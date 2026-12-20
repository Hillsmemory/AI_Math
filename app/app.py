"""
NLP-to-Lean4 辅助证明助手
Streamlit 主入口

Tab1 命题生成：中文命题 → LLM + 编译反馈闭环 → 可编译 Lean4 证明
Tab1.5 结构化形式化：中文命题 → 高可读结构化 Lean4 证明（中文分步注释/命名中间结论/方法总结）
Tab2 证明翻译：Lean4 theorem → 结构化中文讲解
Tab3 证明检查：静态清单 + 真实编译 + #print axioms 伪证明检测
Tab4 项目管理：.lean 扫描 / sorry 定位 / lake build / AI 诊断
Tab5 定理检索与形式化：本地知识库加权检索 → LLM 候选兜底 → Lean 内核 #check 认证 → 陈述级形式化

启动：streamlit run app.py
"""

import base64
import hashlib
import html
import io
import json
import os
import re
import sys
import threading
import time

import pandas as pd
import streamlit as st
from dotenv import load_dotenv

load_dotenv()

# 确保能 import 同目录下的模块
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from agent import ProofAgent, AgentResult, run_demo
from checker_agent import (
    ProofChecker, CheckResult,
    LEVEL_PASS, LEVEL_ERROR, LEVEL_WARNING, LEVEL_INFO,
    SAMPLE_CHECK_CODE,
)
from compiler import LeanCompiler
from llm_client import LLMClient, PRESET_MODELS, model_supports_vision
from project_manager import (
    ProjectManager, ProjectScan, BuildReport,
    build_advisor_prompt, PROJECT_ADVISOR_SYSTEM_PROMPT,
)
from prompts import (
    FORMALIZE_SYSTEM,
    THEOREM_CANDIDATES_SYSTEM,
    build_formalize_fix_prompt,
    build_formalize_prompt,
    build_theorem_candidates_prompt,
    extract_code_from_response,
    extract_theorem_candidates,
)
from theorem_kb import TheoremEntry, get_entry, search_theorems
from translator import LeanTranslator, get_demo_translation


# ============ 导出与 .lean 文件落盘 ============

# 导出证明专用目录：位于 lean-playground 项目内，天然复用其 Lake 环境与 Mathlib 缓存。
# 用 VS Code 以「lean-playground」文件夹为工作区（Open Folder）打开，其中的 .lean 即可直接 `import Mathlib` 验证。
_BASE_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXPORTS_DIR = os.path.join(_BASE_DIR, "exports")

_EXPORT_NAME_SYSTEM = (
    "你是 Lean4 专家。请根据给定的定理声明与证明，起一个简洁、规范的英文文件名"
    "（小写蛇形命名，例如 chain_rule、add_comm、even_square_div4）。"
    "只输出文件名本身，不要 .lean 后缀，不要反引号、代码围栏、解释或其他任何多余字符。"
)


def _sanitize_lean_filename(name: str) -> str:
    """把任意字符串清洗成合法 .lean 文件名（不含扩展名），非法时回退 'proof'。"""
    name = (name or "").strip().strip("`").strip()
    name = name.split("\n")[0].strip()
    name = re.sub(r"[^0-9A-Za-z_\-]+", "_", name)
    name = name.strip("._-")
    return name or "proof"


def _default_lean_name(code: str) -> str:
    """从定理名提取文件名，提取不到则用时间戳兜底。"""
    m = re.search(r"\b(?:theorem|lemma|example|def)\s+([A-Za-z_][\w']*)", code)
    if m:
        return _sanitize_lean_filename(m.group(1))
    return "proof_" + time.strftime("%Y%m%d_%H%M%S")


def _name_from_llm(code: str, llm) -> str | None:
    """让大模型给证明命名；联系不到或返回异常时返回 None。"""
    if llm is None:
        return None
    try:
        out = llm.chat(_EXPORT_NAME_SYSTEM, "定理代码：\n```lean\n" + code[:2000] + "\n```")
    except Exception:
        return None
    return _sanitize_lean_filename(out)


def _resolve_lean_export_name(code: str) -> str:
    """解析导出文件名：优先大模型命名，失败回退默认名；结果按内容哈希缓存。"""
    key = "lean_export_name_" + hashlib.md5(code.encode("utf-8")).hexdigest()
    name = st.session_state.get(key)
    if not name:
        llm = None
        try:
            if api_key:
                llm = LLMClient.from_preset(model_name, api_key=api_key)
        except Exception:
            llm = None
        name = _name_from_llm(code, llm) if llm else None
        if not name:
            name = _default_lean_name(code)
        st.session_state[key] = name
    return name


def _save_lean_export(name: str, code: str) -> str:
    """把证明写入 exports 目录，返回绝对路径。"""
    os.makedirs(EXPORTS_DIR, exist_ok=True)
    path = os.path.join(EXPORTS_DIR, name + ".lean")
    with open(path, "w", encoding="utf-8") as f:
        f.write(code)
    return path


# ============ 页面配置 ============

st.set_page_config(
    page_title="NLP-to-Lean4 辅助证明助手",
    page_icon="∮",
    layout="wide",
    initial_sidebar_state="collapsed",
)

_WS_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# ============ API Key 本地持久化（刷新/重启/换目录启动都不丢） ============
# 存储位置移到用户目录（%APPDATA%），不再放在仓库里，
# 避免 git clean、删仓库重克隆、同步盘回滚等操作把 Key 一并带走。

_KEYS_DIR = os.path.join(
    os.environ.get("APPDATA") or os.path.expanduser("~"), "nlp-lean4"
)
_KEYS_FILE = os.path.join(_KEYS_DIR, "api_keys.json")
# 旧位置（仓库内），首次运行时自动迁移
_LEGACY_KEYS_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), ".api_keys.json")


def _load_saved_keys() -> dict:
    """读取本地保存的 API Key 映射 {env_key: key}（含旧位置一次性迁移）"""
    def _read(path: str) -> dict | None:
        try:
            with open(path, encoding="utf-8") as f:
                data = json.load(f)
            return data if isinstance(data, dict) else None
        except (OSError, ValueError):
            return None

    data = _read(_KEYS_FILE)
    if data is None and os.path.exists(_LEGACY_KEYS_FILE):
        old = _read(_LEGACY_KEYS_FILE)
        if old:
            _write_keys(old)  # 迁移旧文件到新位置
            return old
    return data or {}


def _write_keys(data: dict):
    """原子写入：先写临时文件再 os.replace，避免半截文件覆盖旧数据"""
    try:
        os.makedirs(_KEYS_DIR, exist_ok=True)
        tmp = _KEYS_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False)
        os.replace(tmp, _KEYS_FILE)
    except OSError:
        pass


def _save_key(env_key: str, key: str):
    """把 API Key 合并写入用户目录的存储文件（不在仓库内，不会进版本库）"""
    _write_keys({**_load_saved_keys(), env_key: key})


def _remove_key(env_key: str):
    """删除本地保存的某个 API Key"""
    data = _load_saved_keys()
    data.pop(env_key, None)
    _write_keys(data)


def _save_active_key(env_key: str):
    """记住当前激活的 API Key（刷新页面后仍选中它）"""
    _write_keys({**_load_saved_keys(), "_active_key": env_key})


def _save_model_choice(env_key: str, model: str):
    """记住每把 Key 下用户选的模型（一键一模型，互不影响）"""
    data = _load_saved_keys()
    models = data.get("_models")
    if not isinstance(models, dict):
        models = {}
    if models.get(env_key) == model:
        return
    models[env_key] = model
    data["_models"] = models
    _write_keys(data)


# ============ 图片上传辅助（供支持视觉的模型读取） ============

def _encode_images(files) -> list[str]:
    """把 Streamlit 上传的图片文件转成 data URL 列表"""
    urls: list[str] = []
    for f in files or []:
        try:
            raw = f.read()
        except Exception:
            continue
        if not raw:
            continue
        mime = getattr(f, "type", None) or "image/png"
        b64 = base64.b64encode(raw).decode("ascii")
        urls.append(f"data:{mime};base64,{b64}")
    return urls


def image_uploader(key: str, model: str) -> list[str]:
    """渲染图片上传控件。
    - 模型不支持视觉时：提示并忽略图片，返回空列表
    - 返回当前选中图片的 data URL 列表
    """
    files = st.file_uploader(
        "📷 附加图片（可选，供支持视觉的模型读取，如手写题目/图表）",
        type=["png", "jpg", "jpeg", "webp", "gif"],
        accept_multiple_files=True,
        key=key,
    )
    if not files:
        return []
    if not model_supports_vision(model):
        st.warning(
            f"当前模型 **{model}** 不支持读取图片，已上传的图片将被忽略。"
            "如需读图，请在侧边栏改用支持视觉的模型（DeepSeek Flash / GPT-4o / Qwen VL Max 等）。",
            icon="🖼️",
        )
        return []
    return _encode_images(files)


# ============ 后台任务运行器（让长任务可"随时取消"） ============
# Streamlit 脚本运行期间按钮点击会被排队，无法即时打断。
# 方案：Agent 闭环放到后台线程，界面用 st.fragment 定时轮询渲染进度，
# 「⏹ 停止」按钮在 fragment 内即时响应，置位取消标志，Agent 在最近安全点中止。

_RUNS: dict[str, dict] = {}


def _start_run(run_key: str, agent: ProofAgent, input_text: str, images: list[str] | None):
    """后台线程启动 Agent 闭环"""
    cancel = threading.Event()
    state = {
        "progress": [],          # 只存阶段转换 (round, status)
        "compile_heartbeat": None,  # 编译心跳 (round, secs)，原地更新不堆叠
        "result": None,
        "error": None,
        "done": False,
        "cancel": cancel,
    }
    _RUNS[run_key] = state

    def _on_progress(r, _i, s, detail=None):
        # detail 非 None 表示编译心跳：原地更新秒数，不往列表里堆重复行
        if detail is not None:
            state["compile_heartbeat"] = (r, detail)
        else:
            state["progress"].append((r, s))
            state["compile_heartbeat"] = None  # 新阶段开始，清空上次心跳

    def work():
        try:
            state["result"] = agent.run(
                input_text,
                on_progress=_on_progress,
                images=images,
                should_stop=cancel.is_set,
            )
        except Exception as e:
            state["error"] = str(e)
        finally:
            state["done"] = True

    threading.Thread(target=work, daemon=True).start()


def _render_live_run(run_key: str, result_key: str, label: str):
    """轮询渲染运行状态 + 停止按钮；完成后把结果写入 session_state 并整页重跑"""
    state = _RUNS.get(run_key)
    if not state:
        return

    @st.fragment(run_every=2)
    def _watch():
        if state["done"]:
            _RUNS.pop(run_key, None)
            if state["error"]:
                st.session_state[f"{result_key}_err"] = state["error"]
                st.session_state[result_key] = None
            else:
                st.session_state[result_key] = state["result"]
            st.rerun()

        with st.status(label, expanded=True, state="running"):
            # progress 只含阶段转换 (round, status)；编译心跳单独原地更新
            for r, s in state["progress"]:
                if s == "generating":
                    st.write(f"🔄 第 {r} 轮：调用 LLM {'生成' if r == 1 else '修正'}代码...")
                elif s == "compiling":
                    hb = state.get("compile_heartbeat")
                    if hb and hb[0] == r:
                        secs = hb[1]
                        extra = "（这条提示会原地更新秒数，不代表卡住）" if secs >= 60 else ""
                        st.write(f"⚙️ 第 {r} 轮：Lean 编译检查中... 已等待 {secs} 秒{extra}")
                    else:
                        st.write(f"⚙️ 第 {r} 轮：Lean 编译检查中...")
        if st.button("⏹ 停止", key=f"stop_{run_key}"):
            state["cancel"].set()
            st.toast("已请求停止，将在当前步骤结束后取消", icon="⏹")

    _watch()


# ============ 后台检查运行器（证明检查：编译心跳 + 实时进度） ============

def _start_check_run(run_key: str, checker, code: str, use_llm_review: bool, images: list[str] | None):
    """后台线程启动证明检查；checker.check 的 on_progress 把阶段与编译心跳写进 state"""
    state = {
        "progress": [],            # 阶段列表 ["static", "compiling", "llm"]
        "compile_heartbeat": None,  # 编译心跳秒数
        "result": None,
        "error": None,
        "done": False,
    }
    _RUNS[run_key] = state

    def _on_progress(status, detail=None):
        if detail is not None:
            state["compile_heartbeat"] = detail
        else:
            state["progress"].append(status)
            state["compile_heartbeat"] = None

    def work():
        try:
            state["result"] = checker.check(
                code,
                use_llm_review=use_llm_review,
                images=images,
                on_progress=_on_progress,
            )
        except Exception as e:
            state["error"] = str(e)
        finally:
            state["done"] = True

    threading.Thread(target=work, daemon=True).start()


def _render_check_run(run_key: str, result_key: str, label: str):
    """轮询渲染证明检查进度；完成后写入 session_state 并整页重跑"""
    state = _RUNS.get(run_key)
    if not state:
        return

    @st.fragment(run_every=2)
    def _watch():
        if state["done"]:
            _RUNS.pop(run_key, None)
            if state["error"]:
                st.session_state[f"{result_key}_err"] = state["error"]
                st.session_state[result_key] = None
            else:
                st.session_state[result_key] = state["result"]
            st.rerun()

        with st.status(label, expanded=True, state="running"):
            for s in state["progress"]:
                if s == "static":
                    st.write("🧪 执行静态检查清单...")
                elif s == "compiling":
                    hb = state.get("compile_heartbeat")
                    if hb is not None:
                        st.write(f"⚙️ Lean 编译检查中... 已等待 {hb} 秒（Mathlib 首次加载可能较慢）")
                    else:
                        st.write("⚙️ Lean 编译检查中...")
                elif s == "llm":
                    st.write("🤖 LLM 深度审查中...")

    _watch()


@st.cache_data(show_spinner=False)
def load_env_info() -> tuple[str, str]:
    """读取本环境的 Lean 工具链与 Mathlib 锁定版本（用于展示检索依据）"""
    lean_tc, mathlib_rev = "", ""
    try:
        with open(os.path.join(_WS_DIR, "lean-toolchain"), encoding="utf-8") as f:
            lean_tc = f.read().strip()
    except OSError:
        pass
    try:
        with open(os.path.join(_WS_DIR, "lake-manifest.json"), encoding="utf-8") as f:
            manifest = json.load(f)
        for pkg in manifest.get("packages", []):
            if pkg.get("name") == "mathlib":
                mathlib_rev = (pkg.get("rev") or "")[:12]
                break
    except (OSError, json.JSONDecodeError):
        pass
    return lean_tc, mathlib_rev


# ============ 状态初始化 ============

if "lean_compiler" not in st.session_state:
    st.session_state.lean_compiler = LeanCompiler()
if "last_result" not in st.session_state:
    st.session_state.last_result = None
if "struct_result" not in st.session_state:
    st.session_state.struct_result = None
if "check_result" not in st.session_state:
    st.session_state.check_result = None
# 定理检索相关：签名缓存 / 检索结果 / 形式化结果
if "thm_sig_cache" not in st.session_state:
    st.session_state.thm_sig_cache = {}
if "thm_results" not in st.session_state:
    st.session_state.thm_results = None
if "thm_form" not in st.session_state:
    st.session_state.thm_form = None


# ============ 标题区 ============

st.title("∮ NLP-to-Lean4 辅助证明助手")
st.caption("基于 LLM + Agent 反馈闭环：中文数学命题 ↔ Lean4 形式化证明")

# 状态徽章
compiler = st.session_state.lean_compiler
if compiler.has_mathlib:
    st.success("Lean4 + Mathlib 已就绪（完整模式，支持高级定理）", icon="✅")
elif compiler.available:
    st.success("Lean4 编译器已就绪（核心库模式，不支持 Mathlib 专属定理）", icon="✅")
else:
    st.warning("未检测到 Lean4，将使用静态语法检查（模拟模式）", icon="⚠️")


# ============ Mathlib 预热 ============
# 每次 `lake env lean` 都是新进程，要重新把数 GB 的 Mathlib .olean 读进来。
# 实测：页缓存冷 200s / 热 18s。启动时后台预热一次，避免用户第一轮白等三分钟。

@st.cache_resource(show_spinner=False)
def _prewarm_mathlib(_compiler) -> bool:
    """后台线程跑一次 import Mathlib，把 olean 灌进系统页缓存（仅每进程一次）"""
    def _run():
        try:
            _compiler.compile_code_raw("import Mathlib\n")
        except Exception:
            pass
    threading.Thread(target=_run, daemon=True).start()
    return True


if compiler.has_mathlib:
    _prewarm_mathlib(compiler)


# ============ 定理依赖展示（命题证明 / 结构化形式化 / 证明翻译 共用） ============

def render_dependencies(code: str, cache_key: str = ""):
    """展示该证明**直接依赖**的定理。

    依赖来自 Lean 环境里的证明项：取该定理的 value，遍历其中出现的常量，
    只保留本身是定理（thmInfo）的那些，因此不含递归子/构造子，也不展开间接依赖。
    """
    names = re.findall(r"\b(?:theorem|lemma)\s+([A-Za-z_][\w'.]*)", code or "")
    if not names:
        return

    key = "deps_" + hashlib.md5(((cache_key or "") + (code or "")).encode("utf-8")).hexdigest()
    with st.expander("📚 直接依赖的定理"):
        st.caption("只列该证明直接引用到的定理（取自 Lean 证明项，不展开其间接依赖）")
        if st.button("🔍 分析定理依赖", key=f"btn_{key}"):
            with st.spinner("正在读取 Lean 证明项..."):
                st.session_state[key] = compiler.probe_deps(code, names)
        if key not in st.session_state:
            return
        res = st.session_state[key]
        if res is None:
            st.caption("依赖分析不可用：需要可用的 Lean 内核，且代码需能编译通过")
            return
        for n in names:
            deps = res.get(n)
            if deps is None:
                st.caption(f"`{n}`：未取到依赖（该声明可能未通过编译）")
            elif not deps:
                st.caption(f"`{n}`：没有直接依赖的定理（纯基础构造）")
            else:
                st.markdown(f"**`{n}`** 直接依赖 **{len(deps)}** 个定理")
                st.code("\n".join(deps), language="text")


# 内部/工程性常量的解释性名字（≤20 个字，可带横线）
_DEP_EXPLAIN = {
    "congrArg": "同余引理-函数值相等",
    "congr": "同余引理-整体替换",
    "id": "恒等函数",
    "rfl": "自反性",
    "Eq.ndrec": "等式替换-依赖改写",
    "Eq.mp": "等式前向推导",
    "Eq.mpr": "等式反向推导",
    "Eq.symm": "等式对称性",
    "Eq.trans": "等式传递性",
    "propext": "命题外延公理",
    "Quot.sound": "商类型相等",
    "Quot.lift": "商类型提升",
    "Quot.ind": "商类型归纳",
    "Classical.choice": "选择公理",
    "Classical.em": "排中律",
    "funext": "函数外延性",
    "sorryAx": "未完成占位符",
}


def _dep_label(name: str) -> tuple[str, str]:
    """给依赖定理起名：有正式名字的给正式名字，否则给解释性名字。

    返回 (展示名, 来源)，来源 ∈ {"正式名", "解释名"}。
    解释性名字限制在 20 个字以内（字母名 30 个以内）。
    """
    if name in _DEP_EXPLAIN:
        return _DEP_EXPLAIN[name], "解释名"
    if name.startswith("_private") or name.startswith("_@"):
        return "内部实现引理", "解释名"
    # 带命名空间的（Nat.add_zero / And.intro）都是正式的数学名字
    if "." in name:
        return name, "正式名"
    # 无命名空间的小驼峰常量（congrArg 一类）是工程性工具，给解释性名字
    if name[:1].islower():
        return f"内部辅助-{name}"[:20], "解释名"
    return name, "正式名"


def _export_translation_docx(markdown: str, code: str, deps: list[dict] | None,
                             title: str) -> bytes | None:
    """把证明翻译（Markdown）连同 Lean 原文、依赖定理表导出为 .docx 字节流。

    python-docx 未安装时返回 None，由调用方给出提示。
    """
    try:
        from docx import Document
        from docx.shared import Pt
        from docx.oxml.ns import qn
    except ImportError:
        return None

    doc = Document()

    # 正文中文字体
    normal = doc.styles["Normal"]
    normal.font.name = "微软雅黑"
    normal.font.size = Pt(10.5)
    try:
        normal.element.get_or_add_rPr().rFonts.set(qn("w:eastAsia"), "微软雅黑")
    except Exception:
        pass

    doc.add_heading(title or "证明翻译", level=0)
    doc.add_paragraph(f"生成时间：{time.strftime('%Y-%m-%d %H:%M')}")

    # ---- Lean4 原文 ----
    doc.add_heading("Lean4 原文", level=1)
    p = doc.add_paragraph()
    run = p.add_run(code or "")
    run.font.name = "Consolas"
    run.font.size = Pt(9)

    # ---- 直接依赖的定理 ----
    if deps:
        doc.add_heading("直接依赖的定理", level=1)
        table = doc.add_table(rows=1, cols=3)
        table.style = "Light Grid Accent 1"
        for cell, text in zip(table.rows[0].cells, ("依赖定理", "名称", "来源")):
            cell.text = text
        for row in deps:
            cells = table.add_row().cells
            cells[0].text = str(row.get("依赖定理", ""))
            cells[1].text = str(row.get("名称", ""))
            cells[2].text = str(row.get("来源", ""))

    # ---- 翻译正文（简易 Markdown → Word） ----
    doc.add_heading("翻译讲解", level=1)

    def _write_inline(paragraph, text: str):
        """处理行内 **加粗** 与 `代码`"""
        for part in re.split(r"(\*\*.+?\*\*|`[^`]+`)", text):
            if not part:
                continue
            if part.startswith("**") and part.endswith("**") and len(part) > 4:
                r = paragraph.add_run(part[2:-2])
                r.bold = True
            elif part.startswith("`") and part.endswith("`") and len(part) > 2:
                r = paragraph.add_run(part[1:-1])
                r.font.name = "Consolas"
            else:
                paragraph.add_run(part)

    lines = (markdown or "").splitlines()
    i = 0
    while i < len(lines):
        line = lines[i]
        s = line.strip()

        # 代码块
        if s.startswith("```"):
            block = []
            i += 1
            while i < len(lines) and not lines[i].strip().startswith("```"):
                block.append(lines[i])
                i += 1
            i += 1
            if block:
                cp = doc.add_paragraph()
                cr = cp.add_run("\n".join(block))
                cr.font.name = "Consolas"
                cr.font.size = Pt(9)
            continue

        # 表格
        if s.startswith("|"):
            rows = []
            while i < len(lines) and lines[i].strip().startswith("|"):
                row = [c.strip() for c in lines[i].strip().strip("|").split("|")]
                if not all(set(c) <= set("-: ") for c in row):
                    rows.append(row)
                i += 1
            if rows:
                width = max(len(r) for r in rows)
                t = doc.add_table(rows=0, cols=width)
                t.style = "Light Grid Accent 1"
                for r in rows:
                    cells = t.add_row().cells
                    for j in range(width):
                        cells[j].text = r[j] if j < len(r) else ""
            continue

        if not s:
            i += 1
            continue

        if s.startswith("#"):
            level = len(s) - len(s.lstrip("#"))
            doc.add_heading(s.lstrip("# ").strip(), level=min(level, 4))
        elif s.startswith(("- ", "* ")):
            _write_inline(doc.add_paragraph(style="List Bullet"), s[2:])
        elif re.match(r"^\d+[.)]\s+", s):
            _write_inline(doc.add_paragraph(style="List Number"), re.sub(r"^\d+[.)]\s+", "", s))
        elif s.startswith(">"):
            _write_inline(doc.add_paragraph(style="Intense Quote"), s.lstrip("> ").strip())
        else:
            _write_inline(doc.add_paragraph(), s)
        i += 1

    buf = io.BytesIO()
    doc.save(buf)
    return buf.getvalue()


def render_proof_translation(code: str, cache_key: str = ""):
    """命题证明页的「证明翻译」：中文讲解 + 直接依赖定理的名字标注"""
    st.subheader("📖 证明翻译")
    names = re.findall(r"\b(?:theorem|lemma)\s+([A-Za-z_][\w'.]*)", code or "")
    if not names:
        st.caption("未识别到 theorem/lemma 声明，无法生成翻译")
        return

    base = hashlib.md5(((cache_key or "") + (code or "")).encode("utf-8")).hexdigest()
    dkey, tkey, ekey = "pdeps_" + base, "ptrans_" + base, "ptranserr_" + base

    # ---- 直接依赖的定理（正式名优先，否则解释名） ----
    if st.button("🔍 标出直接依赖的定理", key="pd_" + base):
        _ph = st.empty()
        _ph.caption("⏳ 正在读取 Lean 证明项...（Mathlib 加载较慢，通常 20 秒到 3 分钟）")

        def _hb(sec: int):
            _ph.caption(f"⏳ 正在读取 Lean 证明项...已等待 {sec} 秒（Mathlib 首次加载较慢，请稍候）")

        st.session_state[dkey] = compiler.probe_deps(code, names, on_progress=_hb)
        _ph.empty()

    if dkey in st.session_state:
        res = st.session_state[dkey]
        if res is None:
            st.caption("依赖分析不可用：需要可用的 Lean 内核，且代码需能编译通过")
        else:
            for n in names:
                deps = res.get(n) or []
                if not deps:
                    st.caption(f"`{n}`：没有直接依赖的定理（纯基础构造）")
                    continue
                rows = []
                for d in deps:
                    label, kind = _dep_label(d)
                    rows.append({
                        "依赖定理": d if kind == "正式名" else "（无正式名）",
                        "名称": label,
                        "来源": kind,
                    })
                st.markdown(f"**`{n}`** 直接依赖 **{len(deps)}** 个定理")
                st.table(rows)
        st.caption("说明：只列证明项里直接出现的定理，不展开其间接依赖；"
                   "工程性常量为解释性名字（≤20 字）。")

    # ---- 中文翻译讲解 ----
    if st.button("🈶 生成证明翻译", key="pt_" + base):
        if not api_key:
            st.session_state[ekey] = "需要 API Key 才能生成翻译讲解"
        elif not LLMClient.is_available():
            st.session_state[ekey] = "未安装 openai 包，请运行：pip install openai"
        else:
            with st.spinner("调用 LLM 翻译证明..."):
                try:
                    llm = LLMClient.from_preset(model_name, api_key=api_key)
                    translator = LeanTranslator(
                        llm_client=llm, mathlib_context=compiler.has_mathlib
                    )
                    r = translator.translate(code)
                    if r.success:
                        st.session_state[tkey] = r.markdown
                        st.session_state.pop(ekey, None)
                    else:
                        st.session_state[ekey] = r.error or "翻译失败"
                except Exception as e:
                    st.session_state[ekey] = str(e)

    _err = st.session_state.get(ekey)
    if _err:
        st.warning(f"翻译失败：{_err}")
    _md = st.session_state.get(tkey)
    if _md:
        st.markdown(_md)

        # 导出为 Word：把翻译正文 + Lean 原文 + 依赖定理表一起写进 .docx
        _dep_rows = None
        _deps = st.session_state.get(dkey)
        if _deps:
            _dep_rows = []
            for _n in names:
                for _dep in (_deps.get(_n) or []):
                    _label, _kind = _dep_label(_dep)
                    _dep_rows.append({
                        "依赖定理": _dep if _kind == "正式名" else "（无正式名）",
                        "名称": _label,
                        "来源": _kind,
                    })
        _docx = _export_translation_docx(
            _md, code, _dep_rows, f"证明翻译：{names[0]}"
        )
        if _docx is None:
            st.caption("未安装 python-docx，无法导出 Word（pip install python-docx）")
        else:
            st.download_button(
                label="📥 导出为 Word 文档",
                data=_docx,
                file_name=f"证明翻译_{names[0]}.docx",
                mime="application/vnd.openxmlformats-officedocument.wordprocessingml.document",
                key="dl_" + base,
            )


# ============ 侧边栏设置 ============

with st.sidebar:
    st.header("⚙️ 设置")

    # ---- 多 API 配置：一把 Key 一个配置项，点选 Key 后再选其下模型 ----
    st.subheader("🔑 API 配置")
    _saved_keys = _load_saved_keys()
    model_keys = list(PRESET_MODELS.keys())

    # 服务商显示名（按 Key 的环境变量名分组）
    _PROVIDER_NAMES = {
        "OPENAI_API_KEY": "OpenAI",
        "DEEPSEEK_API_KEY": "DeepSeek",
        "QWEN_API_KEY": "通义千问",
        "MOONSHOT_API_KEY": "Kimi",
    }

    def _key_for(env_key: str) -> str:
        """本地记忆优先，其次环境变量"""
        return _saved_keys.get(env_key, "") or os.getenv(env_key, "")

    def _mask(k: str) -> str:
        return k if len(k) <= 8 else f"{k[:4]}…{k[-4:]}"

    # 按 PRESET_MODELS 声明顺序，把模型归组到各自的 Key 下
    _env_order: list[str] = []
    _env_models: dict[str, list[str]] = {}
    for _m in model_keys:
        _e = PRESET_MODELS[_m]["env_key"]
        if _e not in _env_models:
            _env_models[_e] = []
            _env_order.append(_e)
        _env_models[_e].append(_m)

    # 已配置 Key 的服务商：一把 Key = 一个配置项
    configured_envs = [e for e in _env_order if _key_for(e)]

    # 激活 Key：优先上次点选的；兼容旧字段（_active 曾存模型名）
    _active_env = _saved_keys.get("_active_key", "")
    if _active_env not in configured_envs:
        _old = _saved_keys.get("_active", "")
        if _old in PRESET_MODELS and PRESET_MODELS[_old]["env_key"] in configured_envs:
            _active_env = PRESET_MODELS[_old]["env_key"]
    if _active_env not in configured_envs:
        _active_env = ""

    if configured_envs:
        _default_env = (
            _active_env
            or ("DEEPSEEK_API_KEY" if "DEEPSEEK_API_KEY" in configured_envs else configured_envs[0])
        )
        active_env = st.radio(
            "当前使用的 API Key（点选切换）",
            options=configured_envs,
            index=configured_envs.index(_default_env),
            format_func=lambda e: f"{_PROVIDER_NAMES.get(e, e)} · {_mask(_key_for(e))}",
            key="api_active_env",
        )
        if active_env != _saved_keys.get("_active_key"):
            _save_active_key(active_env)

        # 第二级：这把 Key 下可用的模型，记住各自上次的选择
        _ms = _env_models[active_env]
        _models_pref = _saved_keys.get("_models")
        _pref = _models_pref.get(active_env, "") if isinstance(_models_pref, dict) else ""
        if _pref not in _ms and _saved_keys.get("_active", "") in _ms:
            _pref = _saved_keys["_active"]  # 首次迁移：沿用旧字段记住的模型
        model_name = st.selectbox(
            "使用的模型",
            options=_ms,
            index=_ms.index(_pref) if _pref in _ms else 0,
            format_func=lambda k: PRESET_MODELS[k]["label"],
            key=f"api_model_{active_env}",
        )
        _save_model_choice(active_env, model_name)
    else:
        _default_model = "deepseek-chat" if "deepseek-chat" in model_keys else model_keys[0]
        model_name = st.selectbox(
            "LLM 模型",
            options=model_keys,
            index=model_keys.index(_default_model),
            format_func=lambda k: f"{k} - {PRESET_MODELS[k]['label']}",
            help="尚未配置任何 API Key：可在下方「管理 API Key」添加，或直接使用演示模式",
        )

    # 当前激活模型的可用 Key
    api_key = _key_for(PRESET_MODELS[model_name]["env_key"])

    # ---- 管理 API Key：按服务商增删 Key ----
    with st.expander("🗂 管理 API Key", expanded=not configured_envs):
        manage_env = st.selectbox(
            "服务商（一把 Key 一个账号）",
            options=_env_order,
            index=_env_order.index("DEEPSEEK_API_KEY") if "DEEPSEEK_API_KEY" in _env_order else 0,
            format_func=lambda e: f"{_PROVIDER_NAMES.get(e, e)}（{_env_models[e][0]} 等 {len(_env_models[e])} 个模型）",
            key="api_manage_env",
        )
        _m_cur = _key_for(manage_env)
        if _m_cur:
            _src = "本地记忆" if _saved_keys.get(manage_env) else "环境变量"
            st.caption(f"当前可用：`{_mask(_m_cur)}`（来自{_src}）")
        new_key = st.text_input(
            "新 API Key",
            type="password",
            placeholder=f"填入 {manage_env} 的 Key",
            key="api_manage_key",
        )
        col_save, col_del = st.columns(2)
        with col_save:
            if st.button("💾 保存并启用", use_container_width=True, key="api_save"):
                k = (new_key or "").strip()
                if not k:
                    st.warning("请先输入 Key")
                else:
                    _save_key(manage_env, k)
                    _save_active_key(manage_env)
                    st.rerun()
        with col_del:
            if st.button("🗑 删除本地 Key", use_container_width=True, key="api_del"):
                if _saved_keys.get(manage_env):
                    _remove_key(manage_env)
                    if "api_active_env" in st.session_state:
                        del st.session_state["api_active_env"]
                    st.rerun()
                else:
                    st.info("该服务商没有本地保存的 Key（可能来自环境变量，无法在此删除）")

    # 高级参数
    max_iter = st.slider("最大迭代次数", min_value=1, max_value=10, value=5, step=1)
    use_few_shot = st.checkbox("使用 Few-shot 示例", value=True)

    st.divider()

    # 命题生成演示按钮
    st.subheader("命题生成演示")
    demo_btn_add = st.button("演示：加法交换律", use_container_width=True, key="demo_gen_add")
    demo_btn_even = st.button("演示：偶数平方", use_container_width=True, key="demo_gen_even")

    # 翻译演示选择
    st.subheader("证明翻译演示")
    demo_trans_keys = ["add_zero", "zero_add", "and_comm", "even_square_div4"]
    demo_trans_labels = ["add_zero (rfl)", "zero_add (simp)", "and_comm (↔证明)", "even_square_div4"]
    demo_trans_choice = st.selectbox(
        "预置示例",
        options=demo_trans_keys,
        format_func=lambda k: demo_trans_labels[demo_trans_keys.index(k)],
        key="demo_trans_choice",
    )

    st.divider()
    lean_tc, mathlib_rev = load_env_info()
    st.caption(f"Lean 工具链：`{lean_tc or '未检测到'}`")
    st.caption(f"Mathlib rev：`{mathlib_rev or '未锁定'}`")


# ---- 依赖网：从 FirstOrder.lean 源码解析"谁引用了谁的证明" ----

_FOL_DECL_RE = re.compile(
    r"^(?:private\s+|protected\s+)?(def|theorem|abbrev|inductive)\s+([A-Za-z_][\w'.]*)")
_FOL_NS_RE = re.compile(r"^namespace\s+([A-Za-z_][\w'.]*)\s*$")
_FOL_END_RE = re.compile(r"^end(?:\s+([A-Za-z_][\w'.]*))?\s*$")
_FOL_TOK_RE = re.compile(r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*")
_FOL_NS_STYLE = {
    "Derive": ("#dbeafe", "#1e3a8a"),
    "Q": ("#dcfce7", "#14532d"),
    "Thm": ("#fef3c7", "#78350f"),
}
# 其它项目（通用 .lean 文件）按命名空间轮流取色
_FOL_PALETTE = [
    ("#dbeafe", "#1e3a8a"), ("#dcfce7", "#14532d"), ("#fef3c7", "#78350f"),
    ("#fae8ff", "#701a75"), ("#e0f2fe", "#075985"), ("#fee2e2", "#7f1d1d"),
]


def _safe_join(root: str, rel: str) -> str | None:
    """把用户输入的相对路径安全地拼到 root 下；越界（../、绝对路径）返回 None。"""
    root_abs = os.path.abspath(root)
    p = os.path.abspath(os.path.join(root_abs, (rel or "").replace("\\", "/")))
    if p == root_abs or p.startswith(root_abs + os.sep):
        return p
    return None


def _preceding_doc(raw_lines: list[str], idx: int) -> str:
    """取声明正上方那一段 `/- ... -/` 或 `/-- ... -/` 注释的首行文字（中文说明）。"""
    j = idx - 1
    while j >= 0 and raw_lines[j].strip() == "":
        j -= 1
    if j < 0 or "-/" not in raw_lines[j]:
        return ""
    k = j
    while k >= 0 and "/-" not in raw_lines[k]:
        k -= 1
    if k < 0:
        return ""
    for ln in raw_lines[k:j + 1]:
        ln = ln.strip().lstrip("/-!").strip().replace("-/", "").strip()
        if ln and not ln.startswith("-"):
            return ln[:16]
    return ""


def _short_label(s: str) -> str:
    """把一段中文说明压成 16 字以内的节点标签：优先取冒号前的短语，其次取公式前的短语。"""
    s = s.replace("**", "").replace("`", "").strip()
    for sep in ("：", "；", ":"):
        i = s.find(sep)
        if 1 < i <= 14:
            return s[:i].strip()
    i = s.find(" ")
    if i >= 3:
        return s[:i].strip()
    return s[:16].strip()


def _lean_file_title(raw: str) -> str:
    """从一个 .lean 文件开头的模块注释里抽取中文短标题（取第一个 `# ` 标题行）。

    没有标题时退回注释块的第一句，再退回空串。
    """
    m = re.search(r"/-!?(.*?)-/", raw, flags=re.S)
    if not m:
        return ""
    body = m.group(1)
    for ln in body.splitlines():
        ln = ln.strip()
        if ln.startswith("#"):
            return ln.lstrip("#").strip()[:16]
    for ln in body.splitlines():
        ln = ln.strip().lstrip("#").strip()
        if ln:
            return ln[:16]
    return ""


def _fol_collect(paths: list[str]) -> dict[str, dict]:
    """把若干 .lean 文件里声明的 def/theorem/abbrev/inductive 收集成一张表。

    键是完整名字（命名空间用 `.` 连接）；每项含 file/line/end，便于回读源码片段，
    另带 `title`（该文件模块注释里的中文短标题，用作图上节点的中文注释）。
    """
    decls: dict[str, dict] = {}
    for path in paths:
        try:
            with open(path, encoding="utf-8") as f:
                raw = f.read()
        except OSError:
            continue
        _title = _lean_file_title(raw)
        _raw_lines = raw.splitlines()
        raw = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), raw, flags=re.S)
        lines = [re.sub(r"--.*$", "", ln) for ln in raw.splitlines()]

        ns: list[str] = []
        cur: dict | None = None
        for idx, ln in enumerate(lines):
            m = _FOL_NS_RE.match(ln)
            if m:
                if cur is not None:
                    cur["end"] = idx
                    cur = None
                ns.append(m.group(1))
                continue
            if _FOL_END_RE.match(ln):
                if cur is not None:
                    cur["end"] = idx
                    cur = None
                if len(ns) > 1:
                    ns.pop()
                continue
            m = _FOL_DECL_RE.match(ln)
            if m:
                if cur is not None:
                    cur["end"] = idx
                full = ".".join(ns + [m.group(2)])
                cur = {"full": full, "short": m.group(2), "ns": ns[-1] if ns else "",
                       "kind": m.group(1), "lines": [ln], "ord": len(decls),
                       "line": idx, "end": len(lines), "file": path,
                       "header": _title,
                       "doc": _preceding_doc(_raw_lines, idx)}
                decls[full] = cur
                continue
            if cur is None:
                continue
            if ln == "" or ln[:1] in (" ", "\t"):
                cur["lines"].append(ln)      # 缩进行属于当前声明
            else:
                cur["end"] = idx             # 顶层其它命令：声明结束
                cur = None
    return decls


def _fol_build_nodes(decls: dict[str, dict], require_derive: bool = True) -> list[dict]:
    """在收集好的声明表上解析"谁引用了谁的证明"，返回按源码顺序排好的节点列表。"""
    items = {
        k: v for k, v in decls.items()
        if v["kind"] != "inductive"
        and (not require_derive or "Derive" in "\n".join(v["lines"]))
    }
    by_short: dict[str, list[str]] = {}
    for k, v in items.items():
        by_short.setdefault(v["short"], []).append(k)
    _file_count: dict[str, int] = {}
    for v in items.values():
        _file_count[v["file"]] = _file_count.get(v["file"], 0) + 1

    _roots = sorted({k.split(".")[0] for k in items}) or ["FOL"]

    def _prefixes(nsname: str) -> list[str]:
        out: list[str] = []
        for r in _roots:
            out += [r + ".", r + "." + nsname + "."]
        return out

    out: list[dict] = []
    for k, v in items.items():
        body = "\n".join(v["lines"])
        found: list[str] = []
        for tok in set(_FOL_TOK_RE.findall(body)):
            cand: str | None = None
            if tok in items:
                cand = tok
            elif "." in tok:                     # 省略了命名空间前缀
                for pre in _prefixes(v["ns"]):
                    if pre + tok in items:
                        cand = pre + tok
                        break
            else:
                same = [x for x in by_short.get(tok, []) if items[x]["ns"] == v["ns"]]
                pool = same or by_short.get(tok, [])
                if len(pool) == 1:
                    cand = pool[0]
            if cand and cand != k:
                found.append(cand)
        # 一文件一条证明时用文件标题（更精炼），文件里有多条声明时用声明上方注释
        _one_per_file = _file_count.get(v["file"], 0) == 1
        title = (v.get("header") if _one_per_file and v.get("header") else
                 v.get("doc") or v.get("header") or "")
        out.append({"full": k, "short": v["short"], "ns": v["ns"], "ord": v["ord"],
                    "line": v["line"], "end": v["end"], "file": v["file"],
                    "kind": v.get("kind", ""),
                    "title": _short_label(title),
                    "deps": sorted(set(found), key=lambda x: items[x]["ord"])})
    return out


def _fol_parse_deps(path: str, require_derive: bool = True) -> list[dict]:
    """解析单个 .lean 文件里的已证条目及其直接依赖。"""
    return _fol_build_nodes(_fol_collect([path]), require_derive)


def _fol_parse_deps_multi(paths: list[str], require_derive: bool = True) -> list[dict]:
    """解析一组 .lean 文件（同一项目的模块化工程），依赖可以跨文件。

    `require_derive=True`（一阶逻辑项目）：只保留签名或证明体中出现 `Derive` 的
    证明级引理；`require_derive=False`（通用项目）：保留所有 def/theorem/abbrev。
    """
    return _fol_build_nodes(_fol_collect(paths), require_derive)


def _fol_dep_fig(nodes: list[dict], show_meta: bool = True):
    """把依赖关系画成可点击的分层有向图（Plotly）。

    返回 (figure, 节点数, 边数, 层数)；点击某个节点后 figure 会通过
    `on_select` 把该节点的 `customdata`（完整名字）回传给 Streamlit。
    """
    if not show_meta:
        nodes = [n for n in nodes if n["ns"] == "Thm"]
    meta = {n["full"]: n for n in nodes}
    deps = {n["full"]: [d for d in n["deps"] if d in meta] for n in nodes}
    if not meta:
        return None, 0, 0, 0

    level: dict[str, int] = {}

    def lvl(n: str) -> int:
        if n not in level:
            level[n] = 0 if not deps[n] else 1 + max(lvl(x) for x in deps[n])
        return level[n]

    for n in deps:
        lvl(n)
    maxl = max(level.values())

    rows: dict[int, list[str]] = {}
    for n in sorted(deps, key=lambda x: meta[x]["ord"]):
        rows.setdefault(level[n], []).append(n)

    xs: dict[str, float] = {}
    for _, names in rows.items():
        x = 0.0
        for n in names:
            xs[n] = x
            x += max(3.0, 0.22 * len(meta[n]["short"]) + 1.2)

    import plotly.graph_objects as go

    fig = go.Figure()
    ex, ey, n_edges = [], [], 0
    for n, ds in deps.items():
        for d in ds:
            ex += [xs[d], xs[n], None]
            ey += [level[d], level[n], None]
            n_edges += 1
    fig.add_trace(go.Scatter(
        x=ex, y=ey, mode="lines", hoverinfo="skip", showlegend=False,
        line=dict(color="#c9cfdb", width=0.9),
    ))

    _names = {"Derive": "Derive 元推演层", "Q": "Q 量词工具层", "Thm": "Thm 内定理"}
    for _i, ns in enumerate(sorted({meta[k]["ns"] for k in deps})):
        group = [n for n in deps if meta[n]["ns"] == ns]
        if not group:
            continue
        fill, ink = _FOL_NS_STYLE.get(ns) or _FOL_PALETTE[_i % len(_FOL_PALETTE)]
        hover = []
        for n in group:
            tip = f"{meta[n]['full']}　·　L{level[n]}"
            if meta[n].get("title"):
                tip = f"{meta[n]['title']}　|　{tip}"
            tip += ("　← " + "、".join(d.rsplit(".", 1)[-1] for d in deps[n])) if deps[n] \
                else "　（只由公理 / MP / Gen 搭出）"
            hover.append(tip)
        fig.add_trace(go.Scatter(
            x=[xs[n] for n in group], y=[level[n] for n in group],
            mode="markers+text",
            marker=dict(size=11, color=fill, line=dict(color=ink, width=1.2), symbol="square"),
            text=[meta[n]["short"] + (f"<br>{meta[n]['title']}" if meta[n].get("title") else "")
                  for n in group],
            textposition="bottom center",
            textfont=dict(size=8, color="#374151"),
            customdata=group,
            hovertext=hover, hoverinfo="text",
            name=_names.get(ns, ns),
        ))

    fig.update_layout(
        height=int(min(1400, 92 * (maxl + 1) + 70)),
        margin=dict(l=8, r=8, t=34, b=8),
        plot_bgcolor="#ffffff", paper_bgcolor="#ffffff",
        xaxis=dict(visible=False, fixedrange=False),
        yaxis=dict(visible=False, fixedrange=False, range=[-0.55, maxl + 0.55]),
        legend=dict(orientation="h", y=1.02, x=0, font=dict(size=11)),
        hoverlabel=dict(font_size=11, bgcolor="#ffffff"),
        dragmode=False,             # 关掉拖拽层，点击才能落到节点上
        clickmode="event+select",   # 单击即选中该节点，触发 on_select 回传
    )
    return fig, len(deps), n_edges, maxl + 1


_DIALOG_SHOWN: list[bool] = [False]   # 每次脚本重跑都会重新初始化


def _open_proof_dialog(*args):
    """同一次 rerun 里最多弹一个证明窗口。

    Streamlit 规定同一时刻只能开一个 dialog，而「项目管理」与「一阶逻辑」
    两处依赖网在每次 rerun 都会执行，若两边都还有待处理的选中项就会撞车，
    报 Only one dialog is allowed to be opened at the same time。
    """
    if _DIALOG_SHOWN[0]:
        return
    _DIALOG_SHOWN[0] = True
    _fol_proof_dialog(*args)


def _dep_new_pick(key: str, ev) -> str | None:
    """从 Plotly 的 selection 里取出「本次新点中的节点」。

    Plotly 的选中状态会留在 session_state 里，之后任何一次 rerun（改输入框、
    切标签页、点别处按钮）都会带着同一个 selection，导致证明窗口反复弹出。
    这里用 last-pick 记账，只在选中项发生变化时返回一次。
    """
    pts = ((ev or {}).get("selection") or {}).get("points") or []
    if not pts:
        st.session_state.pop(f"{key}__last", None)
        return None
    picked = pts[0].get("customdata")
    if not picked or st.session_state.get(f"{key}__last") == picked:
        return None
    st.session_state[f"{key}__last"] = picked
    return picked


_FOL_NS_CATEGORY = {"Derive": "元定理", "Q": "逻辑内定理", "Thm": "逻辑内定理"}


def _node_intro(node: dict, fol: bool) -> str:
    """生成弹窗右上角的一行简短介绍。

    - 一阶逻辑项目：按命名空间分「元定理」（`Derive` 元推演层，如演绎定理、三段论）
      与「逻辑内定理」（`Thm` 内定理 + `Q` 量词工具层，证明的是 ⊢ φ 形式的定理），
      其余（`Basic` / `Print` 等）标「定义」；
    - 其它项目（如皮亚诺算术）：定理标「命题」，`def` / `abbrev` / `inductive` 标「定义」。

    冒号后面取节点已有的中文短标签，没有则退回 Lean 声明的短名。
    """
    _title = (node.get("title") or "").strip() or node.get("short") or node["full"]
    if fol:
        _cat = _FOL_NS_CATEGORY.get(node.get("ns") or "", "定义")
    elif (node.get("kind") or "").lower() in ("def", "abbrev", "inductive"):
        _cat = "定义"
    else:
        _cat = "命题"
    return f"{_cat}：{_title}"


_DOC_CACHE: dict[str, tuple] = {}


def _scan_docs(path: str) -> tuple[list, str]:
    """扫出一个 .lean 文件里的全部文档注释：声明上方的 `/-- -/` 与文件头的 `/-! -/`。"""
    try:
        _mt = os.path.getmtime(path)
    except OSError:
        return [], ""
    _hit = _DOC_CACHE.get(path)
    if _hit and _hit[0] == _mt:
        return _hit[1], _hit[2]
    try:
        _lines = open(path, encoding="utf-8").read().splitlines()
    except OSError:
        return [], ""
    _docs: list[tuple] = []
    _module = ""
    _i = 0
    while _i < len(_lines):
        _s = _lines[_i].lstrip()
        if _s.startswith(("/-!", "/--")):
            _j = _i
            while _j < len(_lines) and "-/" not in _lines[_j]:
                _j += 1
            _txt = "\n".join(_lines[_i:_j + 1])
            if _s.startswith("/-!"):
                _module = _txt
            else:
                _docs.append((_i, _j, _txt))
            _i = _j + 1
            continue
        _i += 1
    _DOC_CACHE[path] = (_mt, _docs, _module)
    return _docs, _module


def _doc_fields(doc: str) -> dict[str, str]:
    """把文档注释拆成 {字段名: 内容}，字段形如 `**命题**：…`。"""
    _body = re.sub(r"^\s*/-+!?", "", doc.strip())
    _body = re.sub(r"-/\s*$", "", _body).strip()
    _out: dict[str, str] = {}
    for _part in re.split(r"\n(?=\*\*[^*\n]{1,10}\*\*)", _body):
        _m = re.match(r"\*\*([^*\n]+)\*\*\s*[：:]\s*([\s\S]*)", _part.strip())
        if _m:
            _out[_m.group(1).strip()] = re.sub(r"\s*\n\s*", " ", _m.group(2)).strip()
    return _out


def _standard_proof_md(path: str, decl_line: int) -> str:
    """取该声明自己（或所在文件）的中文说明，整理成「要证 / 证 / 依赖」的标准写法。"""
    if not path:
        return ""
    _docs, _module = _scan_docs(path)
    _best = None
    for _a, _b, _txt in _docs:
        if _b < decl_line and (_best is None or _b > _best[1]):
            _best = (_a, _b, _txt)
    _decl_doc = _best[2] if (_best and decl_line - _best[1] <= 6) else ""
    _doc = _decl_doc or _module
    _f = _doc_fields(_doc)
    if not (_f.get("命题") or _f.get("证明思路") or _f.get("内容")) and _module:
        _mf = _doc_fields(_module)
        if _mf.get("命题") or _mf.get("证明思路"):
            _f, _doc = _mf, _module
    _claim = _f.get("命题") or _f.get("内容") or ""
    _idea = _f.get("证明思路") or _f.get("设计说明") or ""
    _deps = _f.get("依赖") or ""
    _rows = []
    if _claim:
        _rows.append(f"- **要证**：{_claim}")
    if _idea:
        _rows.append("- **证**：" + _idea.replace(" * ", "\n    - "))
    if _deps:
        _rows.append(f"- **用到**：{_deps}")
    if _rows:
        return "\n".join(_rows)
    _plain = re.sub(r"^\s*/-+!?", "", _doc.strip())
    _plain = re.sub(r"-/\s*$", "", _plain).strip()
    _plain = re.sub(r"\s*\n\s*", " ", _plain)
    _plain = _plain.replace(" * ", "\n- ")
    return f"- {_plain}" if _plain else "- **说明**：该条目是定义或工具函数，无独立证明；作用见上方源码。"


@st.dialog("节点证明", width="large")
def _fol_proof_dialog(full: str, snippet: str, lo: int, hi: int,
                      deps_txt: str, users_txt: str, intro: str = "",
                      path: str = ""):
    """点击依赖网节点后弹出的证明窗口。"""
    _h1, _h2 = st.columns([3, 2])
    with _h1:
        st.markdown(f"**`{full}`**　·　源码第 {lo}–{hi} 行")
    with _h2:
        if intro:
            st.markdown(
                "<div style='text-align:right;font-size:0.9rem;color:#1e3a8a'>"
                f"📌 {html.escape(intro)}</div>",
                unsafe_allow_html=True,
            )
    _d1, _d2 = st.columns(2)
    with _d1:
        st.markdown("**直接依赖**：" + deps_txt)
    with _d2:
        st.markdown("**被以下条目引用**：" + users_txt)
    st.code(snippet, language="lean")
    _std = _standard_proof_md(path, lo - 1)
    if _std:
        st.markdown("**📐 标准写法（数学记号）**")
        st.markdown(_std)
    st.caption("右上角一行是这条目的分类：一阶逻辑分「元定理」（演绎定理等导出规则）与"
               "「逻辑内定理」（⊢ φ 形式的定理），其它工程称「命题」。"
               "`theorem ... := by` / `def ... :=` 下面是完整证明；"
               "「标准写法」把它翻成人读的数学写法（要证什么、怎么证、用到哪些引理）。"
               "「直接依赖」是它调用过的引理，「被以下条目引用」是把它的结论当引理用的条目。"
               "关闭本窗口后不会自己再弹；要重看同一条目，先在图上空白处点一下，再点该节点。")


# ============ Tab 结构 ============

tab_gen, tab_struct, tab_trans, tab_chk, tab_proj, tab_theorem, tab_fol, tab_lean_ax = st.tabs(
    ["🪄 命题证明", "📐 结构化形式化", "📖 证明翻译", "🔍 证明检查", "📁 项目管理",
     "📚 定理检索与形式化", "🧩 一阶逻辑", "🧬 Lean 4 公理体系"]
)


# =====================================================
# Tab 1：命题生成
# =====================================================
with tab_gen:
    st.subheader("📝 命题输入")
    user_input = st.text_area(
        "在此输入中文自然语言数学命题",
        height=120,
        placeholder="例如：证明：对任意自然数 n，n + 0 = n",
        label_visibility="collapsed",
        key="gen_user_input",
    )

    gen_images = image_uploader("gen_images", model_name)

    col_run, col_hint = st.columns([1, 3])
    with col_run:
        run_btn = st.button("🚀 开始生成", type="primary", use_container_width=True, key="gen_run")
    with col_hint:
        st.caption("按 Ctrl+Enter 快速提交 · 演示模式无需 API Key")


    # ============ 执行逻辑 ============

    def execute_demo(demo_key: str):
        """演示模式：直接返回预置结果"""
        with st.status(f"运行演示：{demo_key}", expanded=True) as status:
            st.write("📥 加载预置迭代序列...")
            result = run_demo(demo_key)
            st.write(f"✅ 共 {result.total_rounds} 轮迭代，最终{'通过' if result.pass_compilation else '未通过'}编译")
            status.update(label="演示完成", state="complete")
        return result


    def _launch(input_text: str, images: list[str] | None, structured: bool, run_key: str):
        """构造 Agent 并后台启动（可取消）；structured=True 时生成高可读结构化证明"""
        llm = LLMClient.from_preset(model_name, api_key=api_key)
        agent = ProofAgent(
            llm_client=llm,
            compiler=st.session_state.lean_compiler,
            max_iterations=max_iter,
            use_few_shot=use_few_shot,
            structured=structured,
        )
        _start_run(run_key, agent, input_text, images)


    # 触发执行
    if demo_btn_add:
        st.session_state.last_result = execute_demo("加法交换律")
    elif demo_btn_even:
        st.session_state.last_result = execute_demo("偶数平方")
    elif run_btn:
        if not user_input.strip() and not gen_images:
            st.error("请先输入数学命题，或上传一张题目图片（需视觉模型）")
        elif not api_key:
            st.info("未填入 API Key，自动进入演示模式")
            demo_key = "加法交换律"
            if "偶数" in user_input or "平方" in user_input:
                demo_key = "偶数平方"
            st.session_state.last_result = execute_demo(demo_key)
        else:
            if not LLMClient.is_available():
                st.error("未安装 openai 包，请运行：pip install openai")
            else:
                # 只传图未输文字时，指示模型先读图
                input_text = user_input.strip()
                if not input_text and gen_images:
                    input_text = (
                        "数学题目见所附图片。请先读取并转录图片中的题目，"
                        "再将其形式化为 Lean4 定理并给出证明。"
                    )
                _launch(input_text, gen_images, structured=False, run_key="gen")

    # 后台任务进行中：实时进度 + ⏹ 停止
    _render_live_run("gen", "last_result", "🤖 Agent 反馈闭环运行中...")
    _gen_err = st.session_state.pop("last_result_err", None)
    if _gen_err:
        st.error(f"错误：{_gen_err}")


    # ============ 结果展示 ============

    def render_result(result: AgentResult):
        """渲染执行结果"""
        st.divider()

        # 摘要
        if getattr(result, "cancelled", False):
            st.warning(
                f"⏹ **已手动取消**（进行到第 {result.total_rounds} 轮，下方保留已有中间结果）",
                icon="⏹",
            )
        elif result.pass_compilation:
            st.success(
                f"✅ **编译通过！** 经过 {result.total_rounds} 轮迭代，Lean4 代码编译成功"
                + ("" if result.lean4_available else "（模拟模式）"),
                icon="✅",
            )
        else:
            st.warning(
                f"⚠️ **未通过编译** 经过 {result.total_rounds} 轮迭代，代码仍有编译错误，请查看迭代历史"
                + ("" if result.lean4_available else "（模拟模式）"),
                icon="⚠️",
            )

        # 最终代码
        st.subheader("📄 最终 Lean4 代码")
        if result.final_explanation:
            st.info(f"💡 {result.final_explanation}")
        st.code(result.final_code, language="lean")
        render_proof_translation(result.final_code, "gen")

        col_dl, col_tr = st.columns([1, 1])
        with col_dl:
            _code = result.final_code
            _name = _resolve_lean_export_name(_code)
            _save_lean_export(_name, _code)
            st.download_button(
                label="📥 导出为 .lean 文件",
                data=_code,
                file_name=_name + ".lean",
                mime="text/plain",
            )
            st.caption(f"已保存到 `exports/{_name}.lean`，用 VS Code 打开 lean-playground 文件夹即可验证")
        with col_tr:
            st.caption("💡 可在「证明检查」Tab 一键填充此结果做深度检查")

        # 迭代历史
        st.subheader(f"🔄 Agent 迭代历史（共 {len(result.iterations)} 轮）")

        if not result.iterations:
            st.info("无迭代记录")
            return

        for it in result.iterations:
            title = f"第 {it.round} 轮"
            if it.compilation.success:
                title += " ✅ 编译通过"
            else:
                title += f" ❌ {len(it.compilation.errors)} 个错误"

            with st.expander(title, expanded=(it.round == 1)):
                if it.explanation:
                    st.markdown(f"**💡 说明**：{it.explanation}")
                st.code(it.code, language="lean")
                if it.compilation.errors:
                    st.markdown(f"**❌ 编译错误 ({len(it.compilation.errors)})**")
                    for i, err in enumerate(it.compilation.errors):
                        st.markdown(f"- `{err}`")
                        if i < len(it.compilation.error_explanations):
                            st.markdown(f"  - 💡 {it.compilation.error_explanations[i]}")
                if it.compilation.warnings:
                    st.markdown(f"**⚠️ 警告 ({len(it.compilation.warnings)})**")
                    for i, warn in enumerate(it.compilation.warnings):
                        st.markdown(f"- `{warn}`")
                        if i < len(it.compilation.warning_explanations):
                            st.markdown(f"  - 💡 {it.compilation.warning_explanations[i]}")
                if it.round == 1:
                    st.caption("（初始生成）")
                else:
                    st.caption("（基于上一轮错误修正）")


    result: AgentResult | None = st.session_state.last_result
    if not result:
        st.divider()
        st.markdown("""
        ### 👋 欢迎使用 — 命题证明

        **使用流程**：
        1. 在上方填入中文数学命题
        2. 点击 **🚀 开始生成**（无 API Key 时自动进入演示模式）
        3. LLM + Agent 自动迭代：生成代码 → 编译检查 → 错误反馈 → 修正 → 直到通过

        **演示模式**：侧边栏「命题生成演示」按钮
        """)
    else:
        render_result(result)


# =====================================================
# Tab 1.5：结构化形式化（自然语言 → 高可读结构化 Lean4 证明）
# =====================================================
with tab_struct:
    st.subheader("📐 自然语言 → 结构化 Lean4 证明")
    st.caption(
        "生成**可读性极高**的结构化证明：docstring 定理说明、`-- 第 N 步` 中文分步注释、"
        "命名中间结论、复杂命题拆辅助引理、末尾方法总结；同样经过 Lean 编译修正闭环"
    )

    struct_input = st.text_area(
        "在此输入中文自然语言数学命题",
        height=120,
        placeholder="例如：证明：若 n 是偶数，则 n² 是 4 的倍数",
        label_visibility="collapsed",
        key="struct_user_input",
    )

    struct_images = image_uploader("struct_images", model_name)

    col_srun, col_shint = st.columns([1, 3])
    with col_srun:
        struct_run_btn = st.button("🧩 生成结构化证明", type="primary", use_container_width=True, key="struct_run")
    with col_shint:
        st.caption("需要 API Key · 修正轮会保持结构化风格不丢失")

    if struct_run_btn:
        if not struct_input.strip() and not struct_images:
            st.error("请先输入数学命题，或上传一张题目图片（需视觉模型）")
        elif not api_key:
            st.error("结构化形式化需要真实 LLM，请在侧边栏填写 API Key")
        elif not LLMClient.is_available():
            st.error("未安装 openai 包，请运行：pip install openai")
        else:
            # 只传图未输文字时，指示模型先读图
            struct_text = struct_input.strip()
            if not struct_text and struct_images:
                struct_text = (
                    "数学题目见所附图片。请先读取并转录图片中的题目，"
                    "再将其形式化为高可读结构化 Lean4 证明。"
                )
            _launch(struct_text, struct_images, structured=True, run_key="struct")

    # 后台任务进行中：实时进度 + ⏹ 停止
    _render_live_run("struct", "struct_result", "🧩 结构化证明生成中...")
    _struct_err = st.session_state.pop("struct_result_err", None)
    if _struct_err:
        st.error(f"错误：{_struct_err}")

    struct_result: AgentResult | None = st.session_state.struct_result
    if struct_result:
        render_result(struct_result)
    else:
        st.divider()
        st.markdown("""
        **与「🪄 命题证明」的区别**：同一个编译修正闭环，但强制输出教学级可读结构 ——

        | 要求 | 说明 |
        | --- | --- |
        | `/-- ... -/` docstring | 主定理前写清命题的自然语言含义 |
        | `-- 第 N 步：...` | 每个证明阶段前一行中文注释 |
        | 命名中间结论 | `have h_name : 命题 := by ...`，拒绝无名长链 |
        | 辅助引理 | 复杂命题先证 `helper_xxx` 再引用 |
        | 方法总结 | 代码末尾一行注释概括证明策略 |
        """)


# =====================================================
# Tab 2：证明翻译
# =====================================================
with tab_trans:
    st.subheader("📖 Lean4 → 自然语言翻译")
    st.caption("把 Lean4 theorem 代码翻译成结构化中文讲解，帮助理解每一步 tactic 做了什么")

    # 预置样例
    demo_trans_code_map = {
        "add_zero": "theorem add_zero (n : Nat) : n + 0 = n := rfl",
        "zero_add": "theorem zero_add (n : Nat) : 0 + n = n := by simp",
        "and_comm": """theorem and_comm (p q : Prop) : p ∧ q ↔ q ∧ p := by
  constructor
  · intro h
    exact ⟨h.2, h.1⟩
  · intro h
    exact ⟨h.2, h.1⟩""",
        "even_square_div4": """import Mathlib

theorem even_square_div4 (n : Nat) (h : Even n) : 4 ∣ n ^ 2 := by
  obtain ⟨k, hk⟩ := h
  rw [hk, Nat.mul_pow]
  exact dvd_mul_right 4 (k ^ 2)""",
    }

    # 示例操作按钮（放在输入框之前，避免对 widget key 的 session_state 赋值时序问题）
    col_fill, col_demo_show, _spare = st.columns([1, 1, 2])
    with col_fill:
        fill_btn = st.button("📥 用侧边栏示例填充输入框", use_container_width=True, key="trans_fill")
    with col_demo_show:
        demo_only_btn = st.button("🎭 仅看翻译演示（无需 LLM）", use_container_width=True, key="trans_demo_only")

    if fill_btn:
        st.session_state.trans_input = demo_trans_code_map.get(demo_trans_choice, "")
        st.info(f"已填充示例：{demo_trans_choice}")

    # 输入区
    lean_code_input = st.text_area(
        "粘贴 Lean4 theorem 代码",
        height=200,
        placeholder="例如：\ntheorem add_zero (n : Nat) : n + 0 = n := rfl",
        label_visibility="collapsed",
        key="trans_input",
    )

    trans_images = image_uploader("trans_images", model_name)

    col_trans_run, col_trans_hint = st.columns([1, 3])
    with col_trans_run:
        trans_run_btn = st.button("💬 翻译讲解", type="primary", use_container_width=True, key="trans_run")
    with col_trans_hint:
        st.caption("无 API Key 且输入与预置示例完全一致时，自动展示预置翻译")

    # 渲染翻译结果
    def render_translation(markdown: str, source_code: str, is_demo: bool = False):
        """渲染翻译结果"""
        st.divider()
        if is_demo:
            st.info("🎭 以下是预置演示翻译（静态样例，未调用 LLM）", icon="🎭")

        with st.expander("📄 原始 Lean4 代码", expanded=False):
            st.code(source_code, language="lean")

        render_dependencies(source_code, "trans")

        st.markdown(markdown)

        st.download_button(
            label="📥 导出为 Markdown",
            data=markdown,
            file_name="translation.md",
            mime="text/markdown",
        )

    # 触发翻译
    if demo_only_btn:
        demo_md = get_demo_translation(demo_trans_choice)
        if demo_md:
            st.session_state.trans_display = {
                "md": demo_md,
                "code": demo_trans_code_map.get(demo_trans_choice, ""),
                "demo": True,
            }
        else:
            st.warning("该示例暂无预置翻译，请使用真实模式（填入 API Key）或选其他示例")

    elif trans_run_btn:
        code = (lean_code_input or "").strip()
        if not code:
            st.error("请先粘贴 Lean4 代码，或点「📥 用示例填充」")
        elif not api_key:
            st.info("未填入 API Key，尝试匹配预置示例")
            matched_key = None
            for k, v in demo_trans_code_map.items():
                if v.strip() == code:
                    matched_key = k
                    break
            if matched_key:
                demo_md = get_demo_translation(matched_key)
                if demo_md:
                    st.session_state.trans_display = {"md": demo_md, "code": code, "demo": True}
                else:
                    st.warning("匹配到示例但暂无预置翻译")
            else:
                st.warning("未能匹配预置示例，请填入 API Key 使用真实 LLM 翻译")
        else:
            if not LLMClient.is_available():
                st.error("未安装 openai 包，请运行：pip install openai")
            else:
                result = None
                translate_error = None
                with st.status("调用 LLM 翻译中...", expanded=True) as status:
                    try:
                        llm = LLMClient.from_preset(model_name, api_key=api_key)
                        translator = LeanTranslator(
                            llm_client=llm,
                            mathlib_context=compiler.has_mathlib,
                        )
                        st.write("🔌 已连接模型，开始翻译...")
                        result = translator.translate(code, images=trans_images or None)
                        if result.success:
                            status.update(label="✅ 翻译完成", state="complete")
                        else:
                            status.update(label=f"❌ 翻译失败: {result.error}", state="error")
                    except Exception as e:
                        translate_error = str(e)
                        status.update(label=f"❌ 执行失败: {e}", state="error")

                # st.status 底层是一个 expander，不能在其内部再放 expander；
                # 因此等 status 闭合后、回到顶层再渲染翻译结果（render_translation 内含 expander）
                if translate_error:
                    st.error(f"错误：{translate_error}")
                elif result is not None and result.success:
                    st.session_state.trans_display = {"md": result.markdown, "code": code, "demo": False}

    # 回放上一次翻译结果：让「分析定理依赖」等内嵌按钮触发的 rerun 不会清空结果
    _trans_prev = st.session_state.get("trans_display")
    if _trans_prev:
        render_translation(_trans_prev["md"], _trans_prev["code"], is_demo=_trans_prev.get("demo", False))


# =====================================================
# Tab 3：证明检查
# =====================================================
with tab_chk:
    st.subheader("🔍 独立证明检查")
    st.caption("静态检查清单 + 真实编译 + sorryAx 深度检查（#print axioms）+ 可选 LLM 审查")

    # 填充按钮（在输入框之前，避免 session_state 时序问题）
    prefill_cols = st.columns([1, 1, 2])
    with prefill_cols[0]:
        prefill_gen = st.button("📥 填充最近生成结果", use_container_width=True, key="chk_prefill_gen")
    with prefill_cols[1]:
        prefill_sample = st.button("📥 填充检查示例（含 sorry）", use_container_width=True, key="chk_prefill_sample")

    last_result: AgentResult | None = st.session_state.get("last_result")
    if prefill_gen:
        if last_result and last_result.final_code:
            st.session_state.chk_input = last_result.final_code
            st.info("已填充最近一次生成的代码")
        else:
            st.warning("暂无生成结果，请先在「命题证明」Tab 运行一次")
    if prefill_sample:
        st.session_state.chk_input = SAMPLE_CHECK_CODE
        st.info("已填充检查示例（含 sorry，用于演示检查器抓伪证明）")

    chk_code = st.text_area(
        "粘贴待检查的 Lean4 代码",
        height=200,
        placeholder="theorem ... := by ...",
        label_visibility="collapsed",
        key="chk_input",
    )

    use_llm_review = st.checkbox("附加 LLM 深度审查（需 API Key）", value=False, key="chk_use_llm")
    chk_images = image_uploader("chk_images", model_name) if use_llm_review else []
    chk_run_btn = st.button("🔍 开始检查", type="primary", use_container_width=True, key="chk_run")

    # 渲染检查结果
    _LEVEL_ICON = {LEVEL_PASS: "✅", LEVEL_ERROR: "❌", LEVEL_WARNING: "⚠️", LEVEL_INFO: "ℹ️"}

    def render_check_result(res: CheckResult):
        """渲染检查结果"""
        st.divider()
        if res.passed:
            st.success(f"✅ **检查通过**：{res.summary}")
        else:
            st.error(f"❌ **检查未通过**：{res.summary}")

        for item in res.items:
            icon = _LEVEL_ICON.get(item.level, "•")
            with st.expander(f"{icon} {item.name}：{item.message}", expanded=(item.level == LEVEL_ERROR)):
                if item.details:
                    for d in item.details:
                        st.markdown(f"- `{d}`")
                else:
                    st.caption("无附加详情")

        if res.compilation and res.compilation.errors:
            st.subheader("编译错误详情")
            for err in res.compilation.errors:
                st.markdown(f"- `{err}`")

        if res.llm_review:
            st.subheader("🤖 LLM 深度审查")
            st.markdown(res.llm_review)

    if chk_run_btn:
        code = (chk_code or "").strip()
        if not code:
            st.error("请先粘贴 Lean4 代码，或用上方按钮填充")
        else:
            llm = None
            do_llm = False
            if use_llm_review:
                if not api_key:
                    st.warning("未填 API Key，跳过 LLM 审查，仅做规则检查")
                elif not LLMClient.is_available():
                    st.warning("未安装 openai 包，跳过 LLM 审查")
                else:
                    llm = LLMClient.from_preset(model_name, api_key=api_key)
                    do_llm = True

            checker = ProofChecker(compiler=st.session_state.lean_compiler, llm_client=llm)
            _start_check_run("chk", checker, code, do_llm, chk_images or None)

    # 轮询渲染进行中的检查（后台线程 + fragment 心跳，编译期间显示已等待秒数）
    _render_check_run("chk", "check_result", "🔍 证明检查中...")

    _check_err = st.session_state.pop("check_result_err", None)
    if _check_err:
        st.error(f"检查出错：{_check_err}")

    check_res: CheckResult | None = st.session_state.check_result
    if check_res:
        render_check_result(check_res)


# =====================================================
# Tab 4：项目管理
# =====================================================
with tab_proj:
    st.subheader("📁 Lean4 项目辅助管理")
    st.caption("扫描 .lean 文件、索引 theorem、发现未完成证明、批量构建、AI 项目诊断")

    # ---- 按项目划分的管理面板（projects/<name>/，含文件系统操作与项目内证明关系网） ----
    st.markdown("#### 🗂 项目")
    _PROJ_ROOT = os.path.join(_WS_DIR, "projects")
    os.makedirs(_PROJ_ROOT, exist_ok=True)

    def _read_projects() -> list[dict]:
        out: list[dict] = []
        for nm in sorted(os.listdir(_PROJ_ROOT)):
            d = os.path.join(_PROJ_ROOT, nm)
            if not os.path.isdir(d) or nm.startswith("."):
                continue
            item = {"name": nm, "dir": d, "title": nm, "desc": "", "kind": "lean", "entry": ""}
            mf = os.path.join(d, "project.json")
            if os.path.isfile(mf):
                try:
                    with open(mf, encoding="utf-8") as f:
                        item.update({k: v for k, v in json.load(f).items() if k in item})
                except (OSError, ValueError):
                    pass
            out.append(item)
        return out

    _projs = _read_projects()
    _pc1, _pc2 = st.columns([4, 1])
    with _pc1:
        if _projs:
            _labels = [f"{p['title']}　·　projects/{p['name']}" for p in _projs]
            _pi = st.selectbox("选择项目", list(range(len(_projs))),
                               format_func=lambda i: _labels[i], key="pm_pick")
            _proj = _projs[_pi]
        else:
            _proj = None
            st.info("`projects/` 下还没有项目，用右侧「➕ 新建项目」创建一个。")
    with _pc2:
        with st.popover("➕ 新建项目", use_container_width=True):
            _nn = st.text_input("目录名（英文/数字/-_）", key="pm_new_nm", placeholder="group-theory")
            _nt = st.text_input("显示名", key="pm_new_tt")
            _nd = st.text_area("描述", key="pm_new_ds", height=80)
            if st.button("创建项目", type="primary", key="pm_new_go"):
                _nm = re.sub(r"[^0-9A-Za-z_\-]+", "-", (_nn or "").strip()).strip("-")
                if not _nm:
                    st.error("目录名不能为空（只允许英文/数字/-_）")
                elif os.path.exists(os.path.join(_PROJ_ROOT, _nm)):
                    st.error("同名项目已存在")
                else:
                    _d = os.path.join(_PROJ_ROOT, _nm)
                    os.makedirs(_d, exist_ok=True)
                    with open(os.path.join(_d, "project.json"), "w",
                              encoding="utf-8", newline="\n") as _f:
                        json.dump({"name": _nm, "title": _nt or _nm, "desc": _nd,
                                   "kind": "lean", "entry": ""},
                                  _f, ensure_ascii=False, indent=2)
                    st.success(f"已创建 projects/{_nm}")
                    st.rerun()

    if _proj:
        _pd = _proj["dir"]
        st.markdown(
            f"**{_proj['title']}**　·　`projects/{_proj['name']}`"
            + (f"　·　入口 `{_proj['entry']}`" if _proj.get("entry") else "")
        )
        if _proj.get("desc"):
            st.caption(_proj["desc"])

        _pscan = ProjectManager(_pd).scan()
        _s1, _s2, _s3, _s4 = st.columns(4)
        _s1.metric("📄 文件数", _pscan.total_files)
        _s2.metric("📐 声明数", _pscan.total_decls)
        _s3.metric("⚠️ sorry", _pscan.total_sorry)
        _s4.metric("📝 总行数", _pscan.total_lines)

        # 文件清单（含目录），供后续操作复用
        _rows: list[dict] = []
        for _r, _ds, _fs in os.walk(_pd):
            _ds[:] = sorted(x for x in _ds if not x.startswith(".")
                            and x not in ("__pycache__", ".lake"))
            for _d in _ds:
                _rows.append({"类型": "📁 目录",
                              "路径": os.path.relpath(os.path.join(_r, _d), _pd).replace("\\", "/"),
                              "大小": "—", "修改时间": ""})
            for _f in sorted(_fs):
                _fp = os.path.join(_r, _f)
                _size = os.path.getsize(_fp)
                _rows.append({"类型": "📄 文件",
                              "路径": os.path.relpath(_fp, _pd).replace("\\", "/"),
                              "大小": (f"{_size / 1024:.1f} KB" if _size >= 1024 else f"{_size} B"),
                              "修改时间": time.strftime("%m-%d %H:%M",
                                                        time.localtime(os.path.getmtime(_fp)))})
        _files_rel = [r["路径"] for r in _rows if r["类型"] == "📄 文件"]
        _lean_rel = [p for p in _files_rel if p.endswith(".lean")]

        _mt1, _mt2, _mt3 = st.tabs(["🗂 文件系统", "🕸 证明关系网", "🧰 编译与诊断"])
        with _mt1:
            st.dataframe(pd.DataFrame(_rows), use_container_width=True, hide_index=True,
                         height=min(420, 38 * len(_rows) + 40))
            _oc1, _oc2, _oc3 = st.columns(3)
            with _oc1:
                st.markdown("**新建**")
                _npath = st.text_input("相对路径", key="pm_npath",
                                       placeholder="如 logic/Lemma.lean")
                _nkind = st.radio("类型", ["文件", "目录"], horizontal=True, key="pm_nkind")
                if st.button("创建", key="pm_create", use_container_width=True):
                    _t = _safe_join(_pd, _npath or "")
                    if not _t or not (_npath or "").strip():
                        st.error("路径非法或为空")
                    elif os.path.exists(_t):
                        st.error("目标已存在")
                    else:
                        try:
                            if _nkind == "目录":
                                os.makedirs(_t, exist_ok=True)
                            else:
                                os.makedirs(os.path.dirname(_t) or _pd, exist_ok=True)
                                with open(_t, "w", encoding="utf-8", newline="\n"):
                                    pass
                            st.success("已创建")
                            st.rerun()
                        except OSError as _e:
                            st.error(f"创建失败：{_e}")
            with _oc2:
                st.markdown("**重命名 / 删除**")
                _tgt = st.selectbox("目标文件", _files_rel or [""], key="pm_tgt")
                _nrel = st.text_input("新相对路径（重命名用）", key="pm_nrel")
                _r1, _r2 = st.columns(2)
                if _r1.button("重命名", key="pm_rename", use_container_width=True) and _tgt:
                    _src_p = _safe_join(_pd, _tgt)
                    _dst_p = _safe_join(_pd, _nrel or "")
                    if not _dst_p or not (_nrel or "").strip():
                        st.error("新路径非法")
                    elif os.path.exists(_dst_p):
                        st.error("目标已存在")
                    else:
                        try:
                            os.makedirs(os.path.dirname(_dst_p) or _pd, exist_ok=True)
                            os.replace(_src_p, _dst_p)
                            st.success("已重命名")
                            st.rerun()
                        except OSError as _e:
                            st.error(f"重命名失败：{_e}")
                if _r2.button("删除", key="pm_delete", use_container_width=True) and _tgt:
                    _p_del = _safe_join(_pd, _tgt)
                    try:
                        os.remove(_p_del)
                        st.success(f"已删除 {_tgt}")
                        st.rerun()
                    except OSError as _e:
                        st.error(f"删除失败：{_e}")
            with _oc3:
                st.markdown("**上传**")
                _up = st.file_uploader("上传到项目根目录", key="pm_upload")
                if _up is not None and st.button("写入文件", key="pm_up_go",
                                                 use_container_width=True):
                    try:
                        with open(os.path.join(_pd, _up.name), "wb") as _f:
                            _f.write(_up.getbuffer())
                        st.success(f"已写入 {_up.name}")
                        st.rerun()
                    except OSError as _e:
                        st.error(f"写入失败：{_e}")

            st.markdown("**编辑内容**")
            _edf = st.selectbox("选择文件", _files_rel or [""], key="pm_edf")
            if _edf:
                _edp = _safe_join(_pd, _edf)
                try:
                    with open(_edp, encoding="utf-8") as _f:
                        _cur_txt = _f.read()
                except (OSError, UnicodeDecodeError):
                    _cur_txt = ""
                    st.warning("该文件不是 UTF-8 文本，无法在线编辑（可在下方新建文件后粘贴内容）")
                _new_txt = st.text_area("内容", value=_cur_txt, height=300, key=f"pm_txt_{_edf}")
                if st.button("💾 保存", type="primary", key="pm_save"):
                    try:
                        with open(_edp, "w", encoding="utf-8", newline="\n") as _f:
                            _f.write(_new_txt)
                        st.success(f"已保存 {_edf}")
                        st.rerun()
                    except OSError as _e:
                        st.error(f"保存失败：{_e}")

        with _mt2:
            if not _lean_rel:
                st.info("该项目还没有 `.lean` 文件，先到「🗂 文件系统」新建一个。")
            else:
                _all_abs = [p for p in (_safe_join(_pd, r) for r in _lean_rel) if p]
                _req = _proj.get("kind") == "fol"
                _dnodes = _fol_parse_deps_multi(_all_abs, require_derive=_req)
                if not _dnodes:
                    _dnodes = _fol_parse_deps_multi(_all_abs, require_derive=False)
                if not _dnodes:
                    st.info("该项目的定义之间没有可识别的引用关系。")
                else:
                    st.caption(f"整个项目 {len(_all_abs)} 个 `.lean` 文件一起解析，依赖可以跨文件。")
                    _dby = {n["full"]: n for n in _dnodes}
                    _drev: dict[str, list[str]] = {n["full"]: [] for n in _dnodes}
                    for _n in _dnodes:
                        for _d in _n["deps"]:
                            if _d in _drev:
                                _drev[_d].append(_n["short"])
                    _dfig, _n1, _n2, _n3 = _fol_dep_fig(_dnodes, show_meta=True)
                    with st.container(border=True):
                        st.caption(f"{_n1} 个条目 · {_n2} 条依赖边 · 最长链 {_n3} 层　|　"
                                   "点击节点查看该证明；滚轮可缩放")
                        _dev = st.plotly_chart(
                            _dfig, use_container_width=True, key=f"pm_dep_{_proj['name']}",
                            on_select="rerun", selection_mode="points",
                            config={"displayModeBar": False, "scrollZoom": True},
                        )
                        _dpick = _dep_new_pick(f"pm_dep_{_proj['name']}", _dev)
                        if _dpick:
                            _dnd = _dby.get(_dpick)
                            if _dnd:
                                _dlines = open(_dnd["file"], encoding="utf-8").read().splitlines()
                                _open_proof_dialog(
                                    _dnd["full"],
                                    "\n".join(_dlines[_dnd["line"]:_dnd["end"]]).rstrip(),
                                    _dnd["line"] + 1, _dnd["end"],
                                    "、".join(f"`{d.rsplit('.', 1)[-1]}`" for d in _dnd["deps"])
                                    or "（无已证引理依赖）",
                                    "、".join(f"`{x}`" for x in sorted(set(_drev[_dnd["full"]]))) or "—",
                                    _node_intro(_dnd, _req),
                                    _dnd["file"],
                                )

        with _mt3:
            _has_lake = os.path.isfile(os.path.join(_pd, "lakefile.toml"))
            _entry2 = st.selectbox(
                "编译入口（该目录有 lakefile.toml 时走 `lake build` 编译整个包）",
                _lean_rel or [""], key="pm_cc")
            _c1, _c2 = st.columns(2)
            with _c1:
                if st.button("🔍 编译体检", use_container_width=True, key="pm_cc_go") and _entry2:
                    if _has_lake:
                        with st.spinner("lake build ..."):
                            _cok, _cout = compiler.run_lake_build(_pd, timeout=900)
                    else:
                        with st.spinner(f"编译 {_entry2} ..."):
                            _cok, _cout = compiler.run_lean_file(_safe_join(_pd, _entry2), timeout=180)
                    _cerrs = [ln for ln in (_cout or "").splitlines() if ": error" in ln]
                    if _cok and not _cerrs:
                        st.success(f"✅ {_entry2} 编译通过，0 error")
                    else:
                        st.error(f"❌ {_entry2} 编译未通过，共 {len(_cerrs)} 条错误")
                        st.code((_cout or "")[:4000], language="text")
            with _c2:
                if st.button("🏗️ 编译整个项目", use_container_width=True, key="pm_build_go"):
                    if _has_lake:
                        with st.spinner("lake build ..."):
                            _b1, _b2 = compiler.run_lake_build(_pd, timeout=900)
                        _be = [ln for ln in (_b2 or "").splitlines() if ": error" in ln]
                        if _b1 and not _be:
                            st.success("✅ lake build 通过，0 error")
                        else:
                            st.error(f"❌ lake build 失败，共 {len(_be)} 条错误")
                            st.code((_b2 or "")[:4000], language="text")
                    else:
                        st.caption("该目录没有 lakefile.toml，逐个编译其中的 .lean 文件。")
                        _bad = 0
                        for _rel in _lean_rel:
                            _ok1, _o1 = compiler.run_lean_file(_safe_join(_pd, _rel), timeout=180)
                            _e1 = [ln for ln in (_o1 or "").splitlines() if ": error" in ln]
                            if not (_ok1 and not _e1):
                                _bad += 1
                                st.error(f"❌ {_rel}：{len(_e1)} 条错误")
                        if _bad == 0:
                            st.success(f"✅ {len(_lean_rel)} 个文件全部编译通过")

    st.divider()
    st.markdown("#### 🧰 仓库级扫描 / 构建 / AI 诊断")

    # 项目根目录
    _default_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    if "proj_root" not in st.session_state:
        st.session_state.proj_root = _default_root
    proj_root = st.text_input(
        "项目根目录（包含 lakefile.toml）",
        key="proj_root",
        help="默认为本仓库根目录；也可指向其他 Lean4 项目",
    )

    col_scan, col_build = st.columns(2)
    with col_scan:
        scan_btn = st.button("🔄 扫描项目", use_container_width=True, key="proj_scan")
    with col_build:
        build_btn = st.button("🏗️ 批量编译（lake build）", use_container_width=True, key="proj_build")

    # 执行扫描
    if scan_btn:
        with st.status("扫描中...", expanded=True) as status:
            st.write(f"📂 扫描 {proj_root} ...")
            st.session_state.proj_scan_result = ProjectManager(proj_root).scan()
            scan_tmp = st.session_state.proj_scan_result
            st.write(f"✅ {scan_tmp.total_files} 个 .lean 文件，{scan_tmp.total_decls} 个声明")
            status.update(label="扫描完成", state="complete")

    # 执行构建
    if build_btn:
        with st.status("构建中（Mathlib 首次构建可能很慢）...", expanded=True) as status:
            st.session_state.proj_build_result = ProjectManager(proj_root).build(
                compiler=st.session_state.lean_compiler
            )
            rep_tmp: BuildReport = st.session_state.proj_build_result
            if rep_tmp.skipped:
                status.update(label="已跳过构建", state="error")
            elif rep_tmp.success:
                status.update(label=f"✅ 构建成功（{rep_tmp.duration_sec:.1f}s）", state="complete")
            else:
                status.update(label=f"❌ 构建失败（{len(rep_tmp.errors)} 个错误）", state="error")

    # ---- 渲染扫描结果 ----
    scan: ProjectScan | None = st.session_state.get("proj_scan_result")
    if scan:
        st.divider()
        st.caption(f"扫描结果：{scan.root}")
        if scan.errors:
            for err in scan.errors:
                st.warning(f"扫描异常: {err}")

        # 指标行
        m1, m2, m3, m4 = st.columns(4)
        m1.metric("📄 文件数", scan.total_files)
        m2.metric("📐 声明数", scan.total_decls)
        m3.metric("⚠️ sorry 数", scan.total_sorry)
        m4.metric("📝 总行数", scan.total_lines)

        if scan.total_sorry:
            st.error(f"发现 {scan.total_sorry} 处未完成证明（sorry/admit）")
        else:
            st.success("未发现 sorry/admit 占位符")

        # 声明索引表
        flat = scan.decls_flat()
        if flat:
            st.subheader("📋 声明索引")
            df = pd.DataFrame([
                {
                    "文件": d.file,
                    "行": d.line,
                    "类型": d.kind,
                    "名称": d.name,
                    "命名空间": d.namespace or "-",
                    "签名": d.signature[:80],
                    "sorry": "⚠️" if d.has_sorry else "",
                }
                for d in flat
            ])
            st.dataframe(df, use_container_width=True, hide_index=True)

        # import 统计
        stats = scan.import_stats()
        if stats:
            st.subheader("📦 import 统计")
            imp_items = list(stats.items())[:10]
            imp_md = "\n".join(f"- `{imp}`（{cnt} 个文件）" for imp, cnt in imp_items)
            st.markdown(imp_md)

        # sorry 详情
        files_with_sorry = [f for f in scan.files if f.sorry_details]
        if files_with_sorry:
            st.subheader("⚠️ 未完成证明详情")
            for f in files_with_sorry:
                with st.expander(f"{f.path}（{len(f.sorry_details)} 处）", expanded=True):
                    for ln, txt in f.sorry_details:
                        st.markdown(f"- **第 {ln} 行**: `{txt}`")

        # AI 项目诊断
        st.divider()
        st.subheader("🤖 AI 项目诊断")
        st.caption("将扫描摘要交给 LLM，分析项目健康度并给出改进建议")
        if st.button("🤖 开始诊断（需 API Key）", key="proj_ai"):
            if not api_key:
                st.warning("请在侧边栏填入 API Key")
            elif not LLMClient.is_available():
                st.error("未安装 openai 包，请运行：pip install openai")
            elif not scan.files:
                st.warning("扫描结果为空，请确认目录下有 .lean 文件")
            else:
                with st.status("AI 分析中...", expanded=True) as status:
                    try:
                        llm = LLMClient.from_preset(model_name, api_key=api_key)
                        st.write("📊 生成项目摘要...")
                        prompt = build_advisor_prompt(scan)
                        st.write("🤖 调用 LLM 分析...")
                        resp = llm.chat(PROJECT_ADVISOR_SYSTEM_PROMPT, prompt, temperature=0.2)
                        st.session_state.proj_ai_md = resp.strip()
                        status.update(label="✅ 诊断完成", state="complete")
                    except Exception as e:
                        status.update(label=f"❌ 诊断失败: {e}", state="error")
                        st.error(f"错误：{e}")
        ai_md = st.session_state.get("proj_ai_md")
        if ai_md:
            st.markdown(ai_md)

    # ---- 渲染构建结果 ----
    build_rep: BuildReport | None = st.session_state.get("proj_build_result")
    if build_rep:
        st.divider()
        st.subheader("🏗️ 构建结果")
        if build_rep.skipped:
            st.warning(f"已跳过：{build_rep.skip_reason}")
        elif build_rep.success:
            st.success(f"✅ 构建成功（{build_rep.duration_sec:.1f}s）")
        else:
            st.error(f"❌ 构建失败（exit {build_rep.returncode}，{build_rep.duration_sec:.1f}s），共 {len(build_rep.errors)} 个错误")
            for err in build_rep.errors[:20]:
                st.markdown(f"- `{err}`")
        if build_rep.warnings:
            st.markdown(f"**⚠️ 警告 ({len(build_rep.warnings)})**")
            for warn in build_rep.warnings[:10]:
                st.markdown(f"- `{warn}`")
        if build_rep.output:
            with st.expander("查看原始输出"):
                st.code(build_rep.output[-8000:], language="text")

    # 空状态引导
    if not scan and not build_rep:
        st.info("""
        👈 点击 **🔄 扫描项目** 开始：

        - 📋 **声明索引**：所有 theorem/def 的名称、签名、所在位置
        - ⚠️ **未完成证明**：定位所有 sorry/admit（含 AI 诊断补齐建议）
        - 🏗️ **批量编译**：lake build 一键构建并汇总错误
        - 🤖 **AI 项目诊断**：LLM 分析项目健康度与下一步路线
        """)


# =====================================================
# Tab 5：定理检索与形式化
# =====================================================
with tab_theorem:
    st.markdown(
        """
        **三段式管线**：本地定理知识库加权检索 → LLM 候选名兜底 → **Lean 内核 `#check` 探针认证**。
        只有经内核验证存在的定理才会展示真实类型签名——*LLM 可以提议，但只有内核能认证*。
        """
    )

    lean_tc, mathlib_rev = load_env_info()
    env_bits = [b for b in [lean_tc and f"Lean `{lean_tc}`",
                            mathlib_rev and f"Mathlib `{mathlib_rev}`"] if b]
    if env_bits:
        st.caption(" · ".join(env_bits) + " · 签名认证以本环境锁定版本为准")

    # ---------- 检索 ----------
    st.subheader("🔍 定理检索")
    col_q, col_btn = st.columns([4, 1])
    with col_q:
        query = st.text_input(
            "输入定理名称或自然语言描述",
            placeholder="例如：三角不等式 / 鸽巢原理 / 费马小定理 / add_comm",
            label_visibility="collapsed",
        )
    with col_btn:
        st.write("")
        search_btn = st.button("检索并认证", type="primary", use_container_width=True)

    if search_btn:
        if not query.strip():
            st.error("请先输入检索内容")
        else:
            with st.status("执行检索管线...", expanded=True) as status:
                # 1) 本地知识库加权检索
                st.write("① 本地知识库检索（45 条已认证定理，加权评分）...")
                kb_hits = search_theorems(query.strip(), top_k=6)
                kb_names = [e.mathlib_id for e, _ in kb_hits]

                # 2) 知识库无命中时：LLM 候选名兜底
                llm_names: list[str] = []
                if not kb_hits:
                    if api_key and LLMClient.is_available():
                        st.write("② 知识库未命中 → 请求 LLM 给出候选 Mathlib 名（仅候选，待认证）...")
                        try:
                            llm = LLMClient.from_preset(model_name, api_key=api_key)
                            resp = llm.chat(
                                THEOREM_CANDIDATES_SYSTEM,
                                build_theorem_candidates_prompt(query.strip()),
                            )
                            llm_names = extract_theorem_candidates(resp)
                            st.write(f"   LLM 候选：{llm_names if llm_names else '（无）'}")
                        except Exception as e:
                            st.write(f"   LLM 候选失败：{e}")
                    else:
                        st.write("② 知识库未命中，且未配置 API Key → 跳过 LLM 兜底")
                else:
                    st.write("② 知识库已命中，跳过 LLM 兜底")

                # 3) 内核 #check 批量认证（结果缓存，避免重复加载 Mathlib）
                all_names = kb_names + [n for n in llm_names if n not in kb_names]
                cache: dict = st.session_state.thm_sig_cache
                sigs: dict[str, str | None] = {}
                if all_names:
                    if compiler.kernel_available():
                        pending = [n for n in all_names if n not in cache]
                        if pending:
                            st.write(f"③ Lean 内核认证 {len(pending)} 个新标识符（#check 探针，需加载 Mathlib，约 1~2 分钟）...")
                            probed = compiler.probe_signatures(pending)
                            if probed is not None:
                                cache.update(probed)
                        sigs = {n: cache.get(n) for n in all_names}
                    else:
                        st.write("③ 内核不可用 → 无法认证，仅展示候选")
                status.update(label="检索完成", state="complete")

            # 组装结果
            results = []
            for e, score in kb_hits:
                results.append({
                    "name": e.mathlib_id, "entry": e, "score": score,
                    "sig": sigs.get(e.mathlib_id) if sigs else None,
                    "verified": bool(sigs),
                })
            for n in llm_names:
                if n in kb_names:
                    continue
                results.append({
                    "name": n, "entry": None, "score": 0.0,
                    "sig": sigs.get(n) if sigs else None,
                    "verified": bool(sigs),
                })
            st.session_state.thm_results = results

    # ---------- 结果展示 ----------
    results = st.session_state.thm_results
    if results is not None:
        st.divider()
        st.subheader("📚 检索结果")
        if not results:
            st.info("未检索到相关定理。可尝试更通用的关键词，或在侧边栏配置 API Key 启用 LLM 候选兜底。")
        else:
            verified_map: dict[str, str] = {}
            for r in results:
                e: TheoremEntry | None = r["entry"]
                header = f"**{e.zh if e else r['name']}** · `{r['name']}`"
                meta_bits = []
                if e:
                    meta_bits.append(f"领域：{e.domain}")
                    meta_bits.append(f"检索得分：{r['score']:.0f}")
                with st.expander(header, expanded=(r is results[0])):
                    if e:
                        st.markdown(f"**自然语言陈述**：{e.statement}")
                    if not r["verified"]:
                        st.warning("⚠️ 当前环境内核不可用，该条目**未经认证**", icon="⚠️")
                    elif r["sig"]:
                        st.markdown(
                            "✅ **内核签名已验证**（`#check` 于当前 Mathlib 版本实际存在）",
                        )
                        st.code(f"{r['name']} : {r['sig']}", language="lean")
                        verified_map[r["name"]] = r["sig"]
                    else:
                        st.markdown(
                            "❌ **当前 Mathlib 版本中不存在该标识符**（内核 `#check` 报 unknown identifier）",
                        )
            st.session_state.thm_verified = verified_map

    # ---------- 形式化翻译 ----------
    st.divider()
    st.subheader("📐 命题形式化翻译")
    st.caption(
        "将自然语言命题翻译为 Lean4 theorem 陈述；证明体以 `by sorry` 占位，"
        "陈述本身会经过内核编译验证（允许引用上方已认证的定理签名）。"
    )

    verified: dict[str, str] = st.session_state.get("thm_verified") or {}
    options = ["（自定义命题）"] + list(verified.keys())
    sel = st.selectbox(
        "选择参考定理（或自定义）",
        options,
        help="下拉项均为本轮检索中经内核认证的定理",
    )
    default_stmt = ""
    if sel != "（自定义命题）":
        ent = get_entry(sel)
        if ent:
            default_stmt = ent.statement
    statement = st.text_area(
        "待形式化的自然语言命题",
        value=default_stmt,
        height=90,
        placeholder="例如：对任意实数 a b，|a + b| ≤ |a| + |b|",
    )

    if st.button("📐 翻译并经内核验证", type="primary", disabled=not statement.strip()):
        if not (api_key and LLMClient.is_available()):
            st.error("形式化翻译需要 LLM：请在侧边栏选择模型并填入 API Key")
        else:
            rounds = []
            with st.status("LLM 翻译 → 内核编译验证...", expanded=True) as status:
                try:
                    llm = LLMClient.from_preset(model_name, api_key=api_key)
                    prompt = build_formalize_prompt(statement.strip(), verified)
                    final_code, final_ok = "", False
                    for rnd in range(1, 4):
                        st.write(f"🔄 第 {rnd} 轮：调用 LLM 生成/修正陈述...")
                        resp = llm.chat(FORMALIZE_SYSTEM, prompt)
                        code, expl = extract_code_from_response(resp)
                        if not code:
                            rounds.append({"round": rnd, "code": "", "ok": False,
                                           "errors": ["LLM 未返回代码块"], "expl": ""})
                            continue
                        st.write(f"⚙️ 第 {rnd} 轮：lake env lean 编译验证陈述...")
                        comp = compiler.compile_code(code)
                        rounds.append({"round": rnd, "code": code, "ok": comp.success,
                                       "errors": comp.errors, "expl": expl})
                        final_code, final_ok = code, comp.success
                        if comp.success:
                            break
                        prompt = build_formalize_fix_prompt(code, comp.errors)
                    if final_ok:
                        status.update(label="✅ 陈述通过内核编译验证", state="complete")
                    else:
                        status.update(label="⚠️ 陈述未通过编译", state="error")
                    st.session_state.thm_form = {"code": final_code, "ok": final_ok,
                                                 "rounds": rounds}
                except Exception as e:
                    status.update(label=f"❌ 执行失败: {e}", state="error")
                    st.error(f"错误：{e}")

    form = st.session_state.thm_form
    if form and form["code"]:
        if form["ok"]:
            st.success("✅ 该 Lean4 陈述已通过内核编译（证明体为 `sorry` 占位，语义待证明）", icon="✅")
        else:
            st.warning("⚠️ 经过多轮修正仍未通过编译，可查看各轮报错", icon="⚠️")
        st.code(form["code"], language="lean")
        _code5 = form["code"]
        _name5 = _resolve_lean_export_name(_code5)
        _save_lean_export(_name5, _code5)
        st.download_button("📥 导出为 .lean 文件", data=_code5,
                           file_name=_name5 + ".lean", mime="text/plain")
        for it in form["rounds"]:
            title = f"第 {it['round']} 轮 " + ("✅ 编译通过" if it["ok"] else f"❌ {len(it['errors'])} 个错误")
            with st.expander(title, expanded=(not it["ok"])):
                if it["expl"]:
                    st.markdown(f"**💡 说明**：{it['expl']}")
                if it["code"]:
                    st.code(it["code"], language="lean")
                for err in it["errors"]:
                    st.markdown(f"- `{err}`")


# =====================================================
# Tab 6：一阶逻辑
# =====================================================


with tab_fol:
    _fol_dir = os.path.join(_WS_DIR, "projects", "first-order-logic")
    _fol_path = os.path.join(_fol_dir, "FirstOrder.lean")          # barrel（模块化工程的入口）
    _fol_trees_path = os.path.join(_fol_dir, "logic", "firstorder_trees.txt")
    _fol_files = sorted(
        os.path.join(_r, _f)
        for _r, _ds, _fs in os.walk(_fol_dir)
        for _f in _fs if _f.endswith(".lean")
    )
    if not _fol_files:
        st.error(f"未找到形式化文件：{os.path.join(_fol_dir, 'FirstOrder')}*.lean")
    else:
        _fol_mtime = max(os.path.getmtime(p) for p in _fol_files)

        col_a, col_b = st.columns([1, 2])
        with col_a:
            if st.button("⚙️ 重新编译（刷新证明树）", type="primary", use_container_width=True,
                         key="fol_run_btn"):
                with st.spinner(f"正在 lake build {len(_fol_files)} 个模块（不加载 Mathlib）..."):
                    _ok, _out = compiler.run_lake_build(_fol_dir, timeout=600)
                if _ok and (_out or "").strip():
                    with open(_fol_trees_path, "w", encoding="utf-8", newline="\n") as _f:
                        _f.write(_out)
                    st.session_state["fol_msg"] = ("ok", _out)
                else:
                    st.session_state["fol_msg"] = ("bad", _out or "")
        with col_b:
            st.caption(f"模块化工程：{len(_fol_files)} 个 `.lean` 文件，`lake build` 编译（不加载 Mathlib）；"
                       "输出已缓存到 `firstorder_trees.txt`")

        # 证明树输出：优先用本次编译结果，否则读缓存文件（打开页面即可看到）
        _raw: str | None = None
        _bad: str | None = None
        _cached = os.path.isfile(_fol_trees_path)
        _msg = st.session_state.get("fol_msg")
        if _msg:
            if _msg[0] == "ok":
                _raw = _msg[1]
            else:
                _bad = _msg[1]
        elif _cached:
            with open(_fol_trees_path, encoding="utf-8") as _f:
                _raw = _f.read()
            if os.path.getmtime(_fol_trees_path) < _fol_mtime:
                st.warning("证明树缓存生成时间早于源码的修改时间，"
                           "可能不是最新结果，可点击「⚙️ 重新编译」刷新。")

        # 证明树分区解析：lake 输出形如 `info: FirstOrder/ProofTrees.lean:18:0: ===== ... =====`
        _sections: list[tuple[str, str]] = []
        if _raw:
            _cur_title, _cur_lines = None, []
            for _line in _raw.splitlines():
                _body_ln = re.sub(r"^info: [^:]+:\d+:\d+: ?", "", _line)
                if _body_ln.startswith("=====") and _body_ln.rstrip().endswith("====="):
                    if _cur_title is not None:
                        _sections.append((_cur_title, "\n".join(_cur_lines).strip("\n")))
                    _cur_title = _body_ln.strip("= ").strip()
                    _cur_lines = []
                elif _cur_title is not None:
                    _cur_lines.append(_body_ln)
            if _cur_title is not None:
                _sections.append((_cur_title, "\n".join(_cur_lines).strip("\n")))

        _src = open(_fol_path, encoding="utf-8").read() if os.path.isfile(_fol_path) else ""
        _n_lines = _src.count("\n") + 1
        _n_all_lines = sum(1 for p in _fol_files
                           for _ in open(p, encoding="utf-8", errors="replace"))

        sub_src, sub_tree, sub_ax, sub_dep = st.tabs([
            "📄 证明文件（模块化工程）",
            "🌳 证明树 / 定理清单",
            "📐 公理体系详解",
            "🕸 证明依赖网",
        ])
        with sub_src:
            _rel_files = [os.path.relpath(p, _fol_dir).replace("\\", "/") for p in _fol_files]
            _pick_f = st.selectbox(
                f"工程共 {len(_rel_files)} 个 `.lean` 文件（合计 {_n_all_lines} 行），选一个查看：",
                _rel_files, key="fol_src_pick",
            )
            _pick_abs = os.path.join(_fol_dir, _pick_f)
            with open(_pick_abs, encoding="utf-8") as _f:
                _pick_src = _f.read()
            st.caption(f"{_pick_f} · {_pick_src.count(chr(10)) + 1} 行 · {len(_pick_src)} 字符")
            st.download_button("📥 下载该文件", data=_pick_src,
                               file_name=os.path.basename(_pick_f), mime="text/plain")
            st.code(_pick_src, language="lean")

        with sub_tree:
            if _bad is not None:
                st.error("编译未通过（理论上不应发生），原始输出如下：")
                st.code(_bad, language="text")
            elif _raw is None:
                st.info("点击左上角「⚙️ 重新编译（刷新证明树）」即可编译文件并生成可打印的证明树。")
            elif not _sections:
                st.warning("编译通过，但未解析到证明树输出。原始输出：")
                st.code(_raw, language="text")
            else:
                st.success(f"✅ Lean 编译通过，共 {len(_sections)} 棵可打印的证明树"
                           "（每行缩进表示一条推演规则对上方子证明的应用）")
                for _title, _body in _sections:
                    with st.expander(f"🌳 {_title}", expanded=True):
                        st.code(_body, language="text")

        with sub_ax:
            st.markdown(
                """
#### 1. 语言：项、原子公式、合式公式

**项（term）**：`t ::= x | c`，即变元或常元（若需要函数符号，再加 `f(t₁,…,tₙ)`）。
Lean 中对应 `Term.var n` 与 `Term.const c`，`Term.vars t` 给出项中出现的变元。

**原子公式**：`P(t₁,…,tₙ)` 与 `t₁ = t₂`。
Lean 中对应 `atom p ts`（`p` 是谓词符号编号，`ts` 是项列表）；编号 **100 保留给等词**，
`eq s t` 就是 `atom 100 [s, t]`。

**合式公式（formula）**：

```
φ ::= P(t₁,…,tₙ) | t₁ = t₂ | ⊥ | φ → ψ | ∀x φ
```

即 **4 个构造子**：`atom`、`falsum`、`imp`、`all`。其余一切（¬ ∧ ∨ ↔ ∃）都是派生记号（见第 2 节）。

**自由变元与代入**：
* `freeVars φ`：`∀x φ` 会把 `x` 从自由变元表里删掉（`dropVar`）；
* `boundVars φ`：被量词约束的变元；
* `substVar x t φ`：单点代入 `φ[t/x]`，实现时 `∀x` 内部的 `x` 保持不动（定格变元，避免捕获）。
"""
            )

            st.markdown(
                """
#### 2. 派生记号：∧、∨、↔、∃ 全部由 ¬、→ 构造

| 记号 | 定义 | 说明 |
|---|---|---|
| `¬φ` | `φ → ⊥` | 否定 |
| `φ ∧ ψ` | `¬(φ → ¬ψ)` | 合取 |
| `φ ∨ ψ` | `¬φ → ψ` | 析取 |
| `φ ↔ ψ` | `(φ → ψ) ∧ (ψ → φ)` | 双蕴涵 |
| `∃x φ` | `¬∀x ¬φ` | 存在 |

在 Lean 里这些都是 `abbrev`，所以**定义性展开**：写证明时可以直接把它们当 `→`、`⊥`、`∀` 用，
不需要任何转换引理；而打印器又用模式识别把它们还原成 ∧/∨/↔/∃ 的样子。

这样做的好处：
1. 归纳定义只有 4 个构造子 → `subst`、`freeVars`、结构归纳的分支都只有 4 个，不易出错；
2. 公理模式不必为每个联结词各写一套引入/消去公理（否则要多 8 条以上，见 7.4）；
3. 语义上仍然完备：经典逻辑里 ∧∨↔∃ 都能用 ¬→∀ 表达。
"""
            )

            st.markdown(
                """
#### 3. 逻辑公理 A0–A6

| 编号 | 模式 | 作用 |
|---|---|---|
| A0 | `⊥ → φ` | 爆炸原理：从假推出一切 |
| A1 | `φ → (ψ → φ)` | 弱化（加前件） |
| A2 | `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))` | 蕴含分配（三段论 / 演绎定理的核心） |
| A3 | `(¬ψ → ¬φ) → (φ → ψ)` | 逆否形式，提供**经典性** |
| A4 | `∀x φ → φ[t/x]`（`SubstOK x t φ`） | 全称消去，带可替换性侧条件 |
| A5 | `∀x (φ → ψ) → (∀x φ → ∀x ψ)` | 量词对蕴含的分配 |
| A6 | `φ → ∀x φ`（`x ∉ FV φ`） | 概括（当 x 不自由出现时） |

分工说明：

* **A1 + A2** 只讲蕴含，是"演绎定理"能成立的全部燃料——这就是为什么证明规范可以"按元定理扩充"：
  只要把假设压栈，A1/A2 就能把它变成实质蕴含；
* **A3** 是经典逻辑的开关：A0 + A3 给出双重否定消去 `¬¬φ → φ` 与排中律 `φ ∨ ¬φ`；
* **A4–A6** 让 `∀` 行为正确：A4 是消去、A5 是分配、A6 是引入（带侧条件），三者配合才能证明概括定理；
* A6 的侧条件不可省：若允许对含 `x` 自由的公式概括，就会从 `P(x)` 推出 `∀x P(x)`（语义为假）。

> 注意：本项目**没有**额外的"Gen 公理"，概括是规则（见第 5 节），因为它的侧条件依赖上下文。
"""
            )

            st.markdown(
                """
#### 4. 等词公理

| 编号 | 模式 | 直觉 |
|---|---|---|
| Eq1 | `t = t` | 自反 |
| Eq2 | `x = y → (P(…, x, …) → P(…, y, …))` | 等词可替换（只给到原子公式） |

只给到**原子公式**就够了：复合公式的可替换性不必再作公理，用 Eq2 对原子公式逐层归纳即可得到
（这正是"等价替换定理"要证的内容，本项目标注为未形式化）。

`Eq2` 在 Lean 里的写法用 `us ++ Term.var x :: vs` 表示"x 出现在某个位置"，
一条模式覆盖所有谓词、所有位置，不必按元数逐条列举。
"""
            )

            st.markdown(
                """
#### 5. 推理规则：MP 与 Gen

| 规则 | 形式 | 说明 |
|---|---|---|
| **MP** | 由 `φ → ψ` 与 `φ` 得 `ψ` | 唯一的命题级规则 |
| **Gen** | 由 `φ` 得 `∀x φ`（要求 `x` 不在**上下文任何公式**中自由出现） | 唯一的量词级规则 |

**Gen 的侧条件为什么必要**（反例）：若允许无条件概括，取 `Γ = {P(x)}`：

```
P(x) ⊢ P(x)             （假设）
P(x) ⊢ ∀x P(x)          （无条件 Gen）
⊢ P(x) → ∀x P(x)        （演绎定理）
```

最后一条在标准语义下为假（存在 P 只对某个 x 成立），系统立刻不一致。

**三个侧条件各自管什么**：

| 侧条件 | 出现位置 | 约束的对象 |
|---|---|---|
| `SubstOK x t φ` | 公理 A4 | 项 `t` 中的变元不被 `φ` 的量词"捕获" |
| `x ∉ FV φ` | 公理 A6 | 被概括的公式本身 |
| `∀ψ ∈ Γ, x ∉ ψ.freeVars` | 规则 Gen | **上下文**（Γ 的每个公式） |

第三条最容易忽略，也最容易被误当成"和 A6 重复"——它管的是假设，不是结论。
"""
            )

            st.markdown(
                """
#### 6. 证明的形式与规范

`Derive Γ φ` 是一个 **Type 值**的归纳族，四个构造子就是"证明可以怎么造"：

| 构造子 | 含义 |
|---|---|
| `hyp` | 用了上下文里的一条假设（证据是 `φ ∈ Γ`） |
| `ax` | 用了一条逻辑公理（证据是 `Ax φ`） |
| `mp` | 由两条推演经 MP 得到 |
| `gen` | 由一条推演经 Gen 得到（附带侧条件证据） |

所以一个证明**就是一棵树**，叶子是假设或公理，内部结点是 MP / Gen。

"按元定理扩充证明规范"在这套表示下是**可执行**的：演绎定理、概括定理、弱化、三段论……
都是对证明树的递归函数（`Derive.deduction` 等），调用它们得到的仍然是同一类型 `Derive Γ φ` 的元素，
所以扩充不会污染"公理 + MP + Gen"这个最小内核——把宏全部展开后，树里只剩这四类结点。
"""
            )

            st.markdown(
                """
#### 7. Lean 4 里的技术性构造：`Ax` 与 `Derive` 怎么落地

##### 7.1 公理集是无限集，用一个索引归纳族表示

A0–A6 是**公理模式**：每个公式 φ 都给出 A0 的一条实例，所以公理集无限。Lean 里不是"列一张无限清单"，而是定义一个**以公式为索引**的归纳族：

```lean
inductive Ax : Formula → Type where
  | a0 (φ : Formula) : Ax (imp falsum φ)
  | a1 (φ ψ : Formula) : Ax (imp φ (imp ψ φ))
  | a2 (φ ψ χ : Formula) : Ax (imp (imp φ (imp ψ χ)) (imp (imp φ ψ) (imp φ χ)))
  | a3 (φ ψ : Formula) : Ax (imp (imp (neg ψ) (neg φ)) (imp φ ψ))
  | a4 (x : Nat) (t : Term) (φ : Formula) : SubstOK x t φ → Ax (imp (all x φ) (substVar x t φ))
  | a5 (x : Nat) (φ ψ : Formula) : Ax (imp (all x (imp φ ψ)) (imp (all x φ) (all x ψ)))
  | a6 (x : Nat) (φ : Formula) : x ∉ φ.freeVars → Ax (imp φ (all x φ))
  | eqRefl (t : Term) : Ax (eq t t)
  | eqSubst (p : Nat) (us vs : List Term) (x y : Nat) :
      Ax (imp (eq (Term.var x) (Term.var y))
            (imp (atom p (us ++ Term.var x :: vs)) (atom p (us ++ Term.var y :: vs))))
```

四个技术要点：

1. **`Ax : Formula → Type` 冒号右边是索引**：`Ax ψ` 这个类型非空，当且仅当 ψ 是一条公理。构造子把索引写在返回类型里（`a1 (φ ψ) : Ax (imp φ (imp ψ φ))`），Lean 在构造时自动做合一，不需要额外的"这个公式是不是公理"的判定函数。
2. **一个构造子 = 一条公理模式 = 无限多条公理**：`a1 (φ ψ)` 的可变部分就是它的参数；`Ax` 一共 9 个构造子，正好是 A0–A6 加等词两条。
3. **侧条件写成构造子的显式参数**：`a4` 带 `SubstOK x t φ`，`a6` 带 `x ∉ φ.freeVars`。于是 `Ax.a4 x t φ h` 这个值里**存着**那份可替换性证据，后续要用时可以取出来复用；若写成 `where` 子句或隐式 Prop 字段，这份证据就拿不到了。
4. **为什么是 `Type` 而不是 `Prop`**：`Prop` 值不能做大消去（large elimination），"看这条公理是哪一条、把它的名字算成字符串"这种计算就写不出来。写成 `Type` 后，`axName`（公理名）与 `render`（证明树文本）才能对 `Ax` 做模式匹配、算出结果。

##### 7.2 等词公理里 `us ++ Term.var x :: vs` 的作用

`x` 可能出现在原子公式的第 1、第 3……个参数位置，参数个数也不固定。用"某个前缀 `us` + `x` + 某个后缀 `vs`"来表示，一条模式就覆盖了**所有位置与所有元数**，不必为每个元数单独写一条公理。

##### 7.3 `Derive` 也是索引族，但 Γ 是参数、φ 是索引

```lean
inductive Derive (Γ : List Formula) : Formula → Type where
  | hyp {φ : Formula} : φ ∈ Γ → Derive Γ φ
  | ax  {φ : Formula} : Ax φ → Derive Γ φ
  | mp  {φ ψ : Formula} : Derive Γ (imp φ ψ) → Derive Γ φ → Derive Γ ψ
  | gen {φ : Formula} (x : Nat) : (∀ ψ ∈ Γ, x ∉ ψ.freeVars) → Derive Γ φ → Derive Γ (all x φ)
```

- **`Γ` 在冒号左边 = 参数**（全族共享），**`φ` 在右边 = 索引**（每个构造子指定自己的结论）。这一区分让类型系统直接看住"同上下文内推理"：`mp` 要求两个前提在**同一个 Γ** 下，所以"把封闭引理搬进非空上下文"必须显式实现——这正是本文件所有引理都参数化在 Γ 上的原因。
- **`hyp` 的证据是 `φ ∈ Γ`**，它可以被分解（`List.mem_cons`），因此"用的是哪一条假设"在元定理里能做分支：演绎定理的 `hyp` 分支就是靠这个区分"假设恰好是 φ 本身"与"假设在 Γ 里"。
- **`gen` 的侧条件是一个显式参数** `(hx : ∀ ψ ∈ Γ, x ∉ ψ.freeVars)`：想用概括规则就必须交出这份证据。`Q.noSide`（空上下文）与 `Q.sideCons`（加一条假设）就是构造这份证据的两个工具。
- **隐式参数 `{φ ψ}`** 由期望类型推断，因此 `mp d1 d2` 的读法和逻辑规则写法一致，写证明时不必手填公式。

##### 7.4 若换一种写法会失去什么

| 若这么写 | 后果 |
|---|---|
| `inductive Derive : List Formula → Formula → Prop` | 证明树不能遍历、不能打印、不能 `#eval`；演绎定理只能是存在性陈述，拿不到具体证明 |
| 公理用 `axiom a1 : ∀ φ ψ, ...` 平铺 | 无法按模式匹配"这是哪条公理"，`axName` 写不出来，证明树与依赖网都没有规则名可显示 |
| 侧条件写成 `where` 子句或隐式 Prop | 证据取不出来复用，每次用都得重证一遍侧条件 |
| 把 ∧、∨、↔、∃ 当原始符号 | 公理模式要多出 8 条左右（每个联结词的引入/消去），结构归纳也多出 4 个分支 |

一句话：把"公理"和"推演"都做成 **Type 值索引族**，"公理是模式、证明是树、元定理是可执行变换"这三件事才能在同一个对象层里同时成立。
"""
            )

            st.markdown(
                """
#### 8. 常见问题

**Q1：为什么不把 ∧、∨、↔、∃ 当原始符号？**
A：它们都能用 ¬、→、∀ 定义（第 2 节），而每多一个原始符号就要多一组公理和一组结构归纳分支。
定义成 `abbrev` 后，公理只有 A0–A6 + 两条等词公理，证明树也只有四类结点。

**Q2：A3 为什么写成 `(¬ψ → ¬φ) → (φ → ψ)` 这种"逆否"形状？**
A：这个形状配 A1/A2 最好用：它会直接给出经典的逆否推理与双重否定消去；
而更常见的 `(φ → ψ) → (¬ψ → ¬φ)` 在此系统里可由 A1/A2/A3 推出（`Derive.contrapos`）。

**Q3：A0 和 A3 是不是重复了？**
A：不重复。A0 是"假推出一切"（⊥ 消去），A3 是经典否定律；只用 A0 + A1 + A2 得到的是直觉主义逻辑，
加上 A3 才升级为经典逻辑。本项目的一阶逻辑是**经典**的，所以 A3 不能省。

**Q4：这与常见教材（如 Enderton）的系统有何不同？**
A：公理条数与写法不同，但可证性相同：Enderton 用 A1–A3（含 `∀x(φ→ψ)→(∀xφ→∀xψ)` 与 `φ→∀xφ`）+
Gen，本项目把"概括"单列为规则并显式写出侧条件，因此演绎定理可以陈述为最强形式（无需额外限制）。

**Q5：这套系统有语义部分吗（可靠性 / 完备性）？**
A：没有形式化。本栏目只做**证明论**部分（语法、公理、推演、元定理），
没有引入一阶结构、满足关系与语义后承；本系统相对标准一阶语义既可靠又完备，但那部分属于模型论，不在本栏目范围内。
"""
            )

        with sub_dep:
            st.caption(
                "节点 = `FirstOrder.lean` 中所有与推演有关、且已编译通过的条目（元定理 + 逻辑内定理）；"
                "箭头由「被引用的引理」指向「引用它的定理」，沿箭头向上读就是“它用了谁的证明”。"
                "越靠下的层越基础：最底层的条目只由公理 / MP / Gen 搭成。"
                "鼠标悬停在节点上可看完整名字与直接依赖。"
            )
            _dep_nodes = _fol_parse_deps_multi(_fol_files)
            if not _dep_nodes:
                st.warning("未能从源码解析出依赖关系。")
            else:
                _show_meta = st.checkbox(
                    "同时显示元定理层（Derive 元推演 / Q 量词工具）",
                    value=True, key="fol_dep_meta",
                    help="取消勾选后只保留 Thm 命名空间下的逻辑内定理，图会变小但会隐藏跨层依赖",
                )
                _fig, _dn, _de, _dl = _fol_dep_fig(_dep_nodes, _show_meta)
                _rev: dict[str, list[str]] = {n["full"]: [] for n in _dep_nodes}
                for _n in _dep_nodes:
                    for _d in _n["deps"]:
                        if _d in _rev:
                            _rev[_d].append(_n["short"])
                _by_full = {n["full"]: n for n in _dep_nodes}

                with st.container(border=True):
                    st.caption(
                        f"{_dn} 个已证条目 · {_de} 条直接依赖边 · 最长依赖链 {_dl} 层　|　"
                        "**点击任意节点**即可弹出该条目的证明；悬停看完整名字与直接依赖；滚轮可缩放"
                    )
                    if _fig is not None:
                        _ev = st.plotly_chart(
                            _fig, use_container_width=True, key="fol_dep_chart",
                            on_select="rerun", selection_mode="points",
                            config={"displayModeBar": False, "scrollZoom": True},
                        )
                        _picked = _dep_new_pick("fol_dep_chart", _ev)
                        if _picked:
                            _nd = _by_full.get(_picked)
                            if _nd:
                                _lines = open(_nd["file"], encoding="utf-8").read().splitlines()
                                _open_proof_dialog(
                                    _nd["full"],
                                    "\n".join(_lines[_nd["line"]:_nd["end"]]).rstrip(),
                                    _nd["line"] + 1, _nd["end"],
                                    "、".join(f"`{d.rsplit('.', 1)[-1]}`" for d in _nd["deps"])
                                    or "（只由公理 / MP / Gen 搭成）",
                                    "、".join(f"`{x}`" for x in sorted(set(_rev[_nd["full"]]))) or "—",
                                    _node_intro(_nd, True),
                                    _nd["file"],
                                )

                st.markdown("#### 逐条依赖明细")
                _ns_label = {"Derive": "元推演（Derive）", "Q": "量词工具（Q）", "Thm": "内定理（Thm）"}
                _rows = [
                    {
                        "条目": n["short"],
                        "中文注释": n.get("title") or "—",
                        "所属层": _ns_label.get(n["ns"], n["ns"]),
                        "直接依赖": "、".join(d.rsplit(".", 1)[-1] for d in n["deps"]) or "（仅公理 / MP / Gen）",
                        "被以下条目引用": "、".join(sorted(set(_rev[n["full"]]))) or "—",
                    }
                    for n in _dep_nodes
                ]
                st.dataframe(
                    pd.DataFrame(_rows), use_container_width=True, hide_index=True,
                    height=min(560, 38 * len(_rows) + 40),
                )

                _leaf = [n["short"] for n in _dep_nodes if not n["deps"]]
                if _leaf:
                    st.caption(
                        "只由公理 / MP / Gen 直接搭成（不引用其它已证引理）的条目："
                        + "、".join(_leaf)
                    )


# =====================================================
# Tab 7：Lean 4 公理体系（独立一页）
# =====================================================
with tab_lean_ax:
    st.markdown(
        """
### 0. 先分清两套"公理"

这里讲的不是上上一页那套 A0–A6，而是 **Lean 4 自身**的逻辑基础。

| | 一阶逻辑的 A0–A6 | Lean 4 的公理 |
|---|---|---|
| 所在语言 | **对象语言**（我们自己定义的 `Formula`） | **元语言**（依赖类型论） |
| 是什么 | 归纳族 `Ax : Formula → Type` 的构造子 | kernel 内置的原语声明 |
| 谁检查 | 由我们写的 `Derive` 归纳族管住 | 由 Lean kernel 直接信任 |
| 能否证明 | 不需要证明，它们是约定的起点 | **不能**，只能信任（或选择不用） |
| 能否枚举 | 可以（9 个构造子，模式化） | 可以（三条，加 `axiom`/`sorry` 例外） |

一句话：**A0–A6 是我们"造出来"的数学对象，Lean 的三条公理是"托住"整个证明检查器的东西。**
下文第 7 节会给出实测数据：本项目的 FOL 形式化到底用到了 Lean 的哪几条公理。
"""
    )

    st.markdown(
        """
### 1. Lean 4 的逻辑基础：依赖类型论（CIC）

Lean 4 的底层不是一阶逻辑，而是**依赖类型论**（Calculus of Inductive Constructions，CIC 的一个变体）。
它只有三种语句构造：

| 构造 | 写法 | 直觉 |
|---|---|---|
| 函数 / 蕴含 | `A → B` | 给一个 A 的证明，得到 B 的证明 |
| 依赖函数 / 全称 | `(x : α) → β x`，即 `∀ x, β x` | 对**每一个** x 都给一个 `β x` 的证明 |
| 归纳类型 | `inductive` | 由构造子生成的最小型（`Nat`、`List`、`And`、`Eq`、我们的 `Derive`） |

配套的三条规则：**λ 抽象**（造函数）、**应用**（用函数）、**归纳/递归**（`rec`，即数学归纳法与结构递归的统一）。

#### 1.1 命题即类型（Curry–Howard 对应）

- `h : P` 读作"h 是命题 P 的一个**证明**"；
- "若 P 则 Q"就是函数类型 `P → Q`：一个把 P 的证明变成 Q 的证明的程序；
- "对任意 x 有 P x"就是依赖函数 `∀ x, P x`；
- "P 且 Q"是归纳类型 `And P Q`（`Prop` 里的积），"P 或 Q"是 `Or P Q`（`Prop` 里的和）；
- 证明检查 = **类型检查**，而类型检查在 CIC 里是可判定的，所以 Lean 不需要"信任用户"，只需要拒绝类型不对的项。

这就是为什么本项目能把"一阶逻辑的推演"写成归纳族 `Derive`：`Derive Γ φ` 本身就是一个类型，它的元素就是证明树。

#### 1.2 两种相等

| 名称 | 例子 | 判定方式 |
|---|---|---|
| 定义性相等（definitional） | `(fun x => x + 1) 2` 与 `3` | kernel 自动归约（β/δ/ι/η），无需证明 |
| 命题相等（propositional） | `a + b = b + a` | 是一个类型 `Eq`，需要给出证明（`rw`、`simp`、归纳） |

`Eq` 是归纳族，只有构造子 `rfl : a = a`。所有"等词推理"最终都化归为对 `Eq` 的消去（`Eq.rec`/`▸`）加定义性相等。

#### 1.3 宇宙与 `Prop` 的特殊地位

`Type 0 : Type 1 : Type 2 : …`，统称 `Sort u`；而 `Prop` 位于最底层且有一条特殊规则：

- `Prop` 是 **impredicative**（可以量化自身），这使得"命题"可以自由地被更大范围地量化；
- 但 `Prop` **不能大消去**（large elimination）：不能把 `Prop` 的证明"拆开"去构造一个 `Type` 值的数据。

这条限制正是本项目为什么必须把 `Ax` 与 `Derive` 定义成 `Type` 而不是 `Prop`——否则"根据证明树算出字符串/树结构"就直接不合法（详见「一阶逻辑 → 公理体系详解」第 7 节）。

#### 1.4 归纳族的 recursor 与递归

每个 `inductive` 自动生成 recursor（`Nat.rec`、`List.rec`、`Derive.rec`）。结构递归必须能通过终止性检查，否则要么用 `termination_by` 提供递减度量，要么写成 `partial`。
`partial def` 会用"不安全"的实现绕过终止性检查——它不参与定理陈述，因此**不会**影响一致性，但也不能用来证定理。
"""
    )

    st.markdown(
        """
### 2. Lean 4 kernel 的三条公理

Lean 4 的 kernel 只内置三条公理（本质上是三个不可证明的常量声明），其余一切都在此之上构造：

| 公理 | 类型 | 作用 |
|---|---|---|
| `propext` | `(a ↔ b) → a = b` | 命题外延：互相蕴含的两个命题视为相等（让 `simp`/`rw` 能改写 `Prop`） |
| `Quot.sound` | `r a b → Quot.mk r a = Quot.mk r b` | 商类型：等价类的代表元给出相等（`Int`、`Rat`、`ZMod n` 等都靠它） |
| `Classical.choice` | `Nonempty α → α` | 选择公理：从"存在"取出一个元素 |

三条都是**经典数学**的常规假设，相对 ZFC 都是保守的（可以构造模型），所以 Lean 通常被视为一个可信的证明助手；但严格说，一致性只能"相对于更强的元理论"来论证。

实测（在装着本项目的机器上跑 `#print axioms`）：

```text
'propext' depends on axioms: [propext]
'Quot.sound' depends on axioms: [Quot.sound]
'Classical.choice' depends on axioms: [Classical.choice]
'Classical.em' depends on axioms: [propext, Classical.choice, Quot.sound]
'funext' depends on axioms: [Quot.sound]
```

注意后两行：**排中律与函数外延都不是公理，而是定理**——它们各自"继承"了所用公理。这与"把 LEM 直接当公理"的 Hilbert 系统（例如本项目的一阶逻辑）形成有趣对照：同一件事在对象层是公理、在元层是可证的。
"""
    )

    st.markdown(
        """
### 3. 四种"看起来像公理"的东西，但性质完全不同

| 机制 | 例子 | 进入 kernel 的方式 | `#print axioms` 表现 | 是否可用于正式证明 |
|---|---|---|---|---|
| 真公理 | `propext`、`Quot.sound`、`Classical.choice` | kernel 内置 | 列出自身 | 是（默认信任） |
| 用户公理 | `axiom foo : P` | 作为常量加入环境 | 列出 `foo` | 是，但会使定理"依赖未证明假设" |
| 占位符 | `sorry`、`admit` | 生成 `sorryAx` | 列出 `sorryAx` | 编译通过，但**证明未完成** |
| 不安全实现 | `partial def`、`unsafe def`、`native_decide` | 绕过终止性检查 / 信任编译器（`Lean.ofReduceBool`、`Lean.trustCompiler`） | 通常不显示，但可信基扩大 | `native_decide` 可证命题；`partial` 不能 |

实践建议：`#print axioms` 里出现 `sorryAx` 就意味着"这条定理没证完"；出现自定义 `axiom` 就意味着"多了一条需要读者接受的假设"。
"""
    )

    st.markdown(
        """
### 4. 怎么自查一条定理用了哪些公理

| 命令 | 作用 |
|---|---|
| `#print axioms 名字` | 列出该定理依赖的公理（最重要的一条） |
| `#check 名字` | 只看类型（陈述） |
| `#print 名字` | 展开定义/证明项 |
| `#reduce 表达式` | 用 kernel 归约求值（信得过） |
| `#eval 表达式` | 用编译器求值（快，但不属于 kernel 证明） |
| `set_option pp.all true` | 打印完全显式的项（调试类型推断用） |

实践上只要盯住两条：`#print axioms` 里出现 `sorryAx` 说明证明没写完；出现自定义常量说明多了一条假设。

在本项目里，FOL 文件不 `import Mathlib`，所以编译只需
`lean projects/first-order-logic/logic/FirstOrder.lean`；
`#print axioms` 这类命令属于 core，无需额外 import。
"""
    )

    st.markdown(
        """
### 5. 本项目的一阶逻辑形式化用到了 Lean 的哪几条公理（实测）

在 `projects/first-order-logic/logic/FirstOrder.lean` 末尾追加 `#print axioms` 后实测（本机 Lean 4 v4.35.0）：

| 条目 | 实测结果 | 说明 |
|---|---|---|
| `Derive.selfImp` | 不依赖任何公理 | 只用 A1、A2 与 MP 构造，纯组合 |
| `Derive.deduction`（演绎定理） | `[propext]` | 证明中对"假设是不是 φ 本身"做 `by_cases` 与命题改写，用到命题外延 |
| `Thm.eqSymmImp` | `[propext]` | 同上 |
| `Formula.subst_id` | `[propext, Quot.sound]` | 证明里用到 `funext`（代入函数外延），而 `funext` 依赖 `Quot.sound` |
| `Q.forallElim` | `[propext, Quot.sound]` | 经由 `substVar_self` → `subst_id` 带上 `Quot.sound` |
| `Thm.exAllToAllEx`、`Thm.concreteExample` | `[propext, Quot.sound]` | 同上，纯链式继承 |
| `Print.fstr`（打印器） | 不依赖任何公理 | 不参与任何定理陈述 |

结论有三条：

1. **没有 `Classical.choice`**：整个一阶逻辑形式化没有使用选择公理，也没有使用排中律的 `Classical.em`
   （经典逻辑的排中律是在**对象层**用 A0+A3 证出来的，不是借用 Lean 的经典性）。
   这一点可以直接核对：在 `projects/first-order-logic/logic/FirstOrder.lean` 全文搜索 `Classical` 命中 **0 次**。
2. **没有 `sorry`、没有自定义 `axiom`**：文件里每个已声明的定理都有完整证明
   （状态表里标 ❌ 的两个条目是"没写"，而不是用 `sorry` 占位）。
3. `propext` / `Quot.sound` 只出现在**元层**的技术性步骤里（命题外延、函数外延），
   它们不代表"一阶逻辑用到了额外数学假设"——真正决定一阶可证性的，仍然是 A0–A6 与 MP/Gen 这套归纳族。
"""
    )

    st.markdown(
        """
### 6. 两层结构：为什么必须分开

| | 对象层（一阶逻辑） | 元层（Lean 类型论） |
|---|---|---|
| 数据 | `Formula`、`Ax`、`Derive` | `Type`/`Prop`/函数/归纳族本身 |
| "公理" | A0–A6（我们定义的 9 个构造子） | `propext`、`Quot.sound`、`Classical.choice` |
| "证明" | `Derive Γ φ` 的元素（一棵树） | Lean 的项（类型检查通过即成立） |
| 元定理 | 对证明树递归的 Lean 函数 | Lean 自身的定理（如 `funext`） |
| 可以做什么 | 打印证明树、算依赖网、`#eval` 演绎定理 | 证明关于这些对象的一切性质 |

这种"对象层可计算、元层可证明"的双层结构，正是本项目敢把 `Derive` 写成 `Type` 的原因：
如果 `Derive` 是 `Prop`，证明树就不能被遍历，演绎定理就退化成"存在一棵树"的纯逻辑陈述，
依赖网、证明树打印、`#eval` 全部无从谈起。

### 7. 信任边界小结

```text
你的定理
  └── Lean kernel（约数千行，负责类型检查与定义性归约）
        ├── 三条公理：propext / Quot.sound / Classical.choice
        └── 环境里的声明：定义、归纳族、以及你自己加的 axiom
  另：native_decide / partial / unsafe 会把"编译器"也纳入信任范围
```

本项目的 FOL 部分**没有扩大**这个边界：无 `axiom`、无 `sorry`、无 `unsafe`
（唯一一处 `partial def` 是打印器 `Print.fstr`，它只把公式渲染成字符串，不参与任何定理陈述）。

### 8. 想深入的话，按这个顺序读源码

1. Lean 4 工具链 `src/lean/Init/` 目录：`Core.lean`（`Eq`、`Sort`、基础归纳类型）、
   `Logic.lean`、`Classical.lean`（`Classical.choice`、`em` 的推导）、商类型相关文件（`Quot.sound`）；
2. 同目录 `src/kernel/`（C++）：类型检查器本体，例如 `type_checker.cpp`；
3. 官方文档 "Theorem Proving in Lean 4" 第 2–3 章，以及 "Axioms" 一节。
"""
    )

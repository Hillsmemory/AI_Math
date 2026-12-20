"""
「定理偷懒」检测：模型不做任何构造，直接引用一条与目标等价的现成定理收尾。
典型形态：目标是 `a + b = b + a`，证明体却只有一个 `exact Nat.add_comm a b`——
这属于「用结论证结论」，虽然能编译通过，但证明没有真正的推理过程。

判定分两层，先便宜后昂贵：

1. 结构层（纯文本）：证明体是否只有极少数「引用型」步骤，且完全没有构造步骤。
   - 自动化 tactic（omega / simp / ring / norm_num / decide / aesop …）是内核认可的
     真实推理，直接放行，不算偷懒
   - 出现归纳、分类讨论、have、constructor、calc 等构造步骤即放行
2. 证据层（调 Lean）：用 `#check @目标定理` / `#check @被引定理` 取出两者类型，
   α-归一化后比较；完全相同才认定为「等价定理直接引用」。
   证据层只在结构层命中时才跑，避免每题多编译一次。
"""

import re

# 自动化 tactic：内核真正跑了搜索/化简，属于合法推理，不算偷懒
AUTOMATION_TACTICS = {
    "omega", "simp", "simp_all", "simpa_only", "norm_num", "ring", "ring_nf",
    "linarith", "nlinarith", "tauto", "aesop", "decide", "positivity",
    "field_simp", "gcongr", "norm_cast", "push_cast", "norm_num1", "polyrith",
}

# 构造型 tactic：出现任意一个即视为在真正构造证明
CONSTRUCTIVE_TACTICS = {
    "induction", "induction'", "cases", "rcases", "obtain", "have", "let",
    "constructor", "refine", "calc", "ext", "funext", "by_contra", "by_cases",
    "use", "exists", "subst", "suffices", "trans", "repeat", "first",
    "all_goals", "next", "interval_cases", "split", "split_ifs", "match",
    "nomatch", "injection", "exfalso", "contradiction", "left", "right",
    "push_neg", "contrapose", "specialize", "generalize", "clear",
}

# 引用型步骤（可能只是把现成定理搬过来）
CITE_TACTICS = {"exact", "apply", "convert", "assumption", "simpa", "rw", "rwa"}

_DIAG_PREFIX = re.compile(
    r"^\S*?:\d+:\d+(?::\d+:\d+)?:\s*(?:error|warning|info)(?:\([^)]*\))?:\s*"
)
_NAME_RE = re.compile(r"^@?([A-Za-z_][\w.']*)$")


def _strip_comments(s: str) -> str:
    """去掉 -- 行注释与 /- -/ 块注释（避免注释里的引理名干扰判断）"""
    s = re.sub(r"/-.*?-/", " ", s or "", flags=re.S)
    return re.sub(r"--[^\n]*", "", s)


def _split_steps(proof: str) -> list[str]:
    """把证明体拆成单条 tactic（去掉空行、项目符号与 <;> 组合符）"""
    steps = []
    for raw in _strip_comments(proof).splitlines():
        ln = raw.strip()
        if not ln:
            continue
        ln = ln.lstrip("·•*-").strip()
        for part in re.split(r"<;>|\s;\s", ln):
            part = part.strip()
            if part:
                steps.append(part)
    return steps


def _head(step: str) -> str:
    """取一条 tactic 的首个词（tactic 名）"""
    token = step.split()[0] if step.split() else ""
    return token.lstrip("@").rstrip(",")


def _cited_names(step: str) -> list[str]:
    """从引用型步骤里抽被引用的定理名；抽不到返回空列表"""
    head = _head(step)
    rest = step[len(head):].strip()

    if head == "rw" or head == "rwa":
        # rw [Nat.add_comm] / rw [← Nat.add_comm]
        m = re.search(r"\[(.*?)\]", rest, re.S)
        if not m:
            return []
        inner = m.group(1)
        parts = [p.strip().lstrip("←↑").strip() for p in inner.split(",")]
        names = []
        for p in parts:
            token = p.split()[0] if p.split() else ""
            mm = _NAME_RE.match(token)
            if mm:
                names.append(mm.group(1))
        return names

    if head == "simpa":
        m = re.search(r"\busing\s+(.+)$", rest, re.S)
        rest = m.group(1).strip() if m else ""

    token = rest.split()[0] if rest.split() else ""
    # 结构体构造（⟨h.1, h.2⟩）、局部假设（h）、括号表达式都不算引用现成定理
    mm = _NAME_RE.match(token)
    if not mm:
        return []
    return [mm.group(1)]


def _local_names(statement: str) -> set[str]:
    """收集定理参数表里的局部名字（这些不是「现成定理」，引用它们不算偷懒）"""
    locals_: set[str] = set()
    # 只看到 := 之前的声明部分
    decl = statement.split(":=")[0]
    for m in re.finditer(r"[\(\{⦃]([^\(\)\{\}⦃⦄]*)[\)\}⦄]", decl):
        seg = m.group(1)
        if ":" not in seg:
            continue
        head = seg.split(":", 1)[0]
        if re.fullmatch(r"[\w'.\s]+", head):
            locals_.update(head.split())
    return locals_


def analyze_proof_shape(proof: str, statement: str = "") -> dict:
    """结构层判定：只看证明体的形状，不编译。

    返回 {"suspect": bool, "cited": [...], "reason": str}
    suspect=True 只代表「形迹可疑」，还需证据层确认。
    """
    steps = _split_steps(proof)
    if not steps:
        return {"suspect": False, "cited": [], "reason": "空证明体"}

    heads = [_head(s) for s in steps]

    # 有自动化 tactic：内核跑了真实搜索，放行
    if any(h in AUTOMATION_TACTICS for h in heads):
        return {"suspect": False, "cited": [], "reason": "使用了自动化 tactic"}

    # 有构造步骤：真正在做证明，放行
    if any(h in CONSTRUCTIVE_TACTICS for h in heads):
        return {"suspect": False, "cited": [], "reason": "存在构造步骤"}

    # 步数太多说明不是「一步搬定理」
    if len(steps) > 3:
        return {"suspect": False, "cited": [], "reason": "步骤较多"}

    if not all(h in CITE_TACTICS for h in heads):
        return {"suspect": False, "cited": [], "reason": "含非引用型步骤"}

    locals_ = _local_names(statement)
    cited: list[str] = []
    for s in steps:
        for n in _cited_names(s):
            # 引用局部假设 / 参数是正常的，不算搬现成定理
            if n in locals_ or len(n) == 1:
                continue
            cited.append(n)

    if not cited:
        return {"suspect": False, "cited": [], "reason": "只引用了局部假设"}

    return {"suspect": True, "cited": cited, "reason": "证明体只有引用型步骤"}


def _alpha_norm(type_str: str) -> str:
    """把类型字符串里的绑定变量按出现顺序改名为 v0, v1 …，便于比较 α-等价"""
    s = " ".join((type_str or "").split())
    names: list[str] = []
    for m in re.finditer(r"[\(\{⦃]([^\(\)\{\}⦃⦄]*)[\)\}⦄]", s):
        seg = m.group(1)
        if ":" not in seg:
            continue
        head = seg.split(":", 1)[0]
        if re.fullmatch(r"[\w'.\s]+", head):
            names.extend(head.split())
    if not names:
        return s

    mapping: dict[str, str] = {}
    for i, n in enumerate(dict.fromkeys(names)):
        mapping.setdefault(n, f"v{i}")
    pat = re.compile(r"\b(" + "|".join(sorted(map(re.escape, mapping), key=len, reverse=True)) + r")\b")
    return pat.sub(lambda mm: mapping[mm.group(1)], s)


def _probe_types(code: str, names: list[str], compiler) -> dict[str, str]:
    """在已编译通过的代码末尾追加 #check @name，一次编译取回全部类型签名"""
    if not names or compiler is None or not getattr(compiler, "kernel_available", lambda: False)():
        return {}
    probe = code.rstrip() + "\n\n" + "\n".join(f"#check @{n}" for n in names) + "\n"
    try:
        _res, raw = compiler.compile_code_raw(probe)
    except Exception:
        return {}

    types: dict[str, str] = {}
    cur = None
    for line in (raw or "").splitlines():
        text = _DIAG_PREFIX.sub("", line.strip())
        m = re.match(r"^@?([\w.']+)\s+:\s+(\S.*)$", text)
        if m:
            cur = m.group(1)
            types[cur] = m.group(2)
        elif cur and line.startswith((" ", "\t")) and text:
            types[cur] += " " + text
    return types


def _theorem_name(statement: str) -> str | None:
    m = re.search(r"\b(?:theorem|lemma)\s+([A-Za-z_][\w'.]*)", statement or "")
    return m.group(1) if m else None


def detect_laziness(code: str, header: str, statement: str, proof: str, compiler) -> dict:
    """两层检测：结构层命中后再用 Lean 取证「被引定理与目标是否等价」。

    返回 {"lazy": True/False/None, "cited": str|None, "detail": str}
    lazy=None 表示形迹可疑但无法取证（缺内核或定理无名）。
    """
    shape = analyze_proof_shape(proof, statement)
    if not shape["suspect"]:
        return {"lazy": False, "cited": None, "detail": shape["reason"]}

    thm = _theorem_name(statement)
    if not thm:
        return {"lazy": None, "cited": shape["cited"][0], "detail": "定理名为空，无法取证"}

    types = _probe_types(code, [thm] + shape["cited"], compiler)
    goal_type = types.get(thm)
    if not goal_type:
        return {"lazy": None, "cited": shape["cited"][0], "detail": "内核未返回目标类型"}

    for name in shape["cited"]:
        cited_type = types.get(name)
        if not cited_type:
            continue
        if _alpha_norm(goal_type) == _alpha_norm(cited_type):
            return {
                "lazy": True,
                "cited": name,
                "detail": f"直接引用了与目标等价的定理 `{name}`",
            }
    return {"lazy": False, "cited": None, "detail": "被引定理与目标不等价"}


def detect_in_file(code: str, compiler) -> dict:
    """对一整段 .lean 代码做检测（命题生成 Tab 用：LLM 输出的是完整文件）"""
    decl = code
    proof = ""
    if ":= by" in code:
        decl, proof = code.rsplit(":= by", 1)
        decl += ":= by"
    else:
        return {"lazy": False, "cited": None, "detail": "非 tactic 证明，跳过"}
    idx = decl.find("theorem")
    if idx < 0:
        idx = decl.find("lemma")
    header = decl[:idx] if idx > 0 else ""
    statement = decl[idx:]
    return detect_laziness(code, header, statement, proof, compiler)


def lazy_error_message(cited: str | None) -> str:
    """给修正轮构造一条「伪编译错误」，把偷懒原因喂回模型"""
    name = f"`{cited}`" if cited else "某个现成定理"
    return (
        f"证明不成立：你直接引用了与目标命题等价的定理 {name}，这属于「用结论证结论」，"
        f"不计为通过。请去掉这条等价定理引用，改从基础引理逐步构造——"
        f"优先用 induction / cases / constructor / have，配合基础引理 rw，"
        f"或改用 omega / simp / ring 等真正的自动化推理。"
    )

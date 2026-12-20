# NLP-to-Lean4 辅助证明助手

把**中文数学命题**变成**可编译的 Lean 4 证明**的网页系统，核心是「LLM 生成 → 真实编译 → 错误回灌修正」的闭环；
同时内置两个从零构造的形式化工程（一阶逻辑公理体系、皮亚诺算术），可在线浏览证明源码、证明树与证明依赖网。

- 工具链：Lean 4 `v4.35.0-rc1`（`lean-toolchain`），Lean 侧不依赖本项目以外的代码
- 前端：Streamlit 单页应用，8 个栏目
- LLM：任意 OpenAI 兼容接口（DeepSeek / GPT-4o / Qwen 等），API Key 只存在本机用户目录

---

## 零、快速开始（先看这里）

复现分两级：**第一级几分钟就能打开网页**，**第二级才需要装 Lean**。Windows 下均为 PowerShell / cmd 通用命令。

**第一级：打开网页（只需要 Python）**

```bat
pip install -r app\requirements.txt
streamlit run app\app.py
```

浏览器打开提示的 `http://localhost:8501`，侧边栏填入自己的 API Key（DeepSeek / GPT-4o / Qwen 等任意 OpenAI 兼容接口）即可使用生成、翻译、检查等功能。
仓库里不含任何 Key，必须自备；Key 保存在 `%APPDATA%\nlp-lean4\api_keys.json`，不会进版本库。

**第二级：要真实编译，再装 Lean 工具链**

```bat
lake exe cache get                                  :: 拉取 Mathlib 预编译缓存（约 1–2 GB）
cd projects\first-order-logic && lake build          :: 一阶逻辑：104 个模块
cd projects\peano-arithmetic  && lake build          :: 皮亚诺算术：41 个模块
```

没装 Lean 也能启动网页：编译器会自动退到「模拟模式」，只做静态检查、不产生真实编译结果，页面上会明确标注「模拟」。

---

## 一、功能栏目

| 栏目 | 做什么 |
|---|---|
| 🪄 命题证明 | 中文命题 → 生成 Lean 4 证明 → 编译 → 把报错回灌给模型修正（默认最多 3 轮，可随时停止） |
| 📐 结构化形式化 | 同上，但输出「可读性优先」的证明：中文分步注释、命名中间结论、辅助引理、方法总结 |
| 📖 证明翻译 | 输入一段 Lean 证明，输出中文逐步讲解，并标注每条结论依赖的定理名 |
| 🔍 证明检查 | 静态清单 + 真实编译 + `#print axioms` 伪证明检测（揪出「靠 `sorry` 过关」的代码） |
| 📁 项目管理 | 按 `projects/*` 划分的工程管理：网页内浏览/新建/重命名/删除/编辑/上传文件，一键 `lean` 或 `lake build`，并绘制**项目内证明依赖网** |
| 📚 定理检索与形式化 | 本地定理知识库加权检索 → LLM 候选兜底 → Lean `#check` 认证 → 生成定理陈述 |
| 🧩 一阶逻辑 | 一阶逻辑公理体系工程：定理清单、证明源码、可打印的证明树、可点击的依赖网 |
| 🧬 Lean 4 公理体系 | 科普 + 实测：CIC、`propext`/`Quot.sound`/`Classical.choice`、`#print axioms` 自查、信任边界 |

## 二、核心方法：生成—编译—修正闭环

```
中文命题 ──▶ 提示词 + 定理知识库 ──▶ LLM 生成 Lean 代码
                                        │
                                    Lean 真实编译（不模拟、不省略）
                                        │
              ┌──── 编译通过 ───────────┴─── 编译失败 ──┐
              ▼                                        ▼
        输出证明 + 编译日志                  错误分类后回灌模型（≤3 轮）
```

要点：

- **真实编译**：调用本机 `lean` / `lake env lean` / `lake build`，带超时与进程锁，不做静态"看起来对"的判断；
- **错误回灌**：把 `error: unknown identifier ...`、类型不匹配等原文喂回模型，而不是只给一句"请修正"；
- **可中断**：长任务跑在后台线程，界面每 2 秒轮询进度，可随时停止；
- **伪证明检测**：编译通过之后再看 `#print axioms`，若出现 `sorryAx` 即判定为未完成证明。

## 三、代码结构

```
lean-playground/
├── app/                       # Streamlit 应用（全部运行时代码）
│   ├── app.py                 # 主入口：8 个 Tab、依赖网/证明树渲染、Key 持久化、会话状态（约 3000 行）
│   ├── agent.py               # ProofAgent：生成-编译-修正闭环、进度回调、取消标志
│   ├── compiler.py            # LeanCompiler：lean / lake env lean / lake build，超时、进程锁、错误归一化
│   ├── llm_client.py          # LLMClient：OpenAI 兼容封装、预设模型、视觉能力判断
│   ├── checker_agent.py       # 证明检查：静态清单、编译、#print axioms 伪证明检测
│   ├── translator.py          # Lean 证明 → 中文讲解
│   ├── project_manager.py     # .lean 扫描、sorry 定位、lake build 报告、AI 项目诊断
│   ├── prompts.py             # 各任务系统提示词 + 代码/候选提取
│   ├── theorem_kb.py          # 本地定理知识库（加权检索）
│   ├── laziness.py            # "AI 偷懒"识别（占位证明、空洞 tactic 等）
│   ├── demo_data.py           # 演示数据
│   ├── start.bat              # Windows 一键启动
│   └── requirements.txt       # Python 依赖
├── projects/                  # 形式化工程（网页「项目管理」自动收录）
│   ├── first-order-logic/     # 一阶逻辑公理体系，104 个 .lean（Lake 工程）
│   └── peano-arithmetic/      # 皮亚诺算术，41 个 .lean（Lake 工程）
├── 验证集/                    # 评测数据（自建 Simple* + 公开集 minif2f / proofnet / putnambench 等）
├── eval/evaluate.py           # 评测脚本：单轮 vs 闭环、通过率、平均轮数、失败原因
├── docs/                      # 中期答辩 / 最终报告 PPT
├── exports/                   # 网页导出的 .lean 证明
└── lakefile.toml              # Lean + Mathlib 编译环境（供 lake env lean 使用）
```

### 两个形式化工程

| 工程 | 规模 | 要点 | 编译 |
|---|---|---|---|
| `projects/first-order-logic` | 104 个 `.lean`、130 个声明 | Hilbert 型一阶逻辑：`Term`/`Formula`（`¬ ∧ ∨ ↔ ∃` 全部由 `→`、`⊥` 派生）、9 条公理模式、`Derive` 是 **Type 值推演树**（`hyp/ax/mp/gen`）、演绎定理等元定理、32 条内定理与前束化规则；0 `sorry` | `lake build`（106 jobs） |
| `projects/peano-arithmetic` | 41 个 `.lean`、34 条定理 | 自定义 `inductive N`，仅 `succ_ne_zero`、`succ_inj` 两条公理；零的唯一性、加乘交换/结合、分配律、三岐定理、`n+1=S(n)`、强归纳、有限归纳；0 `sorry` | `lake build`（43 jobs） |

两个工程都遵循「**一个证明一个文件**」：文件名 = 定理名的 PascalCase，文件头 `import` 它实际调用的引理，每个文件都带中文说明（命题 / 证明思路 / 依赖）。

### 证明树与依赖网是怎么来的

- 证明树：`Derive` 被定义为 `Type` 值归纳族，所以一个推演就是一棵可遍历的树；`Print.render` 把它渲染成 `MP ⊢ … / 公理[A4 …] ⊢ …` 的缩进树，`lake build` 时由 `#eval` 打印；
- 依赖网：`app.py` 里的轻量解析器扫描工程内所有 `.lean`，按 `namespace` 栈切出每个声明 → 用标识符引用建边 → 按**最长依赖链**分层（第 0 层只靠公理/MP/Gen）→ 用 Plotly 画成可点击的分层图，点节点弹窗显示源码、直接依赖与反向依赖。

## 四、快速开始

```bat
cd /d C:\...\lean-playground
pip install -r app\requirements.txt
streamlit run app\app.py
```

首次使用在侧边栏填入 API Key（保存在 `%APPDATA%\nlp-lean4\api_keys.json`，不进版本库），选择模型即可。

编译相关：

```bat
set PATH=%USERPROFILE%\.elan\bin;%PATH%
cd projects\first-order-logic && lake build       :: 104 个模块，一次编译全部
cd projects\peano-arithmetic  && lake build       :: 41 个模块

:: 无 import 的独立文件可以直接单文件编译（秒级，不加载 Mathlib）
lean some_standalone.lean
```

## 五、评测

```bat
python eval\evaluate.py --benchmark SimpleCore --limit 10    :: 免 Mathlib，跑得快
python eval\evaluate.py --benchmark SimpleLogic --limit 10
:: 默认 --limit 5、--max_rounds 3；--shuffle 随机抽样，--model 指定模型
```

自建验证集共 **200 条**：

- **Simple\***（100 条，SimpleCore 72 / SimpleLogic 10 / SimpleArith 10 / SimpleSet 8）：基础题，用于回归。
- **Standard100**（100 条）：跨 8 个领域的标准集，难度为"简单"（参考证明 1–3 行 tactic 可解）——
  代数 13 / 几何 12 / 微积分 13 / 集合论 12 / 数理逻辑 12 / 抽象代数 13 / 图论 12 / 数论 13。

两者每题都带中文题干与 Lean 陈述，参考证明全部先编译通过才写入（`验证集/build_standard100.py` 是"先验证、后落盘"的生成脚本，按领域分组编译，全通过才写 `standard100.jsonl`）。

仓库内的 `eval_results_*.json` 是**每组 5 条 smoke test** 的真实记录，用作回归检查：

| 数据集 | 模型 | 通过 | 平均轮数 | 备注 |
|---|---|---|---|---|
| SimpleCore | deepseek-flash | 5/5 | 1.0 | 单题 7.4–12.7 s |
| SimpleLogic | deepseek-chat | 5/5 | 1.0 | |
| SimpleSet | deepseek-flash | 5/5 | 1.0 | |
| SimpleArith | deepseek-chat | 0/5 | — | 全部 `type_mismatch` |
| miniF2F-valid | deepseek-chat | 0/5 | — | 超时 / 未知标识符 / 目标未解 |

### 100 题 × 3 模型 × 两种轮数

在 100 道数学基础题（代数、几何、集合论、微积分、抽象代数、牛顿经典力学）上，三个模型使用同一评测脚本与同一编译环境，编译通过且 `#print axioms` 不含 `sorryAx` 才计为正确：

| 模型 | 3 轮 | 5 轮 | 提升 |
|---|---|---|---|
| DeepSeek | 86% | 93% | +7 |
| 豆包 | 73% | 88% | +15 |
| 千问 | 70% | 88% | +18 |

两点结论：闭环轮数是最便宜的提分手段（3→5 轮平均 +13 个百分点）；DeepSeek 全程领先，5 轮时三家差距收窄到 5 个百分点以内。明细见 `eval_results_standard100_100.json`。

依赖 Mathlib 的数据集（算术、竞赛题）是当前主要瓶颈：编译慢、超时多，需要预热的 Mathlib 环境。

## 六、关于 Mathlib 缓存（重要）

- 只跑演示模式、只调 LLM：几十 KB；
- 做真实验证：从 Mathlib 官方缓存服务器拉预编译产物，约 1–2 GB（不拉就要自己编译几小时），`.lake/` 会涨到几个 GB；
- **按 `lake-manifest.json` 锁定的版本拉取**，不要 `lake update`——它会把 Mathlib 升到最新 master，与他人版本不一致。

克隆后拉缓存只需一条命令（在 `lean-playground` 目录下，需先装好 elan / Lean 工具链）：

```bat
lake exe cache get
```

没有 Lean 环境也能启动网页：编译器会自动退到「模拟模式」，只做静态检查、不产生真实编译结果。

## 七、已知限制

1. Mathlib 相关题目编译开销大，容易超时；闭环轮数因此受限；
2. 证明可读性依赖提示词，复杂定理仍可能生成"能过但难读"的代码；
3. 依赖网是**宏级**（按引理引用）粒度，展开到 `hyp/ax/mp/gen` 层级需要看证明树；
4. 未形式化的元定理已在页面中标注（一阶逻辑的常数概括定理、等价替换定理）；
5. 评测覆盖：自建 100 题有三模型 × 3/5 轮的对照结果，Standard100 与公开基准仍以小样本为主，尚不足以给出稳定通过率。

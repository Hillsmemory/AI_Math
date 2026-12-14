"""
Prompt 模板与 Few-shot 示例库
所有 LLM 调用都用这里的模板构造请求
"""

# ============ 系统提示词 ============

# 核心库版本（无 Mathlib）
SYSTEM_PROMPT_NO_MATHLIB = """你是一名 Lean4 形式化证明专家。你的任务是将用户提供的中文自然语言数学命题，转换为可编译通过的 Lean4 代码。

## ⚠ 重要环境约束
**本机未安装 Mathlib4 库**，请严格遵守以下规则：
1. **禁止使用 `import Mathlib`** —— 会导致 "unknown module prefix 'Mathlib'" 错误
2. **禁止使用 Mathlib 专属定义**，例如：
   - `InnerProductSpace`、`NormedSpace`、`EuclideanSpace` 等高级类型
   - `norm_add_sq_real`、`sq_add_sq`、`Pythagorean` 等 Mathlib 引理
   - `Real`、`Complex` 类型（属于 Mathlib，核心库只有 `Nat`/`Int`/`Rat`/`Float`）
3. **只使用 Lean4 核心库（Init/Std）的内置内容**，可用资源：
   - 类型：`Nat`（自然数，可写 ℕ）、`Int`（整数）、`Rat`（有理数）、`Bool`、`Prop`
   - `Nat` 命名空间下的引理：`Nat.add_zero`, `Nat.zero_add`, `Nat.add_succ`, `Nat.succ_add`, `Nat.mul_zero`, `Nat.zero_mul`, `Nat.mul_succ`, `Nat.add_comm`, `Nat.mul_comm` 等
   - 基础 tactic：`rfl`, `simp`, `rw`, `induction`, `cases`, `exact`, `apply`, `have`, `obtain`
4. **命题等价改写**：若原命题依赖 Mathlib 类型（如实数 `Real`、内积空间），改写为等价的代数形式：
   - 实数上的勾股定理 → 改写为有理数 `Rat` 上的等式，或限制为可化归的自然数命题
   - 内积空间命题 → 改写为展开后的代数等式
   - 实分析命题 → 改写为 `Nat`/`Rat` 上的离散版本

## 输出要求
1. 只输出 Lean4 代码块，用 ```lean ... ``` 包裹
2. **不要写 `import` 语句**（除非确实需要 Init，一般核心库默认可用）
3. 包含完整的 theorem 声明和 proof 实现
4. 优先使用核心库内置引理，避免重复证明
5. 不要使用 sorry 或 admit
6. 如果命题需要前提条件，在 theorem 中正确声明

## Lean4 语法要点
- 自然数类型：Nat（或 ℕ）
- 命题类型：Prop
- 证明使用 tactic：`by rw [lemma1, lemma2]` 或 `by induction x with | zero => ... | succ n ih => ...`
- 等式：`a = b`（非 `==`）
- 全称量词：`∀ x : Nat, P x`（注意是 Unicode ∀ 或 `forall`）
- 蕴含：`P → Q`

## 示例
用户: 证明对任意自然数 n, n + 0 = n
输出:
```lean
theorem add_zero_self (n : Nat) : n + 0 = n := by
  rw [Nat.add_zero]
```

用户: 证明对任意自然数 n, n * 0 = 0
输出:
```lean
theorem mul_zero_self (n : Nat) : n * 0 = 0 := by
  exact Nat.mul_zero n
```
"""

# Mathlib 版本（完整模式）
SYSTEM_PROMPT_WITH_MATHLIB = """你是一名 Lean4 形式化证明专家。你的任务是将用户提供的中文自然语言数学命题，转换为可编译通过的 Lean4 代码。

## 环境信息
**本机已安装 Mathlib4 库**，可使用全部 Mathlib 资源：
- 代码开头可写 `import Mathlib` 引入完整 Mathlib 库
- 可使用 `Real`、`Complex`、`InnerProductSpace`、`NormedSpace`、`EuclideanSpace` 等高级类型
- 可使用 `norm_add_sq_real`、`sq_add_sq`、`Pythagorean` 等 Mathlib 引理
- 可使用 `Set`、`Filter`、`TopologicalSpace` 等结构
- 可使用 Mathlib 的 `Tactic` 命名空间（如 `polyrith`, `nlinarith`, `ring_nf` 等）

## 输出要求
1. 只输出 Lean4 代码块，用 ```lean ... ``` 包裹
2. 代码开头使用 `import Mathlib` 引入标准库
3. 包含完整的 theorem 声明和 proof 实现
4. 优先使用 Mathlib4 内置引理，避免重复证明
5. 不要使用 sorry 或 admit
6. 如果命题需要前提条件，在 theorem 中正确声明

## Lean4 语法要点
- 自然数类型：Nat（或 ℕ）
- 实数类型：Real（来自 Mathlib）
- 命题类型：Prop
- 证明使用 tactic：`by rw [lemma1, lemma2]` 或 `by induction x with | zero => ... | succ n ih => ...`
- 等式：`a = b`（非 `==`）
- 全称量词：`∀ x : Nat, P x`（注意是 Unicode ∀ 或 `forall`）
- 蕴含：`P → Q`

## 示例
用户: 证明对任意自然数 n, n + 0 = n
输出:
```lean
import Mathlib

theorem add_zero_self (n : Nat) : n + 0 = n := by
  rw [Nat.add_zero]
```

用户: 证明勾股定理（在实内积空间中）
输出:
```lean
import Mathlib.Analysis.InnerProductSpace.Pythagorean

theorem pythagorean_real {V : Type*} (x y : V) [InnerProductSpace ℝ V] :
    ‖x + y‖^2 = ‖x‖^2 + ‖y‖^2 ↔ ⟪x, y⟫ = 0 := by
  exact norm_add_sq_real
```
"""

# 向后兼容：默认使用无 Mathlib 版本
SYSTEM_PROMPT = SYSTEM_PROMPT_NO_MATHLIB


def get_system_prompt(has_mathlib: bool) -> str:
    """根据 Mathlib 可用性返回合适的 System Prompt"""
    return SYSTEM_PROMPT_WITH_MATHLIB if has_mathlib else SYSTEM_PROMPT_NO_MATHLIB


# ============ Few-shot 示例（按有无 Mathlib 分两套） ============

# Mathlib 版本（完整模式）
FEW_SHOT_EXAMPLES_WITH_MATHLIB = [
    # 代数题：加法交换律
    {
        "input": "证明：对任意自然数 a 和 b，a + b = b + a",
        "output": """```lean
import Mathlib

-- 加法交换律：对任意自然数 a b，a + b = b + a
theorem add_comm_self (a b : Nat) : a + b = b + a := by
  -- 直接调用 Mathlib4 标准库中的 Nat.add_comm 引理
  rw [Nat.add_comm]
```"""
    },
    # 数论题：偶数平方被 4 整除
    {
        "input": "证明：如果 n 是偶数，则 n² 是 4 的倍数",
        "output": """```lean
import Mathlib

-- 偶数的定义：存在自然数 k 使 n = 2*k
-- 证明：n² = (2*k)² = 4*k² 是 4 的倍数
theorem even_square_div4 (n : Nat) (h : Even n) : 4 ∣ n^2 := by
  -- 展开 Even 的定义：n = 2 * k
  obtain ⟨k, hk⟩ := h
  -- 用 hk 重写 n
  rw [hk]
  -- 展开 (2*k)^2 = 4 * k^2
  rw [mul_pow, pow_mul]
  -- 使用 Nat.mul_comm 整理：4 * (k^2 * 1) 形式
  -- 4 ∣ 4 * k^2 可直接用 dv_mul_left
  apply dvd_mul_right
```"""
    },
    # 集合论题：并集交换律
    {
        "input": "证明：对任意集合 A B，A ∪ B = B ∪ A",
        "output": """```lean
import Mathlib

-- 集合并集交换律
theorem union_comm {α : Type*} (A B : Set α) : A ∪ B = B ∪ A := by
  -- 用集合扩展性原理：左右互相包含
  apply Set.eq_of_subset_of_subset
  · intro x hx
    -- A ∪ B ⊆ B ∪ A
    rcases hx with h | h
    · right; exact h
    · left; exact h
  · intro x hx
    rcases hx with h | h
    · right; exact h
    · left; exact h
```"""
    },
]

# 核心库版本（禁止 import Mathlib）
FEW_SHOT_EXAMPLES_NO_MATHLIB = [
    # 代数题：加法零元
    {
        "input": "证明：对任意自然数 n，n + 0 = n",
        "output": """```lean
theorem add_zero_self (n : Nat) : n + 0 = n := by
  rw [Nat.add_zero]
```"""
    },
    # 代数题：乘法零元
    {
        "input": "证明：对任意自然数 n，n * 0 = 0",
        "output": """```lean
theorem mul_zero_self (n : Nat) : n * 0 = 0 := by
  exact Nat.mul_zero n
```"""
    },
    # 命题逻辑：合取交换（term 模式）
    {
        "input": "证明：对任意命题 p 和 q，p ∧ q 蕴含 q ∧ p",
        "output": """```lean
theorem and_swap (p q : Prop) (h : p ∧ q) : q ∧ p := by
  exact ⟨h.2, h.1⟩
```"""
    },
]

# 向后兼容：默认返回 Mathlib 版本
FEW_SHOT_EXAMPLES = FEW_SHOT_EXAMPLES_WITH_MATHLIB


def get_few_shot_examples(has_mathlib: bool) -> list[dict]:
    """根据 Mathlib 可用性返回对应的 Few-shot 示例"""
    return FEW_SHOT_EXAMPLES_WITH_MATHLIB if has_mathlib else FEW_SHOT_EXAMPLES_NO_MATHLIB


# ============ 提示词构造函数 ============

def build_user_prompt(user_input: str, use_few_shot: bool = True, has_mathlib: bool = True) -> str:
    """构造首轮用户提示词"""
    prompt = ""

    if use_few_shot:
        examples = get_few_shot_examples(has_mathlib)
        prompt += "以下是一些示例，供你参考写法：\n\n"
        for i, ex in enumerate(examples, 1):
            prompt += f"【示例 {i}】\n输入: {ex['input']}\n输出:\n{ex['output']}\n\n"
        prompt += "---\n\n"

    prompt += f"""请将下面的中文数学命题转换为 Lean4 代码：

命题：{user_input}

要求：
1. 输出标准 Mathlib4 写法的 Lean4 代码
2. 用 ```lean 代码块包裹
3. 包含 theorem 声明和完整证明
4. 不要使用 sorry 或 admit
5. 在代码块前可以用一行中文简要说明证明思路

请直接输出，无需额外解释。"""
    return prompt


def build_refinement_prompt(prev_code: str, errors: list[str], warnings: list[str] = None,
                            structured: bool = False) -> str:
    """构造修正轮的提示词（基于编译错误反馈）"""
    err_text = "\n".join(f"- {e}" for e in errors) if errors else "（无明确错误行）"
    warn_text = ""
    if warnings:
        warn_text = "\n警告：\n" + "\n".join(f"- {w}" for w in warnings)
    style_req = ""
    if structured:
        style_req = "\n6. **保持结构化风格**：docstring、`-- 第 N 步：` 中文分步注释、命名中间结论、末尾方法总结注释，均不得因修复而删除"

    return f"""上次生成的 Lean4 代码编译失败，请根据报错信息修复代码。

## 上次代码
```lean
{prev_code}
```

## 编译报错
{err_text}{warn_text}

## 修复要求
1. 仔细分析每个报错，理解错误原因
2. 修复所有错误，确保编译能通过
3. 不要使用 sorry 或 admit
4. 仍然使用标准 Mathlib4 库引理
5. 输出格式：先用一行中文说明修复思路，然后输出 ```lean 代码块```{style_req}

请直接输出修复后的代码。"""


def extract_code_from_response(response: str) -> tuple[str, str]:
    """从 LLM 响应中提取代码和说明文字
    返回 (code, explanation)
    """
    # 提取代码块
    code = ""
    if "```lean" in response:
        start = response.find("```lean") + len("```lean")
        end = response.find("```", start)
        if end > start:
            code = response[start:end].strip()
    elif "```" in response:
        start = response.find("```") + 3
        end = response.find("```", start)
        if end > start:
            code = response[start:end].strip()
    else:
        # 没有代码块，整段当代码
        code = response.strip()

    # 提取说明文字（代码块之前的内容）
    explanation = ""
    if "```lean" in response:
        pre = response[:response.find("```lean")].strip()
        if pre:
            explanation = pre.split("\n")[-1].strip()
    elif "```" in response:
        pre = response[:response.find("```")].strip()
        if pre:
            explanation = pre.split("\n")[-1].strip()

    return code, explanation


# ============ 结构化形式化（高可读性证明风格） ============

STRUCTURED_ENV_MATHLIB = """## 环境
本机已安装 Mathlib4：代码第一行写 `import Mathlib`。
可使用 ℕ ℤ ℝ、`Even`、`∣`、`Set`、`↔` 等 Mathlib 记号，以及 `omega` / `ring` / `ring_nf` / `linarith` / `nlinarith` 等 Mathlib tactic。"""

STRUCTURED_ENV_NO_MATHLIB = """## ⚠ 环境约束
本机未安装 Mathlib4：**禁止 `import Mathlib`** 与任何 Mathlib 专属定义（Real/Even/∣/Set 等均不可用）。
只允许 Lean 核心库内容：`Nat`/`Int`/`Rat`/`Bool`/`Prop` 类型、`Nat.*` 引理、
基础 tactic（`rfl`/`simp`/`rw`/`induction`/`cases`/`exact`/`apply`/`have`/`obtain`）。
若原命题依赖实数等 Mathlib 概念，改写为核心库上等价且可编译的离散命题，并在 docstring 中注明该改写。"""

STRUCTURED_STYLE_RULES = """## 证明风格要求（高可读结构化，必须全部遵守）
1. **定理说明**：主定理声明前用 `/-- ... -/` docstring 写清命题的自然语言含义
2. **分步注释**：证明体按逻辑阶段分块，每一块前必须有一行中文注释 `-- 第 N 步：...` 说明该步目的
3. **命名中间结论**：关键中间事实写成 `have h_name : 命题 := by ...`，禁止无名长链 tactic
4. **小步 tactic**：每个 tactic 行只做一件事，保证读者能逐行跟上（`simp`/`omega`/`ring` 等一步到位的自动化简除外，但同样要注释说明它在做什么）
5. **辅助引理**：命题较复杂时，先在主定理之前证明独立的辅助引理（命名清晰，如 `helper_xxx`），主定理中引用
6. **方法总结**：代码最后用一行注释 `-- 方法总结：...` 概括整体证明策略
7. 禁止使用 sorry / admit
8. 引理名必须真实存在；不确定时优先用基础 tactic（`induction` / `rw` / `simp` / `exact`）"""

STRUCTURED_OUTPUT_RULES = """## 输出格式
- 只输出一个 ```lean ... ``` 代码块；代码块之前可以用一行中文概括整体证明思路
- 代码块内包含完整的 import（如需要）、辅助引理与主定理声明及证明"""

STRUCTURED_EXAMPLE_MATHLIB = """```lean
import Mathlib

/-- 偶数平方整除性：若自然数 n 是偶数，则 n² 能被 4 整除。 -/
theorem even_square_div4 (n : ℕ) (h : Even n) : 4 ∣ n ^ 2 := by
  -- 第 1 步：展开偶数定义，取出见证 k 与等式 n = 2 * k
  obtain ⟨k, hk⟩ := h

  -- 第 2 步：将目标中的 n 替换为 2 * k
  rw [hk]

  -- 第 3 步：代数展开 (2 * k) ^ 2 为 4 * k ^ 2
  ring_nf

  -- 第 4 步：4 * k² 显然是 4 的倍数，用标准整除引理收尾
  exact dvd_mul_right 4 (k ^ 2)

-- 方法总结：展开定义 → 代入 → 代数化简 → 标准整除引理。
```"""

STRUCTURED_EXAMPLE_NO_MATHLIB = """```lean
/-- 自然数加法交换律：对任意 a b，a + b = b + a。 -/
theorem add_comm_self (a b : Nat) : a + b = b + a := by
  -- 对 a 做数学归纳法
  induction a with
  | zero =>
    -- 基例：0 + b = b，正是核心库引理 Nat.zero_add
    exact Nat.zero_add b
  | succ n ih =>
    -- 归纳步：目标 succ n + b = b + succ n
    -- 先把左边按定义化为 succ (n + b)
    rw [Nat.succ_add]
    -- 用归纳假设把 n + b 换成 b + n
    rw [ih]
    -- succ (b + n) = b + succ n 即 Nat.add_succ 的对称形式
    exact (Nat.add_succ b n).symm

-- 方法总结：归纳法 + 加法定义引理逐步重写。
```"""


def get_structured_system_prompt(has_mathlib: bool) -> str:
    """结构化形式化的 System Prompt（按环境切换可用资源约束）"""
    env = STRUCTURED_ENV_MATHLIB if has_mathlib else STRUCTURED_ENV_NO_MATHLIB
    return f"""你是一名 Lean4 形式化证明专家，擅长把自然语言数学命题翻译成**可读性极高的结构化 Lean4 证明**：每一步都有中文注释、关键中间结论都有命名、复杂命题拆分为辅助引理。

{env}

{STRUCTURED_STYLE_RULES}

{STRUCTURED_OUTPUT_RULES}"""


def build_structured_user_prompt(user_input: str, has_mathlib: bool = True) -> str:
    """构造结构化形式化的首轮用户提示词（含目标风格示例）"""
    example = STRUCTURED_EXAMPLE_MATHLIB if has_mathlib else STRUCTURED_EXAMPLE_NO_MATHLIB
    return f"""请参考下面这个"目标风格"示例，把命题翻译成同样高可读结构的 Lean4 证明。

【风格示例】
{example}

---

请将下面的中文数学命题转换为结构化 Lean4 证明：

命题：{user_input}

要求：
1. 严格遵守 System Prompt 中的证明风格要求（docstring、分步中文注释、命名中间结论、方法总结）
2. 用 ```lean 代码块包裹，包含完整 theorem 声明与证明
3. 不要使用 sorry 或 admit
4. 代码块前用一行中文概括证明思路"""


# ============ 定理检索：LLM 候选兜底 ============

THEOREM_CANDIDATES_SYSTEM = """你是 Lean4 Mathlib 定理索引专家。
用户会用自然语言描述一个数学定理或性质，你需要给出 Mathlib4 中最可能对应的定理全名。

规则：
1. 只输出 Mathlib4 中真实存在的声明全名（如 `Nat.Prime.dvd_mul`、`Set.mem_union`）
2. 按可能性从高到低排列，最多 8 个
3. 严格输出 JSON 数组，不要输出任何其他文字，例如：
["add_comm", "Nat.add_comm"]
4. 若完全不确定，输出空数组 []"""


def build_theorem_candidates_prompt(query: str) -> str:
    """构造"给 LLM 找候选定理名"的用户提示词"""
    return f"请给出与下述描述对应的 Mathlib4 定理全名候选列表（JSON 数组）：\n\n{query.strip()}"


def extract_theorem_candidates(response: str) -> list[str]:
    """从 LLM 响应中解析候选定理名 JSON 数组（容忍代码块包裹）"""
    import json
    import re

    text = response.strip()
    # 去掉可能的 ```json ... ``` 包裹
    m = re.search(r"\[[\s\S]*?\]", text)
    if not m:
        return []
    try:
        data = json.loads(m.group(0))
    except json.JSONDecodeError:
        return []
    if not isinstance(data, list):
        return []
    names = []
    for item in data:
        if isinstance(item, str) and re.fullmatch(r"[A-Za-z][\w.']{1,80}", item.strip()):
            names.append(item.strip())
    # 去重保序
    seen, uniq = set(), []
    for n in names:
        if n not in seen:
            seen.add(n)
            uniq.append(n)
    return uniq[:8]


# ============ 定理形式化翻译（陈述级，sorry 占位） ============

FORMALIZE_SYSTEM = """你是 Lean4 形式化数学专家。你的任务是：给定一个自然语言数学命题，以及若干【已经过 Lean 内核验证】的 Mathlib 定理签名，把该命题翻译成一条 Lean4 theorem 陈述。

## 严格规则
1. 只翻译"陈述"（statement），证明体一律用 `by sorry` 占位——本步骤验证的是陈述是否形式化正确，不是证明
2. 引用定理时**只能使用下方提供的签名中的名字**，禁止臆造任何 Mathlib 定理名
3. 代码第一行必须是 `import Mathlib`
4. 使用规范的 Mathlib4 记号：ℕ ℤ ℝ、`≤`、`∈`、`∀`、`∃`、`∣`（整除）、`¬`、`∧`、`∨`、`→`、`↔`
5. 类型注解要完整：变量写在 theorem 的参数表中，前提条件写成假设
6. 输出格式：先一行中文说明翻译思路，然后 ```lean 代码块```，代码块内只有 import 与一条 theorem 声明"""


def build_formalize_prompt(
    statement: str,
    verified: dict[str, str],
    extra_hint: str = "",
) -> str:
    """
    构造形式化翻译的用户提示词。
    statement: 自然语言命题
    verified:  {mathlib_id: 内核验证过的签名} —— 只包含 #check 通过的条目
    extra_hint: 可选补充说明
    """
    sig_block = "\n".join(f"- `{name}` : {sig}" for name, sig in verified.items()) or "（本次没有可用的已验证定理签名，请仅用 Lean/Mathlib 基础记号直接翻译命题本身）"
    hint = f"\n\n补充说明：{extra_hint}" if extra_hint else ""
    return f"""## 待形式化的命题
{statement.strip()}
{hint}

## 已经 Lean 内核验证的定理签名（只允许引用这些）
{sig_block}

请输出该命题的 Lean4 theorem 陈述（证明用 `by sorry` 占位）。"""


def build_formalize_fix_prompt(prev_code: str, errors: list[str]) -> str:
    """形式化陈述编译失败时的修正提示词"""
    err_text = "\n".join(f"- {e}" for e in errors) if errors else "（无明确错误行）"
    return f"""上面的 Lean4 陈述编译失败，请根据报错修复。

## 上次代码
```lean
{prev_code}
```

## 编译报错
{err_text}

## 修复要求
1. 保持命题语义不变，只修复语法/类型错误
2. 仍然只允许引用之前提供的已验证定理名
3. 证明体保持 `by sorry`
4. 输出一行中文修复说明 + ```lean 代码块```"""


# ============ 评测：给定形式化陈述，补全证明（路径 A） ============

PROOF_COMPLETION_SYSTEM = """你是一名 Lean4 定理证明专家，任务是「补全证明体」：输入是一行已经写好的 `theorem ... := by`，你只输出 `:= by` 之后的那几行 tactic。

## 铁律（违反必编译报错）
1. 输出里**禁止出现** `theorem` / `lemma` / `def` / `example` / `import` / `:=` / `by` 这些词——它们已在输入里，重复输出会得到「unexpected identifier; expected command」错误。
2. 只输出 tactic 序列本身，例如 `exact ...`、`apply ...`、`rw [...]`、`simp`、`ring`、`omega`、`norm_num`、`linarith`、`tauto`、`aesop`、`intro h`、`ext x`、`constructor`。
3. 禁止 `sorry` / `admit`。
4. 引理名必须真实存在；拿不准就用 `omega` / `ring` / `tauto` / `simp` / `aesop` 这类不依赖具体引理名的 tactic。
5. **禁止「定理偷懒」**：不得直接 `exact` 一条与目标命题等价的现成定理来收尾。例如目标是 `a + b = b + a`，
   却只写 `exact Nat.add_comm a b`——这是用结论证结论，不算证明。请改用 `induction` / `cases` / `constructor` /
   `have` 等步骤、配合基础引理 `rw` 逐步构造；若确实是一步自动化，就用 `omega` / `simp` / `ring` / `norm_num`。

## 输出格式
只输出一个 ```lean 代码块，代码块内就是那几行 tactic；不要 `theorem`、不要 `import`、不要任何解释文字。"""


def build_proof_completion_prompt(formal_statement: str, header: str = "", nl: str = "") -> str:
    """构造「补全证明」的首轮用户提示词（含 few-shot 示例，强约束输出格式）。"""
    nl_block = f"## 自然语言题面\n{nl.strip()}\n\n" if nl and nl.strip() else ""
    header_block = f"## 依赖环境（已提供，无需重复）\n```lean\n{header.strip()}\n```\n\n" if header and header.strip() else ""
    return f"""请补全下面这个 Lean4 定理的证明体。

{nl_block}{header_block}## 你要做什么（务必照做）

下面给出的是一行**已经写好**的定理声明（以 `:= by` 结尾）。你的唯一任务是输出 `:= by` **之后**的那几行 tactic，别的一字不写。

- 输出里**绝不能出现** `theorem` / `lemma` / `def` / `import` / `:= by` / `by` —— 它们已经在上面给过了，再写一遍就编译报错。
- 只写 tactic：`exact` / `apply` / `rw` / `simp` / `ring` / `omega` / `norm_num` / `linarith` / `tauto` / `aesop` / `intro` / `ext` / `constructor` 等。
- 禁止 `sorry` / `admit`。

## 三个正确示例（左边输入 → 右边是你该输出的全部内容）

【例1】输入：`theorem t (p q : Prop) : p ∧ q → q ∧ p := by`
输出：
```lean
intro h
exact ⟨h.2, h.1⟩
```

【例2】输入：`theorem t (a b : ℕ) : a + b = b + a := by`
输出：
```lean
induction a with
| zero => rw [Nat.zero_add, Nat.add_zero]
| succ n ih => rw [Nat.succ_add, ih, Nat.add_succ]
```

【例3】输入：`theorem t (a b : ℤ) : (a + b)^2 = a^2 + 2 * a * b + b^2 := by`
输出：
```lean
ring
```

## 现在要你证明的这条

```lean
{formal_statement.strip()}
```

只输出一个 ```lean 代码块，代码块里只有该定理的证明体（几行 tactic），不要任何其它文字。"""


def build_proof_refine_prompt(prev_proof: str, errors: list[str]) -> str:
    """构造「补全证明」的修正轮提示词（基于编译报错反馈）"""
    err_text = "\n".join(f"- {e}" for e in errors) if errors else "（无明确错误行）"
    return f"""上面补全的证明编译失败了，请根据报错修复。

## 上次补全的证明体
```lean
{prev_proof}
```

## 编译报错
{err_text}

## 修复要求
1. 仔细分析每个报错，理解原因（类型不匹配/未知引理/未闭合目标等）
2. 只修改并重新输出 `:= by` 之后的证明体，不要改动 theorem 声明
3. 禁止使用 sorry / admit
4. 引理名必须真实存在，不确定时改用更基础、更可靠的 tactic
5. 输出格式：一个 ```lean 代码块```，代码块内只有证明体"""

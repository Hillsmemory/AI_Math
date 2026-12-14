import FirstOrder.Basic.Ax

set_option linter.unusedSimpArgs false

/-!
# 推演树 `Derive Γ φ`

**内容**：归纳族 `Derive (Γ : List Formula) : Formula → Type`，四个构造子：
`hyp`（`φ ∈ Γ`）、`ax`（`Ax φ`）、`mp`（由 `φ→ψ` 与 `φ` 得 `ψ`）、`gen x`（概括规则，附带侧条件 `∀ ψ ∈ Γ, x ∉ ψ.freeVars`）。

**设计说明**：`Derive` 的值域是 `Type` 而非 `Prop`，这一点决定了整个工程的写法。
证明项因此是一棵可模式匹配、可递归、可打印的树：元定理写成对证明树的结构递归（`Derive.deduction`、`Q.forallSwapSpec`），
内定理则是具体构造出的树，`Print.render` 还能把它渲染成缩进文本供 `#eval` 查看。
若取 `Prop`，这些函数既无法定义（不能对证明做递归消除），也无法 `#eval`。
`gen` 的侧条件「`x` 不是 `Γ` 中任何公式的自由变元」是概括规则保真的必要条件：
否则可从假设 `P(x)` 得到 `∀x P(x)`。它同时正好是演绎定理 `gen` 分支所需的假设（那里的 `hx φ (List.Mem.head Γ)` 用到 `φ ∈ Γ`）。

**依赖**：`FirstOrder.Basic.Ax`（公理模式 A0–A6 与等词公理）。MP 与 Gen 直接内建为构造子，无需额外公理。
-/

namespace FOL

open Formula

/-- `Derive Γ φ`：从假设集 `Γ` 出发，用公理、MP、概括规则得到 `φ`。
它是 **Type**，因此推演本身就是一棵可遍历的证明树。

`gen` 的侧条件 `∀ ψ ∈ Γ, x ∉ ψ.freeVars` 是概括定理成立的前提，
也正是演绎定理所需的条件。 -/
inductive Derive (Γ : List Formula) : Formula → Type where
  | hyp {φ : Formula} : φ ∈ Γ → Derive Γ φ
  | ax {φ : Formula} : Ax φ → Derive Γ φ
  | mp {φ ψ : Formula} : Derive Γ (imp φ ψ) → Derive Γ φ → Derive Γ ψ
  | gen {φ : Formula} (x : Nat) : (∀ ψ ∈ Γ, x ∉ ψ.freeVars) → Derive Γ φ → Derive Γ (all x φ)

end FOL

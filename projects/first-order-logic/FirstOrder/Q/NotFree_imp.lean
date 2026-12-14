import FirstOrder.Basic

set_option linter.unusedSimpArgs false

/-!
# 蕴含不引入新的自由变元

**命题**：若 `x ∉ φ.freeVars` 且 `x ∉ ψ.freeVars`，则 `x ∉ (φ → ψ).freeVars`。

**证明思路**：`freeVars` 在 `imp` 上定义为两个列表拼接，于是把 `x ∉ l₁ ++ l₂`
用 `List.mem_append` 与 `not_or` 化成两个分量，正好是两个前提。

**依赖**：只依赖 `Basic`（`Formula.freeVars` 的递归定义）。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

theorem notFree_imp {x : Nat} {φ ψ : Formula} (h1 : x ∉ φ.freeVars)
    (h2 : x ∉ ψ.freeVars) : x ∉ (imp φ ψ).freeVars := by
  simp only [Formula.freeVars, List.mem_append, not_or]
  exact ⟨h1, h2⟩

end Q

end FOL

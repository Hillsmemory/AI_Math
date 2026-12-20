import FirstOrder.Basic

set_option linter.unusedSimpArgs false

/-!
# 存在量化不会让别的变元变成自由变元

**命题**：若 `x ∉ φ.freeVars`，则 `x ∉ (∃y φ).freeVars`。

**证明思路**：与 `NotFree_all_other` 同构：`simp only` 把 `ex`、`neg`、`freeVars` 与空表拼接展开，
剩下 `dropVar y`，再用 `not_mem_dropVar_of_not_mem` 传递前提。

**依赖**：只依赖 `Basic`（`Formula.not_mem_dropVar_of_not_mem`）。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

theorem notFree_ex_other {x y : Nat} {φ : Formula} (h : x ∉ φ.freeVars) :
    x ∉ (ex y φ).freeVars := by
  simp only [Formula.ex, Formula.neg, Formula.freeVars, List.append_nil]
  exact Formula.not_mem_dropVar_of_not_mem y x h

end Q

end FOL

import FirstOrder.Basic

set_option linter.unusedSimpArgs false

/-!
# 全称量化不会让别的变元变成自由变元

**命题**：若 `x ∉ φ.freeVars`，则 `x ∉ (∀y φ).freeVars`（无论 `x = y` 与否）。

**证明思路**：`(∀y φ).freeVars = dropVar y φ.freeVars`，而删除元素只会让列表变短，
所以 `not_mem_dropVar_of_not_mem` 把「不在原列表」传递到「不在删除后的列表」。

**依赖**：只依赖 `Basic`（`Formula.not_mem_dropVar_of_not_mem`）。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

theorem notFree_all_other {x y : Nat} {φ : Formula} (h : x ∉ φ.freeVars) :
    x ∉ (all y φ).freeVars :=
  Formula.not_mem_dropVar_of_not_mem y x h

end Q

end FOL

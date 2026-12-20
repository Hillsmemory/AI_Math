import FirstOrder.Basic

set_option linter.unusedSimpArgs false

/-!
# 否定不引入新的自由变元

**命题**：若 `x ∉ φ.freeVars`，则 `x ∉ (¬φ).freeVars`。

**证明思路**：`¬φ` 就是 `φ → ⊥`，而 `⊥` 没有自由变元，所以 `simp [neg, freeVars]`
化简后右端退化为 `x ∉ φ.freeVars`，正是前提本身。

**依赖**：只依赖 `Basic`（`neg` 与 `freeVars` 的定义）。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

theorem notFree_neg {x : Nat} {φ : Formula} (h : x ∉ φ.freeVars) :
    x ∉ (neg φ).freeVars := by
  simpa [Formula.neg, Formula.freeVars] using h

end Q

end FOL

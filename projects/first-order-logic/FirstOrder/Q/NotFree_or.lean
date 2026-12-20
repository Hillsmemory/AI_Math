import FirstOrder.Basic
import FirstOrder.Q.NotFree_imp
import FirstOrder.Q.NotFree_neg

set_option linter.unusedSimpArgs false

/-!
# 析取不引入新的自由变元

**命题**：若 `x ∉ φ.freeVars` 且 `x ∉ ψ.freeVars`，则 `x ∉ (φ ∨ ψ).freeVars`。

**证明思路**：`φ ∨ ψ` 是 `¬φ → ψ`，于是用 `NotFree_imp (NotFree_neg h1) h2`，
再用 `simp` 把 `or`、`neg` 展开成目标形状。

**依赖**：`Q.NotFree_imp`、`Q.NotFree_neg`；只依赖 `Basic`。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

theorem notFree_or {x : Nat} {φ ψ : Formula} (h1 : x ∉ φ.freeVars)
    (h2 : x ∉ ψ.freeVars) : x ∉ (or φ ψ).freeVars := by
  have := notFree_imp (notFree_neg h1) h2
  simpa [Formula.or, Formula.neg, Formula.freeVars] using this

end Q

end FOL

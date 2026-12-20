import FirstOrder.Basic
import FirstOrder.Q.NotFree_neg
import FirstOrder.Q.NotFree_imp

set_option linter.unusedSimpArgs false

/-!
# 合取不引入新的自由变元

**命题**：若 `x ∉ φ.freeVars` 且 `x ∉ ψ.freeVars`，则 `x ∉ (φ ∧ ψ).freeVars`。

**证明思路**：`φ ∧ ψ` 是 `¬(φ → ¬ψ)`，于是把 `NotFree_neg` 套在
`NotFree_imp h1 (NotFree_neg h2)` 外面即得；最后用 `simp` 把 `and`、`neg` 展开对齐目标形状。

**依赖**：`Q.NotFree_imp`、`Q.NotFree_neg`；只依赖 `Basic`。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

theorem notFree_and {x : Nat} {φ ψ : Formula} (h1 : x ∉ φ.freeVars)
    (h2 : x ∉ ψ.freeVars) : x ∉ (and φ ψ).freeVars := by
  have := notFree_neg (notFree_imp h1 (notFree_neg h2))
  simpa [Formula.and, Formula.neg, Formula.freeVars] using this

end Q

end FOL

import FirstOrder.Basic
import FirstOrder.Q.AllImp2
import FirstOrder.Q.NotOrIntro

set_option linter.unusedSimpArgs false

/-!
# 两个全称否定推出析取的全称否定

**命题**：若 `x ∉ FV(Γ)`，则 `Γ ⊢ ∀x¬φ → ∀x¬ψ → ∀x¬(φ∨ψ)`。

**证明思路**：先用 `gen x` 把 `NotOrIntro`（`¬φ → ¬ψ → ¬(φ∨ψ)`）概括成
`∀x(¬φ → ¬ψ → ¬(φ∨ψ))`，再交给 `AllImp2`（双重全称分配），
最后对两个前提 `∀x¬φ`、`∀x¬ψ` 依次 MP。

**依赖**：`Q.AllImp2`、`Q.NotOrIntro`；只依赖 `Basic`（`gen` 与 MP/Gen）。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

/-- ⊢ ∀x¬φ → ∀x¬ψ → ∀x¬(φ∨ψ) -/
def allNotOrIntro (x : Nat) (φ ψ : Formula) (hx : ∀ χ ∈ Γ, x ∉ χ.freeVars) :
    Derive Γ (imp (all x (neg φ)) (imp (all x (neg ψ)) (all x (neg (or φ ψ))))) :=
  mp (allImp2 x (neg φ) (neg ψ) (neg (or φ ψ))) (gen x hx (notOrIntro φ ψ))

end Q

end FOL

import FirstOrder.Basic
import FirstOrder.Derive.Contrapos
import FirstOrder.Derive.OrIntro2Imp

set_option linter.unusedSimpArgs false

/-!
# 把全称否定分配到析取的右支

**命题**：若 `x ∉ FV(Γ)`，则 `Γ ⊢ ∀x¬(φ∨ψ) → ∀x¬ψ`。

**证明思路**：与左支完全对称：`OrIntro2Imp`（`ψ → φ∨ψ`）经 `Contrapos` 得 `¬(φ∨ψ) → ¬ψ`，
`gen x` 概括后再用 A5 的实例 MP 分配到全称量词之下。

**依赖**：`Derive.Contrapos`、`Derive.OrIntro2Imp`；只依赖 `Basic`（A5 与 `gen`）。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

/-- ⊢ ∀x¬(φ∨ψ) → ∀x¬ψ -/
def allNotOrRightImp (x : Nat) (φ ψ : Formula) (hx : ∀ χ ∈ Γ, x ∉ χ.freeVars) :
    Derive Γ (imp (all x (neg (or φ ψ))) (all x (neg ψ))) :=
  mp (ax (Ax.a5 x (neg (or φ ψ)) (neg ψ)))
    (gen x hx (mp (contrapos ψ (or φ ψ)) (orIntro2Imp φ ψ)))

end Q

end FOL

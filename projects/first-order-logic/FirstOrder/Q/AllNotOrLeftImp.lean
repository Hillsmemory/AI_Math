import FirstOrder.Basic
import FirstOrder.Derive.Contrapos
import FirstOrder.Derive.OrIntro1Imp

set_option linter.unusedSimpArgs false

/-!
# 把全称否定分配到析取的左支

**命题**：若 `x ∉ FV(Γ)`，则 `Γ ⊢ ∀x¬(φ∨ψ) → ∀x¬φ`。

**证明思路**：先在命题层证 `¬(φ∨ψ) → ¬φ`：由 `OrIntro1Imp`（`φ → φ∨ψ`）
经 `Contrapos` 逆否得到；再 `gen x` 把它概括，最后用 A5 的实例
`∀x(¬(φ∨ψ) → ¬φ) → ∀x¬(φ∨ψ) → ∀x¬φ` 作 MP。

**依赖**：`Derive.Contrapos`、`Derive.OrIntro1Imp`；只依赖 `Basic`（A5 与 `gen`）。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

/-- ⊢ ∀x¬(φ∨ψ) → ∀x¬φ -/
def allNotOrLeftImp (x : Nat) (φ ψ : Formula) (hx : ∀ χ ∈ Γ, x ∉ χ.freeVars) :
    Derive Γ (imp (all x (neg (or φ ψ))) (all x (neg φ))) :=
  mp (ax (Ax.a5 x (neg (or φ ψ)) (neg φ)))
    (gen x hx (mp (contrapos φ (or φ ψ)) (orIntro1Imp φ ψ)))

end Q

end FOL

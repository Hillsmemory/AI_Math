import FirstOrder.Basic
import FirstOrder.Q.ForallElim
import FirstOrder.Derive.Deduction

set_option linter.unusedSimpArgs false

/-!
# 全称消去（蕴含形式）

**命题**：`Γ ⊢ ∀x φ → φ`。

**证明思路**：对 `ForallElim`（`∀xφ :: Γ ⊢ φ`）用一次 `Deduction`，把前提搬回蕴含的左边。

**依赖**：`Q.ForallElim`、`Derive.Deduction`；只依赖 `Basic`（A4、MP/Gen）。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

/-- ⊢ ∀x φ → φ -/
def forallElimImp (x : Nat) (φ : Formula) : Derive Γ (imp (all x φ) φ) :=
  deduction _ (forallElim (Γ := Γ) x φ)

end Q

end FOL

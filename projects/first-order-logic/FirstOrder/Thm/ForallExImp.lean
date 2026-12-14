import FirstOrder.Basic
import FirstOrder.Q.ForallElimImp
import FirstOrder.Q.ExistsIntroImp
import FirstOrder.Derive.Syl

set_option linter.unusedSimpArgs false

/-!
# 全称蕴含存在

**命题**：`Γ ⊢ ∀x φ → ∃x φ`。

**证明思路**：`Syl` 串起两段：`ForallElimImp`（`∀xφ → φ`）与 `ExistsIntroImp`（`φ → ∃xφ`），
都是无条件成立的，因此不需要任何侧条件。

**依赖**：`Q.ForallElimImp`、`Q.ExistsIntroImp`、`Derive.Syl`；只依赖 `Basic`（A4、`gen`）。
-/

namespace FOL

open Formula

namespace Thm

open Derive

open Q

variable {Γ : List Formula}

/-- ⊢ ∀x φ → ∃x φ -/
def forallExImp (x : Nat) (φ : Formula) : Derive Γ (imp (all x φ) (ex x φ)) :=
  syl (forallElimImp x φ) (existsIntroImp x φ)

end Thm

end FOL

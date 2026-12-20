import FirstOrder.Basic
import FirstOrder.Derive.AndElim1Imp

set_option linter.unusedSimpArgs false

/-!
# 取出合取的左支

**命题**：由 `Γ ⊢ φ ∧ ψ` 得 `Γ ⊢ φ`。

**证明思路**：这是 `AndElim1Imp`（`⊢ φ ∧ ψ → φ`）与已有推演的一次 MP。

**依赖**：`Derive.AndElim1Imp`；只依赖 `Basic`（公理 A0–A6）与 MP/Gen。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 从 `Γ ⊢ φ ∧ ψ` 得 `Γ ⊢ φ` -/
def andLeft {φ ψ : Formula} (h : Derive Γ (and φ ψ)) : Derive Γ φ :=
  mp (andElim1Imp φ ψ) h

end Derive

end FOL

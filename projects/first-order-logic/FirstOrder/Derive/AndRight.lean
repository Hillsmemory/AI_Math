import FirstOrder.Basic
import FirstOrder.Derive.AndElim2Imp

set_option linter.unusedSimpArgs false

/-!
# 取出合取的右支

**命题**：由 `Γ ⊢ φ ∧ ψ` 得 `Γ ⊢ ψ`。

**证明思路**：这是 `AndElim2Imp`（`⊢ φ ∧ ψ → ψ`）与已有推演的一次 MP，与 `AndLeft` 对称。

**依赖**：`Derive.AndElim2Imp`；只依赖 `Basic`（公理 A0–A6）与 MP/Gen。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 从 `Γ ⊢ φ ∧ ψ` 得 `Γ ⊢ ψ` -/
def andRight {φ ψ : Formula} (h : Derive Γ (and φ ψ)) : Derive Γ ψ :=
  mp (andElim2Imp φ ψ) h

end Derive

end FOL

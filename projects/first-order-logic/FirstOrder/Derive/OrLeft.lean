import FirstOrder.Basic
import FirstOrder.Derive.OrIntro1Imp

set_option linter.unusedSimpArgs false

/-!
# 从左侧引入析取

**命题**：由 `Γ ⊢ φ` 得 `Γ ⊢ φ ∨ ψ`。

**证明思路**：用 `OrIntro1Imp`（`⊢ φ → φ ∨ ψ`）与已有推演作一次 MP。

**依赖**：`Derive.OrIntro1Imp`；只依赖 `Basic`（公理 A0–A6）与 MP/Gen。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 由 `Γ ⊢ φ` 得 `Γ ⊢ φ ∨ ψ` -/
def orLeft {φ ψ : Formula} (h : Derive Γ φ) : Derive Γ (or φ ψ) :=
  mp (orIntro1Imp φ ψ) h

end Derive

end FOL

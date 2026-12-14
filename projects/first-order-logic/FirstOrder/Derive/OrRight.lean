import FirstOrder.Basic
import FirstOrder.Derive.OrIntro2Imp

set_option linter.unusedSimpArgs false

/-!
# 从右侧引入析取

**命题**：由 `Γ ⊢ ψ` 得 `Γ ⊢ φ ∨ ψ`。

**证明思路**：用 `OrIntro2Imp`（`⊢ ψ → φ ∨ ψ`）与已有推演作一次 MP；与 `OrLeft` 对称。

**依赖**：`Derive.OrIntro2Imp`；只依赖 `Basic`（公理 A0–A6）与 MP/Gen。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 由 `Γ ⊢ ψ` 得 `Γ ⊢ φ ∨ ψ` -/
def orRight {φ ψ : Formula} (h : Derive Γ ψ) : Derive Γ (or φ ψ) :=
  mp (orIntro2Imp φ ψ) h

end Derive

end FOL

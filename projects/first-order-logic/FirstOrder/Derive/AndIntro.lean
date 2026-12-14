import FirstOrder.Basic
import FirstOrder.Derive.AndIntroImp

set_option linter.unusedSimpArgs false

/-!
# 合取引入（作用于推演）

**命题**：由 `Γ ⊢ φ` 与 `Γ ⊢ ψ` 得 `Γ ⊢ φ ∧ ψ`。

**证明思路**：把重言式 `φ → ψ → φ ∧ ψ`（`AndIntroImp`）连续用于两个已得的推演，两次 MP 即可，
不需要任何额外假设。

**依赖**：`Derive.AndIntroImp`；只依赖 `Basic`（公理 A0–A6）与 MP/Gen。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 合取引入（对推演） -/
def andIntro {φ ψ : Formula} (h1 : Derive Γ φ) (h2 : Derive Γ ψ) : Derive Γ (and φ ψ) :=
  mp (mp (andIntroImp φ ψ) h1) h2

end Derive

end FOL

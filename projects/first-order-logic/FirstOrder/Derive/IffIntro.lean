import FirstOrder.Basic
import FirstOrder.Derive.IffIntroImp

set_option linter.unusedSimpArgs false

/-!
# 双蕴涵引入（作用于推演）

**命题**：由 `Γ ⊢ φ → ψ` 与 `Γ ⊢ ψ → φ` 得 `Γ ⊢ φ ↔ ψ`。

**证明思路**：以 `IffIntroImp`（`⊢ (φ→ψ) → (ψ→φ) → (φ↔ψ)`）为骨架，对两个已得推演各作一次 MP。

**依赖**：`Derive.IffIntroImp`；只依赖 `Basic`（公理 A0–A6）与 MP/Gen。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 双蕴涵引入（对推演） -/
def iffIntro {φ ψ : Formula} (h1 : Derive Γ (imp φ ψ)) (h2 : Derive Γ (imp ψ φ)) :
    Derive Γ (iff φ ψ) :=
  mp (mp (iffIntroImp φ ψ) h1) h2

end Derive

end FOL

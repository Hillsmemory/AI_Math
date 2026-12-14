import FirstOrder.Basic
import FirstOrder.Derive.Contrapos

set_option linter.unusedSimpArgs false

/-!
# 逆否律（作用于推演）

**命题**：由 `Γ ⊢ φ → ψ` 得 `Γ ⊢ ¬ψ → ¬φ`。

**证明思路**：把 `Contrapos`（`⊢ (φ → ψ) → (¬ψ → ¬φ)`）与已有推演作一次 MP。

**依赖**：`Derive.Contrapos`；只依赖 `Basic`（公理 A0–A6）与 MP/Gen。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 由 `Γ ⊢ φ → ψ` 得 `Γ ⊢ ¬ψ → ¬φ` -/
def contraposD {φ ψ : Formula} (h : Derive Γ (imp φ ψ)) : Derive Γ (imp (neg ψ) (neg φ)) :=
  mp (contrapos φ ψ) h

end Derive

end FOL

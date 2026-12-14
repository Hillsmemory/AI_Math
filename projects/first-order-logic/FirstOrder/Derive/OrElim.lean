import FirstOrder.Basic
import FirstOrder.Derive.OrElimImp

set_option linter.unusedSimpArgs false

/-!
# 析取消去（作用于推演）

**命题**：由 `Γ ⊢ φ ∨ ψ`、`Γ ⊢ φ → χ`、`Γ ⊢ ψ → χ` 得 `Γ ⊢ χ`。

**证明思路**：以 `OrElimImp`（`⊢ φ∨ψ → (φ→χ) → (ψ→χ) → χ`）为骨架，
对三个已得推演连续三次 MP。这就是通常的分情况证明：两支撑出同一个结论，则析取本身给出该结论。

**依赖**：`Derive.OrElimImp`；只依赖 `Basic`（公理 A0–A6）与 MP/Gen。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 由 `Γ ⊢ φ ∨ ψ`、`Γ ⊢ φ → χ`、`Γ ⊢ ψ → χ` 得 `Γ ⊢ χ` -/
def orElim {φ ψ χ : Formula} (h : Derive Γ (or φ ψ)) (h1 : Derive Γ (imp φ χ))
    (h2 : Derive Γ (imp ψ χ)) : Derive Γ χ :=
  mp (mp (mp (orElimImp φ ψ χ) h) h1) h2

end Derive

end FOL

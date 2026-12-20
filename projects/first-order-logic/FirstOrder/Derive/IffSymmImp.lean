import FirstOrder.Basic
import FirstOrder.Derive.Deduction
import FirstOrder.Derive.AndRight
import FirstOrder.Derive.AndLeft
import FirstOrder.Derive.AndIntro

set_option linter.unusedSimpArgs false

/-!
# 双蕴涵的对称性

**命题**：`Γ ⊢ (φ ↔ ψ) → (ψ ↔ φ)`。

**证明思路**：一次 `Deduction`，假设 `φ ↔ ψ`；它的两个合取支由 `AndRight`（得 `ψ → φ`）与
`AndLeft`（得 `φ → ψ`）取出，再按交换后的顺序交给 `AndIntro` 组装成 `ψ ↔ φ`。

**依赖**：`Derive.Deduction`、`Derive.AndLeft`、`Derive.AndRight`、`Derive.AndIntro`；只依赖 `Basic`（公理 A0–A6）与 MP/Gen。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 双蕴涵对称：⊢ (φ ↔ ψ) → (ψ ↔ φ) -/
def iffSymmImp (φ ψ : Formula) : Derive Γ (imp (iff φ ψ) (iff ψ φ)) := by
  apply deduction
  have h : Derive (iff φ ψ :: Γ) (iff φ ψ) := hyp (by simp)
  exact andIntro (andRight h) (andLeft h)

end Derive

end FOL

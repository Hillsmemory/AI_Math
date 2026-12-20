import FirstOrder.Basic
import FirstOrder.Derive.Deduction
import FirstOrder.Derive.Syl

set_option linter.unusedSimpArgs false

/-!
# 逆否律

**命题**：`Γ ⊢ (φ → ψ) → (¬ψ → ¬φ)`。

**证明思路**：两次 `Deduction`，把 `φ → ψ` 与 `¬ψ` 放入假设集；
`Syl` 把 `φ → ψ` 与 `¬ψ = ψ → ⊥` 接成 `φ → ⊥`，也就是 `¬φ`。

**依赖**：`Derive.Deduction`、`Derive.Syl`；只依赖 `Basic`（公理 A0–A6）与 MP/Gen。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 逆否律：⊢ (φ → ψ) → (¬ψ → ¬φ) -/
def contrapos (φ ψ : Formula) : Derive Γ (imp (imp φ ψ) (imp (neg ψ) (neg φ))) := by
  apply deduction
  apply deduction
  let C : List Formula := (neg ψ) :: (imp φ ψ) :: Γ
  have h1 : Derive C (imp φ ψ) := hyp (by simp [C])
  have h2 : Derive C (neg ψ) := hyp (by simp [C])
  exact syl h1 h2

end Derive

end FOL

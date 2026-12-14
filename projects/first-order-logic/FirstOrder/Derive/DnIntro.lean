import FirstOrder.Basic
import FirstOrder.Derive.Deduction

set_option linter.unusedSimpArgs false

/-!
# 双重否定引入

**命题**：`Γ ⊢ φ → ¬¬φ`。

**证明思路**：两次 `Deduction`，假设集为 `¬φ, φ`；把 `¬φ`（即 `φ → ⊥`）用于 `φ` 得到 `⊥`，
这正好是 `¬¬φ` 展开后的结论。

**依赖**：`Derive.Deduction`；只依赖 `Basic`（公理 A0–A6）与 MP/Gen。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 双重否定引入：⊢ φ → ¬¬φ -/
def dnIntro (φ : Formula) : Derive Γ (imp φ (neg (neg φ))) := by
  apply deduction
  apply deduction
  let C : List Formula := (neg φ) :: φ :: Γ
  have h1 : Derive C φ := hyp (by simp [C])
  have h2 : Derive C (neg φ) := hyp (by simp [C])
  exact mp h2 h1

end Derive

end FOL

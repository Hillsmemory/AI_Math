import FirstOrder.Basic
import FirstOrder.Derive.Deduction

set_option linter.unusedSimpArgs false

/-!
# 析取引入（左）

**命题**：`Γ ⊢ φ → φ ∨ ψ`，其中 `φ ∨ ψ` 展开为 `¬φ → ψ`。

**证明思路**：两次 `Deduction`，假设集为 `¬φ, φ`；两者 MP 得 `⊥`，
再用 A0 的实例 `⊥ → ψ` 得到 `ψ`，正是 `¬φ → ψ` 所需的后件。

**依赖**：`Derive.Deduction`；只依赖 `Basic`（公理 A0–A6）与 MP/Gen，本条用到 A0。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 析取引入（左）：⊢ φ → φ ∨ ψ -/
def orIntro1Imp (φ ψ : Formula) : Derive Γ (imp φ (or φ ψ)) := by
  apply deduction
  apply deduction
  let C : List Formula := (neg φ) :: φ :: Γ
  have h1 : Derive C φ := hyp (by simp [C])
  have h2 : Derive C (neg φ) := hyp (by simp [C])
  exact mp (ax (Ax.a0 ψ)) (mp h2 h1)

end Derive

end FOL

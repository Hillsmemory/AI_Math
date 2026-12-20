import FirstOrder.Basic
import FirstOrder.Derive.Deduction

set_option linter.unusedSimpArgs false

/-!
# 合取引入（重言式形式）

**命题**：`Γ ⊢ φ → ψ → φ ∧ ψ`，其中 `φ ∧ ψ` 展开为 `¬(φ → ¬ψ)`。

**证明思路**：连用三次 `Deduction`，把 `φ`、`ψ`，以及 `φ ∧ ψ` 反展开后的否定
`φ → ¬ψ` 都搬进假设集；在假设集 `φ → ¬ψ, ψ, φ` 下，先把 `φ → ¬ψ` 用于 `φ` 得到 `¬ψ`，
再与 `ψ` 作 MP 得到 `⊥`，这正是 `¬(φ → ¬ψ)` 所需。

**依赖**：`Derive.Deduction`；只依赖 `Basic`（公理 A0–A6）与 MP/Gen。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 合取引入：⊢ φ → ψ → φ ∧ ψ -/
def andIntroImp (φ ψ : Formula) : Derive Γ (imp φ (imp ψ (and φ ψ))) := by
  apply deduction
  apply deduction
  apply deduction
  let C : List Formula := (imp φ (neg ψ)) :: ψ :: φ :: Γ
  have h1 : Derive C φ := hyp (by simp [C])
  have h2 : Derive C ψ := hyp (by simp [C])
  have h3 : Derive C (imp φ (neg ψ)) := hyp (by simp [C])
  exact mp (mp h3 h1) h2

end Derive

end FOL

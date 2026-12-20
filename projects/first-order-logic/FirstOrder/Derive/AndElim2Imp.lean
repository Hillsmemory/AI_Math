import FirstOrder.Basic
import FirstOrder.Derive.Deduction
import FirstOrder.Derive.DnElim
import FirstOrder.Derive.Weaken

set_option linter.unusedSimpArgs false

/-!
# 合取消去（右）

**命题**：`Γ ⊢ φ ∧ ψ → ψ`。

**证明思路**：与左消去对称。`Deduction` 后目标为在 `φ ∧ ψ` 下证 `ψ`，
再借 `DnElim` 转成证 `¬¬ψ`。在假设集 `¬ψ, φ ∧ ψ` 下，`φ ∧ ψ` 展开是 `(φ → ¬ψ) → ⊥`，
用 `Weaken` 把已有的 `¬ψ` 加强为 `φ → ¬ψ`，再与 `φ ∧ ψ` 作 MP 得 `⊥`。

**依赖**：`Derive.Deduction`、`Derive.DnElim`、`Derive.Weaken`；只依赖 `Basic`（公理 A0–A6）与 MP/Gen。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 合取消去（右）：⊢ φ ∧ ψ → ψ -/
def andElim2Imp (φ ψ : Formula) : Derive Γ (imp (and φ ψ) ψ) := by
  apply deduction
  refine mp (dnElim ψ) ?_
  apply deduction
  let C : List Formula := (neg ψ) :: (and φ ψ) :: Γ
  have h1 : Derive C (and φ ψ) := hyp (by simp [C])
  have h2 : Derive C (neg ψ) := hyp (by simp [C])
  exact mp h1 (weaken h2 φ)

end Derive

end FOL

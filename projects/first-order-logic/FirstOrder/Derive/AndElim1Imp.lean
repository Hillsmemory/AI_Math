import FirstOrder.Basic
import FirstOrder.Derive.Deduction
import FirstOrder.Derive.DnElim
import FirstOrder.Derive.Syl

set_option linter.unusedSimpArgs false

/-!
# 合取消去（左）

**命题**：`Γ ⊢ φ ∧ ψ → φ`。

**证明思路**：`φ ∧ ψ` 是 `¬(φ → ¬ψ)`。用 `Deduction` 把结论化成「在 `φ ∧ ψ` 下证 `φ`」，
再用一次 `Deduction` 把目标改写成 `¬φ → ⊥`（即 `¬¬φ`，由 `DnElim` 收尾）。
在假设集 `¬φ, φ ∧ ψ` 下：由 A1 的实例 `⊥ → ¬ψ` 与 `¬φ` 作 `Syl` 得 `φ → ¬ψ`，
把它与 `φ ∧ ψ` 作 MP 即得 `⊥`。

**依赖**：`Derive.Deduction`、`Derive.DnElim`、`Derive.Syl`；只依赖 `Basic`（公理 A0–A6）与 MP/Gen，另用到 A1。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 合取消去（左）：⊢ φ ∧ ψ → φ -/
def andElim1Imp (φ ψ : Formula) : Derive Γ (imp (and φ ψ) φ) := by
  apply deduction
  refine mp (dnElim φ) ?_
  apply deduction
  let C : List Formula := (neg φ) :: (and φ ψ) :: Γ
  have h1 : Derive C (and φ ψ) := hyp (by simp [C])
  have h2 : Derive C (neg φ) := hyp (by simp [C])
  have h3 : Derive C (imp φ (neg ψ)) := syl h2 (ax (Ax.a1 falsum ψ))
  exact mp h1 h3

end Derive

end FOL

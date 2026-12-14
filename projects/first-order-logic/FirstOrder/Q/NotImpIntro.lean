import FirstOrder.Basic
import FirstOrder.Derive.Deduction

set_option linter.unusedSimpArgs false

/-!
# 否定蕴含的引入

**命题**：`Γ ⊢ φ → ¬χ → ¬(φ → χ)`。

**证明思路**：三次 `Deduction`，假设集为 `φ→χ`、`¬χ`、`φ`：
先用 `φ→χ` 与 `φ` 作 MP 得 `χ`，再与 `¬χ` 作 MP 得 `⊥`，正是 `¬(φ→χ)` 的定义展开。

**依赖**：`Derive.Deduction`；只依赖 `Basic`（公理 A0–A6 与 MP/Gen）。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

/-- 若 φ 与 ¬χ 都成立，则 ¬(φ→χ) -/
def notImpIntro (φ χ : Formula) : Derive Γ (imp φ (imp (neg χ) (neg (imp φ χ)))) := by
  apply deduction
  apply deduction
  apply deduction
  let C : List Formula := (imp φ χ) :: (neg χ) :: φ :: Γ
  have h1 : Derive C (imp φ χ) := hyp (by simp [C])
  have h2 : Derive C (neg χ) := hyp (by simp [C])
  have h3 : Derive C φ := hyp (by simp [C])
  exact mp h2 (mp h1 h3)

end Q

end FOL

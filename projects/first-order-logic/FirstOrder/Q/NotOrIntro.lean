import FirstOrder.Basic
import FirstOrder.Derive.Deduction

set_option linter.unusedSimpArgs false

/-!
# 由两个否定得析取的否定

**命题**：`Γ ⊢ ¬φ → ¬ψ → ¬(φ ∨ ψ)`。

**证明思路**：三次 `Deduction`，假设集为 `φ∨ψ`、`¬ψ`、`¬φ`：
`φ∨ψ` 展开为 `¬φ → ψ`，与 `¬φ` 作 MP 得 `ψ`，再与 `¬ψ` 作 MP 得 `⊥`。

**依赖**：`Derive.Deduction`；只依赖 `Basic`（公理 A0–A6 与 MP/Gen）。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

/-- 由 ¬φ 与 ¬ψ 得 ¬(φ∨ψ) -/
def notOrIntro (φ ψ : Formula) :
    Derive Γ (imp (neg φ) (imp (neg ψ) (neg (or φ ψ)))) := by
  apply deduction
  apply deduction
  apply deduction
  let C : List Formula := (or φ ψ) :: (neg ψ) :: (neg φ) :: Γ
  have h1 : Derive C (or φ ψ) := hyp (by simp [C])
  have h2 : Derive C (neg ψ) := hyp (by simp [C])
  have h3 : Derive C (neg φ) := hyp (by simp [C])
  exact mp h2 (mp h1 h3)

end Q

end FOL

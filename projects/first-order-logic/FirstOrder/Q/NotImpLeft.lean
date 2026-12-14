import FirstOrder.Basic
import FirstOrder.Derive.Deduction
import FirstOrder.Derive.DnElim
import FirstOrder.Derive.Syl

set_option linter.unusedSimpArgs false

/-!
# 由 ¬(φ→ψ) 得 φ

**命题**：`Γ ⊢ ¬(φ → ψ) → φ`。

**证明思路**：`Deduction` 后用 `DnElim` 把目标 `φ` 换成证 `¬¬φ`，
再 `Deduction` 一次，在 `¬φ`、`¬(φ→ψ)` 下证 `⊥`：
`Syl` 把 `¬φ`（即 `φ → ⊥`）与 A0 的实例 `⊥ → ψ` 接成 `φ → ψ`，再与 `¬(φ→ψ)` 作 MP。

**依赖**：`Derive.Deduction`、`Derive.DnElim`、`Derive.Syl`；只依赖 `Basic`（A0）。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

/-- 由 ¬(φ→ψ) 得 φ -/
def notImpLeft (φ ψ : Formula) : Derive Γ (imp (neg (imp φ ψ)) φ) := by
  apply deduction
  refine mp (dnElim φ) ?_
  apply deduction
  let C : List Formula := (neg φ) :: (neg (imp φ ψ)) :: Γ
  have h1 : Derive C (neg (imp φ ψ)) := hyp (by simp [C])
  have h2 : Derive C (neg φ) := hyp (by simp [C])
  exact mp h1 (syl h2 (ax (Ax.a0 ψ)))

end Q

end FOL

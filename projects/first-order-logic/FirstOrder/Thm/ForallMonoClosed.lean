import FirstOrder.Basic
import FirstOrder.Q.ForallMonoQuant
import FirstOrder.Q.NoSide

set_option linter.unusedSimpArgs false

/-!
# 全称单调（封闭形式）

**命题**：若 `⊢ φ → ψ`，则 `⊢ ∀x φ → ∀x ψ`。

**证明思路**：`ForallMonoQuant` 在 `Γ = []` 时的特例，概括所需的侧条件由 `NoSide x` 自动满足，
因此内部的那次 `gen x` 不会留下任何约束。

**依赖**：`Q.ForallMonoQuant`、`Q.NoSide`；只依赖 `Basic`（`gen` 与 A5）。
-/

namespace FOL

open Formula

namespace Thm

open Derive

open Q

variable {Γ : List Formula}

/-- 全称量词的单调规则（封闭形式）：若 ⊢ φ → ψ 则 ⊢ ∀x φ → ∀x ψ -/
def forallMonoClosed {φ ψ : Formula} (h : Derive ([] : List Formula) (imp φ ψ)) (x : Nat) :
    Derive ([] : List Formula) (imp (all x φ) (all x ψ)) :=
  forallMonoQuant h x (noSide x)

end Thm

end FOL

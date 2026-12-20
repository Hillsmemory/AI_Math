import FirstOrder.Basic

set_option linter.unusedSimpArgs false

/-!
# 空假设集上的概括侧条件

**命题**：`∀ ψ ∈ ([] : List Formula), x ∉ ψ.freeVars`，即空假设集的侧条件恒成立。

**证明思路**：对 `hψ : ψ ∈ []` 做 `simp at hψ` 即可消去这个不可能的情况。
凡是 `Γ = []` 的封闭形式引理（`ForallDropImp`、`ForallSwapImp`、`AllAndIff` 等）都靠它把 `gen` 的侧条件补上。

**依赖**：只依赖 `Basic`（`List` 的成员关系）。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

/-- 空假设集上的概括侧条件 -/
theorem noSide (x : Nat) : ∀ ψ ∈ ([] : List Formula), x ∉ ψ.freeVars := by
  intro ψ hψ; simp at hψ

end Q

end FOL

import FirstOrder.Basic

set_option linter.unusedSimpArgs false

/-!
# 侧条件在增加一前提时的传递

**命题**：若 `x ∉ A.freeVars` 且 `∀ ψ ∈ Γ, x ∉ ψ.freeVars`，则 `∀ ψ ∈ (A :: Γ), x ∉ ψ.freeVars`。

**证明思路**：对 `ψ ∈ A :: Γ` 用 `List.mem_cons` 分两种情形：`ψ = A` 用 `hA`，
否则 `ψ ∈ Γ` 用 `hΓ`。这是把 `gen` 的侧条件逐层搭起来的标准砖块：
`Deduction` 之后假设集多了一项，就靠它重新装配侧条件。

**依赖**：只依赖 `Basic`（`List.mem_cons`）。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

/-- 侧条件在增加一个前提时的传递 -/
theorem sideCons {A : Formula} {x : Nat} (hA : x ∉ A.freeVars)
    (hΓ : ∀ ψ ∈ Γ, x ∉ ψ.freeVars) : ∀ ψ ∈ (A :: Γ), x ∉ ψ.freeVars := by
  intro ψ hψ
  rcases List.mem_cons.1 hψ with rfl | hin
  · exact hA
  · exact hΓ ψ hin

end Q

end FOL

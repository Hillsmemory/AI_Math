import FirstOrder.Basic

set_option linter.unusedSimpArgs false

/-!
# 全称量词对蕴含单调

**命题**：若 `Γ ⊢ α → β` 且 `x ∉ FV(Γ)`，则 `Γ ⊢ ∀x α → ∀x β`。

**证明思路**：先用 `gen x` 把已有推演概括成 `∀x(α → β)`，再用 A5 的实例
`∀x(α→β) → ∀xα → ∀xβ` 作 MP。`x ∉ FV(Γ)` 这一侧条件不能去掉：
若 `Γ` 含 `x` 的自由出现，概括出的全称公式就超出了 `Γ` 能保证的范围。

**依赖**：只依赖 `Basic`（`gen` 与 A5）。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

/-- 全称量词对蕴含单调：由 `Γ ⊢ α → β` 得 `Γ ⊢ ∀x α → ∀x β`（需 `x ∉ FV(Γ)`） -/
def forallMonoQuant {α β : Formula} (h : Derive Γ (imp α β)) (x : Nat)
    (hx : ∀ ψ ∈ Γ, x ∉ ψ.freeVars) : Derive Γ (imp (all x α) (all x β)) :=
  mp (ax (Ax.a5 x α β)) (gen x hx h)

end Q

end FOL

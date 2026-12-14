import FirstOrder.Basic
import FirstOrder.Derive.Deduction

set_option linter.unusedSimpArgs false

/-!
# 双重全称分配

**命题**：`Γ ⊢ ∀x(α → β → χ) → ∀x α → ∀x β → ∀x χ`。

**证明思路**：三次 `Deduction`，在假设 `∀xβ`、`∀xα`、`∀x(α→β→χ)` 下两次使用 A5：
先用 A5 取 `(α, β→χ)` 得 `∀xα → ∀x(β→χ)` 并 MP 消去 `∀xα`，
再用 A5 取 `(β, χ)` 得 `∀x(β→χ) → ∀xβ → ∀xχ`，两次 MP 依次消去 `∀x(β→χ)` 与 `∀xβ`。

**依赖**：`Derive.Deduction`；只依赖 `Basic`（A5 与 MP/Gen）。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

/-- 全称量词分配（两条全称蕴含）：⊢ ∀x(α→β→χ) → (∀xα → ∀xβ → ∀xχ) -/
def allImp2 (x : Nat) (α β χ : Formula) :
    Derive Γ (imp (all x (imp α (imp β χ))) (imp (all x α) (imp (all x β) (all x χ)))) := by
  apply deduction
  apply deduction
  apply deduction
  let C : List Formula := (all x β) :: (all x α) :: (all x (imp α (imp β χ))) :: Γ
  have h1 : Derive C (all x α) := hyp (by simp [C])
  have h2 : Derive C (all x β) := hyp (by simp [C])
  have h3 : Derive C (all x (imp α (imp β χ))) := hyp (by simp [C])
  have m1 : Derive C (imp (all x α) (all x (imp β χ))) :=
    mp (ax (Ax.a5 x α (imp β χ))) h3
  exact mp (mp (ax (Ax.a5 x β χ)) (mp m1 h1)) h2

end Q

end FOL

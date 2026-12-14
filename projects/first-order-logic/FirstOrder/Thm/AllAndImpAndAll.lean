import FirstOrder.Basic
import FirstOrder.Q.SideCons
import FirstOrder.Q.NotFree_all_self
import FirstOrder.Q.ForallMonoQuant
import FirstOrder.Derive.AndElim1Imp
import FirstOrder.Derive.AndElim2Imp
import FirstOrder.Derive.AndIntro
import FirstOrder.Derive.Deduction

set_option linter.unusedSimpArgs false

/-!
# 全称分配到合取支

**命题**：若 `x ∉ FV(Γ)`，则 `Γ ⊢ ∀x(φ∧ψ) → (∀xφ ∧ ∀xψ)`。

**证明思路**：`Deduction` 后在假设 `∀x(φ∧ψ)` 下，用 `ForallMonoQuant` 分别把
`AndElim1Imp` 与 `AndElim2Imp` 提升为 `∀x(φ∧ψ) → ∀xφ` 与 `∀x(φ∧ψ) → ∀xψ`，
各 MP 一次，再 `AndIntro` 合成合取。侧条件由 `notFree_all_self` 与 `sideCons` 提供。

**依赖**：`Q.SideCons`、`Q.NotFree_all_self`、`Q.ForallMonoQuant`、`Derive.AndElim1Imp`、`Derive.AndElim2Imp`、`Derive.AndIntro`、`Derive.Deduction`。
-/

namespace FOL

open Formula

namespace Thm

open Derive

open Q

variable {Γ : List Formula}

/-- ⊢ ∀x(φ∧ψ) → (∀x φ ∧ ∀x ψ) -/
def allAndImpAndAll (x : Nat) (φ ψ : Formula) (hx : ∀ χ ∈ Γ, x ∉ χ.freeVars) :
    Derive Γ (imp (all x (and φ ψ)) (and (all x φ) (all x ψ))) := by
  apply deduction
  let C : List Formula := all x (and φ ψ) :: Γ
  have hC : ∀ χ ∈ C, x ∉ χ.freeVars := sideCons (notFree_all_self x (and φ ψ)) hx
  have q1 : Derive C (imp (all x (and φ ψ)) (all x φ)) :=
    forallMonoQuant (andElim1Imp φ ψ) x hC
  have q2 : Derive C (imp (all x (and φ ψ)) (all x ψ)) :=
    forallMonoQuant (andElim2Imp φ ψ) x hC
  exact andIntro (mp q1 (hyp (List.Mem.head Γ))) (mp q2 (hyp (List.Mem.head Γ)))

end Thm

end FOL

import FirstOrder.Basic
import FirstOrder.Q.SideCons
import FirstOrder.Q.NotFree_ex_self
import FirstOrder.Thm.ForallImpExImp
import FirstOrder.Derive.AndElim1Imp
import FirstOrder.Derive.AndElim2Imp
import FirstOrder.Derive.AndIntro
import FirstOrder.Derive.Deduction

set_option linter.unusedSimpArgs false

/-!
# 存在的合取推出合取的存在

**命题**：若 `x ∉ FV(Γ)`，则 `Γ ⊢ ∃x(φ∧ψ) → (∃xφ ∧ ∃xψ)`。

**证明思路**：`Deduction` 后，把 `AndElim1Imp`、`AndElim2Imp` 各用 `gen x` 概括，
得到 `∀x(φ∧ψ → φ)` 与 `∀x(φ∧ψ → ψ)`；再用 `ForallImpExImp` 把它们转成
`∃x(φ∧ψ) → ∃xφ` 与 `∃x(φ∧ψ) → ∃xψ`，对同一个假设各 MP 一次，最后 `AndIntro` 合并。

**依赖**：`Q.SideCons`、`Q.NotFree_ex_self`、`Thm.ForallImpExImp`、`Derive.AndElim1Imp`、`Derive.AndElim2Imp`、`Derive.AndIntro`、`Derive.Deduction`。
-/

namespace FOL

open Formula

namespace Thm

open Derive

open Q

variable {Γ : List Formula}

/-- ⊢ ∃x(φ∧ψ) → (∃x φ ∧ ∃x ψ) -/
def exAndImpAndEx (x : Nat) (φ ψ : Formula) (hx : ∀ χ ∈ Γ, x ∉ χ.freeVars) :
    Derive Γ (imp (ex x (and φ ψ)) (and (ex x φ) (ex x ψ))) := by
  apply deduction
  let C : List Formula := ex x (and φ ψ) :: Γ
  have hC : ∀ χ ∈ C, x ∉ χ.freeVars := sideCons (notFree_ex_self x (and φ ψ)) hx
  have q1 : Derive C (imp (ex x (and φ ψ)) (ex x φ)) :=
    mp (forallImpExImp x (and φ ψ) φ hC) (gen x hC (andElim1Imp φ ψ))
  have q2 : Derive C (imp (ex x (and φ ψ)) (ex x ψ)) :=
    mp (forallImpExImp x (and φ ψ) ψ hC) (gen x hC (andElim2Imp φ ψ))
  exact andIntro (mp q1 (hyp (List.Mem.head Γ))) (mp q2 (hyp (List.Mem.head Γ)))

end Thm

end FOL

import FirstOrder.Basic
import FirstOrder.Q.SideCons
import FirstOrder.Q.NotFree_and
import FirstOrder.Q.NotFree_all_self
import FirstOrder.Derive.AndLeft
import FirstOrder.Derive.AndRight
import FirstOrder.Q.AllImp2
import FirstOrder.Derive.AndIntroImp
import FirstOrder.Derive.Deduction

set_option linter.unusedSimpArgs false

/-!
# 两个全称合成全称的合取

**命题**：若 `x ∉ FV(Γ)`，则 `Γ ⊢ (∀xφ ∧ ∀xψ) → ∀x(φ∧ψ)`。

**证明思路**：`Deduction` 后用 `AndLeft`、`AndRight` 取出两个全称；
把 `gen x (AndIntroImp φ ψ)` 得到 `∀x(φ → ψ → φ∧ψ)`，
再用 `AllImp2`（双重全称分配）把它与两个全称前提连锁三次 MP。
要注意这里 `x ∉ FV(Γ)` 仍不可省：中间那次概括的对象是 `φ → ψ → φ∧ψ`。

**依赖**：`Q.AllImp2`、`Derive.AndLeft`、`Derive.AndRight`、`Derive.AndIntroImp`、`Derive.Deduction`。
-/

namespace FOL

open Formula

namespace Thm

open Derive

open Q

variable {Γ : List Formula}

/-- ⊢ (∀x φ ∧ ∀x ψ) → ∀x(φ∧ψ) -/
def andAllImpAllAnd (x : Nat) (φ ψ : Formula) (hx : ∀ χ ∈ Γ, x ∉ χ.freeVars) :
    Derive Γ (imp (and (all x φ) (all x ψ)) (all x (and φ ψ))) := by
  apply deduction
  let C : List Formula := and (all x φ) (all x ψ) :: Γ
  have hC : ∀ χ ∈ C, x ∉ χ.freeVars :=
    sideCons (notFree_and (notFree_all_self x φ) (notFree_all_self x ψ)) hx
  have h1 : Derive C (all x φ) := andLeft (hyp (List.Mem.head Γ))
  have h2 : Derive C (all x ψ) := andRight (hyp (List.Mem.head Γ))
  exact mp (mp (mp (allImp2 x φ ψ (and φ ψ)) (gen x hC (andIntroImp φ ψ))) h1) h2

end Thm

end FOL

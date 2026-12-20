import FirstOrder.Basic
import FirstOrder.Q.SideCons
import FirstOrder.Q.NotFree_or
import FirstOrder.Q.NotFree_all_self
import FirstOrder.Derive.OrElim
import FirstOrder.Derive.OrIntro1Imp
import FirstOrder.Derive.OrIntro2Imp
import FirstOrder.Derive.Deduction

set_option linter.unusedSimpArgs false

/-!
# 两个全称的析取推出析取的全称

**命题**：若 `x ∉ FV(Γ)`，则 `Γ ⊢ (∀x φ ∨ ∀x ψ) → ∀x(φ∨ψ)`。

**证明思路**：`Deduction` 后用 `OrElim` 分两支，两支形式相同：
先 `gen x (OrIntro1Imp φ ψ)`（或右支版本）得到 `∀x(φ → φ∨ψ)`，
再用 A5 的实例把它分配到 `∀xφ`（或 `∀xψ`）之下 MP 一次。
反方向不成立（`∀x(φ∨ψ)` 不能推出某一支上的全称），所以这里只是单边蕴含。

**依赖**：`Q.SideCons`、`Q.NotFree_or`、`Q.NotFree_all_self`、`Derive.OrElim`、`Derive.OrIntro1Imp`、`Derive.OrIntro2Imp`、`Derive.Deduction`。
-/

namespace FOL

open Formula

namespace Thm

open Derive

open Q

variable {Γ : List Formula}

/-- ⊢ ∀x φ ∨ ∀x ψ → ∀x(φ∨ψ) -/
def allOrImpAllOr (x : Nat) (φ ψ : Formula) (hx : ∀ χ ∈ Γ, x ∉ χ.freeVars) :
    Derive Γ (imp (or (all x φ) (all x ψ)) (all x (or φ ψ))) := by
  apply deduction
  let C : List Formula := or (all x φ) (all x ψ) :: Γ
  have hC : ∀ χ ∈ C, x ∉ χ.freeVars :=
    sideCons (notFree_or (notFree_all_self x φ) (notFree_all_self x ψ)) hx
  have p1 : Derive C (imp (all x φ) (all x (or φ ψ))) :=
    mp (ax (Ax.a5 x φ (or φ ψ))) (gen x hC (orIntro1Imp φ ψ))
  have p2 : Derive C (imp (all x ψ) (all x (or φ ψ))) :=
    mp (ax (Ax.a5 x ψ (or φ ψ))) (gen x hC (orIntro2Imp φ ψ))
  exact orElim (hyp (List.Mem.head Γ)) p1 p2

end Thm

end FOL

import FirstOrder.Basic
import FirstOrder.Q.SideCons
import FirstOrder.Q.NotFree_or
import FirstOrder.Q.NotFree_ex_self
import FirstOrder.Derive.Contrapos
import FirstOrder.Q.AllNotOrLeftImp
import FirstOrder.Q.AllNotOrRightImp
import FirstOrder.Derive.OrElim
import FirstOrder.Derive.Deduction

set_option linter.unusedSimpArgs false

/-!
# 两个存在的析取推出析取的存在

**命题**：若 `x ∉ FV(Γ)`，则 `Γ ⊢ (∃xφ ∨ ∃xψ) → ∃x(φ∨ψ)`。

**证明思路**：`AllNotOrLeftImp` 与 `AllNotOrRightImp` 分别给出 `∀x¬(φ∨ψ) → ∀x¬φ` 及其右支版本；
对它们各作一次 `Contrapos`，由于 `∃ = ¬∀¬`，得到的正是 `∃xφ → ∃x(φ∨ψ)` 与 `∃xψ → ∃x(φ∨ψ)`；
最后 `OrElim` 分两支收尾。

**依赖**：`Q.SideCons`、`Q.NotFree_or`、`Q.NotFree_ex_self`、`Derive.Contrapos`、`Q.AllNotOrLeftImp`、`Q.AllNotOrRightImp`、`Derive.OrElim`、`Derive.Deduction`。
-/

namespace FOL

open Formula

namespace Thm

open Derive

open Q

variable {Γ : List Formula}

/-- ⊢ ∃x φ ∨ ∃x ψ → ∃x(φ∨ψ) -/
def exOrImpExOr (x : Nat) (φ ψ : Formula) (hx : ∀ χ ∈ Γ, x ∉ χ.freeVars) :
    Derive Γ (imp (or (ex x φ) (ex x ψ)) (ex x (or φ ψ))) := by
  apply deduction
  let C : List Formula := or (ex x φ) (ex x ψ) :: Γ
  have hC : ∀ χ ∈ C, x ∉ χ.freeVars :=
    sideCons (notFree_or (notFree_ex_self x φ) (notFree_ex_self x ψ)) hx
  have h1 : Derive C (imp (ex x φ) (ex x (or φ ψ))) :=
    mp (contrapos (all x (neg (or φ ψ))) (all x (neg φ))) (allNotOrLeftImp x φ ψ hC)
  have h2 : Derive C (imp (ex x ψ) (ex x (or φ ψ))) :=
    mp (contrapos (all x (neg (or φ ψ))) (all x (neg ψ))) (allNotOrRightImp x φ ψ hC)
  exact orElim (hyp (List.Mem.head Γ)) h1 h2

end Thm

end FOL

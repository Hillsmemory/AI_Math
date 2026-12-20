import FirstOrder.Basic
import FirstOrder.Q.SideCons
import FirstOrder.Q.NotFree_all_self
import FirstOrder.Q.NotFree_neg
import FirstOrder.Q.NotFree_ex_self
import FirstOrder.Derive.DnElim
import FirstOrder.Q.AllNotOrIntro
import FirstOrder.Derive.Deduction

set_option linter.unusedSimpArgs false

/-!
# 析取的存在推出存在的析取

**命题**：若 `x ∉ FV(Γ)`，则 `Γ ⊢ ∃x(φ∨ψ) → (∃xφ ∨ ∃xψ)`。

**证明思路**：把结论展开成 `¬∃xφ → ∃xψ`，再把 `∃xψ` 展开成 `¬∀x¬ψ`，
于是三次 `Deduction` 后假设恰为 `∀x¬ψ`、`¬∃xφ`、`∃x(φ∨ψ)`，目标是 `⊥`。
`DnElim` 把 `¬∃xφ = ¬¬∀x¬φ` 化成 `∀x¬φ`，`AllNotOrIntro` 把它与 `∀x¬ψ` 合成 `∀x¬(φ∨ψ)`，
最后与 `∃x(φ∨ψ)` 直接冲突。

**依赖**：`Q.SideCons`、`Q.NotFree_all_self`、`Q.NotFree_neg`、`Q.NotFree_ex_self`、`Derive.DnElim`、`Q.AllNotOrIntro`、`Derive.Deduction`。
-/

namespace FOL

open Formula

namespace Thm

open Derive

open Q

variable {Γ : List Formula}

/-- ⊢ ∃x(φ∨ψ) → ∃x φ ∨ ∃x ψ -/
def exOrOfExOr (x : Nat) (φ ψ : Formula) (hx : ∀ χ ∈ Γ, x ∉ χ.freeVars) :
    Derive Γ (imp (ex x (or φ ψ)) (or (ex x φ) (ex x ψ))) := by
  apply deduction
  apply deduction
  apply deduction
  let C : List Formula :=
    (all x (neg ψ)) :: (neg (ex x φ)) :: (neg (all x (neg (or φ ψ)))) :: Γ
  have hC : ∀ χ ∈ C, x ∉ χ.freeVars :=
    sideCons (notFree_all_self x (neg ψ))
      (sideCons (notFree_neg (notFree_ex_self x φ))
        (sideCons (notFree_neg (notFree_all_self x (neg (or φ ψ)))) hx))
  have h1 : Derive C (neg (ex x φ)) := hyp (by simp [C])
  have h2 : Derive C (all x (neg ψ)) := hyp (by simp [C])
  have h3 : Derive C (neg (all x (neg (or φ ψ)))) := hyp (by simp [C])
  have h4 : Derive C (all x (neg φ)) := mp (dnElim (all x (neg φ))) h1
  have h5 : Derive C (all x (neg (or φ ψ))) :=
    mp (mp (allNotOrIntro x φ ψ hC) h4) h2
  exact mp h3 h5

end Thm

end FOL

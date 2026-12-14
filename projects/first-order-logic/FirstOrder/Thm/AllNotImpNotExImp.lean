import FirstOrder.Basic
import FirstOrder.Q.NotFree_all_self
import FirstOrder.Q.NotImpLeft
import FirstOrder.Q.ForallMonoQuant
import FirstOrder.Q.NotImpRight
import FirstOrder.Q.NotImpIntro
import FirstOrder.Derive.DnIntro
import FirstOrder.Derive.Deduction

set_option linter.unusedSimpArgs false

/-!
# ∀x¬(φ→ψ) 推出 ¬(φ → ∃xψ)

**命题**：`⊢ ∀x¬(φ→ψ) → ¬(φ → ∃xψ)`。

**证明思路**：`Deduction` 后用 A4 得到 `¬(φ→ψ)`，`NotImpLeft` 从中取出 `φ`；
`ForallMonoQuant (NotImpRight φ ψ)` 把全称分配到 `∀x¬ψ`，再由 `DnIntro` 得 `¬∃xψ`；
最后 `NotImpIntro` 把 `φ` 与 `¬∃xψ` 合成 `¬(φ → ∃xψ)`。全程不需要任何侧条件，因为 `x` 只在量词内部出现。

**依赖**：`Q.NotFree_all_self`、`Q.NotImpLeft`、`Q.ForallMonoQuant`、`Q.NotImpRight`、`Q.NotImpIntro`、`Derive.DnIntro`、`Derive.Deduction`。
-/

namespace FOL

open Formula

namespace Thm

open Derive

open Q

variable {Γ : List Formula}

/-- ⊢ ∀x¬(φ→ψ) → ¬(φ→∃xψ) -/
def allNotImpNotExImp (x : Nat) (φ ψ : Formula) :
    Derive ([] : List Formula) (imp (all x (neg (imp φ ψ))) (neg (imp φ (ex x ψ)))) := by
  apply deduction
  let C : List Formula := [all x (neg (imp φ ψ))]
  have hC : ∀ χ ∈ C, x ∉ χ.freeVars :=
    fun χ hχ => by
      rw [show χ = all x (neg (imp φ ψ)) from by simpa [C] using hχ]
      exact notFree_all_self x _
  have hA4 : Derive C (neg (imp φ ψ)) := by
    have h : Derive C (substVar x (Term.var x) (neg (imp φ ψ))) :=
      mp (ax (Ax.a4 x (Term.var x) (neg (imp φ ψ)) (substOK_var x _)))
        (hyp (List.Mem.head []))
    rwa [substVar_self x (neg (imp φ ψ))] at h
  have hφ : Derive C φ := mp (notImpLeft φ ψ) hA4
  have hnotψ : Derive C (all x (neg ψ)) :=
    mp (forallMonoQuant (notImpRight φ ψ) x hC) (hyp (List.Mem.head []))
  have hnotEx : Derive C (neg (ex x ψ)) := mp (dnIntro (all x (neg ψ))) hnotψ
  exact mp (mp (notImpIntro φ (ex x ψ)) hφ) hnotEx

end Thm

end FOL

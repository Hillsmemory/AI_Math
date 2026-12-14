import FirstOrder.Basic
import FirstOrder.Derive.IffIntro
import FirstOrder.Derive.Deduction
import FirstOrder.Q.SideCons
import FirstOrder.Q.NotFree_imp
import FirstOrder.Q.NotFree_ex_self
import FirstOrder.Q.NoSide
import FirstOrder.Derive.DnElim
import FirstOrder.Derive.AbsurdD
import FirstOrder.Derive.OrElim
import FirstOrder.Derive.SelfImp
import FirstOrder.Q.NotImpRight
import FirstOrder.Q.ExistsElimImp
import FirstOrder.Q.ExistsIntroImp

set_option linter.unusedSimpArgs false

/-!
# 前束化：`φ → ∃xψ`

**命题**：若 `x ∉ FV(φ)`，则 `⊢ (φ → ∃x ψ) ↔ ∃x(φ → ψ)`。

**证明思路**：←：`Deduction` 两次，用 `ExistsElimImp` 消去 `∃x(φ→ψ)`；
内层把 `φ→ψ` 用于 `φ`，再 `ExistsIntroImp` 得 `∃xψ`。
→：反证 `¬∃x(φ→ψ)`，先 `DnElim` 转成 `∀x¬(φ→ψ)`；再按排中律 `φ ∨ ¬φ` 分两支
（`¬φ → ¬φ` 由 `SelfImp` 提供）：`φ` 支由 A4 与 `NotImpRight` 得 `∀x¬ψ`，
配合假设 `φ → ∃xψ` 用 `ExistsElimImp` 推出 `⊥`；`¬φ` 支由 `AbsurdD` 直接得到 `φ→ψ`，
与 `∃x(φ→ψ)` 冲突。

**依赖**：`Derive.IffIntro`、`Derive.Deduction`、`Q.SideCons`、`Q.NotFree_imp`、`Q.NotFree_ex_self`、`Q.NoSide`、`Derive.DnElim`、`Derive.AbsurdD`、`Derive.OrElim`、`Derive.SelfImp`、`Q.NotImpRight`、`Q.ExistsElimImp`、`Q.ExistsIntroImp`。
-/

namespace FOL

open Formula

namespace Thm

open Derive

open Q

variable {Γ : List Formula}

/-- 若 x ∉ FV φ，则 ⊢ (φ → ∃x ψ) ↔ ∃x(φ → ψ) -/
def prenexImpExIff (x : Nat) (φ ψ : Formula) (hxφ : x ∉ φ.freeVars) :
    Derive ([] : List Formula) (iff (imp φ (ex x ψ)) (ex x (imp φ ψ))) :=
  iffIntro
    (by
      apply deduction
      let C : List Formula := [imp φ (ex x ψ)]
      have hC : ∀ χ ∈ C, x ∉ χ.freeVars :=
        sideCons (notFree_imp hxφ (notFree_ex_self x ψ)) (noSide x)
      refine mp (dnElim (ex x (imp φ ψ))) ?_
      apply deduction
      let D : List Formula := (neg (ex x (imp φ ψ))) :: C
      have hD : ∀ χ ∈ D, x ∉ χ.freeVars :=
        sideCons (notFree_neg (notFree_ex_self x (imp φ ψ))) hC
      have hnall : Derive D (all x (neg (imp φ ψ))) :=
        mp (dnElim (all x (neg (imp φ ψ)))) (hyp (List.Mem.head _))
      have hcase1 : Derive D (imp φ falsum) := by
        apply deduction
        let E : List Formula := φ :: D
        have hE : ∀ χ ∈ E, x ∉ χ.freeVars := sideCons hxφ hD
        have hgen : Derive E (all x (neg ψ)) := by
          refine gen x hE ?_
          have hnimp : Derive E (neg (imp φ ψ)) := by
            have hmem : neg (ex x (imp φ ψ)) ∈ E :=
              List.Mem.tail φ (List.Mem.head C)
            have hnallE : Derive E (all x (neg (imp φ ψ))) :=
              mp (dnElim (all x (neg (imp φ ψ)))) (hyp hmem)
            have h := mp (ax (Ax.a4 x (Term.var x) (neg (imp φ ψ)) (substOK_var x _))) hnallE
            rwa [substVar_self x (neg (imp φ ψ))] at h
          exact mp (notImpRight φ ψ) hnimp
        have hexψ : Derive E (ex x ψ) :=
          mp (hyp (by simp [E, D, C])) (hyp (List.Mem.head _))
        exact mp (mp (existsElimImp x ψ falsum (by simp [Formula.freeVars]) hE) hgen) hexψ
      have hcase2 : Derive D (imp (neg φ) falsum) := by
        apply deduction
        let E : List Formula := (neg φ) :: D
        have hpq : Derive E (imp φ ψ) := by
          apply deduction
          let F : List Formula := φ :: E
          exact absurdD (hyp (List.Mem.head _)) (hyp (by simp [F, E]))
        exact mp (hyp (by simp [E, D])) (mp (existsIntroImp x (imp φ ψ)) hpq)
      exact orElim (selfImp (neg φ)) hcase1 hcase2)
    (by
      apply deduction
      apply deduction
      let C : List Formula := [ex x (imp φ ψ)]
      let D : List Formula := φ :: C
      have hD : ∀ χ ∈ D, x ∉ χ.freeVars :=
        sideCons hxφ (sideCons (notFree_ex_self x (imp φ ψ)) (noSide x))
      have step : Derive D (imp (imp φ ψ) (ex x ψ)) := by
        apply deduction
        let E : List Formula := (imp φ ψ) :: D
        exact mp (existsIntroImp x ψ)
          (mp (hyp (List.Mem.head _)) (hyp (by simp [E, D])))
      exact mp (mp (existsElimImp x (imp φ ψ) (ex x ψ) (notFree_ex_self x ψ) hD)
        (gen x hD step))
        (hyp (List.Mem.tail φ (List.Mem.head ([] : List Formula)))))

end Thm

end FOL

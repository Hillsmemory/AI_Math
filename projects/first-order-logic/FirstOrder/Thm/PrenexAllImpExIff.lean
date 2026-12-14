import FirstOrder.Basic
import FirstOrder.Derive.IffIntro
import FirstOrder.Derive.Deduction
import FirstOrder.Q.SideCons
import FirstOrder.Q.NotFree_imp
import FirstOrder.Q.NotFree_all_self
import FirstOrder.Q.NotFree_neg
import FirstOrder.Q.NotFree_ex_self
import FirstOrder.Q.NoSide
import FirstOrder.Derive.DnElim
import FirstOrder.Derive.DnIntro
import FirstOrder.Derive.Syl
import FirstOrder.Derive.Weaken
import FirstOrder.Q.ForallMonoQuant
import FirstOrder.Q.NotImpLeft
import FirstOrder.Q.ExistsElimImp

set_option linter.unusedSimpArgs false

/-!
# 前束化：`∀xφ → ψ`

**命题**：若 `x ∉ FV(ψ)`，则 `⊢ (∀x φ → ψ) ↔ ∃x(φ → ψ)`。

**证明思路**：→：反证 `¬∃x(φ→ψ)`，`DnElim` 化成 `∀x¬(φ→ψ)`。
先由 `NotImpLeft` 取 `φ`、再 `DnIntro` 得 `¬¬φ`，用 `ForallMonoQuant` 与 `Syl` 提升为 `∀x¬¬φ`；
再证 `∃x¬φ`：假设 `∀x¬¬φ`，`ForallMonoQuant (DnElim φ)` 得 `∀xφ`，与假设 MP 得 `ψ`，
A4 又给出 `¬(φ→ψ)`，与 `Weaken` 出的 `φ→ψ` 冲突。两支相撞得 `⊥`。
←：`ExistsElimImp` 消去 `∃x(φ→ψ)`，内层用 A4 从 `∀xφ` 取出 `φ`，与 `φ→ψ` MP 得 `ψ`。

**依赖**：`Derive.IffIntro`、`Derive.Deduction`、`Q.SideCons`、`Q.NotFree_imp`、`Q.NotFree_all_self`、`Q.NotFree_neg`、`Q.NotFree_ex_self`、`Q.NoSide`、`Derive.DnElim`、`Derive.DnIntro`、`Derive.Syl`、`Derive.Weaken`、`Q.ForallMonoQuant`、`Q.NotImpLeft`、`Q.ExistsElimImp`。
-/

namespace FOL

open Formula

namespace Thm

open Derive

open Q

variable {Γ : List Formula}

/-- 若 x ∉ FV ψ，则 ⊢ (∀x φ → ψ) ↔ ∃x(φ → ψ) -/
def prenexAllImpExIff (x : Nat) (φ ψ : Formula) (hxψ : x ∉ ψ.freeVars) :
    Derive ([] : List Formula) (iff (imp (all x φ) ψ) (ex x (imp φ ψ))) :=
  iffIntro
    (by
      apply deduction
      let C : List Formula := [imp (all x φ) ψ]
      have hC : ∀ χ ∈ C, x ∉ χ.freeVars :=
        sideCons (notFree_imp (notFree_all_self x φ) hxψ) (noSide x)
      refine mp (dnElim (ex x (imp φ ψ))) ?_
      apply deduction
      let D : List Formula := (neg (ex x (imp φ ψ))) :: C
      have hD : ∀ χ ∈ D, x ∉ χ.freeVars :=
        sideCons (notFree_neg (notFree_ex_self x (imp φ ψ))) hC
      have hnall : Derive D (all x (neg (imp φ ψ))) :=
        mp (dnElim (all x (neg (imp φ ψ)))) (hyp (List.Mem.head _))
      have hexnot : Derive D (ex x (neg φ)) := by
        apply deduction
        let E : List Formula := (all x (neg (neg φ))) :: D
        have hE : ∀ χ ∈ E, x ∉ χ.freeVars :=
          sideCons (notFree_all_self x (neg (neg φ))) hD
        have hAllφ : Derive E (all x φ) :=
          mp (forallMonoQuant (dnElim φ) x hE) (hyp (List.Mem.head _))
        have hψ : Derive E ψ := mp (hyp (by simp [E, D, C])) hAllφ
        have hnimp : Derive E (neg (imp φ ψ)) := by
          have hmem : neg (ex x (imp φ ψ)) ∈ E :=
            List.Mem.tail (all x (neg (neg φ))) (List.Mem.head C)
          have hnallE : Derive E (all x (neg (imp φ ψ))) :=
            mp (dnElim (all x (neg (imp φ ψ)))) (hyp hmem)
          have h := mp (ax (Ax.a4 x (Term.var x) (neg (imp φ ψ)) (substOK_var x _))) hnallE
          rwa [substVar_self x (neg (imp φ ψ))] at h
        exact mp hnimp (weaken hψ φ)
      have hnn : Derive D (all x (neg (neg φ))) :=
        mp (forallMonoQuant (syl (notImpLeft φ ψ) (dnIntro φ)) x hD) hnall
      exact mp hexnot hnn)
    (by
      apply deduction
      apply deduction
      let C : List Formula := [ex x (imp φ ψ)]
      let D : List Formula := (all x φ) :: C
      have hD : ∀ χ ∈ D, x ∉ χ.freeVars :=
        sideCons (notFree_all_self x φ)
          (sideCons (notFree_ex_self x (imp φ ψ)) (noSide x))
      have step : Derive D (imp (imp φ ψ) ψ) := by
        apply deduction
        let E : List Formula := (imp φ ψ) :: D
        have h2 : Derive E φ := by
          have hmem : all x φ ∈ E := List.Mem.tail (imp φ ψ) (List.Mem.head C)
          have h := mp (ax (Ax.a4 x (Term.var x) φ (substOK_var x φ))) (hyp hmem)
          rwa [substVar_self x φ] at h
        exact mp (hyp (List.Mem.head _)) h2
      exact mp (mp (existsElimImp x (imp φ ψ) ψ hxψ hD) (gen x hD step))
        (hyp (by simp [D])))

end Thm

end FOL

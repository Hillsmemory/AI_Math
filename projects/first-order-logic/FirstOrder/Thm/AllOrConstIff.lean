import FirstOrder.Basic
import FirstOrder.Derive.IffIntro
import FirstOrder.Derive.OrElim
import FirstOrder.Q.SideCons
import FirstOrder.Q.NotFree_or
import FirstOrder.Q.NotFree_all_self
import FirstOrder.Derive.DnElim
import FirstOrder.Q.ForallMonoQuant
import FirstOrder.Derive.OrIntro1Imp
import FirstOrder.Derive.OrIntro2Imp
import FirstOrder.Derive.Deduction
import FirstOrder.Q.NotFree_neg
import FirstOrder.Q.NoSide
import FirstOrder.Derive.Mt

set_option linter.unusedSimpArgs false

/-!
# 全称与常量公式的析取

**命题**：若 `x ∉ FV(ψ)`，则 `⊢ (∀x φ ∨ ψ) ↔ ∀x(φ∨ψ)`。

**证明思路**：→：`OrElim` 分两支。左支把 `gen x (OrIntro1Imp)`（即 `∀x(φ → φ∨ψ)`）用 A5 分配到 `∀xφ` 之下；
右支先用 A6 把 `ψ` 提升成 `∀xψ`（侧条件正好是 `hxψ`），再走同样的 A5 + `gen x (OrIntro2Imp)`。
←：反证。三次 `Deduction` 后假设为 `¬ψ`、`¬∀xφ`、`∀x(φ∨ψ)`，目标 `⊥`：
先 `gen x` 得 `∀x¬ψ`，再用 `ForallMonoQuant` 把 `∀x(φ∨ψ)` 提升为 `∀x(¬ψ → φ)`
（内层由 `∨` 展开加 `Mt`、`DnElim` 得 `φ`），A5 分配后与 `∀x¬ψ` 作 MP 得 `∀xφ`，与 `¬∀xφ` 冲突。

**依赖**：`Derive.IffIntro`、`Derive.OrElim`、`Q.SideCons`、`Q.NotFree_or`、`Q.NotFree_all_self`、`Derive.DnElim`、`Q.ForallMonoQuant`、`Derive.OrIntro1Imp`、`Derive.OrIntro2Imp`、`Derive.Deduction`、`Q.NotFree_neg`、`Q.NoSide`、`Derive.Mt`。
-/

namespace FOL

open Formula

namespace Thm

open Derive

open Q

variable {Γ : List Formula}

/-- 若 x ∉ FV ψ，则 ⊢ (∀x φ ∨ ψ) ↔ ∀x(φ∨ψ) -/
def allOrConstIff (x : Nat) (φ ψ : Formula) (hxψ : x ∉ ψ.freeVars) :
    Derive ([] : List Formula) (iff (or (all x φ) ψ) (all x (or φ ψ))) :=
  iffIntro
    (by
      apply deduction
      let C : List Formula := [or (all x φ) ψ]
      have hor : Derive C (or (all x φ) ψ) := hyp (List.Mem.head [])
      have hC : ∀ χ ∈ C, x ∉ χ.freeVars :=
        sideCons (notFree_or (notFree_all_self x φ) hxψ) (noSide x)
      have p1 : Derive C (imp (all x φ) (all x (or φ ψ))) :=
        mp (ax (Ax.a5 x φ (or φ ψ))) (gen x hC (orIntro1Imp φ ψ))
      have p2 : Derive C (imp ψ (all x (or φ ψ))) :=
        syl (ax (Ax.a6 x ψ hxψ))
          (mp (ax (Ax.a5 x ψ (or φ ψ))) (gen x hC (orIntro2Imp φ ψ)))
      exact orElim hor p1 p2)
    (by
      apply deduction
      apply deduction
      refine mp (dnElim ψ) ?_
      apply deduction
      let C : List Formula := (neg ψ) :: (neg (all x φ)) :: [all x (or φ ψ)]
      have hC : ∀ χ ∈ C, x ∉ χ.freeVars := by
        refine sideCons (notFree_neg hxψ) (sideCons (notFree_neg (notFree_all_self x φ)) ?_)
        exact sideCons (notFree_all_self x (or φ ψ)) (noSide x)
      have hnotψ : Derive C (all x (neg ψ)) := gen x hC (hyp (by simp [C]))
      have hnotall : Derive C (neg (all x φ)) := hyp (by simp [C])
      have horAll : Derive C (all x (or φ ψ)) := hyp (by simp [C])
      have step : Derive C (imp (all x (or φ ψ)) (all x (imp (neg ψ) φ))) :=
        forallMonoQuant
          (by
            apply deduction
            apply deduction
            let D : List Formula := (neg ψ) :: (or φ ψ) :: C
            have h1 : Derive D (or φ ψ) := hyp (by simp [D])
            have h2 : Derive D (neg ψ) := hyp (by simp [D])
            exact mp (dnElim φ) (Derive.mt h1 h2))
          x hC
      have h2 : Derive C (all x (imp (neg ψ) φ)) := mp step horAll
      exact mp hnotall (mp (mp (ax (Ax.a5 x (neg ψ) φ)) h2) hnotψ))

end Thm

end FOL

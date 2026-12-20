import FirstOrder.Basic
import FirstOrder.Derive.IffIntro
import FirstOrder.Thm.ForallImpExImp
import FirstOrder.Q.SideCons
import FirstOrder.Q.NotFree_or
import FirstOrder.Q.NotFree_ex_self
import FirstOrder.Derive.OrElim
import FirstOrder.Q.ExistsIntroImp
import FirstOrder.Derive.OrIntro1Imp
import FirstOrder.Derive.OrIntro2Imp
import FirstOrder.Thm.ForallExImp
import FirstOrder.Q.ExistsElimImp
import FirstOrder.Q.NoSide
import FirstOrder.Derive.Deduction

set_option linter.unusedSimpArgs false

/-!
# 存在与常量公式的析取

**命题**：若 `x ∉ FV(ψ)`，则 `⊢ (∃xφ ∨ ψ) ↔ ∃x(φ∨ψ)`。

**证明思路**：→：`OrElim` 分两支。左支把 `gen x (OrIntro1Imp)` 交给 `ForallImpExImp`，得 `∃xφ → ∃x(φ∨ψ)`；
右支先用 A6 把 `ψ` 提升为 `∀xψ`，再用 A5 + `gen x (OrIntro2Imp)` 得 `∀xψ → ∀x(φ∨ψ)`，
与 `ForallExImp` 串成 `ψ → ∃x(φ∨ψ)`。
←：`ExistsElimImp` 消去 `∃x(φ∨ψ)`，内层演绎给出 `φ∨ψ → (∃xφ ∨ ψ)`：`φ` 支由 `ExistsIntroImp` 转成 `∃xφ`，
`ψ` 支直接右引入，两支交给 `OrElim`。

**依赖**：`Derive.IffIntro`、`Thm.ForallImpExImp`、`Q.SideCons`、`Q.NotFree_or`、`Q.NotFree_ex_self`、`Derive.OrElim`、`Q.ExistsIntroImp`、`Derive.OrIntro1Imp`、`Derive.OrIntro2Imp`、`Thm.ForallExImp`、`Q.ExistsElimImp`、`Q.NoSide`、`Derive.Deduction`。
-/

namespace FOL

open Formula

namespace Thm

open Derive

open Q

variable {Γ : List Formula}

/-- 若 x ∉ FV ψ，则 ⊢ (∃x φ ∨ ψ) ↔ ∃x(φ∨ψ) -/
def exOrConstIff (x : Nat) (φ ψ : Formula) (hxψ : x ∉ ψ.freeVars) :
    Derive ([] : List Formula) (iff (or (ex x φ) ψ) (ex x (or φ ψ))) :=
  iffIntro
    (by
      apply deduction
      let C : List Formula := [or (ex x φ) ψ]
      have hC : ∀ χ ∈ C, x ∉ χ.freeVars :=
        sideCons (notFree_or (notFree_ex_self x φ) hxψ) (noSide x)
      have p1 : Derive C (imp (ex x φ) (ex x (or φ ψ))) :=
        mp (forallImpExImp x φ (or φ ψ) hC) (gen x hC (orIntro1Imp φ ψ))
      have p2 : Derive C (imp ψ (ex x (or φ ψ))) :=
        syl (ax (Ax.a6 x ψ hxψ))
          (syl (mp (ax (Ax.a5 x ψ (or φ ψ))) (gen x hC (orIntro2Imp φ ψ)))
            (forallExImp x (or φ ψ)))
      exact orElim (hyp (List.Mem.head _)) p1 p2)
    (by
      apply deduction
      let C : List Formula := [ex x (or φ ψ)]
      have hC : ∀ χ ∈ C, x ∉ χ.freeVars :=
        sideCons (notFree_ex_self x (or φ ψ)) (noSide x)
      have inner : Derive C (imp (or φ ψ) (or (ex x φ) ψ)) := by
        apply deduction
        let D : List Formula := (or φ ψ) :: C
        have e1 : Derive D (imp φ (or (ex x φ) ψ)) :=
          syl (existsIntroImp x φ) (orIntro1Imp (ex x φ) ψ)
        exact orElim (hyp (List.Mem.head _)) e1 (orIntro2Imp (ex x φ) ψ)
      exact mp (mp (existsElimImp x (or φ ψ) (or (ex x φ) ψ)
          (notFree_or (notFree_ex_self x φ) hxψ) hC) (gen x hC inner))
        (hyp (List.Mem.head _)))

end Thm

end FOL

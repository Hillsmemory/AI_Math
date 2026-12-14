import FirstOrder.Basic
import FirstOrder.Derive.IffIntro
import FirstOrder.Thm.ForallImpExImp
import FirstOrder.Q.SideCons
import FirstOrder.Q.NotFree_and
import FirstOrder.Q.NotFree_ex_self
import FirstOrder.Derive.AndLeft
import FirstOrder.Derive.AndRight
import FirstOrder.Derive.AndIntro
import FirstOrder.Q.ExistsElimImp
import FirstOrder.Q.ExistsIntroImp
import FirstOrder.Thm.ExElimOfNotFree
import FirstOrder.Q.NoSide
import FirstOrder.Derive.Syl
import FirstOrder.Derive.Deduction

set_option linter.unusedSimpArgs false

/-!
# 存在与常量公式的合取

**命题**：若 `x ∉ FV(ψ)`，则 `⊢ (∃xφ ∧ ψ) ↔ ∃x(φ∧ψ)`。

**证明思路**：→：`Deduction` 后在 `∃xφ ∧ ψ` 下证 `φ → ∃x(φ∧ψ)`
（内层 `AndIntro` 后接 `ExistsIntroImp`），`gen x` 概括并用 `ExistsElimImp` 消去 `∃xφ`。
←：`∀x(φ∧ψ → φ)` 与 `∀x(φ∧ψ → ψ)` 分别经 `ForallImpExImp` 得两个存在；
第一支直接给出 `∃xφ`，第二支再用 `ExElimOfNotFree x ψ hxψ` 化成 `ψ`（消耗 `x ∉ FV(ψ)`），最后 `AndIntro`。

**依赖**：`Derive.IffIntro`、`Thm.ForallImpExImp`、`Q.SideCons`、`Q.NotFree_and`、`Q.NotFree_ex_self`、`Derive.AndLeft`、`Derive.AndRight`、`Derive.AndIntro`、`Q.ExistsElimImp`、`Q.ExistsIntroImp`、`Thm.ExElimOfNotFree`、`Q.NoSide`、`Derive.Syl`、`Derive.Deduction`。
-/

namespace FOL

open Formula

namespace Thm

open Derive

open Q

variable {Γ : List Formula}

/-- 若 x ∉ FV ψ，则 ⊢ (∃x φ ∧ ψ) ↔ ∃x(φ∧ψ) -/
def exAndConstIff (x : Nat) (φ ψ : Formula) (hxψ : x ∉ ψ.freeVars) :
    Derive ([] : List Formula) (iff (and (ex x φ) ψ) (ex x (and φ ψ))) :=
  iffIntro
    (by
      apply deduction
      let C : List Formula := [and (ex x φ) ψ]
      have hC : ∀ χ ∈ C, x ∉ χ.freeVars :=
        sideCons (notFree_and (notFree_ex_self x φ) hxψ) (noSide x)
      have hstep : Derive C (imp φ (ex x (and φ ψ))) := by
        apply deduction
        let D : List Formula := φ :: C
        exact mp (existsIntroImp x (and φ ψ))
          (andIntro (hyp (List.Mem.head _))
            (andRight (hyp (List.Mem.tail φ (List.Mem.head ([] : List Formula))))))
      exact mp (mp (existsElimImp x φ (ex x (and φ ψ))
          (notFree_ex_self x (and φ ψ)) hC) (gen x hC hstep))
        (andLeft (hyp (List.Mem.head _))))
    (by
      apply deduction
      let C : List Formula := [ex x (and φ ψ)]
      have hC : ∀ χ ∈ C, x ∉ χ.freeVars :=
        sideCons (notFree_ex_self x (and φ ψ)) (noSide x)
      have q1 : Derive C (imp (ex x (and φ ψ)) (ex x φ)) :=
        mp (forallImpExImp x (and φ ψ) φ hC) (gen x hC (andElim1Imp φ ψ))
      have q2 : Derive C (imp (ex x (and φ ψ)) (ex x ψ)) :=
        mp (forallImpExImp x (and φ ψ) ψ hC) (gen x hC (andElim2Imp φ ψ))
      exact andIntro (mp q1 (hyp (List.Mem.head _)))
        (mp (syl q2 (exElimOfNotFree x ψ hxψ hC)) (hyp (List.Mem.head _))))

end Thm

end FOL

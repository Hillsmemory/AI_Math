import FirstOrder.Basic
import FirstOrder.Derive.IffIntro
import FirstOrder.Q.SideCons
import FirstOrder.Q.NotFree_ex_self
import FirstOrder.Derive.Syl
import FirstOrder.Thm.ExAndImpAndEx
import FirstOrder.Derive.AndElim1Imp
import FirstOrder.Derive.AndElim2Imp
import FirstOrder.Derive.AndIntro
import FirstOrder.Thm.ExElimOfNotFree
import FirstOrder.Thm.AndExImpExAnd
import FirstOrder.Q.NoSide
import FirstOrder.Derive.Deduction

set_option linter.unusedSimpArgs false

/-!
# 存在与合取（特征变元不在 φ 中自由）

**命题**：若 `x ∉ FV(φ)`，则 `⊢ ∃x(φ∧ψ) ↔ (φ ∧ ∃xψ)`。

**证明思路**：→：先由 `ExAndImpAndEx` 得 `∃x(φ∧ψ) → (∃xφ ∧ ∃xψ)`，
再用 `Syl` 各接上 `AndElim1Imp`、`AndElim2Imp` 取出两支；
左支用 `ExElimOfNotFree x φ hxφ` 把 `∃xφ` 化成 `φ`——`x ∉ FV(φ)` 正是在这一步被消耗；最后 `AndIntro`。
←：直接交给 `AndExImpExAnd`。

**依赖**：`Derive.IffIntro`、`Q.SideCons`、`Q.NotFree_ex_self`、`Derive.Syl`、`Thm.ExAndImpAndEx`、`Derive.AndElim1Imp`、`Derive.AndElim2Imp`、`Derive.AndIntro`、`Thm.ExElimOfNotFree`、`Thm.AndExImpExAnd`、`Q.NoSide`、`Derive.Deduction`。
-/

namespace FOL

open Formula

namespace Thm

open Derive

open Q

variable {Γ : List Formula}

/-- ⊢ ∃x(φ∧ψ) ↔ (φ ∧ ∃x ψ)（当 x ∉ FV φ） -/
def exAndIff (x : Nat) (φ ψ : Formula) (hxφ : x ∉ φ.freeVars) :
    Derive ([] : List Formula) (iff (ex x (and φ ψ)) (and φ (ex x ψ))) :=
  iffIntro
    (by
      apply deduction
      let C : List Formula := [ex x (and φ ψ)]
      have hC : ∀ χ ∈ C, x ∉ χ.freeVars := sideCons (notFree_ex_self x (and φ ψ)) (noSide x)
      have h1 : Derive C (ex x φ) :=
        mp (syl (exAndImpAndEx (Γ := C) x φ ψ hC) (andElim1Imp (ex x φ) (ex x ψ)))
          (hyp (List.Mem.head []))
      have h2 : Derive C (ex x ψ) :=
        mp (syl (exAndImpAndEx (Γ := C) x φ ψ hC) (andElim2Imp (ex x φ) (ex x ψ)))
          (hyp (List.Mem.head []))
      exact andIntro (mp (exElimOfNotFree x φ hxφ hC) h1) h2)
    (andExImpExAnd (Γ := []) x φ ψ hxφ (noSide x))

end Thm

end FOL

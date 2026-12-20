import FirstOrder.Basic
import FirstOrder.Derive.IffIntro
import FirstOrder.Derive.AndLeft
import FirstOrder.Derive.AndRight
import FirstOrder.Q.SideCons
import FirstOrder.Q.NotFree_and
import FirstOrder.Q.NotFree_all_self
import FirstOrder.Derive.Deduction
import FirstOrder.Q.ForallElimImp
import FirstOrder.Derive.AndIntro
import FirstOrder.Q.NoSide
import FirstOrder.Q.ForallMonoQuant
import FirstOrder.Derive.AndElim1Imp

set_option linter.unusedSimpArgs false

/-!
# 全称与常量公式的合取

**命题**：若 `x ∉ FV(ψ)`，则 `⊢ (∀x φ ∧ ψ) ↔ ∀x(φ∧ψ)`。

**证明思路**：两个方向都用 `Deduction`。
→：从 `∀xφ ∧ ψ` 取出两支，A4 得 `φ`，`AndIntro` 合成后 `gen x`，
侧条件为 `notFree_and (notFree_all_self x φ) hxψ`。
←：由 `∀x(φ∧ψ)` 经 `ForallMonoQuant (AndElim1Imp)` 得 `∀xφ`，
同时 A4 取 `φ∧ψ` 再 `AndRight` 得 `ψ`。这体现了「常量化」：
只有 `ψ` 不含自由的 `x`，才能把它从量词下提到合取的另一边。

**依赖**：`Derive.IffIntro`、`Derive.AndLeft`、`Derive.AndRight`、`Derive.AndIntro`、`Q.SideCons`、`Q.NotFree_and`、`Q.NotFree_all_self`、`Derive.Deduction`、`Q.ForallElimImp`、`Q.NoSide`、`Q.ForallMonoQuant`、`Derive.AndElim1Imp`。
-/

namespace FOL

open Formula

namespace Thm

open Derive

open Q

variable {Γ : List Formula}

/-- 若 x ∉ FV ψ，则 ⊢ (∀x φ ∧ ψ) ↔ ∀x(φ∧ψ) -/
def allAndConstIff (x : Nat) (φ ψ : Formula) (hxψ : x ∉ ψ.freeVars) :
    Derive ([] : List Formula) (iff (and (all x φ) ψ) (all x (and φ ψ))) :=
  iffIntro
    (by
      apply deduction
      let C : List Formula := [(and (all x φ) ψ)]
      have hφ : Derive C (all x φ) := andLeft (hyp (List.Mem.head []))
      have hψ : Derive C ψ := andRight (hyp (List.Mem.head []))
      have hC : ∀ χ ∈ C, x ∉ χ.freeVars :=
        sideCons (notFree_and (notFree_all_self x φ) hxψ) (noSide x)
      exact gen x hC (andIntro (mp (forallElimImp x φ) hφ) hψ))
    (by
      apply deduction
      let C : List Formula := [all x (and φ ψ)]
      have hx : ∀ χ ∈ C, x ∉ χ.freeVars :=
        sideCons (notFree_all_self x (and φ ψ)) (noSide x)
      have h1 : Derive C (all x φ) :=
        mp (forallMonoQuant (andElim1Imp φ ψ) x hx) (hyp (List.Mem.head []))
      have h2 : Derive C ψ :=
        mp (forallElimImp x (and φ ψ)) (hyp (List.Mem.head [])) |> andRight
      exact andIntro h1 h2)

end Thm

end FOL

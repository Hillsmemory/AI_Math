import FirstOrder.Basic
import FirstOrder.Derive.IffIntro
import FirstOrder.Q.SideCons
import FirstOrder.Q.NotFree_imp
import FirstOrder.Q.NotFree_all_self
import FirstOrder.Q.NoSide
import FirstOrder.Derive.Deduction

set_option linter.unusedSimpArgs false

/-!
# 前束化：`φ → ∀xψ`

**命题**：若 `x ∉ FV(φ)`，则 `⊢ (φ → ∀x ψ) ↔ ∀x(φ → ψ)`。

**证明思路**：→：`Deduction` 后在 `φ → ∀xψ` 下再演绎一次取 `φ`，MP 得 `∀xψ`，A4 得 `ψ`；
内层结论 `φ→ψ` 用 `gen x` 概括，侧条件为 `notFree_imp hxφ (notFree_all_self x ψ)`。
←：`Deduction` 两次；A6 先把 `φ` 概括成 `∀xφ`（侧条件即 `hxφ`），
A5 把 `∀x(φ→ψ)` 分配到 `∀xφ → ∀xψ`，再 MP 得到 `ψ`。

**依赖**：`Derive.IffIntro`、`Q.SideCons`、`Q.NotFree_imp`、`Q.NotFree_all_self`、`Q.NoSide`、`Derive.Deduction`；只依赖 `Basic`（A4–A6 与 `gen`）。
-/

namespace FOL

open Formula

namespace Thm

open Derive

open Q

variable {Γ : List Formula}

/-- 若 x ∉ FV φ，则 ⊢ (φ → ∀x ψ) ↔ ∀x(φ → ψ) -/
def prenexImpAllIff (x : Nat) (φ ψ : Formula) (hxφ : x ∉ φ.freeVars) :
    Derive ([] : List Formula) (iff (imp φ (all x ψ)) (all x (imp φ ψ))) :=
  iffIntro
    (by
      apply deduction
      let C : List Formula := [imp φ (all x ψ)]
      have hC : ∀ χ ∈ C, x ∉ χ.freeVars :=
        sideCons (notFree_imp hxφ (notFree_all_self x ψ)) (noSide x)
      have inner : Derive C (imp φ ψ) := by
        apply deduction
        let D : List Formula := φ :: C
        have hAll : Derive D (all x ψ) := mp (hyp (by simp [D, C])) (hyp (List.Mem.head _))
        have h := mp (ax (Ax.a4 x (Term.var x) ψ (substOK_var x ψ))) hAll
        rwa [substVar_self x ψ] at h
      exact gen x hC inner)
    (by
      apply deduction
      apply deduction
      let C : List Formula := [all x (imp φ ψ)]
      let D : List Formula := φ :: C
      have hAll : Derive D (all x (imp φ ψ)) := hyp (by simp [D, C])
      have hgx : Derive D (all x φ) := mp (ax (Ax.a6 x φ hxφ)) (hyp (List.Mem.head _))
      exact mp (mp (ax (Ax.a5 x φ ψ)) hAll) hgx)

end Thm

end FOL

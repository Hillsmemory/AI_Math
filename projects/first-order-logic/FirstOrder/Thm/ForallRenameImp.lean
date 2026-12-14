import FirstOrder.Basic
import FirstOrder.Derive.Deduction
import FirstOrder.Q.NotFree_all_other

set_option linter.unusedSimpArgs false

/-!
# 全称量词的换名

**命题**：若 `y` 不被 `φ` 约束且 `y ∉ FV(φ)`，则 `⊢ ∀x φ → ∀y φ[y/x]`。

**证明思路**：`Deduction` 后用 A4 取 `t = var y` 消去 `∀x`，
侧条件 `SubstOK x (var y) φ` 由 `y ∉ φ.boundVars` 直接给出（`var y` 的变元表里只有 `y`）。
随后 `gen y` 概括，侧条件是 `y ∉ FV(∀x φ)`，由 `NotFree_all_other hyF` 提供。

**依赖**：`Derive.Deduction`、`Q.NotFree_all_other`；只依赖 `Basic`（A4 与 `gen`）。
-/

namespace FOL

open Formula

namespace Thm

open Derive

open Q

variable {Γ : List Formula}

/-- 换名：若 y 不被 φ 约束且 y ∉ FV φ，则 ⊢ ∀x φ → ∀y φ[y/x] -/
def forallRenameImp (x y : Nat) (φ : Formula) (hyB : y ∉ φ.boundVars) (hyF : y ∉ φ.freeVars) :
    Derive ([] : List Formula) (imp (all x φ) (all y (substVar x (Term.var y) φ))) := by
  apply deduction
  let C : List Formula := [all x φ]
  have hSub : SubstOK x (Term.var y) φ := by
    intro z hz hne
    simp only [Term.vars, List.mem_cons, List.not_mem_nil, or_false] at hz
    subst hz
    exact hyB
  have h1 : Derive C (substVar x (Term.var y) φ) :=
    mp (ax (Ax.a4 x (Term.var y) φ hSub)) (hyp (List.Mem.head []))
  have hC : ∀ χ ∈ C, y ∉ χ.freeVars := by
    intro χ hχ
    rw [show χ = all x φ from by simpa [C] using hχ]
    exact notFree_all_other hyF
  exact gen y hC h1

end Thm

end FOL

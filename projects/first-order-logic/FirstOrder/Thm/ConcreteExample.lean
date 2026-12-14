import FirstOrder.Basic
import FirstOrder.Thm.P
import FirstOrder.Thm.Q

set_option linter.unusedSimpArgs false

/-!
# 具体推演示例

**命题**：`{Q(y), ∀y(Q(y) → ∀z P(z))} ⊢ ∀x P(x)`，
即从「`Q(y)`」与「对所有 y，`Q(y)` 蕴含所有 z 满足 P」推出「所有 x 满足 P」。

**证明思路**：A4 取 `t = var 1`（即 y）消去 `∀y`，与假设 `Q(y)` 作 MP 得 `∀z P(z)`；
再 A4 取 `t = var 0` 得 `P(x)`，这里的侧条件 `SubstOK 2 (var 0) (P(var 2))` 要手证：
`P` 是原子公式、没有约束变元，`simp [P, boundVars]` 即成立；
最后 `gen 0` 概括成 `∀x P(x)`，两个假设都不以变元 0 为自由变元，逐项 `simp` 验证。

**依赖**：`Thm.P`、`Thm.Q`；只依赖 `Basic`（A4 与 `gen`）。
-/

namespace FOL

open Formula

namespace Thm

open Derive

variable {Γ : List Formula}

/-- {Q(y), ∀y(Q(y) → ∀z P(z))} ⊢ ∀x P(x) -/
def concreteExample :
    Derive [Q (Term.var 1), all 1 (imp (Q (Term.var 1)) (all 2 (P (Term.var 2))))]
      (all 0 (P (Term.var 0))) := by
  let C : List Formula :=
    [Q (Term.var 1), all 1 (imp (Q (Term.var 1)) (all 2 (P (Term.var 2))))]
  have hQ : Derive C (Q (Term.var 1)) := hyp (List.Mem.head _)
  have h2 : Derive C (all 1 (imp (Q (Term.var 1)) (all 2 (P (Term.var 2))))) :=
    hyp (List.Mem.tail _ (List.Mem.head _))
  have h3 : Derive C (imp (Q (Term.var 1)) (all 2 (P (Term.var 2)))) := by
    have h : Derive C (substVar 1 (Term.var 1)
        (imp (Q (Term.var 1)) (all 2 (P (Term.var 2))))) :=
      mp (ax (Ax.a4 1 (Term.var 1) _ (substOK_var 1 _))) h2
    rwa [substVar_self 1 _] at h
  have h4 : Derive C (all 2 (P (Term.var 2))) := mp h3 hQ
  have h5 : Derive C (P (Term.var 0)) := by
    have hSub : SubstOK 2 (Term.var 0) (P (Term.var 2)) := by
      intro z hz _
      simp [Term.vars] at hz
      subst hz
      simp [P, Formula.boundVars]
    have h : Derive C (substVar 2 (Term.var 0) (P (Term.var 2))) :=
      mp (ax (Ax.a4 2 (Term.var 0) (P (Term.var 2)) hSub)) h4
    have hEq : substVar 2 (Term.var 0) (P (Term.var 2)) = P (Term.var 0) := by
      simp [substVar, Formula.subst, P, Term.subst, idsub]
    rwa [hEq] at h
  refine gen 0 ?_ h5
  intro χ hχ
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hχ
  rcases hχ with rfl | rfl
  · simp [Q, Formula.freeVars, Term.vars]
  · simp [Q, P, Formula.freeVars, Formula.dropVar, Term.vars]

end Thm

end FOL

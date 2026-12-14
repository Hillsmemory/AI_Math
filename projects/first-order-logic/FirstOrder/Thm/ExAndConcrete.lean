import FirstOrder.Basic
import FirstOrder.Thm.P
import FirstOrder.Thm.Q
import FirstOrder.Thm.ExAndIff

set_option linter.unusedSimpArgs false

/-!
# 合取与存在的具体实例

**命题**：`⊢ (∃x (P(y) ∧ Q(x))) ↔ (P(y) ∧ ∃x Q(x))`，其中 `x` 取变元 0、`y` 取变元 1。

**证明思路**：`ExAndIff` 在 `φ := P(y)`、`ψ := Q(x)` 上的直接实例；
唯一的额外工作是侧条件 `0 ∉ FV(P(y))`，由 `simp [P, freeVars, Term.vars]` 直接成立。

**依赖**：`Thm.P`、`Thm.Q`、`Thm.ExAndIff`。
-/

namespace FOL

open Formula

namespace Thm

open Derive

variable {Γ : List Formula}

/-- P(y) = atom 0 [y]，Q(x) = atom 0.. 用 P/Q 记号：x 为变元 0，y 为变元 1 -/
def exAndConcrete :
    Derive ([] : List Formula)
      (iff (ex 0 (and (P (Term.var 1)) (Q (Term.var 0))))
           (and (P (Term.var 1)) (ex 0 (Q (Term.var 0))))) :=
  exAndIff 0 (P (Term.var 1)) (Q (Term.var 0))
    (by simp [P, Formula.freeVars, Term.vars])

end Thm

end FOL

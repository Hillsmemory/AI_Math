import FirstOrder.Basic
import FirstOrder.Derive.Deduction

set_option linter.unusedSimpArgs false

/-!
# 等词对称

**命题**：`Γ ⊢ x = y → y = x`。

**证明思路**：`Deduction` 后假设 `x = y`。取 `eqSubst` 的实例：谓词编号 100（即等词）、
`us = []`、`vs = [var x]`、要替换的变元是 `x → y`，得到 `x = y → (x = x → y = x)`；
对假设作 MP 得 `x = x → y = x`，再用 `eqRefl (var x)` 作 MP，就得到 `y = x`。
关键是选 `x = x` 当「待替换的原子公式」，让替换恰好作用在第二个参数上。

**依赖**：`Derive.Deduction`；只依赖 `Basic`（`eqRefl`、`eqSubst`）。
-/

namespace FOL

open Formula

namespace Thm

open Derive

variable {Γ : List Formula}

/-- 对称：⊢ x = y → y = x -/
def eqSymmImp (x y : Nat) :
    Derive Γ (imp (eq (Term.var x) (Term.var y)) (eq (Term.var y) (Term.var x))) := by
  apply deduction
  let C : List Formula := eq (Term.var x) (Term.var y) :: Γ
  have h1 : Derive C (eq (Term.var x) (Term.var x)) := ax (Ax.eqRefl (Term.var x))
  have h2 : Derive C (imp (eq (Term.var x) (Term.var y))
        (imp (eq (Term.var x) (Term.var x)) (eq (Term.var y) (Term.var x)))) :=
    ax (Ax.eqSubst 100 [] [Term.var x] x y)
  exact mp (mp h2 (hyp (List.Mem.head Γ))) h1

end Thm

end FOL

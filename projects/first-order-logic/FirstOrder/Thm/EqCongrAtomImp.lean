import FirstOrder.Basic

set_option linter.unusedSimpArgs false

/-!
# 相等替换（原子公式）

**命题**：`Γ ⊢ x = y → (p(…, x, …) → p(…, y, …))`，即在原子公式参数表的某个位置把 `x` 换成 `y`。

**证明思路**：这里不含任何推理，直接返回等词公理 `Ax.eqSubst p us vs x y`——
该公理陈述的正是 `us ++ [var x] ++ vs` 与 `us ++ [var y] ++ vs` 之间的替换。
一般公式上的合同性不在本文件：库只把公理给到原子层，其余靠 `Thm` 层的结构归纳另行推出。

**依赖**：只依赖 `Basic`（等词公理 `eqSubst`）。
-/

namespace FOL

open Formula

namespace Thm

open Derive

variable {Γ : List Formula}

/-- 相等替换（原子公式）：⊢ x = y → (P(…x…) → P(…y…)) -/
def eqCongrAtomImp (p : Nat) (us vs : List Term) (x y : Nat) :
    Derive Γ (imp (eq (Term.var x) (Term.var y))
      (imp (atom p (us ++ Term.var x :: vs)) (atom p (us ++ Term.var y :: vs)))) :=
  ax (Ax.eqSubst p us vs x y)

end Thm

end FOL

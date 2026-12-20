import FirstOrder.Basic
import FirstOrder.Derive.Deduction
import FirstOrder.Thm.EqSymmImp

set_option linter.unusedSimpArgs false

/-!
# 等词传递

**命题**：`Γ ⊢ x = y → y = z → x = z`。

**证明思路**：两次 `Deduction`，假设 `x = y` 与 `y = z`。
先用 `EqSymmImp` 把 `x = y` 翻成 `y = x`；再取 `eqSubst` 的实例
（`us = []`、`vs = [var z]`、把 `y` 换成 `x`），得 `y = x → (y = z → x = z)`，
两次 MP 依次消去两个前提。

**依赖**：`Derive.Deduction`、`Thm.EqSymmImp`；只依赖 `Basic`（`eqSubst`）。
-/

namespace FOL

open Formula

namespace Thm

open Derive

variable {Γ : List Formula}

/-- 传递：⊢ x = y → y = z → x = z -/
def eqTransImp (x y z : Nat) :
    Derive Γ (imp (eq (Term.var x) (Term.var y))
      (imp (eq (Term.var y) (Term.var z)) (eq (Term.var x) (Term.var z)))) := by
  apply deduction
  apply deduction
  let C : List Formula := eq (Term.var y) (Term.var z) :: eq (Term.var x) (Term.var y) :: Γ
  have hyx : Derive C (eq (Term.var y) (Term.var x)) :=
    mp (eqSymmImp (Γ := C) x y) (hyp (by simp [C]))
  have hyz : Derive C (eq (Term.var y) (Term.var z)) := hyp (by simp [C])
  have hstep : Derive C (imp (eq (Term.var y) (Term.var x))
        (imp (eq (Term.var y) (Term.var z)) (eq (Term.var x) (Term.var z)))) :=
    ax (Ax.eqSubst 100 [] [Term.var z] y x)
  exact mp (mp hstep hyx) hyz

end Thm

end FOL

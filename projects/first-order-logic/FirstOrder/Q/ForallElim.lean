import FirstOrder.Basic

set_option linter.unusedSimpArgs false

/-!
# 全称消去

**命题**：`∀x φ :: Γ ⊢ φ`。

**证明思路**：A4 取 `t = Term.var x`，侧条件由 `substOK_var` 提供（`var x` 中的变元只有 `x` 本身），
得到的实例是 `∀xφ → φ[x/x]`；与假设 `∀xφ` 作 MP 得 `φ[x/x]`，
再用 `substVar_self` 把 `φ[x/x]` 改写成 `φ`。

**依赖**：只依赖 `Basic`；用到 A4，以及 `Basic.Syntax` 的 `substOK_var`、`substVar_self`。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

/-- ∀x φ ⊢ φ（A4 的直接后果） -/
def forallElim (x : Nat) (φ : Formula) : Derive (all x φ :: Γ) φ := by
  have h : Derive (all x φ :: Γ) (substVar x (Term.var x) φ) :=
    mp (ax (Ax.a4 x (Term.var x) φ (substOK_var x φ))) (hyp (List.Mem.head Γ))
  rwa [substVar_self x φ] at h

end Q

end FOL

import FirstOrder.Basic

set_option linter.unusedSimpArgs false

/-!
# 等词自反（全称形式）

**命题**：若 `x ∉ FV(Γ)`，则 `Γ ⊢ ∀x (x = x)`。

**证明思路**：先取等词自反公理 `Ax.eqRefl (Term.var x)` 得 `x = x`，
再用 `gen x` 概括成全称，侧条件直接由参数 `hxΓ` 提供。

**依赖**：只依赖 `Basic`（`eqRefl` 公理与推演构造子 `gen`）。
-/

namespace FOL

open Formula

namespace Thm

open Derive

variable {Γ : List Formula}

/-- 自反：⊢ ∀x (x = x) -/
def eqReflImp (x : Nat) (hxΓ : ∀ χ ∈ Γ, x ∉ χ.freeVars) :
    Derive Γ (all x (eq (Term.var x) (Term.var x))) :=
  gen x hxΓ (ax (Ax.eqRefl (Term.var x)))

end Thm

end FOL

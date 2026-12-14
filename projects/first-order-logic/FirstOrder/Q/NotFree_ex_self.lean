import FirstOrder.Basic

set_option linter.unusedSimpArgs false

/-!
# 存在量化后自身的变元不再自由

**命题**：`x ∉ (∃x φ).freeVars`。

**证明思路**：`∃x φ` 展开为 `¬∀x¬φ`，先 `simp only` 把 `ex`、`neg`、`freeVars`
与末尾的空表拼接化掉，剩下的就是 `x ∉ dropVar x (¬φ).freeVars`，
用 `not_mem_dropVar` 直接得证。

**依赖**：只依赖 `Basic`（`ex`、`freeVars` 与 `not_mem_dropVar`）。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

theorem notFree_ex_self (x : Nat) (φ : Formula) : x ∉ (ex x φ).freeVars := by
  simp only [Formula.ex, Formula.neg, Formula.freeVars, List.append_nil]
  exact Formula.not_mem_dropVar x _

end Q

end FOL

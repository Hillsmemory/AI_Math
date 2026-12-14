import FirstOrder.Basic

set_option linter.unusedSimpArgs false

/-!
# 全称量化后自身的变元不再自由

**命题**：`x ∉ (∀x φ).freeVars`。

**证明思路**：`(∀x φ).freeVars` 按定义是 `dropVar x φ.freeVars`，
于是直接引用 `Basic.Syntax` 里对任意列表证明的 `not_mem_dropVar`。

**依赖**：只依赖 `Basic`（`Formula.freeVars` 与 `Formula.not_mem_dropVar`）。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

theorem notFree_all_self (x : Nat) (φ : Formula) : x ∉ (all x φ).freeVars :=
  Formula.not_mem_dropVar x φ.freeVars

end Q

end FOL

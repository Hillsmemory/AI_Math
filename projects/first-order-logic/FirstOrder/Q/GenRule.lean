import FirstOrder.Basic

set_option linter.unusedSimpArgs false

/-!
# 概括定理

**命题**：若 `x` 不是 `Γ` 中任何公式的自由变元，则由 `Γ ⊢ φ` 得 `Γ ⊢ ∀x φ`。

**证明思路**：这就是推演构造子 `gen x`，本文件只是把侧条件提成显式参数后包一层，
使调用点在 `Q` 命名空间里可以像用定理一样使用它，并与 `ForallElim`（A4）成对出现。

**依赖**：只依赖 `Basic`（推演构造子 `gen`，自身的侧条件即假设）。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

/-- **概括定理**：若 `x` 不是 `Γ` 中任何公式的自由变元，则 `Γ ⊢ φ` 蕴含 `Γ ⊢ ∀x φ` -/
def genRule {φ : Formula} (x : Nat) (h : ∀ ψ ∈ Γ, x ∉ ψ.freeVars) (d : Derive Γ φ) :
    Derive Γ (all x φ) := gen x h d

end Q

end FOL

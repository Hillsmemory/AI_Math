import FirstOrder.Basic
import FirstOrder.Derive.ContraposD

set_option linter.unusedSimpArgs false

/-!
# 否定后件（modus tollens）

**命题**：由 `Γ ⊢ φ → ψ` 与 `Γ ⊢ ¬ψ` 得 `Γ ⊢ ¬φ`。

**证明思路**：先用 `ContraposD` 把 `φ → ψ` 转成 `¬ψ → ¬φ`，再与 `Γ ⊢ ¬ψ` 作一次 MP。

**依赖**：`Derive.ContraposD`；只依赖 `Basic`（公理 A0–A6）与 MP/Gen。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 否定后件（modus tollens） -/
def mt {φ ψ : Formula} (h1 : Derive Γ (imp φ ψ)) (h2 : Derive Γ (neg ψ)) : Derive Γ (neg φ) :=
  mp (contraposD h1) h2

end Derive

end FOL

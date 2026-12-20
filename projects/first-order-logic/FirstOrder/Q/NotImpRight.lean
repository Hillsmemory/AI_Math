import FirstOrder.Basic
import FirstOrder.Derive.Contrapos

set_option linter.unusedSimpArgs false

/-!
# 由 ¬(φ→ψ) 得 ¬ψ

**命题**：`Γ ⊢ ¬(φ → ψ) → ¬ψ`。

**证明思路**：A1 给出 `ψ → (φ → ψ)`；`Contrapos` 取 `ψ` 与 `φ → ψ`，
把这条蕴含逆否成 `¬(φ→ψ) → ¬ψ`，不需要再作 MP（`Contrapos` 的结论已经是蕴含）。

**依赖**：`Derive.Contrapos`；只依赖 `Basic`（A1）。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

/-- 由 ¬(φ→ψ) 得 ¬ψ -/
def notImpRight (φ ψ : Formula) : Derive Γ (imp (neg (imp φ ψ)) (neg ψ)) :=
  mp (contrapos ψ (imp φ ψ)) (ax (Ax.a1 ψ φ))

end Q

end FOL

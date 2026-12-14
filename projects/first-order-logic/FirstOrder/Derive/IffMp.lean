import FirstOrder.Basic
import FirstOrder.Derive.IffElim1Imp

set_option linter.unusedSimpArgs false

/-!
# 用双蕴涵作前向推理

**命题**：由 `Γ ⊢ φ ↔ ψ` 与 `Γ ⊢ φ` 得 `Γ ⊢ ψ`。

**证明思路**：先用 `IffElim1Imp` 从等价中取出 `φ → ψ`，再与 `Γ ⊢ φ` 作 MP。两次 MP 串成一条「等值替换（正向）」规则。

**依赖**：`Derive.IffElim1Imp`；只依赖 `Basic`（公理 A0–A6）与 MP/Gen。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 由 `Γ ⊢ φ ↔ ψ` 与 `Γ ⊢ φ` 得 `Γ ⊢ ψ` -/
def iffMp {φ ψ : Formula} (h : Derive Γ (iff φ ψ)) (ha : Derive Γ φ) : Derive Γ ψ :=
  mp (mp (iffElim1Imp φ ψ) h) ha

end Derive

end FOL

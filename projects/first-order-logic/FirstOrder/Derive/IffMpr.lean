import FirstOrder.Basic
import FirstOrder.Derive.IffElim2Imp

set_option linter.unusedSimpArgs false

/-!
# 用双蕴涵作反向推理

**命题**：由 `Γ ⊢ φ ↔ ψ` 与 `Γ ⊢ ψ` 得 `Γ ⊢ φ`。

**证明思路**：先用 `IffElim2Imp` 从等价中取出 `ψ → φ`，再与 `Γ ⊢ ψ` 作 MP；是 `IffMp` 的镜像。

**依赖**：`Derive.IffElim2Imp`；只依赖 `Basic`（公理 A0–A6）与 MP/Gen。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 由 `Γ ⊢ φ ↔ ψ` 与 `Γ ⊢ ψ` 得 `Γ ⊢ φ` -/
def iffMpr {φ ψ : Formula} (h : Derive Γ (iff φ ψ)) (hb : Derive Γ ψ) : Derive Γ φ :=
  mp (mp (iffElim2Imp φ ψ) h) hb

end Derive

end FOL

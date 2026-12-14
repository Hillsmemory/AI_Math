import FirstOrder.Basic
import FirstOrder.Derive.AndElim1Imp

set_option linter.unusedSimpArgs false

/-!
# 双蕴涵消去（正向）

**命题**：`Γ ⊢ (φ ↔ ψ) → (φ → ψ)`。

**证明思路**：`φ ↔ ψ` 是 `(φ → ψ) ∧ (ψ → φ)`，于是本条正是合取消去（左）
`AndElim1Imp` 取前件为 `φ → ψ`、`ψ → φ` 的实例。

**依赖**：`Derive.AndElim1Imp`；只依赖 `Basic`（公理 A0–A6）与 MP/Gen。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 双蕴涵消去（正向）：⊢ (φ ↔ ψ) → (φ → ψ) -/
def iffElim1Imp (φ ψ : Formula) : Derive Γ (imp (iff φ ψ) (imp φ ψ)) :=
  andElim1Imp (imp φ ψ) (imp ψ φ)

end Derive

end FOL

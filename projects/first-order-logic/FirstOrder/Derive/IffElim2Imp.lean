import FirstOrder.Basic
import FirstOrder.Derive.AndElim2Imp

set_option linter.unusedSimpArgs false

/-!
# 双蕴涵消去（反向）

**命题**：`Γ ⊢ (φ ↔ ψ) → (ψ → φ)`。

**证明思路**：与正向消去对称，是合取消去（右）`AndElim2Imp` 在 `(φ → ψ) ∧ (ψ → φ)` 上的实例，
取出的正是反向的那一半 `ψ → φ`。

**依赖**：`Derive.AndElim2Imp`；只依赖 `Basic`（公理 A0–A6）与 MP/Gen。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 双蕴涵消去（反向）：⊢ (φ ↔ ψ) → (ψ → φ) -/
def iffElim2Imp (φ ψ : Formula) : Derive Γ (imp (iff φ ψ) (imp ψ φ)) :=
  andElim2Imp (imp φ ψ) (imp ψ φ)

end Derive

end FOL

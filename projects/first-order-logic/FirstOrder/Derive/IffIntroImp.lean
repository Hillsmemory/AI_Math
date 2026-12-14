import FirstOrder.Basic
import FirstOrder.Derive.AndIntroImp

set_option linter.unusedSimpArgs false

/-!
# 双蕴涵引入（重言式形式）

**命题**：`Γ ⊢ (φ → ψ) → (ψ → φ) → (φ ↔ ψ)`。

**证明思路**：`φ ↔ ψ` 定义为 `(φ → ψ) ∧ (ψ → φ)`，所以这条就是 `AndIntroImp` 在
两个前件取 `φ → ψ` 与 `ψ → φ` 时的实例，没有任何额外工作。

**依赖**：`Derive.AndIntroImp`；只依赖 `Basic`（公理 A0–A6）与 MP/Gen。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 双蕴涵引入：⊢ (φ → ψ) → (ψ → φ) → (φ ↔ ψ) -/
def iffIntroImp (φ ψ : Formula) :
    Derive Γ (imp (imp φ ψ) (imp (imp ψ φ) (iff φ ψ))) :=
  andIntroImp (imp φ ψ) (imp ψ φ)

end Derive

end FOL

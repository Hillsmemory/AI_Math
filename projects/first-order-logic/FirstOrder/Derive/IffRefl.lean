import FirstOrder.Basic
import FirstOrder.Derive.AndIntro
import FirstOrder.Derive.SelfImp

set_option linter.unusedSimpArgs false

/-!
# 双蕴涵自反

**命题**：`Γ ⊢ φ ↔ φ`。

**证明思路**：`φ ↔ φ` 是 `(φ → φ) ∧ (φ → φ)`，两个合取支都用 `SelfImp`，再交 `AndIntro` 组合。

**依赖**：`Derive.AndIntro`、`Derive.SelfImp`；只依赖 `Basic`（公理 A0–A6）与 MP/Gen。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 双蕴涵自反：⊢ φ ↔ φ -/
def iffRefl (φ : Formula) : Derive Γ (iff φ φ) :=
  andIntro (selfImp φ) (selfImp φ)

end Derive

end FOL

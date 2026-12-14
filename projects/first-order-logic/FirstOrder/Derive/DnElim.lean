import FirstOrder.Basic
import FirstOrder.Derive.DnIntro

set_option linter.unusedSimpArgs false

/-!
# 双重否定消去

**命题**：`Γ ⊢ ¬¬φ → φ`（这里用到经典逻辑，构造主义下不成立）。

**证明思路**：取 A3 的实例，把公式取成 `¬¬φ` 与 `φ`：`(¬φ → ¬¬¬φ) → (¬¬φ → φ)`。
它的前件正是 `DnIntro (¬φ)` 给出的 `¬φ → ¬¬¬φ`（`¬¬¬φ` 即 `¬(¬¬φ)`），
一次 MP 就把前件消去，得到 `¬¬φ → φ`。这也是 `AndElim`、`OrElim` 等规则的经典性来源。

**依赖**：`Derive.DnIntro`；只依赖 `Basic`（公理 A0–A6）与 MP/Gen，本条用到 A3。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 双重否定消去：⊢ ¬¬φ → φ -/
def dnElim (φ : Formula) : Derive Γ (imp (neg (neg φ)) φ) :=
  mp (ax (Ax.a3 (neg (neg φ)) φ)) (dnIntro (neg φ))

end Derive

end FOL

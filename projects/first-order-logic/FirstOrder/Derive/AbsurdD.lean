import FirstOrder.Basic

set_option linter.unusedSimpArgs false

/-!
# 矛盾推出一切（爆炸）

**命题**：由 `Γ ⊢ φ` 与 `Γ ⊢ ¬φ` 得 `Γ ⊢ ψ`，其中 `ψ` 任意。

**证明思路**：`¬φ` 展开即 `φ → ⊥`，对它和 `Γ ⊢ φ` 作 MP 得 `Γ ⊢ ⊥`；
再用 A0 的实例 `⊥ → ψ` 作一次 MP 得到 `ψ`。

**依赖**：只依赖 `Basic`（公理 A0–A6）与 MP/Gen；本条用到 A0。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 由 `Γ ⊢ φ` 与 `Γ ⊢ ¬φ` 得任意公式（爆炸） -/
def absurdD {φ ψ : Formula} (a : Derive Γ φ) (b : Derive Γ (neg φ)) : Derive Γ ψ :=
  mp (ax (Ax.a0 ψ)) (mp b a)

end Derive

end FOL

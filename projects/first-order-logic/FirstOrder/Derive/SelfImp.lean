import FirstOrder.Basic

set_option linter.unusedSimpArgs false

/-!
# 自蕴涵

**命题**：`Γ ⊢ φ → φ`（对任意假设集 `Γ`）。

**证明思路**：不用演绎定理，直接拼公理：A1 给出 `φ → (φ → φ)` 与 `φ → φ`，
A2 的实例 `(φ → φ → φ) → ((φ → φ) → (φ → φ))` 把两者接起来，两次 MP 收尾。

**依赖**：只依赖 `Basic`（公理 A0–A6）与 MP/Gen；本条用到 A1、A2。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 自蕴涵 -/
def selfImp (φ : Formula) : Derive Γ (imp φ φ) :=
  mp (mp (ax (Ax.a2 φ (imp φ φ) φ)) (ax (Ax.a1 φ (imp φ φ)))) (ax (Ax.a1 φ φ))

end Derive

end FOL

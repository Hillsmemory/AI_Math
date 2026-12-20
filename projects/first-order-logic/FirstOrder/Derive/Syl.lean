import FirstOrder.Basic
import FirstOrder.Derive.Weaken

set_option linter.unusedSimpArgs false

/-!
# 三段论

**命题**：由 `Γ ⊢ φ → ψ` 与 `Γ ⊢ ψ → χ` 得 `Γ ⊢ φ → χ`。

**证明思路**：取 A2 的实例 `(φ → ψ → χ) → (φ → ψ) → (φ → χ)`；
先用 `Weaken` 把 `ψ → χ` 加强为 `φ → (ψ → χ)`，然后两次 MP 依次消去 A2 的两个前件。

**依赖**：`Derive.Weaken`；只依赖 `Basic`（公理 A0–A6）与 MP/Gen，本条用到 A2。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 三段论：(φ→ψ) 与 (ψ→χ) 得 (φ→χ) -/
def syl {φ ψ χ : Formula} (h1 : Derive Γ (imp φ ψ)) (h2 : Derive Γ (imp ψ χ)) :
    Derive Γ (imp φ χ) :=
  mp (mp (ax (Ax.a2 φ ψ χ)) (weaken h2 φ)) h1

end Derive

end FOL

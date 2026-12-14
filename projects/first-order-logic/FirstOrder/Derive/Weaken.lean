import FirstOrder.Basic

set_option linter.unusedSimpArgs false

/-!
# 弱化

**命题**：若 `Γ ⊢ ψ`，则对任意公式 `φ` 有 `Γ ⊢ φ → ψ`。

**证明思路**：`Ax.a1 ψ φ` 给出 A1 的实例 `ψ → (φ → ψ)`，再与已有的 `Γ ⊢ ψ` 作一次 MP 即得。

**依赖**：只依赖 `Basic`（公理 A0–A6）与 MP/Gen；本条用到 A1。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 弱化（加一个前件）：由 `Γ ⊢ ψ` 得 `Γ ⊢ φ → ψ` -/
def weaken {ψ : Formula} (h : Derive Γ ψ) (φ : Formula) : Derive Γ (imp φ ψ) :=
  mp (ax (Ax.a1 ψ φ)) h

end Derive

end FOL

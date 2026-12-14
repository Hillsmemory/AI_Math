import FirstOrder.Basic

set_option linter.unusedSimpArgs false

/-!
# 析取引入（右）

**命题**：`Γ ⊢ ψ → φ ∨ ψ`。

**证明思路**：`φ ∨ ψ` 就是 `¬φ → ψ`，所以本条与 A1 的实例
`ψ → (¬φ → ψ)`（取 `φ := ψ`、`ψ := ¬φ`）在定义上完全相同，直接返回该公理。

**依赖**：只依赖 `Basic`（公理 A0–A6）与 MP/Gen；本条用到 A1，不需要演绎定理。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 析取引入（右）：⊢ ψ → φ ∨ ψ -/
def orIntro2Imp (φ ψ : Formula) : Derive Γ (imp ψ (or φ ψ)) :=
  ax (Ax.a1 ψ (neg φ))

end Derive

end FOL

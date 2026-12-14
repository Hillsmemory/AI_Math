import FirstOrder.Basic
import FirstOrder.Derive.Deduction
import FirstOrder.Derive.DnElim
import FirstOrder.Derive.Mt

set_option linter.unusedSimpArgs false

/-!
# 析取消去（重言式形式）

**命题**：`Γ ⊢ φ ∨ ψ → (φ → χ) → (ψ → χ) → χ`。

**证明思路**：三次 `Deduction` 后目标是 `χ`，先用 `DnElim` 把目标换成证 `¬¬χ`，
再用一次 `Deduction` 在假设集 `¬χ, ψ→χ, φ→χ, φ∨ψ` 下证 `⊥`：
`φ∨ψ` 展开为 `¬φ → ψ`，与 `Mt hφχ hχ` 得到的 `¬φ` 作 MP 得 `ψ`，再用 `ψ → χ` 得 `χ`，与 `¬χ` 冲突。
经典性全部来自 `DnElim`。

**依赖**：`Derive.Deduction`、`Derive.DnElim`、`Derive.Mt`；只依赖 `Basic`（公理 A0–A6）与 MP/Gen。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 析取消去：⊢ (φ ∨ ψ) → (φ → χ) → (ψ → χ) → χ -/
def orElimImp (φ ψ χ : Formula) :
    Derive Γ (imp (or φ ψ) (imp (imp φ χ) (imp (imp ψ χ) χ))) := by
  apply deduction
  apply deduction
  apply deduction
  refine mp (dnElim χ) ?_
  apply deduction
  let C : List Formula := (neg χ) :: (imp ψ χ) :: (imp φ χ) :: (or φ ψ) :: Γ
  have hχ : Derive C (neg χ) := hyp (by simp [C])
  have hψχ : Derive C (imp ψ χ) := hyp (by simp [C])
  have hφχ : Derive C (imp φ χ) := hyp (by simp [C])
  have hor : Derive C (or φ ψ) := hyp (by simp [C])
  exact mp hχ (mp hψχ (mp hor (mt hφχ hχ)))

end Derive

end FOL

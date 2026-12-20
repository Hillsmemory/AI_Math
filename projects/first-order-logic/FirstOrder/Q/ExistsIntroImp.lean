import FirstOrder.Basic
import FirstOrder.Derive.Deduction

set_option linter.unusedSimpArgs false

/-!
# 存在引入

**命题**：`Γ ⊢ φ → ∃x φ`，其中 `∃x φ` 定义为 `¬∀x¬φ`。

**证明思路**：两次 `Deduction`，假设集为 `∀x¬φ` 与 `φ`；A4 取 `t = var x`
把 `∀x¬φ` 消成 `¬φ`（`substVar_self` 化简），再与 `φ` 作 MP 得 `⊥`。

**依赖**：`Derive.Deduction`；只依赖 `Basic`（A4、`substOK_var`、`substVar_self`）。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

/-- 存在引入：⊢ φ → ∃x φ -/
def existsIntroImp (x : Nat) (φ : Formula) : Derive Γ (imp φ (ex x φ)) := by
  apply deduction
  apply deduction
  let C : List Formula := (all x (neg φ)) :: φ :: Γ
  have h1 : Derive C φ := hyp (by simp [C])
  have h2 : Derive C (all x (neg φ)) := hyp (by simp [C])
  have h3 : Derive C (neg φ) :=
    (substVar_self x (neg φ)) ▸
      mp (ax (Ax.a4 x (Term.var x) (neg φ) (substOK_var x _))) h2
  exact mp h3 h1

end Q

end FOL

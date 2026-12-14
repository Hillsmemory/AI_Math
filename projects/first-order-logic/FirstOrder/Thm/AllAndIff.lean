import FirstOrder.Basic
import FirstOrder.Derive.IffIntro
import FirstOrder.Thm.AllAndImpAndAll
import FirstOrder.Thm.AndAllImpAllAnd
import FirstOrder.Q.NoSide

set_option linter.unusedSimpArgs false

/-!
# 全称与合取可交换

**命题**：`⊢ ∀x(φ∧ψ) ↔ (∀x φ ∧ ∀x ψ)`。

**证明思路**：`IffIntro` 组合两个已证方向：`AllAndImpAndAll`（全称分配到两支）
与 `AndAllImpAllAnd`（两支合成全称），侧条件都取空假设集上的 `NoSide x`。
这里双向都成立，因此不需要「`x` 不在某个子公式中自由」这类限制。

**依赖**：`Thm.AllAndImpAndAll`、`Thm.AndAllImpAllAnd`、`Derive.IffIntro`、`Q.NoSide`。
-/

namespace FOL

open Formula

namespace Thm

open Derive

open Q

variable {Γ : List Formula}

/-- ⊢ ∀x(φ∧ψ) ↔ (∀x φ ∧ ∀x ψ) -/
def allAndIff (x : Nat) (φ ψ : Formula) :
    Derive ([] : List Formula) (iff (all x (and φ ψ)) (and (all x φ) (all x ψ))) :=
  iffIntro (allAndImpAndAll (Γ := []) x φ ψ (noSide x))
    (andAllImpAllAnd (Γ := []) x φ ψ (noSide x))

end Thm

end FOL

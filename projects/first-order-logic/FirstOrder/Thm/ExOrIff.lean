import FirstOrder.Basic
import FirstOrder.Derive.IffIntro
import FirstOrder.Thm.ExOrImpExOr
import FirstOrder.Thm.ExOrOfExOr
import FirstOrder.Q.NoSide

set_option linter.unusedSimpArgs false

/-!
# 析取与存在可交换

**命题**：`⊢ (∃xφ ∨ ∃xψ) ↔ ∃x(φ∨ψ)`。

**证明思路**：`IffIntro` 组合两个方向 `ExOrImpExOr` 与 `ExOrOfExOr`，
两个方向都只在空假设集上成立，侧条件用 `NoSide x` 满足。

**依赖**：`Derive.IffIntro`、`Thm.ExOrImpExOr`、`Thm.ExOrOfExOr`、`Q.NoSide`。
-/

namespace FOL

open Formula

namespace Thm

open Derive

open Q

variable {Γ : List Formula}

/-- ⊢ ∃x φ ∨ ∃x ψ ↔ ∃x(φ∨ψ) -/
def exOrIff (x : Nat) (φ ψ : Formula) :
    Derive ([] : List Formula) (iff (or (ex x φ) (ex x ψ)) (ex x (or φ ψ))) :=
  iffIntro (exOrImpExOr (Γ := []) x φ ψ (noSide x)) (exOrOfExOr (Γ := []) x φ ψ (noSide x))

end Thm

end FOL

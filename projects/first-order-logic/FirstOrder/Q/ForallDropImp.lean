import FirstOrder.Basic
import FirstOrder.Q.ForallDropSpec
import FirstOrder.Q.NoSide
import FirstOrder.Derive.Deduction

set_option linter.unusedSimpArgs false

/-!
# 量词消去（蕴含形式）

**命题**：`⊢ ∀x∀y φ → ∀x φ`（空假设集）。

**证明思路**：对 `ForallDropSpec` 用一次 `Deduction`，并用 `NoSide` 提供空假设集上的侧条件。

**依赖**：`Q.ForallDropSpec`、`Q.NoSide`、`Derive.Deduction`；只依赖 `Basic`（A4、`gen`）。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

/-- ⊢ ∀x∀y φ → ∀x φ -/
def forallDropImp (x y : Nat) (φ : Formula) :
    Derive ([] : List Formula) (imp (all x (all y φ)) (all x φ)) :=
  deduction _ (forallDropSpec (Γ := []) x y φ (noSide x))

end Q

end FOL

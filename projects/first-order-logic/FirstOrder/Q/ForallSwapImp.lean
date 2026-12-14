import FirstOrder.Basic
import FirstOrder.Q.ForallSwapSpec
import FirstOrder.Q.NoSide
import FirstOrder.Derive.Deduction

set_option linter.unusedSimpArgs false

/-!
# 量词换位（蕴含形式）

**命题**：`⊢ ∀x∀y φ → ∀y∀x φ`（空假设集）。

**证明思路**：对 `ForallSwapSpec` 用一次 `Deduction`，空假设集上的两个侧条件都由 `NoSide` 提供。

**依赖**：`Q.ForallSwapSpec`、`Q.NoSide`、`Derive.Deduction`；只依赖 `Basic`（A4、`gen`）。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

/-- ⊢ ∀x∀y φ → ∀y∀x φ -/
def forallSwapImp (x y : Nat) (φ : Formula) :
    Derive ([] : List Formula) (imp (all x (all y φ)) (all y (all x φ))) :=
  deduction _ (forallSwapSpec (Γ := []) x y φ (noSide x) (noSide y))

end Q

end FOL

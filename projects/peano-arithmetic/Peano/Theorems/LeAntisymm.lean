import Peano.Basic
import Peano.Theorems.AddAssoc
import Peano.Theorems.AddEqZero
import Peano.Theorems.AddLeftCancel
import Peano.Theorems.AddZero

/-!
# `≤` 的反对称性

若 `a + k = b`、`b + j = a`，则 `a + (k + j) = a`，用左消去律得 `k + j = 0`，
再由 `add_eq_zero` 得 `k = 0`，于是 `a + 0 = b` 即 `a = b`。

## 中文说明

**命题**：`a ≤ b → b ≤ a → a = b`。

**证明思路**：拆出差量 `k`（`a + k = b`）与 `j`（`b + j = a`）。用结合律得 `a + (k + j) = (a + k) + j = b + j = a = a + 0`，于是由左消去律 `add_left_cancel` 得 `k + j = 0`；再用 `add_eq_zero` 从「和为零」得出 `k = 0`；代回 `hk` 即 `a + 0 = b`，用 `add_zero` 得 `a = b`。这里 `add_eq_zero` 是把 `k + j = 0` 拆成 `k = 0` 的关键环节。

**依赖**：`Theorems.AddAssoc`、`Theorems.AddEqZero`、`Theorems.AddLeftCancel`、`Theorems.AddZero`。
-/

namespace PA
open N

theorem le_antisymm {a b : N} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  obtain ⟨k, hk⟩ := hab
  obtain ⟨j, hj⟩ := hba
  have h1 : a + (k + j) = a + N.zero := by
    rw [← add_assoc, hk, hj, add_zero]
  have h2 : k + j = N.zero := add_left_cancel a (k + j) N.zero h1
  have hk0 : k = N.zero := add_eq_zero k j h2
  rw [hk0, add_zero] at hk
  exact hk

end PA

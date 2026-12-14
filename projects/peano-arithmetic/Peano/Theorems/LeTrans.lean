import Peano.Basic
import Peano.Theorems.AddAssoc

/-!
# `≤` 的传递性

若 `a + k = b`、`b + j = c`，则 `a + (k + j) = c`。

## 中文说明

**命题**：`a ≤ b → b ≤ c → a ≤ c`。

**证明思路**：把两个前提按 `le` 的定义拆成差量 `k`（`a + k = b`）与 `j`（`b + j = c`），取 `a` 到 `c` 的差量为 `k + j`。由结合律 `add_assoc`，`a + (k + j) = (a + k) + j = b + j = c`，于是 `∃ k + j, …` 成立。差量可以直接相加，正是 `le` 定义为 `∃ k, a + k = b` 的好处。

**依赖**：`Theorems.AddAssoc`。
-/

namespace PA
open N

theorem le_trans {a b c : N} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  obtain ⟨k, hk⟩ := hab
  obtain ⟨j, hj⟩ := hbc
  exact ⟨k + j, by rw [← add_assoc, hk, hj]⟩

end PA

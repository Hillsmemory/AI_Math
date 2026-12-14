import Peano.Basic
import Peano.Theorems.AddEqZero

/-!
# 辅助引理 `¬ n < 0`

`n < 0` 即 `S(n) ≤ 0`，即存在 `k` 使 `S(n) + k = 0`，
由 `add_eq_zero` 得 `S(n) = 0`，与 `succ_ne_zero` 矛盾。

## 中文说明

**命题**：`¬ n < 0`。

**证明思路**：`n < 0` 按定义即 `S(n) ≤ 0`，拆出差量 `k` 使 `S(n) + k = 0`；用 `add_eq_zero` 从「和为零」得 `S(n) = 0`，与公理 `succ_ne_zero n` 矛盾。它是强归纳法基例（`m < 0` 不可能）的唯一依据。

**依赖**：`Theorems.AddEqZero`。
-/

namespace PA
open N

theorem not_lt_zero (n : N) : ¬ n < N.zero := by
  intro h
  obtain ⟨k, hk⟩ := h
  exact succ_ne_zero n (add_eq_zero (N.succ n) k hk)

end PA

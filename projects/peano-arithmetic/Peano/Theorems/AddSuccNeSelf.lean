import Peano.Basic
import Peano.Theorems.SuccAdd
import Peano.Theorems.ZeroAdd

/-!
# 辅助引理 `n + S(k) ≠ n`

对 `n` 归纳：`0 + S(k) = S(k) ≠ 0`；`S(n) + S(k) = S(n + S(k)) ≠ S(n)`
用公理 `succ_inj` 与归纳假设。

## 中文说明

**命题**：`n + S(k) ≠ n`，即加上一个正数不会得到自己。

**证明思路**：对 `n` 归纳。`n = 0` 时 `0 + S(k) = S(k)`（用 `zero_add`），而 `S(k) ≠ 0` 正是公理 `succ_ne_zero`；`n = S(n')` 时 `S(n') + S(k) = S(n' + S(k))`（用 `succ_add`），若它等于 `S(n')`，由公理 `succ_inj` 脱掉 `S` 得 `n' + S(k) = n'`，与归纳假设矛盾。它是 `<` 反自反性的直接来源。

**依赖**：`Theorems.SuccAdd`、`Theorems.ZeroAdd`。
-/

namespace PA
open N

theorem add_succ_ne_self (n k : N) : n + N.succ k ≠ n := by
  induction n with
  | zero =>
      intro h
      rw [zero_add] at h
      exact succ_ne_zero k h
  | succ n ih =>
      intro h
      rw [succ_add] at h
      exact ih (succ_inj h)

end PA

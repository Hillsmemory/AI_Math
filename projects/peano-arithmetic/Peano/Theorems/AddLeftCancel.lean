import Peano.Basic
import Peano.Theorems.SuccAdd
import Peano.Theorems.ZeroAdd

/-!
# 加法的左消去律 `a + b = a + c → b = c`

对 `a` 归纳：后继情形用 `succ_add` 与公理 `succ_inj`。

## 中文说明

**命题**：`a + b = a + c → b = c`（加法的左消去律）。

**证明思路**：对 `a` 归纳。`a = 0` 时用 `zero_add` 把假设两边都化简，得到 `b = c` 本身；`a = S(a')` 时用 `succ_add` 把假设化成 `S(a' + b) = S(a' + c)`，再用公理 `succ_inj` 脱掉外层 `S`，交给归纳假设 `ih`。这条消去律是 `le_antisymm` 证明中把 `a + (k + j) = a + 0` 化成 `k + j = 0` 的关键一步。

**依赖**：`Theorems.SuccAdd`、`Theorems.ZeroAdd`。
-/

namespace PA
open N

theorem add_left_cancel (a b c : N) (h : a + b = a + c) : b = c := by
  induction a with
  | zero =>
      rw [zero_add, zero_add] at h
      exact h
  | succ a ih =>
      have h1 : N.succ (a + b) = N.succ (a + c) := by
        rw [succ_add, succ_add] at h
        exact h
      exact ih (succ_inj h1)

end PA

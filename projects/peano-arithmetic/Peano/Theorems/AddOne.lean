import Peano.Basic
import Peano.Theorems.AddSucc
import Peano.Theorems.AddZero

/-!
# `n + 1 = S(n)`

`1 = S(0)`，于是 `n + S(0) = S(n + 0) = S(n)`。

## 中文说明

**命题**：`n + 1 = S(n)`，其中 `1` 就是 `N.one := S(0)`。

**证明思路**：把 `1` 展开为 `S(0)`，用 `add_succ` 得 `n + S(0) = S(n + 0)`，再用 `add_zero` 把 `n + 0` 化成 `n`，得到 `S(n)`。全程只是两次定义等式改写，不需要归纳，也不需要公理。

**依赖**：`Theorems.AddSucc`、`Theorems.AddZero`。
-/

namespace PA
open N

theorem add_one (n : N) : n + N.succ N.zero = N.succ n := by
  rw [add_succ, add_zero]

end PA

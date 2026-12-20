import Peano.Basic
import Peano.Theorems.AddSucc
import Peano.Theorems.AddZero
import Peano.Theorems.SuccAdd
import Peano.Theorems.ZeroAdd

/-!
# 加法交换律 `m + n = n + m`

对 `n` 归纳：零情形用 `add_zero` 与 `zero_add`，
后继情形用 `add_succ`、`succ_add` 与归纳假设。

## 中文说明

**命题**：`m + n = n + m`。

**证明思路**：对 `n` 归纳（`m` 固定为任意）。`n = 0` 时 `m + 0 = m` 用 `add_zero`、`0 + m = m` 用 `zero_add`，两边对上；`n = S(n')` 时左边 `m + S(n') = S(m + n')`（`add_succ`）、右边 `S(n') + m = S(n' + m)`（`succ_add`），再用归纳假设 `m + n' = n' + m` 把括号内两项交换。注意零情形必须同时用 `add_zero` 和 `zero_add`，因为定义只对第二个参数递归。

**依赖**：`Theorems.AddSucc`、`Theorems.AddZero`、`Theorems.SuccAdd`、`Theorems.ZeroAdd`。
-/

namespace PA
open N

theorem add_comm (m n : N) : m + n = n + m := by
  induction n with
  | zero => rw [add_zero, zero_add]
  | succ n ih => rw [add_succ, succ_add, ih]

end PA

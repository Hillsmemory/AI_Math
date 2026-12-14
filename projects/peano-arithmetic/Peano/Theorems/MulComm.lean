import Peano.Basic
import Peano.Theorems.MulSucc
import Peano.Theorems.MulZero
import Peano.Theorems.SuccMul
import Peano.Theorems.ZeroMul

/-!
# 乘法交换律 `m * n = n * m`

对 `n` 归纳：零情形用 `mul_zero` / `zero_mul`，
后继情形用 `mul_succ` / `succ_mul` 与归纳假设。

## 中文说明

**命题**：`m * n = n * m`。

**证明思路**：对 `n` 归纳（`m` 固定）。`n = 0` 时 `m * 0 = 0` 用 `mul_zero`、`0 * m = 0` 用 `zero_mul`；`n = S(n')` 时 `mul_succ` 给出 `m * S(n') = m * n' + m`，`succ_mul` 给出 `S(n') * m = n' * m + m`，再用归纳假设把 `m * n'` 换成 `n' * m`，两边即同形。注意这里两个展开方向必须分别用 `mul_succ` 与 `succ_mul`（后者本身要对 `n` 归纳才能证）。

**依赖**：`Theorems.MulSucc`、`Theorems.MulZero`、`Theorems.SuccMul`、`Theorems.ZeroMul`。
-/

namespace PA
open N

theorem mul_comm (m n : N) : m * n = n * m := by
  induction n with
  | zero => rw [mul_zero, zero_mul]
  | succ n ih => rw [mul_succ, succ_mul, ih]

end PA

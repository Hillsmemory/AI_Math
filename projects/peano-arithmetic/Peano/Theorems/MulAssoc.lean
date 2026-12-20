import Peano.Basic
import Peano.Theorems.MulAdd
import Peano.Theorems.MulSucc
import Peano.Theorems.MulZero

/-!
# 乘法结合律 `a * b * c = a * (b * c)`

对 `c` 归纳；后继情形用 `mul_succ` 把两边的 `* S(c)` 展开，
再用分配律 `mul_add` 与归纳假设。

## 中文说明

**命题**：`(a * b) * c = a * (b * c)`。

**证明思路**：对 `c` 归纳。`c = 0` 时三次 `mul_zero` 把两边都化成 `0`；`c = S(c')` 时用 `mul_succ` 分别展开左右两边：左边得 `a * b * c' + a * b`，右边得 `a * (b * c' + b)`；再用左分配律 `mul_add` 把右边拆成 `a * (b * c') + a * b`，此时两边首个加数正好是归纳假设 `(a * b) * c' = a * (b * c')`，改写即完成。归纳对象必须是 `c` 而不是 `a` 或 `b`，因为 `mul` 的定义递归在第二个参数上。

**依赖**：`Theorems.MulAdd`、`Theorems.MulSucc`、`Theorems.MulZero`。
-/

namespace PA
open N

theorem mul_assoc (a b c : N) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rw [mul_zero, mul_zero, mul_zero]
  | succ c ih => rw [mul_succ, mul_succ, mul_add a (b * c) b, ih]

end PA

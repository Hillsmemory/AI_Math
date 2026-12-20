import Peano.Basic
import Peano.Theorems.AddSucc
import Peano.Theorems.AddZero

/-!
# 加法结合律 `a + b + c = a + (b + c)`

对 `c` 归纳；后继情形把两个 `S` 都提到最外层后用归纳假设。

## 中文说明

**命题**：`(a + b) + c = a + (b + c)`。

**证明思路**：对 `c` 归纳。`c = 0` 时左右两边分别由两次 `add_zero` 化成 `a + b`；`c = S(c')` 时用三次 `add_succ` 把左边两处 `S` 与右边一处 `S` 全部提到最外层，使归纳假设 `a + b + c' = a + (b + c')` 处在一个 `S` 之下，改写后两边同形。结合律是加法唯一的「重新结合」许可，`le_trans`、`le_antisymm`、`succ_mul` 都依赖它。

**依赖**：`Theorems.AddSucc`、`Theorems.AddZero`。
-/

namespace PA
open N

theorem add_assoc (a b c : N) : a + b + c = a + (b + c) := by
  induction c with
  | zero => rw [add_zero, add_zero]
  | succ c ih => rw [add_succ, add_succ, add_succ, ih]

end PA

import Peano.Basic
import Peano.Theorems.MulSucc
import Peano.Theorems.ZeroAdd

/-!
# `0 * n = 0`

对 `n` 归纳；后继情形用 `mul_succ` 展开后归约到归纳假设。

## 中文说明

**命题**：`0 * n = 0`。

**证明思路**：对 `n` 归纳。`n = 0` 时是 `mul` 的基例，`rfl` 即可；`n = S(n')` 时用 `mul_succ` 展开成 `0 * n' + 0`，归纳假设把 `0 * n'` 化成 `0`，再用 `zero_add` 把 `0 + 0` 收成 `0`。这条不能靠 `rfl`，因为 `mul` 只对第二个参数递归，`0` 在第一个位置时只能靠归纳。

**依赖**：`Theorems.MulSucc`、`Theorems.ZeroAdd`。
-/

namespace PA
open N

theorem zero_mul (n : N) : N.zero * n = N.zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mul_succ, ih, zero_add]

end PA

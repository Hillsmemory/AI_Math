import Peano.Basic
import Peano.Theorems.AddAssoc
import Peano.Theorems.AddSucc
import Peano.Theorems.AddZero
import Peano.Theorems.MulSucc
import Peano.Theorems.MulZero

/-!
# 左分配律 `a * (b + c) = a * b + a * c`

对 `c` 归纳；后继情形用 `add_succ`、`mul_succ` 与结合律。

## 中文说明

**命题**：`a * (b + c) = a * b + a * c`（左分配律）。

**证明思路**：对 `c` 归纳。`c = 0` 时用 `add_zero` 把左边变成 `a * b`，用 `mul_zero` 与 `add_zero` 把右边变成 `a * b + 0 = a * b`；`c = S(c')` 时用 `add_succ` 把 `b + S(c')` 变成 `S(b + c')`，再用 `mul_succ` 在左右两边各展开出一个 `+ a`，最后用归纳假设与结合律 `add_assoc` 把三个加数对齐。这条把乘法与加法挂上钩，是乘法结合律的必需品。

**依赖**：`Theorems.AddAssoc`、`Theorems.AddSucc`、`Theorems.AddZero`、`Theorems.MulSucc`、`Theorems.MulZero`。
-/

namespace PA
open N

theorem mul_add (a b c : N) : a * (b + c) = a * b + a * c := by
  induction c with
  | zero => rw [add_zero, mul_zero, add_zero]
  | succ c ih => rw [add_succ, mul_succ, mul_succ, ih, add_assoc]

end PA

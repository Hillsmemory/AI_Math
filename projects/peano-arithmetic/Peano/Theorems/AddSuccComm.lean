import Peano.Basic
import Peano.Theorems.AddComm
import Peano.Theorems.AddSucc

/-!
# 辅助引理 `a + S(b) = b + S(a)`

把两个后继参数「错位」：用于 `succ_mul` 的归纳步。
证明：两边都归约到 `S(a + b)`，再用交换律。

## 中文说明

**命题**：`a + S(b) = b + S(a)`。

**证明思路**：两边都用 `add_succ` 展开：左边得 `S(a + b)`，右边得 `S(b + a)`，再用加法交换律 `add_comm a b` 交换括号内的加数即可。它的作用是把「错位」的两个后继参数对调，专门服务 `succ_mul` 归纳步中 `n' + S(m)` 改写为 `m + S(n')` 那一步。

**依赖**：`Theorems.AddComm`、`Theorems.AddSucc`。
-/

namespace PA
open N

theorem add_succ_comm (a b : N) : a + N.succ b = b + N.succ a := by
  rw [add_succ, add_succ, add_comm a b]

end PA

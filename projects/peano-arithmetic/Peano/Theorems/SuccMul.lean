import Peano.Basic
import Peano.Theorems.AddAssoc
import Peano.Theorems.AddSuccComm
import Peano.Theorems.MulSucc

/-!
# `S(m) * n = m * n + n`

对 `n` 归纳；后继情形把两边的「块」用结合律重新结合，
再用辅助引理 `add_succ_comm` 交换错位的后继。

## 中文说明

**命题**：`S(m) * n = m * n + n`。

**证明思路**：对 `n` 归纳。`n = 0` 时两边都是 `0`（`rfl`）；`n = S(n')` 时先用 `mul_succ` 把左边展开为 `S(m) * n' + S(m)`，用归纳假设换成 `(m * n' + n') + S(m)`，再用结合律 `add_assoc` 重新结合、用辅助引理 `add_succ_comm` 把错位的 `n' + S(m)` 换成 `m + S(n')`，最后再用一次 `mul_succ` 把 `m * n' + m` 折叠回 `m * S(n')`。整条证明就是一段 `calc` 链，两次结合律一正一逆。

**依赖**：`Theorems.AddAssoc`、`Theorems.AddSuccComm`、`Theorems.MulSucc`。
-/

namespace PA
open N

theorem succ_mul (m n : N) : N.succ m * n = m * n + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      calc N.succ m * N.succ n
          = N.succ m * n + N.succ m := mul_succ (N.succ m) n
        _ = (m * n + n) + N.succ m := by rw [ih]
        _ = m * n + (n + N.succ m) := add_assoc (m * n) n (N.succ m)
        _ = m * n + (m + N.succ n) := by rw [add_succ_comm n m]
        _ = (m * n + m) + N.succ n := (add_assoc (m * n) m (N.succ n)).symm
        _ = m * N.succ n + N.succ n := by rw [mul_succ m n]

end PA

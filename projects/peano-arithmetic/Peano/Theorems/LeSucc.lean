import Peano.Basic
import Peano.Theorems.AddSucc
import Peano.Theorems.AddZero

/-!
# `n ≤ S(n)`

取差量 `k = S(0) = 1`：`n + 1 = S(n)`。

## 中文说明

**命题**：`n ≤ S(n)`。

**证明思路**：取差量 `k = S(0) = 1`，只需证 `n + S(0) = S(n)`：用 `add_succ` 把左边变成 `S(n + 0)`，再用 `add_zero` 收成 `S(n)`。证明即一次构造加两次定义等式改写。

**依赖**：`Theorems.AddSucc`、`Theorems.AddZero`。
-/

namespace PA
open N

theorem le_succ (n : N) : n ≤ N.succ n := ⟨N.succ N.zero, by rw [add_succ, add_zero]⟩

end PA

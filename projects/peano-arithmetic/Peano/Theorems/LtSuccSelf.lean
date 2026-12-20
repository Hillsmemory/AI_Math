import Peano.Basic
import Peano.Theorems.LeRefl

/-!
# `n < S(n)`

`n < S(n)` 即 `S(n) ≤ S(n)`，是 `≤` 的反身性。

## 中文说明

**命题**：`n < S(n)`。

**证明思路**：按 `lt` 的定义，`n < S(n)` 就是 `S(n) ≤ S(n)`，取差量 `0` 即 `≤` 的反身性，因此证明直接是 `le_refl (S n)`。它说明后继严格大于原数，与 `lt_irrefl` 一起刻画了 `<` 的基本形状。

**依赖**：`Theorems.LeRefl`。
-/

namespace PA
open N

theorem lt_succ_self (n : N) : n < N.succ n := le_refl (N.succ n)

end PA

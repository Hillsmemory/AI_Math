import Peano.Basic
import Peano.Theorems.SuccLeSuccIff

/-!
# `m < S(n) ↔ m ≤ n`

按定义 `m < S(n)` 就是 `S(m) ≤ S(n)`，正是 `succ_le_succ_iff` 的左端。
这条等价是强归纳法归纳步的关键。

## 中文说明

**命题**：`m < S(n) ↔ m ≤ n`。

**证明思路**：按 `lt` 的定义 `m < b := S(m) ≤ b`，取 `b = S(n)` 得 `m < S(n)` 就是 `S(m) ≤ S(n)`，这正是 `succ_le_succ_iff m n` 的左端，所以整条定理只是一次定义展开（`exact succ_le_succ_iff m n`）。它是强归纳法归纳步把前提 `m < S(n')` 转成更好用的 `m ≤ n'` 的关键。

**依赖**：`Theorems.SuccLeSuccIff`。
-/

namespace PA
open N

theorem lt_succ_iff (m n : N) : m < N.succ n ↔ m ≤ n := succ_le_succ_iff m n

end PA

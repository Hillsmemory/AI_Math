import Peano.Basic
import Peano.Theorems.ZeroAdd

/-!
# 辅助引理 `0 ≤ n`

差量取 `k = n`：`0 + n = n`。

## 中文说明

**命题**：`0 ≤ n`。

**证明思路**：按 `le` 的定义取差量 `k = n`，需要证 `0 + n = n`，这正好是 `zero_add`；所以证明只是一个 `⟨n, zero_add n⟩` 构造。它是 `le_total` 两个分支的收尾手段。

**依赖**：`Theorems.ZeroAdd`。
-/

namespace PA
open N

theorem zero_le (n : N) : N.zero ≤ n := ⟨n, zero_add n⟩

end PA

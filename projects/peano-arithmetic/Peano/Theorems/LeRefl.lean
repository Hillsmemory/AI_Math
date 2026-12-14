import Peano.Basic
import Peano.Theorems.AddZero

/-!
# `a ≤ a`

反身性：取差量 `k = 0`。

## 中文说明

**命题**：`a ≤ a`。

**证明思路**：按 `le` 的定义，只需给出差量 `k = 0` 并证 `a + 0 = a`；后者正是 `add_zero`，所以证明就是一个 `⟨N.zero, add_zero a⟩` 构造，不需要归纳。

**依赖**：`Theorems.AddZero`。
-/

namespace PA
open N

theorem le_refl (a : N) : a ≤ a := ⟨N.zero, add_zero a⟩

end PA

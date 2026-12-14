import Peano.Basic

/-!
# `m + S(n) = S(m + n)`

`add` 在第二个参数上递归的定义等式。

## 中文说明

**命题**：`m + S(n) = S(m + n)`。

**证明思路**：这正是 `add` 对第二个参数的递归步，两边按定义就是同一个项，所以证明直接 `rfl`，不需要归纳，也不需要任何公理。它是后续几乎所有加法引理的改写工具（把 `S` 从加号右边提到外面）。

**依赖**：只依赖 `Basic/Nat` 的两条公理与 `add` 的递归定义（`import Peano.Basic`）。
-/

namespace PA
open N

theorem add_succ (m n : N) : m + N.succ n = N.succ (m + n) := rfl

end PA

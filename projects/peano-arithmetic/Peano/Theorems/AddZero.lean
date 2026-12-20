import Peano.Basic

/-!
# `n + 0 = n`

直接由 `add` 在第二个参数上的递归定义得到（定义等式，无需归纳）。

## 中文说明

**命题**：`n + 0 = n`。

**证明思路**：`add` 递归定义的基例，`add n zero` 按定义就等于 `n`，所以证明是 `rfl`。这里既不用归纳（归纳原理只用于第二个参数含 `succ` 的情形），也用不到 `succ_inj`、`succ_ne_zero`。

**依赖**：只依赖 `Basic/Nat` 的两条公理与 `add` 的递归定义（`import Peano.Basic`）。
-/

namespace PA
open N

theorem add_zero (n : N) : n + N.zero = n := rfl

end PA

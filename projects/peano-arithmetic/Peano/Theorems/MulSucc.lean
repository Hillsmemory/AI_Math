import Peano.Basic

/-!
# `m * S(n) = m * n + m`

`mul` 在第二个参数上递归的定义等式。

## 中文说明

**命题**：`m * S(n) = m * n + m`。

**证明思路**：`mul` 递归定义的递归步，两边按定义相等，故为 `rfl`。它把「乘以后继」展开成「乘以原数再加一次 `m`」，是乘法结合律、分配律、交换律证明中反复使用的展开规则。

**依赖**：只依赖 `Basic/Nat` 的两条公理与 `mul`（及 `add`）的递归定义（`import Peano.Basic`）。
-/

namespace PA
open N

theorem mul_succ (m n : N) : m * N.succ n = m * n + m := rfl

end PA

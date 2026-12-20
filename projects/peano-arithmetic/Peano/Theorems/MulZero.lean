import Peano.Basic

/-!
# `n * 0 = 0`

`mul` 在第二个参数上递归的定义等式。

## 中文说明

**命题**：`n * 0 = 0`。

**证明思路**：`mul` 递归定义的基例，`mul n zero` 按定义就是 `zero`，因此证明是 `rfl`。与 `add_zero` 对称：右零元由定义直接给出，而左零元 `0 * n = 0` 需要对 `n` 归纳（见 `Theorems/ZeroMul`）。

**依赖**：只依赖 `Basic/Nat` 的两条公理与 `mul` 的递归定义（`import Peano.Basic`）。
-/

namespace PA
open N

theorem mul_zero (n : N) : n * N.zero = N.zero := rfl

end PA

import Peano.Basic

/-!
# `0 + n = n`

对 `n` 归纳：零情形是定义等式，后继情形用归纳假设。

## 中文说明

**命题**：`0 + n = n`。

**证明思路**：对 `n` 归纳（即用 `N` 的归纳原理 `N.rec`）。`n = 0` 时是 `add` 的基例 `0 + 0 = 0`，`rfl` 即可；`n = S(n')` 时 `0 + S(n') = S(0 + n')`，把归纳假设 `0 + n' = n'` 用 `congrArg N.succ` 提到 `S` 外面即得 `S(n')`。这条不能靠 `rfl`，因为 `add` 只对第二个参数递归。

**依赖**：只依赖 `Basic/Nat` 的两条公理与 `add` 的递归定义（`import Peano.Basic`）。
-/

namespace PA
open N

theorem zero_add (n : N) : N.zero + n = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg N.succ ih

end PA

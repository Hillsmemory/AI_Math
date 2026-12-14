import Peano.Basic

/-!
# `S(m) + n = S(m + n)`

对 `n` 归纳：把「第一个参数是后继」拉到加法外面。

## 中文说明

**命题**：`S(m) + n = S(m + n)`。

**证明思路**：对 `n` 归纳。`n = 0` 时 `S(m) + 0 = S(m)`、`S(m + 0) = S(m)`，按定义成立（`rfl`）；`n = S(n')` 时两边分别是 `S(S(m) + n')` 与 `S(S(m + n'))`，用 `congrArg N.succ` 把归纳假设 `S(m) + n' = S(m + n')` 提到外层 `S` 里面即可。它与 `add_succ` 一起构成「`S` 可以从加法任一侧提出去」的两条规则。

**依赖**：只依赖 `Basic/Nat` 的两条公理与 `add` 的递归定义（`import Peano.Basic`）。
-/

namespace PA
open N

theorem succ_add (m n : N) : N.succ m + n = N.succ (m + n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg N.succ ih

end PA

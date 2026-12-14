import Peano.Basic
import Peano.Theorems.SuccAdd

/-!
# 辅助引理 `a + b = 0 → a = 0`

对 `a` 分类：`a = 0` 平凡；`a = S(a')` 时 `S(a' + b) = 0`，
与公理 `succ_ne_zero` 矛盾。

## 中文说明

**命题**：`a + b = 0 → a = 0`。

**证明思路**：对第一个参数 `a` 按构造子分情形（不是归纳，因为结论只关于 `a`）。`a = 0` 时目标就是 `rfl`；`a = S(a')` 时用 `succ_add` 把假设改写成 `S(a' + b) = 0`，与公理 `succ_ne_zero` 直接矛盾（`absurd`）。这条引理是「把和为零拆开」的工具，`le_antisymm`、`not_lt_zero` 都用它把差量为零的情形逼出矛盾或等式。

**依赖**：`Theorems.SuccAdd`。
-/

namespace PA
open N

theorem add_eq_zero (a b : N) (h : a + b = N.zero) : a = N.zero := by
  cases a with
  | zero => rfl
  | succ a =>
      have h' : N.succ (a + b) = N.zero := by
        rw [← succ_add]
        exact h
      exact absurd h' (succ_ne_zero (a + b))

end PA

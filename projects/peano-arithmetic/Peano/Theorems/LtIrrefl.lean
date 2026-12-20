import Peano.Basic
import Peano.Theorems.AddSucc
import Peano.Theorems.AddSuccNeSelf
import Peano.Theorems.SuccAdd

/-!
# `<` 的反自反性 `¬ n < n`

`n < n` 即 `S(n) ≤ n`，即存在 `k` 使 `S(n) + k = n`。
换成 `n + S(k) = S(n) + k = n`，与 `add_succ_ne_self` 矛盾。

## 中文说明

**命题**：`¬ n < n`。

**证明思路**：`n < n` 按定义即 `S(n) ≤ n`，拆出差量 `k` 使 `S(n) + k = n`。用 `succ_add` 把左边写成 `S(n + k)`，再用 `add_succ` 逆推成 `n + S(k) = n`，这与辅助引理 `add_succ_ne_self n k`（加上正数不等于自己）直接矛盾。

**依赖**：`Theorems.AddSucc`、`Theorems.AddSuccNeSelf`、`Theorems.SuccAdd`。
-/

namespace PA
open N

theorem lt_irrefl (n : N) : ¬ n < n := by
  intro h
  obtain ⟨k, hk⟩ := h
  exact add_succ_ne_self n k (by rw [add_succ, ← succ_add]; exact hk)

end PA

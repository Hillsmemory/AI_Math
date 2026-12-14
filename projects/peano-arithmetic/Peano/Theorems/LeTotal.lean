import Peano.Basic
import Peano.Theorems.SuccAdd
import Peano.Theorems.ZeroLe

/-!
# `≤` 的全序性 `m ≤ n ∨ n ≤ m`

对 `m` 归纳（`n` 保持一般）：
* `m = 0`：`0 ≤ n`；
* `m = S(m')`：对 `n` 分类。`n = 0` 时 `0 ≤ S(m')`；
  `n = S(n')` 时对归纳假设 `m' ≤ n' ∨ n' ≤ m'` 分类，
  两个方向都用同一个差量 `k`，把 `S` 提到加法外面即可。

## 中文说明

**命题**：`m ≤ n ∨ n ≤ m`（`≤` 是全序）。

**证明思路**：对 `m` 归纳，`generalizing n` 让 `n` 在归纳过程中保持一般（归纳假设对任意 `n` 都可用）。`m = 0` 时 `zero_le n` 直接给出 `0 ≤ n`；`m = S(m')` 时对 `n` 分类：`n = 0` 用 `zero_le (S m')`；`n = S(n')` 时对归纳假设 `m' ≤ n' ∨ n' ≤ m'` 分两支，两支都沿用同一个差量 `k`，只需用 `succ_add` 把 `S` 提到加法外面，方向自然保持。它是三岐定理 `trichotomy` 的第一块基石。

**依赖**：`Theorems.SuccAdd`、`Theorems.ZeroLe`。
-/

namespace PA
open N

theorem le_total (m n : N) : m ≤ n ∨ n ≤ m := by
  induction m generalizing n with
  | zero => exact Or.inl (zero_le n)
  | succ m ih =>
      cases n with
      | zero => exact Or.inr (zero_le (N.succ m))
      | succ n =>
          rcases ih n with h | h
          · obtain ⟨k, hk⟩ := h
            exact Or.inl ⟨k, by rw [succ_add, hk]⟩
          · obtain ⟨k, hk⟩ := h
            exact Or.inr ⟨k, by rw [succ_add, hk]⟩

end PA

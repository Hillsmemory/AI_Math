import Peano.Basic
import Peano.Theorems.AddSucc
import Peano.Theorems.AddZero
import Peano.Theorems.SuccAdd

/-!
# 辅助引理 `a ≤ b ↔ a = b ∨ S(a) ≤ b`

「`≤` 的离散步」：要么相等（差量为 `0`），要么严格小于（差量仍是后继）。

这是三岐定理与强归纳法的关键引理。

## 中文说明

**命题**：`a ≤ b ↔ a = b ∨ S(a) ≤ b`。

**证明思路**：正向把差量 `k` 分类：`k = 0` 时 `a + 0 = b` 即 `a = b`；`k = S(k')` 时 `a + S(k') = S(a + k')`（`add_succ` 提出 `S`，再逆用 `succ_add`），于是存在差量 `k'` 使 `S(a) + k' = b`，即 `S(a) ≤ b`。反向分两支：`a = b` 时取差量 `0`（`add_zero`）；`S(a) ≤ b` 时把差量 `k` 换成 `S(k)`，用 `add_succ` 与 `succ_add` 把 `a + S(k)` 与 `S(a) + k` 互化。这条「离散步」引理把 `≤` 拆成「相等」或「严格小于」，是三岐定理与强归纳法归纳步的核心。

**依赖**：`Theorems.AddSucc`、`Theorems.AddZero`、`Theorems.SuccAdd`。
-/

namespace PA
open N

theorem le_iff_eq_or_lt (a b : N) : a ≤ b ↔ a = b ∨ N.succ a ≤ b := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    cases k with
    | zero => exact Or.inl hk
    | succ k => exact Or.inr ⟨k, by rw [succ_add, ← add_succ]; exact hk⟩
  · intro h
    rcases h with h | h
    · rw [h]
      exact ⟨N.zero, add_zero b⟩
    · obtain ⟨k, hk⟩ := h
      exact ⟨N.succ k, by rw [add_succ, ← succ_add]; exact hk⟩

end PA

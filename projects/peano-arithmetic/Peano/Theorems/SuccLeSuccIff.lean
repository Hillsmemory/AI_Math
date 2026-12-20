import Peano.Basic
import Peano.Theorems.SuccAdd

/-!
# `S(m) ≤ S(n) ↔ m ≤ n`

存在性双向搬运：`S(m) + k = S(n) ⟺ S(m + k) = S(n) ⟺ m + k = n`
（最后一步用公理 `succ_inj`）。

## 中文说明

**命题**：`S(m) ≤ S(n) ↔ m ≤ n`。

**证明思路**：双向搬运同一个差量 `k`。正向：`S(m) + k = S(n)`，由 `succ_add` 即 `S(m + k) = S(n)`，再用公理 `succ_inj` 脱掉 `S` 得 `m + k = n`；反向：由 `m + k = n` 用 `succ_add` 得 `S(m) + k = S(m + k) = S(n)`。它说明「后继」在序关系上是严格单调的，并被 `lt_succ_iff` 直接复用。

**依赖**：`Theorems.SuccAdd`。
-/

namespace PA
open N

theorem succ_le_succ_iff (m n : N) : N.succ m ≤ N.succ n ↔ m ≤ n := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    exact ⟨k, succ_inj (by rw [← succ_add]; exact hk)⟩
  · intro h
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by rw [succ_add, hk]⟩

end PA

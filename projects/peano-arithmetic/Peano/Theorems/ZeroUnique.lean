import Peano.Basic

/-!
# 零的唯一性：除 `0` 外每个数都是某个数的后继

即 `n ≠ 0 → ∃ m, n = S(m)`。对 `n` 只有两个构造子，直接分类。

## 中文说明

**命题**：`n ≠ 0 → ∃ m, n = S(m)`，即除 `0` 外每个自然数都是某个数的后继。

**证明思路**：`N` 只有 `zero` 与 `succ` 两个构造子，直接对 `n` 做 `cases` 分类：`n = 0` 时与假设 `h` 矛盾（`absurd rfl h`）；`n = S(m)` 时取见证 `m` 即 `rfl`。这一步体现的是皮亚诺系统「`0` 与后继穷尽所有自然数」这一结构事实，也是把「某数是否为 0」拆成两种情形的标准工具——后继情形下才用得上 `succ_inj`、`succ_ne_zero` 这些公理。

**依赖**：只依赖 `Basic/Nat` 的归纳类型定义与两条公理（`import Peano.Basic`）。
-/

namespace PA
open N

theorem zero_unique (n : N) (h : n ≠ N.zero) : ∃ m, n = N.succ m := by
  cases n with
  | zero => exact absurd rfl h
  | succ m => exact ⟨m, rfl⟩

end PA

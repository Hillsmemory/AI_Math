import Peano.Basic

/-!
# 有限（普通）归纳法

皮亚诺第五公理：若 `P 0` 且 `P n → P (S n)`，则对所有 `n` 有 `P n`。
直接就是归纳类型 `N` 的结构递归子 `N.rec`（`induction` 用的也是它）。

## 中文说明

**命题**：若 `P 0` 成立且 `∀ n, P n → P (S n)`，则 `∀ n, P n`。

**证明思路**：对 `n` 归纳：`n = 0` 交给前提 `hz`；`n = S(n')` 用前提 `hs n' ih`。这里用到的归纳原理并不是额外公理，而正是归纳类型 `N` 自动生成的结构递归子 `N.rec`——即皮亚诺第五公理在 Lean 里的内建形式。本文件把它显式写成一条定理，方便在需要「把归纳法当函数用」的地方直接调用。

**依赖**：只依赖 `Basic/Nat` 中 `N` 的归纳类型定义（不涉及两条公理）。
-/

namespace PA
open N

theorem finite_induction (P : N → Prop) (hz : P N.zero)
    (hs : ∀ n, P n → P (N.succ n)) : ∀ n, P n := by
  intro n
  induction n with
  | zero => exact hz
  | succ n ih => exact hs n ih

end PA

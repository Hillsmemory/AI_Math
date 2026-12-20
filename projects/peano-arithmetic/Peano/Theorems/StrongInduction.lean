import Peano.Basic
import Peano.Theorems.LeIffEqOrLt
import Peano.Theorems.LtSuccIff
import Peano.Theorems.NotLtZero

/-!
# 强归纳法（良基归纳）

若对每个 `n`，只要所有 `m < n` 都满足 `P` 就能推出 `P n`，
则所有 `n` 都满足 `P`。

证明：用普通归纳法证明加强命题 `key n : ∀ m, m < n → P m`。
* `n = 0`：`m < 0` 不可能（`not_lt_zero`）；
* `n = S(n')`：`m < S(n')` 给出 `m ≤ n'`（`lt_succ_iff`），
  再用 `le_iff_eq_or_lt` 分成 `m = n'`（用 `h n' ih`）与 `m < n'`（用 `ih`）。

最后 `P n` 由 `key n` 与 `h` 得到。

## 中文说明

**命题**：若 `∀ n, (∀ m, m < n → P m) → P n`，则 `∀ n, P n`（强归纳，等价于良基归纳）。

**证明思路**：先用普通归纳（`N.rec`）证加强命题 `key n : ∀ m, m < n → P m`。`n = 0` 时 `m < 0` 不可能，直接由 `not_lt_zero` 导出矛盾；`n = S(n')` 时前提 `m < S(n')` 经 `lt_succ_iff` 化成 `m ≤ n'`，再用 `le_iff_eq_or_lt` 分成两支：`m = n'` 时目标化为 `P n'`，正好是 `h n' ih`（`ih` 就是 `∀ m, m < n' → P m`）；`m < n'` 时直接用 `ih m hlt`。最后对任意 `n` 用 `h n (key n)` 收尾。可见强归纳不是新公理，只是普通归纳的一个应用。

**依赖**：`Theorems.LeIffEqOrLt`、`Theorems.LtSuccIff`、`Theorems.NotLtZero`。
-/

namespace PA
open N

theorem strong_induction (P : N → Prop)
    (h : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  have key : ∀ n, ∀ m, m < n → P m := by
    intro n
    induction n with
    | zero =>
        intro m hm
        exact absurd hm (not_lt_zero m)
    | succ n ih =>
        intro m hm
        rcases (le_iff_eq_or_lt m n).1 ((lt_succ_iff m n).1 hm) with heq | hlt
        · rw [heq]
          exact h n ih
        · exact ih m hlt
  intro n
  exact h n (key n)

end PA

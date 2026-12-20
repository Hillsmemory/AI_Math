import Peano.Basic
import Peano.Theorems.LeIffEqOrLt
import Peano.Theorems.LeTotal

/-!
# 三岐定理 `a < b ∨ a = b ∨ b < a`

由 `le_total` 得到 `a ≤ b` 或 `b ≤ a`，
再用 `le_iff_eq_or_lt` 把每种情形拆成「相等」或「严格小于」。

## 中文说明

**命题**：`a < b ∨ a = b ∨ b < a`（三岐：任两数必然小、等、大之一）。

**证明思路**：先用 `le_total` 得到 `a ≤ b` 或 `b ≤ a`。若 `a ≤ b`，用 `le_iff_eq_or_lt` 把它拆成 `a = b`（放进第二支）或 `S(a) ≤ b` 即 `a < b`（放进第一支）；若 `b ≤ a`，同样拆成 `b = a`（用 `.symm` 换成 `a = b` 放进第二支）或 `b < a`（放进第三支）。三岐之所以成立，本质上依赖 `le` 的「离散步」：`≤` 只有「相等」与「差量为后继」两种可能。

**依赖**：`Theorems.LeIffEqOrLt`、`Theorems.LeTotal`。
-/

namespace PA
open N

theorem trichotomy (a b : N) : a < b ∨ a = b ∨ b < a := by
  rcases le_total a b with h | h
  · rcases (le_iff_eq_or_lt a b).1 h with heq | hlt
    · exact Or.inr (Or.inl heq)
    · exact Or.inl hlt
  · rcases (le_iff_eq_or_lt b a).1 h with heq | hlt
    · exact Or.inr (Or.inl heq.symm)
    · exact Or.inr (Or.inr hlt)

end PA

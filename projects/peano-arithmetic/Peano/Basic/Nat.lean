/-
# 皮亚诺自然数 `N`

只用 Lean 4 核心库（不 import Mathlib，也不使用内置的 `Nat`）。

* `N` 由 `zero`、`succ` 两个构造子定义，归纳原理就是编译器自动生成的
  结构递归子 `N.rec`（`induction n` 用的正是它），不是额外公理。
* 整个工程只有两条公理：
  - `succ_ne_zero`：零不是任何数的后继；
  - `succ_inj`：后继函数是单射。
* `DecidableEq`、`Repr` 由结构比较 / 结构打印自动派生（不引入公理）。
-/

/-!
## 中文说明

**内容**：归纳类型 `N`（只有 `zero`、`succ` 两个构造子）、两条显式公理 `succ_ne_zero` 与 `succ_inj`，以及缩写 `N.one := succ zero`；`DecidableEq`、`Repr` 由 `deriving` 自动派生。

**设计说明**：这是皮亚诺系统的语言部分。公理「零是自然数」「每个数都有后继」由两个构造子承担；公理「零不是任何数的后继」与「后继是单射」就是这里声明的两条 `axiom`；而归纳法公理无需声明——`N` 是归纳类型，编译器自动生成结构递归子 `N.rec`，`induction n` 用的正是它。刻意不用内置 `Nat`，是为了保证后面每个定理都只建立在以上基础上，没有隐藏的算术前提可用。

**依赖**：只依赖 Lean 4 核心库，不 import 本工程任何模块。
-/

namespace PA

/-- 皮亚诺自然数：`zero` 与后继 `succ` -/
inductive N : Type where
  | zero : N
  | succ : N → N
  deriving DecidableEq, Repr

namespace N

/-- 公理 1：零不是任何数的后继 -/
axiom succ_ne_zero : ∀ n : N, N.succ n ≠ N.zero

/-- 公理 2：后继函数是单射 -/
axiom succ_inj : ∀ {m n : N}, N.succ m = N.succ n → m = n

/-- `1 := S(0)` -/
def one : N := succ zero

end N

end PA

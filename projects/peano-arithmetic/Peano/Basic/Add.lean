import Peano.Basic.Nat

/-!
# 加法

`add a b` 对第二个参数做结构递归（即皮亚诺的加法递归定义）：

* `a + 0     = a`
* `a + S(b)  = S(a + b)`

由此 `Add N` 实例让 `+` 记号可用。

## 中文说明

**内容**：二元函数 `add : N → N → N`，两条递归方程 `add a zero = a`、`add a (succ b) = succ (add a b)`；并注册 `Add N` 实例，让 `+` 记号可用。

**设计说明**：这正是皮亚诺算术中加法的递归定义——只对**第二个**参数作结构递归：`a + 0 := a` 是基例，`a + S(b) := S(a + b)` 是递归步。因为递归发生在第二个参数上，任给两个自然数都能按后继的层数有限次展开算出结果，所以这是可计算的定义而非公理。也正因为只对第二个参数递归，`a + 0 = a` 可以直接 `rfl`，而 `0 + n = n` 必须对 `n` 归纳（见 `Theorems/ZeroAdd`）。

**依赖**：`Peano.Basic.Nat`（`N` 与两条公理）。
-/

namespace PA
open N

/-- 加法（对第二个参数递归） -/
def add : N → N → N
  | a, N.zero => a
  | a, N.succ b => N.succ (add a b)

instance : Add N := ⟨add⟩

end PA

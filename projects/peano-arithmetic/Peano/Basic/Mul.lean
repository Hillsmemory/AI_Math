import Peano.Basic.Add

/-!
# 乘法

`mul a b` 对第二个参数做结构递归：

* `a * 0     = 0`
* `a * S(b)  = a * b + a`

由此 `Mul N` 实例让 `*` 记号可用。

## 中文说明

**内容**：二元函数 `mul : N → N → N`，两条递归方程 `mul _ zero = zero`、`mul a (succ b) = mul a b + a`；并注册 `Mul N` 实例，让 `*` 记号可用。

**设计说明**：这是乘法的递归定义，同样对第二个参数作结构递归：`a * 0 := 0`、`a * S(b) := a * b + a`，即「乘法是加法的迭代」。递归步里用到了 `+`，所以本文件必须 import `Peano.Basic.Add` 才能拿到 `Add N` 实例。与 `add` 一样，因为递归在第二个参数上，`n * 0 = 0` 是定义等式，`0 * n = 0` 则要对 `n` 归纳（见 `Theorems/ZeroMul`）。

**依赖**：`Peano.Basic.Add`（`add` 与 `+` 记号），并间接依赖 `Peano.Basic.Nat`。
-/

namespace PA
open N

/-- 乘法（对第二个参数递归） -/
def mul : N → N → N
  | _, N.zero => N.zero
  | a, N.succ b => mul a b + a

instance : Mul N := ⟨mul⟩

end PA

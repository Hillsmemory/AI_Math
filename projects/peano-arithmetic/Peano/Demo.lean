import Peano.Basic
import Peano.Theorems.AddComm
import Peano.Theorems.MulComm
import Peano.Theorems.Trichotomy

/-!
# 演算示例（`#eval`）

这里只用于展示「`+`、`*` 真的能算」，`lake build` 会打印结果。
数用一元形式渲染：`0`、`s(0)`、`s(s(0))`……

为了写 `2 + 2` 这样的字面量，这里额外给出 `OfNat N 1..4` 实例
（只是 `N.one` 与其后继的缩写，不引入任何公理）。

## 中文说明

**内容**：一元渲染函数 `N.render`（输出 `0`、`s(0)`、`s(s(0))` …）、`OfNat N 0..4` 实例，以及若干 `#eval`（打印 `2 + 2`、`3 * 4`、`0 + 3`、`4 * 0` 和 `decide` 的等式判定）与 `example`（`rfl` 的定义计算、以及直接调用 `mul_comm`、`add_comm`、`trichotomy`）。

**设计说明**：`OfNat` 实例只是把字面量 `0`…`4` 展开成 `N.zero`、`N.one` 及其后继，不引入任何公理，纯粹为了能写 `2 + 2`。`#eval` 能算出结果，说明 `add`/`mul` 确实是可计算函数；`example ... := rfl` 说明定义等式层面的计算成立；`example ... := mul_comm 3 4` 说明抽象定理可以直接当作具体数字的计算来用。这一节不参与任何证明，只做「跑起来看看」的展示。

**依赖**：`Peano.Basic`（符号与递归定义）、`Peano.Theorems.AddComm`、`Peano.Theorems.MulComm`、`Peano.Theorems.Trichotomy`。
-/

namespace PA
open N

/-- 一元渲染：`0`、`s(0)`、`s(s(0))`…… -/
def N.render : N → String
  | N.zero => "0"
  | N.succ k => "s(" ++ N.render k ++ ")"

instance : OfNat N 0 := ⟨N.zero⟩
instance : OfNat N 1 := ⟨N.one⟩
instance : OfNat N 2 := ⟨N.succ N.one⟩
instance : OfNat N 3 := ⟨N.succ (N.succ N.one)⟩
instance : OfNat N 4 := ⟨N.succ (N.succ (N.succ N.one))⟩

-- 2 + 2：直接用派生的 `Repr` 打印构造子形式
#eval (2 + 2 : N)
-- 换成好读的一元写法
#eval N.render (2 + 2 : N)
#eval N.render (3 * 4 : N)
#eval N.render (0 + 3 : N)
#eval N.render (4 * 0 : N)

-- `decide` 用派生的 `DecidableEq` 做布尔检查
#eval decide ((2 : N) + 2 = 4)
#eval decide ((3 : N) + 1 = 2 + 2)
#eval decide ((3 : N) * 4 = 4 * 3)

-- 定义等式层面的检查（`rfl` 即按定义计算）
example : (2 + 2 : N) = 4 := rfl
example : (3 + 1 : N) = 4 := rfl

-- 已证明的定理也能直接当计算用
example : (3 * 4 : N) = 4 * 3 := mul_comm 3 4
example : (2 + 3 : N) = 3 + 2 := add_comm 2 3
example : (2 : N) < 3 ∨ (2 : N) = 3 ∨ (3 : N) < 2 := trichotomy 2 3

end PA

/-
# 皮亚诺算术（Peano Arithmetic）的 Lean 4 形式化

只依赖 Lean 4 核心库：不用 Mathlib，也不用内置的 `Nat`。

## 一、语言与公理（`Peano/Basic`）
* `N`：归纳类型，构造子只有 `zero` 与 `succ`；归纳原理就是自动生成的 `N.rec`
* 全工程只有两条公理：`succ_ne_zero`（零非后继）与 `succ_inj`（后继单射）
* `add`、`mul` 分别对第二个参数做结构递归，配 `Add N` / `Mul N` 实例
* `le a b := ∃ k, a + k = b`，`lt a b := le (succ a) b`，配 `LE N` / `LT N` 实例

## 二、定理（`Peano/Theorems`，**每个文件一条定理**）
* 加法：`add_zero`、`zero_add`、`add_succ`、`succ_add`、`add_comm`、`add_assoc`
* 乘法：`mul_zero`、`zero_mul`、`mul_succ`、`succ_mul`、`mul_comm`、`mul_assoc`、`mul_add`
* 序：`le_refl`、`le_succ`、`le_trans`、`le_antisymm`、`lt_irrefl`、`lt_succ_self`、
  `le_total`、`succ_le_succ_iff`、`lt_succ_iff`
* 任务清单：`zero_unique`（零的唯一性）、`trichotomy`（三岐定理）、`add_one`、
  `strong_induction`（强归纳）、`finite_induction`（有限归纳）
* 证明中额外用到的辅助引理：`add_eq_zero`、`add_left_cancel`、`add_succ_ne_self`、
  `add_succ_comm`、`zero_le`、`le_iff_eq_or_lt`、`not_lt_zero`

## 三、演示（`Peano/Demo.lean`）
若干 `#eval` 与 `example`，`lake build` 时会打印加乘法的计算结果。

全工程不含任何未完成的占位证明（0 个）。
-/

import Peano.Basic
import Peano.Demo
import Peano.Theorems.AddAssoc
import Peano.Theorems.AddComm
import Peano.Theorems.AddEqZero
import Peano.Theorems.AddLeftCancel
import Peano.Theorems.AddOne
import Peano.Theorems.AddSucc
import Peano.Theorems.AddSuccComm
import Peano.Theorems.AddSuccNeSelf
import Peano.Theorems.AddZero
import Peano.Theorems.FiniteInduction
import Peano.Theorems.LeAntisymm
import Peano.Theorems.LeIffEqOrLt
import Peano.Theorems.LeRefl
import Peano.Theorems.LeSucc
import Peano.Theorems.LeTotal
import Peano.Theorems.LeTrans
import Peano.Theorems.LtIrrefl
import Peano.Theorems.LtSuccIff
import Peano.Theorems.LtSuccSelf
import Peano.Theorems.MulAdd
import Peano.Theorems.MulAssoc
import Peano.Theorems.MulComm
import Peano.Theorems.MulSucc
import Peano.Theorems.MulZero
import Peano.Theorems.NotLtZero
import Peano.Theorems.StrongInduction
import Peano.Theorems.SuccAdd
import Peano.Theorems.SuccLeSuccIff
import Peano.Theorems.SuccMul
import Peano.Theorems.Trichotomy
import Peano.Theorems.ZeroAdd
import Peano.Theorems.ZeroLe
import Peano.Theorems.ZeroMul
import Peano.Theorems.ZeroUnique

/-!
# `Peano` 顶层汇总（中文说明）

## 中文说明

**内容**：整个工程的唯一根模块，不含任何声明，只是把 `Peano.Basic`、`Peano.Demo` 与 `Peano/Theorems` 下 34 个定理模块全部 import 一遍。

**设计说明**：`lake build` 默认构建库的根模块，因此这个 barrel 决定了「整个工程都会被检查」。把每条定理拆成一个文件、再由这里统一汇总，既保证单个证明的依赖关系一目了然（每个 `Theorems/*.lean` 的 import 就是它的全部前提），又保证 `lake build` 一次编译全部 34 条定理、0 个占位证明。依赖是单向的：`Basic/Nat` → `Basic/Add` → `Basic/Mul`/`Basic/Le` → `Theorems/*` → `Demo`，没有任何循环。

**依赖**：`Peano.Basic`、`Peano.Demo`，以及 `Peano.Theorems` 下的 AddAssoc、AddComm、AddEqZero、AddLeftCancel、AddOne、AddSucc、AddSuccComm、AddSuccNeSelf、AddZero、FiniteInduction、LeAntisymm、LeIffEqOrLt、LeRefl、LeSucc、LeTotal、LeTrans、LtIrrefl、LtSuccIff、LtSuccSelf、MulAdd、MulAssoc、MulComm、MulSucc、MulZero、NotLtZero、StrongInduction、SuccAdd、SuccLeSuccIff、SuccMul、Trichotomy、ZeroAdd、ZeroLe、ZeroMul、ZeroUnique。
-/

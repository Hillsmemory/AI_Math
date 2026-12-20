import Peano.Basic.Add
import Peano.Basic.Le
import Peano.Basic.Mul
import Peano.Basic.Nat

/-!
# `Peano/Basic` 汇总（barrel）

## 中文说明

**内容**：本文件没有任何声明，只做 import 汇总：`Peano.Basic.Nat`（`N`、两条公理、`N.one`）、`Peano.Basic.Add`（`add`、`Add N`）、`Peano.Basic.Le`（`le`、`lt`、`LE N`、`LT N`）、`Peano.Basic.Mul`（`mul`、`Mul N`）。

**设计说明**：把「语言与公理 + 三个递归定义」打包成单一入口，`Peano/Theorems/*` 与 `Peano/Demo` 只需 `import Peano.Basic` 就能拿到全部基础符号，不必关心它们分散在哪四个文件、依赖顺序如何。四个子模块自身有依赖链（`Nat` → `Add` → `Mul`/`Le`），由编译器按 import 顺序处理，本文件只负责暴露名字。

**依赖**：`Peano.Basic.Nat`、`Peano.Basic.Add`、`Peano.Basic.Le`、`Peano.Basic.Mul`。
-/

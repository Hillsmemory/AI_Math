import FirstOrder.Basic

set_option linter.unusedSimpArgs false

/-!
# 示例谓词 `Q`

**内容**：`Q t` 定义为原子公式 `atom 1 [t]`，即一元谓词 `Q` 作用于项 `t`，与 `Thm.P`（谓词编号 0）配对。

**设计说明**：本文件的声明没有文档注释，功能与 `Thm.P` 完全对称；
`ConcreteExample` 用它写出假设 `Q(y)` 与 `∀y(Q(y) → ∀z P(z))`。

**依赖**：只依赖 `Basic`。
-/

namespace FOL

open Formula

namespace Thm

open Derive

variable {Γ : List Formula}

def Q (t : Term) : Formula := atom 1 [t]

end Thm

end FOL

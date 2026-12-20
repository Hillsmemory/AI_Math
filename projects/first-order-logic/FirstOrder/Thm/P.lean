import FirstOrder.Basic

set_option linter.unusedSimpArgs false

/-!
# 示例谓词 `P`

**内容**：`P t` 定义为原子公式 `atom 0 [t]`，即一元谓词 `P` 作用于项 `t`。

**设计说明**：`ConcreteExample`、`ExAndConcrete` 等示范性文件需要一个具体谓词才能写出可读的公式；
用 `def` 而不是 `abbrev`，是为了让 `simp [P]` 在需要时展开它，同时保留 `P` 这个记号参与打印与匹配。

**依赖**：只依赖 `Basic`。
-/

namespace FOL

open Formula

namespace Thm

open Derive

variable {Γ : List Formula}

/-- 自由变元：P(x) = atom 0 [x]，Q(y) = atom 1 [y] -/
def P (t : Term) : Formula := atom 0 [t]

end Thm

end FOL

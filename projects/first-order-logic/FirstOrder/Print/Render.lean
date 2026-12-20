import FirstOrder.Basic
import FirstOrder.Print.AxName
import FirstOrder.Print.Fstr
import FirstOrder.Print.Indent

set_option linter.unusedSimpArgs false

/-!
# 证明树的渲染器

**内容**：`Derive.render` 对 `Derive Γ φ` 做结构递归，输出多行文本：
`hyp` 印成「假设 ⊢ φ」，`ax` 印成「公理[名字] ⊢ φ」，
`mp` 印成「MP ⊢ ψ」加上两棵缩进的子证明，`gen` 印成「Gen x=… ⊢ ∀x φ」加上一棵缩进的子证明。

**设计说明**：递归时结论 `φ` 直接取自类型下标，所以每行都能同时给出规则名与它证成的公式。
`gen` 的侧条件证明用 `_` 忽略——它参与构造但不参与展示。子证明统一经 `Print.indent` 右移一层，
于是树的父子关系在纯文本里就是缩进层次；这样 `#eval` 的输出可以直接当教学用的证明树看。

**依赖**：`Basic`（`Derive` 的四个构造子）、`Print.AxName`、`Print.Fstr`、`Print.Indent`。
-/

namespace FOL

open Formula

namespace Derive

/-- 把证明树渲染成缩进文本（规则名 + 结论） -/
def render {Γ : List Formula} : (d : Derive Γ φ) → String
  | .hyp _ => "假设 ⊢ " ++ Print.fstr φ
  | .ax a => "公理[" ++ axName a ++ "] ⊢ " ++ Print.fstr φ
  | .mp d1 d2 =>
      "MP ⊢ " ++ Print.fstr φ ++ "\n" ++ Print.indent (render d1) ++ "\n"
        ++ Print.indent (render d2)
  | .gen x _ d0 =>
      "Gen x=" ++ Print.varName x ++ " ⊢ " ++ Print.fstr φ ++ "\n"
        ++ Print.indent (render d0)

end Derive

end FOL

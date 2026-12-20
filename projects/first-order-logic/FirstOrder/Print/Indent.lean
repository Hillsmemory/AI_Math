import FirstOrder.Basic

set_option linter.unusedSimpArgs false

/-!
# 缩进工具

**内容**：`Print.indent` 把一个多行字符串的每一行前面加上四个空格。

**设计说明**：`Derive.render` 采用「先写规则名与结论，再把子证明整体缩进」的方式画出树形，
因此缩进是渲染器唯一的布局原语；抽成独立函数让 `Render` 只关心递归与拼接。
按 `splitOn "\n"` 再 `intercalate` 实现，空行也会得到四个空格，从而各层对齐不受影响。

**依赖**：只依赖 `Basic`（实际只用到 `String` 的分割与拼接）。
-/

namespace FOL

open Formula

namespace Print

/-- 每行加两个空格缩进 -/
def indent (s : String) : String :=
  String.intercalate "\n" ((s.splitOn "\n").map (fun l => "    " ++ l))

end Print

end FOL

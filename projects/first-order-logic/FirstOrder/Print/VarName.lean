import FirstOrder.Basic

set_option linter.unusedSimpArgs false

/-!
# 变元的显示名

**内容**：`Print.varName` 把 0–3 号变元分别印成 `x`、`y`、`z`、`w`，其余印成 `x<n>`。

**设计说明**：命名规则与 `Term.toStr` 完全一致，保证同一个变元在项和公式里看起来是同一个名字；
单独成文件是为了让 `Print.Fstr` 与 `Derive.render` 共用同一份映射，不各写一遍。

**依赖**：只依赖 `Basic`（实际只用到 `Nat` 与 `toString`）。
-/

namespace FOL

open Formula

namespace Print

/-- 变元的显示名 -/
def varName : Nat → String
  | 0 => "x"
  | 1 => "y"
  | 2 => "z"
  | 3 => "w"
  | n => "x" ++ toString n

end Print

end FOL

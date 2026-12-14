import FirstOrder.Basic
import FirstOrder.Print.VarName

set_option linter.unusedSimpArgs false

/-!
# 公式的显示形式

**内容**：`Print.fstr` 把 `Formula` 印成人读字符串：`⊥`、`P(t₁,…,tₙ)`（谓词编号 0–3 印成 `P Q R S`，其余印成 `P<n>`）、
等词 `atom 100 [s,t]` 印成 `s = t`，以及 `∃x φ`、`∀x φ`、`¬φ`、`φ ∧ ψ`、`φ ↔ ψ`、`φ ∨ ψ`、`φ → ψ`。

**设计说明**：语法里只有 `imp`、`falsum`、`all`，所以每条模式都是对派生联结词的「反展开」：
`¬φ` 是 `imp φ ⊥`，`∃x φ` 是 `imp (all x (imp φ ⊥)) ⊥`，`φ∨ψ` 是 `imp (¬φ) ψ`，`φ∧ψ` 是 `(φ → ¬ψ) → ⊥`。
因此匹配顺序必须由特殊到一般（`∃`、`∧`/`↔`、`¬`、`∨` 都排在最一般的 `→` 之前），否则会被 `imp` 分支先吞掉；
`∧` 与 `↔` 外形相同（都是两个蕴涵的否定），于是在同一分支里再比较两个前件是否恰好互为逆否来区分。
用 `partial` 是因为这是普通递归函数，它的终止性对编译器并不显然，且该函数只在 `#eval` 中使用。

**依赖**：`Basic`（`Formula` 的构造子）与 `Print.VarName`。
-/

namespace FOL

open Formula

namespace Print

/-- 公式的字符串形式（面向人阅读） -/
partial def fstr : Formula → String
  | .falsum => "⊥"
  | .atom 100 [s, t] => Term.toStr s ++ " = " ++ Term.toStr t
  | .atom p ts =>
      let name := match p with
        | 0 => "P" | 1 => "Q" | 2 => "R" | 3 => "S"
        | n => "P" ++ toString n
      if ts.isEmpty then name
      else name ++ "(" ++ String.intercalate "," (ts.map Term.toStr) ++ ")"
  | .imp (.all x (.imp α .falsum)) .falsum => "∃" ++ varName x ++ " " ++ fstr α
  | .imp (.imp α (.imp β .falsum)) .falsum =>
      match α, β with
      | .imp γ δ, .imp δ' γ' =>
          if (γ == γ') && (δ == δ') then "(" ++ fstr γ ++ " ↔ " ++ fstr δ ++ ")"
          else "(" ++ fstr α ++ " ∧ " ++ fstr β ++ ")"
      | _, _ => "(" ++ fstr α ++ " ∧ " ++ fstr β ++ ")"
  | .imp α .falsum => "¬" ++ fstr α
  | .all x α => "∀" ++ varName x ++ " " ++ fstr α
  | .imp (.imp α .falsum) β => "(" ++ fstr α ++ " ∨ " ++ fstr β ++ ")"
  | .imp α β => "(" ++ fstr α ++ " → " ++ fstr β ++ ")"

end Print

end FOL

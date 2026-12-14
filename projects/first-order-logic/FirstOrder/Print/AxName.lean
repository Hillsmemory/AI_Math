import FirstOrder.Basic

set_option linter.unusedSimpArgs false

/-!
# 公理的显示名

**内容**：`Derive.axName` 对 `Ax φ` 做模式匹配，给每个构造子返回一个中文标签，
如 `"A0 ⊥→φ"`、`"A3 逆否"`、`"A4 量词消去"`、`"Eq-替换"`。

**设计说明**：这是对 `Ax` 的依赖消去（返回 `String` 而不看下标 `φ`），因此类型下标统一写 `_`。
把「公理叫什么」与「树怎么排版」拆开，`Print.Render` 只需调用本函数，
以后想改措辞（或换成英文编号）不必碰渲染逻辑。

**依赖**：只依赖 `Basic`（`Ax` 的构造子表）。
-/

namespace FOL

open Formula

namespace Derive

/-- 公理名 -/
def axName : {φ : Formula} → Ax φ → String
  | _, .a0 _ => "A0 ⊥→φ"
  | _, .a1 _ _ => "A1 φ→ψ→φ"
  | _, .a2 _ _ _ => "A2"
  | _, .a3 _ _ => "A3 逆否"
  | _, .a4 _ _ _ _ => "A4 量词消去"
  | _, .a5 _ _ _ => "A5 ∀分配"
  | _, .a6 _ _ _ => "A6 ∀引入"
  | _, .eqRefl _ => "Eq-自反"
  | _, .eqSubst _ _ _ _ _ => "Eq-替换"

end Derive

end FOL

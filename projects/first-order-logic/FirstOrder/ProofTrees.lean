import FirstOrder.Basic
import FirstOrder.Q.ForallElim
import FirstOrder.Q.ForallSwapSpec
import FirstOrder.Q.NoSide
import FirstOrder.Q.ForallDropSpec
import FirstOrder.Thm.ConcreteExample
import FirstOrder.Thm.EqSymmImp
import FirstOrder.Print.Render


/-!
# 示例：把证明树打印出来

**内容**：用 `#eval` 调用 `Derive.render`，输出五棵具体证明树的缩进文本：
`∀x φ ⊢ φ`（`Q.forallElim` 的 A4 实例）、`∀x∀y φ ⊢ ∀y∀x φ`（`Q.forallSwapSpec`）、
`Thm.concreteExample`（`{Q(y), ∀y(Q(y)→∀zP(z))} ⊢ ∀x P(x)`）、`∀x∀y φ ⊢ ∀x φ`（`Q.forallDropSpec`）、
`x = y ⊢ y = x`（`Thm.eqSymmImp`）。`showTree` 只负责加分隔标题。

**设计说明**：这是对「`Derive` 是 `Type`」的直接检验：只有证明树是可计算对象，`#eval` 才可能在编译期把它的形状求出来，
`Prop` 值意义上的「证明」做不到这一点。各样例都显式传 `Γ := []` 或构造侧条件（`Q.noSide`、`Q.noSide 1`），
说明侧条件是证明项的一部分而不是可忽略的元语言附注。

**依赖**：`Basic`（经 `Q.ForallElim`、`Q.ForallSwapSpec`、`Q.ForallDropSpec`、`Q.NoSide` 取具体树）、
`Thm.ConcreteExample`、`Thm.EqSymmImp`、`Print.Render`。
-/

/-! ## 八、示例：打印若干证明树 -/

open FOL FOL.Print in
def showTree (name : String) (s : String) : IO Unit :=
  IO.println s!"\n===== {name} =====\n{s}"

open FOL FOL.Print FOL.Formula FOL.Derive in
#eval showTree "∀x φ ⊢ φ（A4 直接实例）"
  (Derive.render (Q.forallElim (Γ := []) 0 (atom 0 [Term.var 0])))

open FOL FOL.Print FOL.Formula FOL.Derive in
#eval showTree "∀x∀y φ ⊢ ∀y∀x φ（量词换位）"
  (Derive.render (Q.forallSwapSpec (Γ := []) 0 1 (atom 0 [Term.var 0, Term.var 1])
    (Q.noSide 0) (Q.noSide 1)))

open FOL FOL.Print FOL.Derive in
#eval showTree "{Q(y), ∀y(Q(y)→∀zP(z))} ⊢ ∀x P(x)"
  (Derive.render Thm.concreteExample)

open FOL FOL.Print FOL.Formula FOL.Derive in
#eval showTree "∀x∀y φ ⊢ ∀x φ（量词消去）"
  (Derive.render (Q.forallDropSpec (Γ := []) 0 1 (atom 0 [Term.var 0]) (Q.noSide 0)))

open FOL FOL.Print FOL.Derive in
#eval showTree "x = y ⊢ y = x（等词对称，A4/Eq 公理实例）"
  (Derive.render (Thm.eqSymmImp (Γ := []) 0 1))

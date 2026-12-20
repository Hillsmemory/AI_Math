import FirstOrder.Basic.Syntax

set_option linter.unusedSimpArgs false

/-!
# 逻辑公理模式 A0–A6 与等词公理

**内容**：归纳族 `Ax : Formula → Type`，九个构造子给出
A0 `⊥ → φ`、A1 `φ → ψ → φ`、A2 `(φ→ψ→χ) → (φ→ψ) → (φ→χ)`、A3 `(¬ψ→¬φ) → (φ→ψ)`、
A4 `∀x φ → φ[t/x]`（参数 `SubstOK x t φ`）、A5 `∀x(φ→ψ) → ∀xφ → ∀xψ`、A6 `φ → ∀xφ`（参数 `x ∉ φ.freeVars`）、
等词自反 `t = t` 与等词替换 `x = y → P(…x…) → P(…y…)`（仅对原子公式陈述）。

**设计说明**：`Ax` 的下标是它证成的公式，构造子同时携带所需的侧条件证据，
这样 `Derive.ax` 可以直接把公理塞进推演树，侧条件不会在传递中丢失。
A6 的侧条件不可省：若允许对含 `x` 自由出现的公式概括，`x = x ⊢ ∀x x = x` 这类错误推导就能成立；
它同时也是 `Derive.deduction` 在 `gen` 情形下唯一能用的公理（配合 A5）。
A4 只用 `SubstOK`（`t` 中除 `x` 外的变元都不被 `φ` 约束）而不做完整可替换性定义，
好处是所有公理实例的侧条件都能在定义处一眼验证，代价是换名要走 A6 与 `Thm.ForallRenameImp`。
等词替换只给原子情形，一般公式上的合同性（`Thm.EqCongrAtomImp` 是它的公理形式）留给 `Thm` 层按结构归纳。

**依赖**：`FirstOrder.Basic.Syntax`（项、公式、`substVar` 与 `SubstOK`）。
-/

namespace FOL

open Formula

/-- 逻辑公理模式。
* A0：⊥ → φ（爆炸原理）
* A1：φ → (ψ → φ)
* A2：(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))
* A3：(¬ψ → ¬φ) → (φ → ψ)（经典逆否）
* A4：∀x φ → φ[t/x]（带可替换性侧条件）
* A5：∀x (φ → ψ) → (∀x φ → ∀x ψ)
* A6：φ → ∀x φ（当 x 不是 φ 的自由变元） -/
inductive Ax : Formula → Type where
  | a0 (φ : Formula) : Ax (imp falsum φ)
  | a1 (φ ψ : Formula) : Ax (imp φ (imp ψ φ))
  | a2 (φ ψ χ : Formula) : Ax (imp (imp φ (imp ψ χ)) (imp (imp φ ψ) (imp φ χ)))
  | a3 (φ ψ : Formula) : Ax (imp (imp (neg ψ) (neg φ)) (imp φ ψ))
  | a4 (x : Nat) (t : Term) (φ : Formula) : SubstOK x t φ → Ax (imp (all x φ) (substVar x t φ))
  | a5 (x : Nat) (φ ψ : Formula) : Ax (imp (all x (imp φ ψ)) (imp (all x φ) (all x ψ)))
  | a6 (x : Nat) (φ : Formula) : x ∉ φ.freeVars → Ax (imp φ (all x φ))
  | eqRefl (t : Term) : Ax (eq t t)
  | eqSubst (p : Nat) (us vs : List Term) (x y : Nat) :
      Ax (imp (eq (Term.var x) (Term.var y))
            (imp (atom p (us ++ Term.var x :: vs)) (atom p (us ++ Term.var y :: vs))))

end FOL

import FirstOrder.Basic
import FirstOrder.Q.NotFree_all_self
import FirstOrder.Q.SideCons

set_option linter.unusedSimpArgs false

/-!
# 量词消去（保留外层全称）

**命题**：`∀x∀y φ :: Γ ⊢ ∀x φ`，其中要求 `x ∉ FV(Γ)`（供最后的概括使用）。

**证明思路**：两次 A4 得到 `φ`：先取 `t = var x` 从 `∀x∀yφ` 得 `∀yφ`，
再取 `t = var y` 得 `φ`，两次都用 `substVar_self` 化简实例；随后 `gen x` 概括回 `∀xφ`，
侧条件由 `notFree_all_self x (∀yφ)` 与 `sideCons` 拼出。因为 A4 里代入项都是变元本身，不需要任何换名。

**依赖**：`Q.NotFree_all_self`、`Q.SideCons`；只依赖 `Basic`（A4 与 `gen`）。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

/-- ∀x∀y φ ⊢ ∀x φ -/
def forallDropSpec (x y : Nat) (φ : Formula) (hx : ∀ ψ ∈ Γ, x ∉ ψ.freeVars) :
    Derive (all x (all y φ) :: Γ) (all x φ) := by
  let C : List Formula := all x (all y φ) :: Γ
  have h0 : Derive C (all x (all y φ)) := hyp (List.Mem.head Γ)
  have h1 : Derive C (all y φ) :=
    (substVar_self x (all y φ)) ▸
      mp (ax (Ax.a4 x (Term.var x) (all y φ) (substOK_var x _))) h0
  have h2 : Derive C φ :=
    (substVar_self y φ) ▸ mp (ax (Ax.a4 y (Term.var y) φ (substOK_var y _))) h1
  exact gen x (sideCons (notFree_all_self x (all y φ)) hx) h2

end Q

end FOL

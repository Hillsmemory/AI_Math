import FirstOrder.Basic
import FirstOrder.Q.NotFree_all_self
import FirstOrder.Q.NotFree_all_other
import FirstOrder.Q.SideCons

set_option linter.unusedSimpArgs false

/-!
# 量词换位

**命题**：`∀x∀y φ :: Γ ⊢ ∀y∀x φ`，要求 `x`、`y` 都不是 `Γ` 的自由变元。

**证明思路**：两次 A4 消去两个全称得到 `φ`，然后反方向概括：先 `gen x`（侧条件
`notFree_all_self x (∀yφ)`，即 `x ∉ FV(∀yφ)`），再 `gen y`（侧条件
`notFree_all_other (notFree_all_self y φ)` 给出 `y ∉ FV(∀xφ)`），两者都用 `sideCons` 并入假设 `∀x∀yφ`。
关键是两次概括的先后顺序与 A4 的消去顺序相反，因此不需要换名就能得到交换后的量词前缀。

**依赖**：`Q.NotFree_all_self`、`Q.NotFree_all_other`、`Q.SideCons`；只依赖 `Basic`（A4 与 `gen`）。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

/-- ∀x∀y φ ⊢ ∀y∀x φ -/
def forallSwapSpec (x y : Nat) (φ : Formula) (hx : ∀ ψ ∈ Γ, x ∉ ψ.freeVars)
    (hy : ∀ ψ ∈ Γ, y ∉ ψ.freeVars) :
    Derive (all x (all y φ) :: Γ) (all y (all x φ)) := by
  let C : List Formula := all x (all y φ) :: Γ
  have h0 : Derive C (all x (all y φ)) := hyp (List.Mem.head Γ)
  have h1 : Derive C (all y φ) :=
    (substVar_self x (all y φ)) ▸
      mp (ax (Ax.a4 x (Term.var x) (all y φ) (substOK_var x _))) h0
  have h2 : Derive C φ :=
    (substVar_self y φ) ▸ mp (ax (Ax.a4 y (Term.var y) φ (substOK_var y _))) h1
  have hxC : ∀ ψ ∈ C, x ∉ ψ.freeVars :=
    sideCons (notFree_all_self x (all y φ)) hx
  have hyC : ∀ ψ ∈ C, y ∉ ψ.freeVars :=
    sideCons (notFree_all_other (notFree_all_self y φ)) hy
  exact gen y hyC (gen x hxC h2)

end Q

end FOL

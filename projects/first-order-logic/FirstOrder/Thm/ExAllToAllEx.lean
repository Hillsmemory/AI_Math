import FirstOrder.Basic
import FirstOrder.Q.ForallElimImp
import FirstOrder.Q.ExistsIntroImp
import FirstOrder.Q.ExistsElimImp
import FirstOrder.Q.NotFree_all_self
import FirstOrder.Q.NotFree_all_other
import FirstOrder.Q.NotFree_ex_self
import FirstOrder.Derive.Syl

set_option linter.unusedSimpArgs false

/-!
# ∃∀ 推出 ∀∃

**命题**：若 `x ∉ FV(Γ)`、`y ∉ FV(Γ)`，则 `Γ ⊢ ∃x∀y φ → ∀y∃x φ`（反向不成立）。

**证明思路**：先用 `Syl` 把 `∀yφ → φ`（A4）与 `φ → ∃xφ` 接成 `∀yφ → ∃xφ`；
`gen y` 概括后用 A5 分配，再由 A6 把 `∀yφ` 提升为 `∀y∀yφ`（侧条件 `notFree_all_self y φ`），
`Syl` 收束为 `∀yφ → ∀y∃xφ`；再 `gen x` 概括，最后用 `ExistsElimImp` 消去 `∃x`——
那里要求 `x ∉ FV(∀y∃xφ)`，由 `notFree_all_other (notFree_ex_self x φ)` 提供。

**依赖**：`Q.ForallElimImp`、`Q.ExistsIntroImp`、`Q.ExistsElimImp`、`Q.NotFree_all_self`、`Q.NotFree_all_other`、`Q.NotFree_ex_self`、`Derive.Syl`；只依赖 `Basic`（A4–A6 与 `gen`）。
-/

namespace FOL

open Formula

namespace Thm

open Derive

open Q

variable {Γ : List Formula}

/-- ⊢ ∃x∀y φ → ∀y∃x φ -/
def exAllToAllEx (x y : Nat) (φ : Formula) (hx : ∀ χ ∈ Γ, x ∉ χ.freeVars)
    (hy : ∀ χ ∈ Γ, y ∉ χ.freeVars) :
    Derive Γ (imp (ex x (all y φ)) (all y (ex x φ))) :=
  let s1 : Derive Γ (imp (all y φ) (ex x φ)) :=
    syl (forallElimImp y φ) (existsIntroImp x φ)
  let g : Derive Γ (all y (imp (all y φ) (ex x φ))) := gen y hy s1
  let s2 : Derive Γ (imp (all y (all y φ)) (all y (ex x φ))) :=
    mp (ax (Ax.a5 y (all y φ) (ex x φ))) g
  let s3 : Derive Γ (imp (all y φ) (all y (all y φ))) :=
    ax (Ax.a6 y (all y φ) (notFree_all_self y φ))
  let s4 : Derive Γ (imp (all y φ) (all y (ex x φ))) := syl s3 s2
  let g2 : Derive Γ (all x (imp (all y φ) (all y (ex x φ)))) := gen x hx s4
  mp (existsElimImp x (all y φ) (all y (ex x φ))
        (notFree_all_other (notFree_ex_self x φ)) hx) g2

end Thm

end FOL

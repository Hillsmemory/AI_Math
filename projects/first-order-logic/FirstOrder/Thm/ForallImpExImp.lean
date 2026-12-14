import FirstOrder.Basic
import FirstOrder.Q.ForallMonoQuant
import FirstOrder.Derive.Contrapos
import FirstOrder.Derive.Syl

set_option linter.unusedSimpArgs false

/-!
# 全称蕴含推出存在蕴含

**命题**：若 `x ∉ FV(Γ)`，则 `Γ ⊢ ∀x(φ→ψ) → (∃xφ → ∃xψ)`。

**证明思路**：先用 `ForallMonoQuant` 把 `Contrapos` 给出的 `¬ψ → ¬φ` 提升为
`∀x(¬ψ→¬φ)`，再用 A5 分配到 `∀x¬ψ → ∀x¬φ`；
最后对整条蕴含作一次 `Contrapos`，得到 `¬∀x¬φ → ¬∀x¬ψ`，
按 `∃ = ¬∀¬` 的定义就是 `∃xφ → ∃xψ`。

**依赖**：`Q.ForallMonoQuant`、`Derive.Contrapos`、`Derive.Syl`；只依赖 `Basic`（A5 与 `gen`）。
-/

namespace FOL

open Formula

namespace Thm

open Derive

open Q

variable {Γ : List Formula}

/-- ⊢ ∀x(φ→ψ) → (∃x φ → ∃x ψ) -/
def forallImpExImp (x : Nat) (φ ψ : Formula) (hx : ∀ χ ∈ Γ, x ∉ χ.freeVars) :
    Derive Γ (imp (all x (imp φ ψ)) (imp (ex x φ) (ex x ψ))) :=
  let m : Derive Γ (imp (all x (imp φ ψ)) (all x (imp (neg ψ) (neg φ)))) :=
    forallMonoQuant (contrapos φ ψ) x hx
  let a : Derive Γ (imp (all x (imp (neg ψ) (neg φ)))
                          (imp (all x (neg ψ)) (all x (neg φ)))) :=
    ax (Ax.a5 x (neg ψ) (neg φ))
  let s1 := syl m a
  let s2 : Derive Γ (imp (imp (all x (neg ψ)) (all x (neg φ)))
                          (imp (neg (all x (neg φ))) (neg (all x (neg ψ))))) :=
    contrapos (all x (neg ψ)) (all x (neg φ))
  syl s1 s2

end Thm

end FOL

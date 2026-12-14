import FirstOrder.Basic
import FirstOrder.Q.SideCons
import FirstOrder.Q.NotFree_and
import FirstOrder.Q.NotFree_ex_self
import FirstOrder.Derive.AndLeft
import FirstOrder.Derive.AndRight
import FirstOrder.Q.ExistsIntroImp
import FirstOrder.Derive.Deduction
import FirstOrder.Derive.AndIntro
import FirstOrder.Q.ExistsElimImp

set_option linter.unusedSimpArgs false

/-!
# φ 与存在的合取转成存在的合取

**命题**：若 `x ∉ FV(φ)`（且 `x ∉ FV(Γ)`），则 `Γ ⊢ (φ ∧ ∃xψ) → ∃x(φ∧ψ)`。

**证明思路**：`Deduction` 后取出 `φ` 与 `∃xψ`；内层演绎给出 `φ → ψ → ∃x(φ∧ψ)`
（`AndIntro` 后接 `ExistsIntroImp`），再 `gen x` 概括为 `∀x(ψ → ∃x(φ∧ψ))`。
这里的侧条件要求 `φ` 与 `∃xψ` 都不含自由的 `x`，由 `notFree_and hxφ (notFree_ex_self x ψ)` 提供；
最后用 `ExistsElimImp x ψ (∃x(φ∧ψ))` 消去假设里的 `∃xψ`。

**依赖**：`Q.SideCons`、`Q.NotFree_and`、`Q.NotFree_ex_self`、`Derive.AndLeft`、`Derive.AndRight`、`Q.ExistsIntroImp`、`Derive.Deduction`、`Derive.AndIntro`、`Q.ExistsElimImp`。
-/

namespace FOL

open Formula

namespace Thm

open Derive

open Q

variable {Γ : List Formula}

/-- 若 x ∉ FV φ，则 ⊢ (φ ∧ ∃x ψ) → ∃x(φ∧ψ) -/
def andExImpExAnd (x : Nat) (φ ψ : Formula) (hxφ : x ∉ φ.freeVars)
    (hx : ∀ χ ∈ Γ, x ∉ χ.freeVars) :
    Derive Γ (imp (and φ (ex x ψ)) (ex x (and φ ψ))) := by
  apply deduction
  let C : List Formula := and φ (ex x ψ) :: Γ
  have hC : ∀ χ ∈ C, x ∉ χ.freeVars :=
    sideCons (notFree_and hxφ (notFree_ex_self x ψ)) hx
  have hφ : Derive C φ := andLeft (hyp (List.Mem.head Γ))
  have hψ : Derive C (ex x ψ) := andRight (hyp (List.Mem.head Γ))
  have step : Derive C (imp φ (imp ψ (ex x (and φ ψ)))) := by
    apply deduction
    apply deduction
    let D : List Formula := ψ :: φ :: C
    have ha : Derive D φ := hyp (by simp [D])
    have hb : Derive D ψ := hyp (by simp [D])
    exact mp (existsIntroImp x (and φ ψ)) (andIntro ha hb)
  have hgen : Derive C (all x (imp ψ (ex x (and φ ψ)))) := gen x hC (mp step hφ)
  exact mp (mp (existsElimImp x ψ (ex x (and φ ψ)) (notFree_ex_self x (and φ ψ)) hC) hgen) hψ

end Thm

end FOL

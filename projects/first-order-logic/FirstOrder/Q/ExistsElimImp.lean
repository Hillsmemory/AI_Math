import FirstOrder.Basic
import FirstOrder.Derive.Deduction
import FirstOrder.Derive.DnElim
import FirstOrder.Derive.Mt
import FirstOrder.Q.NotFree_neg
import FirstOrder.Q.NotFree_ex_self
import FirstOrder.Q.NotFree_all_self
import FirstOrder.Q.SideCons

set_option linter.unusedSimpArgs false

/-!
# 存在消去

**命题**：若 `x ∉ FV(ψ)`（且 `x ∉ FV(Γ)`），则 `Γ ⊢ ∀x(φ→ψ) → (∃x φ → ψ)`。

**证明思路**：两次 `Deduction` 后用 `DnElim` 把目标 `ψ` 换成证 `¬¬ψ`，
再 `Deduction` 一次，在假设 `¬ψ`、`∃xφ`、`∀x(φ→ψ)` 下证 `⊥`：
A4 得 `φ → ψ`，`Mt` 得 `¬φ`，把它 `gen x` 概括成 `∀x¬φ`；
`∃xφ` 正是 `¬∀x¬φ`，MP 得 `⊥`。
关键在于 `gen` 的侧条件：`¬ψ` 需要 `x ∉ FV(ψ)`，`∃xφ`、`∀x(φ→ψ)` 由 `notFree_ex_self`、`notFree_all_self`
保证，再用 `sideCons` 与 `hxΓ` 合并——这就是「特征变元不得在结论中自由出现」的机器实现。

**依赖**：`Derive.Deduction`、`Derive.DnElim`、`Derive.Mt`、`Q.NotFree_neg`、`Q.NotFree_ex_self`、`Q.NotFree_all_self`、`Q.SideCons`；只依赖 `Basic`（A4 与 `gen`）。
-/

namespace FOL

open Formula

namespace Q

open Derive

variable {Γ : List Formula}

/-- **存在消去**：若 `x ∉ FV(ψ)`，则 ⊢ ∀x(φ→ψ) → (∃x φ → ψ) -/
def existsElimImp (x : Nat) (φ ψ : Formula) (hxψ : x ∉ ψ.freeVars)
    (hxΓ : ∀ χ ∈ Γ, x ∉ χ.freeVars) :
    Derive Γ (imp (all x (imp φ ψ)) (imp (ex x φ) ψ)) := by
  apply deduction
  apply deduction
  refine mp (dnElim ψ) ?_
  apply deduction
  let C : List Formula := (neg ψ) :: (ex x φ) :: (all x (imp φ ψ)) :: Γ
  have h1 : Derive C (all x (imp φ ψ)) := hyp (by simp [C])
  have h2 : Derive C (ex x φ) := hyp (by simp [C])
  have h3 : Derive C (neg ψ) := hyp (by simp [C])
  have h4 : Derive C (neg φ) := by
    have hφψ : Derive C (imp φ ψ) := by
      have h : Derive C (substVar x (Term.var x) (imp φ ψ)) :=
        mp (ax (Ax.a4 x (Term.var x) (imp φ ψ) (substOK_var x _))) h1
      rwa [substVar_self x (imp φ ψ)] at h
    exact mt hφψ h3
  have hxC : ∀ χ ∈ C, x ∉ χ.freeVars :=
    sideCons (notFree_neg hxψ)
      (sideCons (notFree_ex_self x φ) (sideCons (notFree_all_self x (imp φ ψ)) hxΓ))
  exact mp h2 (gen x hxC h4)

end Q

end FOL

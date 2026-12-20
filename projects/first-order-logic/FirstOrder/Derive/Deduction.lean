import FirstOrder.Basic
import FirstOrder.Derive.Weaken
import FirstOrder.Derive.SelfImp
import FirstOrder.Derive.Syl

set_option linter.unusedSimpArgs false

/-!
# 演绎定理

**命题**：若 `φ :: Γ ⊢ ψ`，则 `Γ ⊢ φ → ψ`。这是本工程使用频率最高的元定理，
几乎所有「⊢ A → B」形式的引理都是先 `apply deduction` 把它转成「在假设 `A` 下证 `B`」再证。

**证明思路**：对推演树作结构递归，四种构造子分别处理：
* `hyp`：若 `ψ` 就是 `φ`，用 `SelfImp`；否则 `ψ ∈ Γ`，用 `Weaken` 弱化成 `φ → ψ`。
* `ax`：直接 `Weaken`，公理不依赖前提。
* `mp`：对两个子推演分别递归得到 `φ → (α → ψ)` 与 `φ → α`，
  用 A2 的实例 `(φ → α → ψ) → (φ → α) → (φ → ψ)` 接起来。
* `gen x`：对子推演递归得 `φ → α`，把它概括成 `∀x(φ → α)`（侧条件来自 `gen` 自带的 `hx`，用 `List.Mem.tail` 跳过新增的 `φ`），
  再用 A5 分配到 `∀xφ → ∀xα`；另一侧由 `hx φ (List.Mem.head Γ)` 得到 `x ∉ φ.freeVars`，
  用 A6 得 `φ → ∀xφ`；最后 `Syl` 把 `φ → ∀xφ` 与 `∀xφ → ∀xα` 串成目标。

**依赖**：`Derive.Weaken`、`Derive.SelfImp`、`Derive.Syl`；只依赖 `Basic`（公理 A0–A6）与 MP/Gen，本条用到 A2、A5、A6。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- **演绎定理**：若 `φ :: Γ ⊢ ψ`，则 `Γ ⊢ φ → ψ`。
证明是对证明树的递归（结构归纳），`gen` 情形用 A5 + A6。 -/
def deduction {φ : Formula} : (ψ : Formula) → Derive (φ :: Γ) ψ → Derive Γ (imp φ ψ)
  | ψ', .hyp h => by
      by_cases hh : ψ' = φ
      · rw [hh]; exact selfImp φ
      · have hin : ψ' ∈ Γ := by
          cases List.mem_cons.1 h with
          | inl heq => exact absurd heq hh
          | inr hin => exact hin
        exact weaken (hyp hin) φ
  | _, .ax a => weaken (ax a) φ
  | _, .mp d1 d2 => mp (mp (ax (Ax.a2 φ _ _)) (deduction _ d1)) (deduction _ d2)
  | _, .gen x hx d0 =>
      syl (ax (Ax.a6 x φ (hx φ (List.Mem.head Γ))))
          (mp (ax (Ax.a5 x φ _))
              (gen x (fun ψ hψ => hx ψ (List.Mem.tail φ hψ)) (deduction _ d0)))

end Derive

end FOL

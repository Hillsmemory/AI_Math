import FirstOrder.Basic
import FirstOrder.Q.ForallMonoQuant
import FirstOrder.Derive.DnIntro
import FirstOrder.Derive.DnElim
import FirstOrder.Q.NoSide
import FirstOrder.Derive.IffIntro
import FirstOrder.Derive.Contrapos

set_option linter.unusedSimpArgs false

/-!
# `¬∀` 与 `∃¬` 等价

**命题**：`⊢ ¬∀x φ ↔ ∃x ¬φ`。

**证明思路**：先用 `ForallMonoQuant` 把 `DnIntro φ` 与 `DnElim φ` 分别提升为
`∀xφ → ∀x¬¬φ` 与 `∀x¬¬φ → ∀xφ`；对这两条蕴含各作一次 `Contrapos`，
得到 `¬∀x¬¬φ → ¬∀xφ` 与 `¬∀xφ → ¬∀x¬¬φ`；
而 `¬∀x¬¬φ` 按定义正是 `∃x¬φ`。

**依赖**：`Q.ForallMonoQuant`、`Derive.DnIntro`、`Derive.DnElim`、`Q.NoSide`、`Derive.IffIntro`、`Derive.Contrapos`。
-/

namespace FOL

open Formula

namespace Thm

open Derive

open Q

variable {Γ : List Formula}

/-- ⊢ ¬∀x φ ↔ ∃x ¬φ -/
def notAllIffExNot (x : Nat) (φ : Formula) :
    Derive ([] : List Formula) (iff (neg (all x φ)) (ex x (neg φ))) := by
  have h1 : Derive ([] : List Formula) (imp (all x φ) (all x (neg (neg φ)))) :=
    forallMonoQuant (Γ := []) (dnIntro φ) x (noSide x)
  have h2 : Derive ([] : List Formula) (imp (all x (neg (neg φ))) (all x φ)) :=
    forallMonoQuant (Γ := []) (dnElim φ) x (noSide x)
  exact iffIntro
    (mp (contrapos (all x (neg (neg φ))) (all x φ)) h2)
    (mp (contrapos (all x φ) (all x (neg (neg φ)))) h1)

end Thm

end FOL

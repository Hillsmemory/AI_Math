import FirstOrder.Basic
import FirstOrder.Derive.IffIntro
import FirstOrder.Derive.DnElim
import FirstOrder.Derive.DnIntro

set_option linter.unusedSimpArgs false

/-!
# `¬∃` 与 `∀¬` 等价

**命题**：`⊢ ¬∃x φ ↔ ∀x ¬φ`。

**证明思路**：`∃xφ` 就是 `¬∀x¬φ`，所以左边是 `¬¬∀x¬φ`；
两个方向分别由 `DnElim`（`¬¬∀x¬φ → ∀x¬φ`）与 `DnIntro`（反向）直接给出，
既不需要公理实例也不需要侧条件。

**依赖**：`Derive.IffIntro`、`Derive.DnElim`、`Derive.DnIntro`。
-/

namespace FOL

open Formula

namespace Thm

open Derive

variable {Γ : List Formula}

/-- ⊢ ¬∃x φ ↔ ∀x ¬φ -/
def notExIffAllNot (x : Nat) (φ : Formula) :
    Derive ([] : List Formula) (iff (neg (ex x φ)) (all x (neg φ))) :=
  iffIntro (Derive.dnElim (all x (neg φ))) (Derive.dnIntro (all x (neg φ)))

end Thm

end FOL

import FirstOrder.Basic
import FirstOrder.Q.ExistsElimImp
import FirstOrder.Derive.SelfImp

set_option linter.unusedSimpArgs false

/-!
# 特征变元不自由时的存在消去

**命题**：若 `x ∉ FV(φ)`，则 `Γ ⊢ ∃xφ → φ`。

**证明思路**：`ExistsElimImp` 取 `ψ := φ`，于是只需提供 `∀x(φ→φ)`；
后者由 `gen x (SelfImp φ)` 给出，侧条件就是参数 `hxΓ`。一次 MP 即得 `∃xφ → φ`。
这条规则是后面把 `∃x` 从合取支、析取支上摘掉（`ExAndIff`、`ExAndConstIff`）的关键工具。

**依赖**：`Q.ExistsElimImp`、`Derive.SelfImp`；只依赖 `Basic`（A4、`gen`）。
-/

namespace FOL

open Formula

namespace Thm

open Derive

open Q

variable {Γ : List Formula}

/-- 若 x ∉ FV φ，则 ⊢ ∃x φ → φ -/
def exElimOfNotFree (x : Nat) (φ : Formula) (hxφ : x ∉ φ.freeVars)
    (hxΓ : ∀ χ ∈ Γ, x ∉ χ.freeVars) :
    Derive Γ (imp (ex x φ) φ) :=
  mp (existsElimImp x φ φ hxφ hxΓ) (gen x hxΓ (selfImp φ))

end Thm

end FOL

import FirstOrder.Basic

set_option linter.unusedSimpArgs false

/-!
# 公理即推演

**命题**：若 `φ` 是逻辑公理（`Ax φ`），则对任意 `Γ` 有 `Γ ⊢ φ`。

**证明思路**：直接套构造子 `Derive.ax`，不消耗任何前提。它是 `Derive.ax` 的同义包装，
让上层在 `Derive` 命名空间内书写时不必反复区分公理构造子与推演构造子。

**依赖**：只依赖 `Basic`（公理 A0–A6）与 MP/Gen。
-/

namespace FOL

open Formula

namespace Derive

variable {Γ : List Formula}

/-- 从公理得到推演 -/
def ofAx {φ : Formula} (a : Ax φ) : Derive Γ φ := ax a

end Derive

end FOL

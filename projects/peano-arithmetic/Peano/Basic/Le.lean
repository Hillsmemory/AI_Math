import Peano.Basic.Add

/-!
# 序

* `le a b := ∃ k, a + k = b`（存在差量 `k`）
* `lt a b := le (succ a) b`（严格小于即后继小于等于）

由此 `LE N` / `LT N` 实例让 `≤` / `<` 记号可用。

## 中文说明

**内容**：`le a b := ∃ k, a + k = b`；`lt a b := le (succ a) b`；注册 `LE N`、`LT N` 实例，让 `≤`、`<` 记号可用。

**设计说明**：皮亚诺算术的语言里只有 `0`、`succ`、`+`、`*`，没有原始的序关系，所以 `≤` 必须用加法定义：`a ≤ b` 当且仅当存在「差量」`k` 使 `a + k = b`。这样序关系完全归约到已定义的 `add` 上，不引入新公理。`a < b` 再定义为 `S(a) ≤ b`（严格小于 ≡ 后继不超过）。选择 `∃ k` 这种形式，是为了让后续证明可以 `obtain ⟨k, hk⟩` 直接拿到差量来操作。

**依赖**：`Peano.Basic.Add`（定义中用到 `+`）。
-/

namespace PA
open N

/-- `a ≤ b`：存在 `k` 使 `a + k = b` -/
def le (a b : N) : Prop := ∃ k, a + k = b

/-- `a < b`：`S(a) ≤ b` -/
def lt (a b : N) : Prop := le (N.succ a) b

instance : LE N := ⟨le⟩

instance : LT N := ⟨lt⟩

end PA

set_option linter.unusedSimpArgs false

/-!
# 一阶语言的语法

**内容**：项 `Term`（`var n` / `const c`）、公式 `Formula`（`atom p ts` / `falsum` / `imp` / `all`），
以及把常用联结词写成派生记号：`neg`、`and`、`or`、`iff`、`ex`，等词 `eq` 取谓词编号 100。
配套的计算函数包括 `Term.vars`、`Term.consts`、`Term.toStr`、`freeVars`、`boundVars`、`consts`、`subst`、`substVar`，
自由变元表上的辅助函数 `dropVar` 及其三条引理（`not_mem_dropVar` 等），
还有代入的良行为：`subst_congr`（函数外延相同则结果相同）、`subst_id`（恒等代入不动点）、`substVar_self`（`φ[x/x] = φ`），
以及 A4 的可替换性谓词 `SubstOK` 及其两个易判情形 `substOK_var`、`substOK_const`。

**设计说明**：原始语法只保留 `imp`、`falsum`、`all` 三个构造子，其余五个联结词全部用 `abbrev` 展开，
因此公理模式与推演规则只需覆盖极少的构造子，`∧ ∨ ↔ ∃` 的规则一律作为引理推出（见 `Derive`、`Q`、`Thm`）。
`all x φ` 的自由变元用 `dropVar x` 从 `φ.freeVars` 中删去，于是「`x` 不是 `φ` 的自由变元」就是命题 `x ∉ φ.freeVars`，
不需要另设判断；`dropVar` 的实现还顺带证明了删除后确实不再出现（`not_mem_dropVar`）。
公式代入刻意做成「同名变元不换」的形式：遇到 `all x φ` 时 `x` 保持为 `var x`，
一般代入的正确性交给 `SubstOK` 侧条件约束，从而避免在语法层引入 α-换名与捕获避免的计算。

**依赖**：只依赖 Lean 4 核心库（`List`、`Nat` 等），不 import Mathlib，也不 import 本工程其它模块。
-/

namespace FOL

/-- 项：变元 `var n` 与常元 `const c`。
（若需函数符号，可加构造子 `app : Nat → List Term → Term`，其余定义照搬。） -/
inductive Term where
  | var : Nat → Term
  | const : Nat → Term
  deriving DecidableEq, Repr

namespace Term

/-- 项中出现的变元 -/
def vars : Term → List Nat
  | var n => [n]
  | const _ => []

/-- 项中出现的常元 -/
def consts : Term → List Nat
  | var _ => []
  | const c => [c]

/-- 项的字符串形式 -/
def toStr : Term → String
  | .var 0 => "x"
  | .var 1 => "y"
  | .var 2 => "z"
  | .var 3 => "w"
  | .var n => "x" ++ toString n
  | .const c => "c" ++ toString c

/-- 项替换（代入函数 `σ`） -/
def subst (σ : Nat → Term) : Term → Term
  | var n => σ n
  | const c => const c

end Term

/-- 恒等代入 -/
def idsub : Nat → Term := fun n => Term.var n

theorem Term.subst_id (t : Term) : t.subst idsub = t := by
  cases t with
  | var n => rfl
  | const c => rfl

/-- 合式公式。
* `atom p ts`：`p` 为谓词符号编号、`ts` 为项列表（编号 100 保留给等词）
* `falsum`：常假 ⊥
* `imp φ ψ`：蕴含 φ → ψ
* `all x φ`：全称 ∀x φ -/
inductive Formula where
  | atom : Nat → List Term → Formula
  | falsum : Formula
  | imp : Formula → Formula → Formula
  | all : Nat → Formula → Formula
  deriving DecidableEq, Repr

namespace Formula

/-- 否定 ¬φ := φ → ⊥ -/
abbrev neg (φ : Formula) : Formula := imp φ falsum

/-- 合取 φ ∧ ψ := ¬(φ → ¬ψ) -/
abbrev and (φ ψ : Formula) : Formula := neg (imp φ (neg ψ))

/-- 析取 φ ∨ ψ := ¬φ → ψ -/
abbrev or (φ ψ : Formula) : Formula := imp (neg φ) ψ

/-- 双蕴涵 φ ↔ ψ := (φ → ψ) ∧ (ψ → φ) -/
abbrev iff (φ ψ : Formula) : Formula := and (imp φ ψ) (imp ψ φ)

/-- 存在 ∃x φ := ¬∀x ¬φ -/
abbrev ex (x : Nat) (φ : Formula) : Formula := neg (all x (neg φ))

/-- 等词 s = t（谓词编号 100 保留） -/
abbrev eq (s t : Term) : Formula := atom 100 [s, t]

/-- 从变元表中删除一个变元 -/
def dropVar (x : Nat) : List Nat → List Nat
  | [] => []
  | a :: l => if a = x then dropVar x l else a :: dropVar x l

theorem not_mem_dropVar (x : Nat) : (l : List Nat) → x ∉ dropVar x l
  | [] => by simp [dropVar]
  | a :: l => by
      simp only [dropVar]
      split
      · exact not_mem_dropVar x l
      · rename_i hne
        intro hmem
        rcases List.mem_cons.1 hmem with heq | hin
        · exact hne heq.symm
        · exact not_mem_dropVar x l hin

theorem mem_of_mem_dropVar (x : Nat) : (l : List Nat) → ∀ a, a ∈ dropVar x l → a ∈ l
  | [], _, h => by simp [dropVar] at h
  | b :: l, a, h => by
      simp only [dropVar] at h
      split at h
      · exact List.mem_cons_of_mem b (mem_of_mem_dropVar x l a h)
      · rcases List.mem_cons.1 h with rfl | hin
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem b (mem_of_mem_dropVar x l a hin)

theorem not_mem_dropVar_of_not_mem (b a : Nat) {l : List Nat} (h : a ∉ l) :
    a ∉ dropVar b l :=
  fun hc => h (mem_of_mem_dropVar b l a hc)

/-- 公式的自由变元 -/
def freeVars : Formula → List Nat
  | atom _ ts => (ts.map Term.vars).flatten
  | falsum => []
  | imp φ ψ => φ.freeVars ++ ψ.freeVars
  | all x φ => dropVar x φ.freeVars

/-- 公式中被量词约束的变元 -/
def boundVars : Formula → List Nat
  | atom _ _ => []
  | falsum => []
  | imp φ ψ => φ.boundVars ++ ψ.boundVars
  | all x φ => x :: φ.boundVars

/-- 公式中出现的常元 -/
def consts : Formula → List Nat
  | atom _ ts => (ts.map Term.consts).flatten
  | falsum => []
  | imp φ ψ => φ.consts ++ ψ.consts
  | all _ φ => φ.consts

/-- 代入：把变元 `n` 换成 `σ n`。
对 `all x φ`：`x` 保持不动（若需一般代入，须再用 `SubstOK` 之类的侧条件）。 -/
def subst (σ : Nat → Term) : Formula → Formula
  | atom p ts => atom p (ts.map (Term.subst σ))
  | falsum => falsum
  | imp φ ψ => imp (φ.subst σ) (ψ.subst σ)
  | all x φ => all x (φ.subst (fun n => if n = x then Term.var n else σ n))

/-- 单点代入 φ[t/x] -/
def substVar (x : Nat) (t : Term) (φ : Formula) : Formula :=
  φ.subst (fun n => if n = x then t else idsub n)

theorem Term.subst_congr (σ τ : Nat → Term) (h : ∀ n, σ n = τ n) :
    (t : Term) → t.subst σ = t.subst τ
  | .var n => h n
  | .const _ => rfl

theorem subst_congr (σ τ : Nat → Term) (h : ∀ n, σ n = τ n) :
    (φ : Formula) → φ.subst σ = φ.subst τ
  | atom p ts => by
      simp only [subst]
      congr 1
      exact List.map_congr_left (fun t _ => Term.subst_congr σ τ h t)
  | falsum => rfl
  | imp φ ψ => by
      simp only [subst]
      rw [subst_congr σ τ h φ, subst_congr σ τ h ψ]
  | all x φ => by
      simp only [subst]
      congr 1
      exact subst_congr _ _ (fun n => by by_cases hn : n = x <;> simp [hn, h]) φ

theorem subst_id : (φ : Formula) → φ.subst idsub = φ
  | atom p ts => by
      simp only [subst]
      congr 1
      have h : ts.map (Term.subst idsub) = ts.map id :=
        List.map_eq_map_iff.2 (fun t _ => Term.subst_id t)
      simpa using h
  | falsum => rfl
  | imp φ ψ => by simp [subst, subst_id φ, subst_id ψ]
  | all x φ => by
      simp only [subst]
      congr 1
      have hfun : (fun n => if n = x then Term.var n else idsub n) = idsub := by
        funext n
        by_cases hn : n = x <;> simp [hn, idsub]
      rw [hfun, subst_id φ]

/-- φ[var x / x] = φ：自己代入自己不动 -/
theorem substVar_self (x : Nat) (φ : Formula) : substVar x (Term.var x) φ = φ := by
  unfold substVar
  rw [subst_congr (fun n => if n = x then Term.var x else idsub n) idsub
        (fun n => by by_cases hn : n = x <;> simp [hn, idsub])]
  exact subst_id φ

end Formula

open Formula

/-- A4 的可替换性侧条件：项 `t` 中出现的每个变元（除 `x` 本身外）
都不被公式 `φ` 的量词约束。`var x` 与常元恒满足此条件。 -/
def SubstOK (x : Nat) (t : Term) (φ : Formula) : Prop :=
  ∀ z ∈ t.vars, z ≠ x → z ∉ φ.boundVars

theorem substOK_var (x : Nat) (φ : Formula) : SubstOK x (Term.var x) φ := by
  intro z hz hne
  simp [Term.vars] at hz
  exact absurd hz hne

theorem substOK_const (x c : Nat) (φ : Formula) : SubstOK x (Term.const c) φ := by
  intro z hz
  simp [Term.vars] at hz

end FOL

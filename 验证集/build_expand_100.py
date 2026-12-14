"""把自建验证集从 49 条扩充到 100 条（SimpleCore 72 + SimpleLogic 10 + SimpleArith 10 + SimpleSet 8）。

流程：
  1. 每条新增题目都带参考证明（本文件内保存，只用于验证，不写入 jsonl）；
  2. 按 benchmark 分组拼成一个检查文件，**一次编译**全部题目：
       SimpleCore           → lean <file>          （仅核心库，秒级）
       Simple{Logic,Arith,Set} → lake env lean <file>（需 Mathlib，较慢）
  3. 编译成功后把记录追加进对应 jsonl（已存在的 id 自动跳过），并打印各集条数。

用法：python build_expand_100.py
"""

import json
import os
import shutil
import subprocess

BASE = os.path.dirname(os.path.abspath(__file__))
WS = os.path.dirname(BASE)              # lean-playground
CORE_HEADER = "import Lean\n"
ML_HEADER = "import Mathlib\nimport Aesop\n"

# (id, tags, nl, formal_statement, proof)
CORE_NEW = [
    # ---------- 命题逻辑（20 题） ----------
    ("eval_core_imp_self", ["logic"], "证明：对任意命题 p，若 p 成立则 p 成立。",
     "theorem eval_core_imp_self (p : Prop) : p → p := by", "intro h\nexact h"),
    ("eval_core_and_into_imp", ["logic"],
     "证明：对任意命题 p、q、r，若 p 蕴含 q 且 p 蕴含 r，则由 p 可得 q 且 r。",
     "theorem eval_core_and_into_imp (p q r : Prop) : (p → q) → (p → r) → p → q ∧ r := by",
     "intro h1 h2 hp\nexact ⟨h1 hp, h2 hp⟩"),
    ("eval_core_iff_comm", ["logic"], "证明：对任意命题 p、q，p 当且仅当 q 与 q 当且仅当 p 等价。",
     "theorem eval_core_iff_comm (p q : Prop) : (p ↔ q) ↔ (q ↔ p) := by",
     "constructor\n· intro h; exact ⟨h.2, h.1⟩\n· intro h; exact ⟨h.2, h.1⟩"),
    ("eval_core_iff_mp", ["logic"], "证明：对任意命题 p、q，若 p 当且仅当 q，则 p 蕴含 q。",
     "theorem eval_core_iff_mp (p q : Prop) : (p ↔ q) → p → q := by",
     "intro h hp\nexact h.mp hp"),
    ("eval_core_and_left", ["logic"], "证明：对任意命题 p、q，若 p 且 q，则 p。",
     "theorem eval_core_and_left (p q : Prop) : p ∧ q → p := by", "intro h\nexact h.1"),
    ("eval_core_and_right", ["logic"], "证明：对任意命题 p、q，若 p 且 q，则 q。",
     "theorem eval_core_and_right (p q : Prop) : p ∧ q → q := by", "intro h\nexact h.2"),
    ("eval_core_or_intro_left", ["logic"], "证明：对任意命题 p、q，若 p 成立，则 p 或 q 成立。",
     "theorem eval_core_or_intro_left (p q : Prop) : p → p ∨ q := by", "intro hp\nexact Or.inl hp"),
    ("eval_core_or_intro_right", ["logic"], "证明：对任意命题 p、q，若 q 成立，则 p 或 q 成立。",
     "theorem eval_core_or_intro_right (p q : Prop) : q → p ∨ q := by", "intro hq\nexact Or.inr hq"),
    ("eval_core_not_not_intro", ["logic"], "证明：对任意命题 p，若 p 成立，则非 p 不成立。",
     "theorem eval_core_not_not_intro (p : Prop) : p → ¬¬p := by", "intro hp hn\nexact hn hp"),
    ("eval_core_curry", ["logic"], "证明：对任意命题 p、q、r，若 p 且 q 蕴含 r，则由 p、q 可得 r（柯里化）。",
     "theorem eval_core_curry (p q r : Prop) : (p ∧ q → r) → p → q → r := by",
     "intro h hp hq\nexact h ⟨hp, hq⟩"),
    ("eval_core_uncurry", ["logic"], "证明：对任意命题 p、q、r，若 p 蕴含 q 蕴含 r，则由 p 且 q 可得 r（去柯里化）。",
     "theorem eval_core_uncurry (p q r : Prop) : (p → q → r) → p ∧ q → r := by",
     "intro h hpq\nexact h hpq.1 hpq.2"),
    ("eval_core_not_imp", ["logic"], "证明：对任意命题 p、q，若 p 蕴含 q 不成立，则 p 成立且 q 不成立。",
     "theorem eval_core_not_imp (p q : Prop) : ¬(p → q) → p ∧ ¬q := by",
     "intro h\nconstructor\n· exact Classical.byContradiction (fun hnp => h (fun hp => absurd hp hnp))\n"
     "· intro hq; exact h (fun _ => hq)"),
    ("eval_core_and_swap", ["logic"], "证明：对任意命题 p、q，p 且 q 与 q 且 p 等价。",
     "theorem eval_core_and_swap (p q : Prop) : p ∧ q ↔ q ∧ p := by",
     "constructor\n· intro ⟨hp, hq⟩; exact ⟨hq, hp⟩\n· intro ⟨hq, hp⟩; exact ⟨hp, hq⟩"),
    ("eval_core_forall_elim", ["logic"], "证明：对任意性质 P，若所有自然数都满足 P，则 0 满足 P。",
     "theorem eval_core_forall_elim (P : Nat → Prop) : (∀ n, P n) → P 0 := by",
     "intro h\nexact h 0"),
    ("eval_core_forall_and", ["logic"],
     "证明：对任意性质 P、Q，若每个自然数同时满足 P 与 Q，则（所有数满足 P）且（所有数满足 Q）。",
     "theorem eval_core_forall_and (P Q : Nat → Prop) : (∀ n, P n ∧ Q n) → (∀ n, P n) ∧ (∀ n, Q n) := by",
     "intro h\nexact ⟨fun n => (h n).1, fun n => (h n).2⟩"),
    ("eval_core_forall_imp", ["logic"],
     "证明：对任意性质 P、Q，若每个自然数满足 P 蕴含 Q，且每个数满足 P，则每个数满足 Q。",
     "theorem eval_core_forall_imp (P Q : Nat → Prop) : (∀ n, P n → Q n) → (∀ n, P n) → ∀ n, Q n := by",
     "intro h1 h2 n\nexact h1 n (h2 n)"),
    ("eval_core_exists_and_const", ["logic"],
     "证明：对任意性质 P 与命题 q，若存在自然数满足 P 且 q 成立，则存在自然数同时满足 P 与 q。",
     "theorem eval_core_exists_and_const (P : Nat → Prop) (q : Prop) : (∃ n, P n) → q → ∃ n, P n ∧ q := by",
     "intro ⟨n, hn⟩ hq\nexact ⟨n, hn, hq⟩"),
    ("eval_core_not_exists", ["logic"],
     "证明：对任意性质 P，若每个自然数都不满足 P，则不存在满足 P 的自然数。",
     "theorem eval_core_not_exists (P : Nat → Prop) : (∀ n, ¬P n) → ¬∃ n, P n := by",
     "intro h ⟨n, hn⟩\nexact h n hn"),
    ("eval_core_exists_not_forall", ["logic"],
     "证明：对任意性质 P，若存在自然数不满足 P，则并非所有自然数都满足 P。",
     "theorem eval_core_exists_not_forall (P : Nat → Prop) : (∃ n, ¬P n) → ¬∀ n, P n := by",
     "intro ⟨n, hn⟩ h\nexact hn (h n)"),
    ("eval_core_exists_succ", ["logic"], "证明：对任意自然数 n，存在自然数 m 使 m = n + 1。",
     "theorem eval_core_exists_succ : ∀ n : Nat, ∃ m, m = n + 1 := by",
     "intro n\nexact ⟨n + 1, rfl⟩"),
    # ---------- 自然数算术（10 题，均可判定/定义性相等） ----------
    ("eval_core_nat_three_four", ["arith"], "证明：3 + 4 = 7。",
     "theorem eval_core_nat_three_four : (3 : Nat) + 4 = 7 := by", "decide"),
    ("eval_core_nat_seven_sub_two", ["arith"], "证明：7 - 2 = 5（自然数减法）。",
     "theorem eval_core_nat_seven_sub_two : (7 : Nat) - 2 = 5 := by", "decide"),
    ("eval_core_nat_five_mul_four", ["arith"], "证明：5 × 4 = 20。",
     "theorem eval_core_nat_five_mul_four : (5 : Nat) * 4 = 20 := by", "decide"),
    ("eval_core_nat_two_pow_ten", ["arith"], "证明：2 的 10 次方等于 1024。",
     "theorem eval_core_nat_two_pow_ten : (2 : Nat) ^ 10 = 1024 := by", "decide"),
    ("eval_core_nat_hundred_sub_fifty", ["arith"], "证明：100 - (30 + 20) = 50。",
     "theorem eval_core_nat_hundred_sub_fifty : (100 : Nat) - (30 + 20) = 50 := by", "decide"),
    ("eval_core_nat_six_mul_seven", ["arith"], "证明：6 × 7 = 42。",
     "theorem eval_core_nat_six_mul_seven : (6 : Nat) * 7 = 42 := by", "decide"),
    ("eval_core_nat_twelve_mod_five", ["arith"], "证明：12 除以 5 的余数是 2。",
     "theorem eval_core_nat_twelve_mod_five : (12 : Nat) % 5 = 2 := by", "decide"),
    ("eval_core_nat_mul_zero", ["arith"], "证明：对任意自然数 a，a × 0 = 0。",
     "theorem eval_core_nat_mul_zero (a : Nat) : a * 0 = 0 := by", "simp"),
    ("eval_core_nat_mul_one", ["arith"], "证明：对任意自然数 a，a × 1 = a。",
     "theorem eval_core_nat_mul_one (a : Nat) : a * 1 = a := by", "simp"),
    ("eval_core_nat_succ_eq", ["arith"], "证明：对任意自然数 a，a 的后继等于 a + 1。",
     "theorem eval_core_nat_succ_eq (a : Nat) : Nat.succ a = a + 1 := by", "rfl"),
    # ---------- 列表 / 选项 / 基础数据类型（10 题） ----------
    ("eval_core_list_append_literal", ["list"], "证明：[1,2] 与 [3] 拼接得到 [1,2,3]。",
     "theorem eval_core_list_append_literal : [1, 2] ++ [3] = [(1 : Nat), 2, 3] := by", "rfl"),
    ("eval_core_list_reverse_literal", ["list"], "证明：[1,2,3] 反转得到 [3,2,1]。",
     "theorem eval_core_list_reverse_literal : ([1, 2, 3] : List Nat).reverse = [3, 2, 1] := by", "decide"),
    ("eval_core_list_length_literal", ["list"], "证明：[1,2,3] 的长度是 3。",
     "theorem eval_core_list_length_literal : ([1, 2, 3] : List Nat).length = 3 := by", "decide"),
    ("eval_core_list_map_literal", ["list"], "证明：对 [1,2,3] 每个元素加 1 得到 [2,3,4]。",
     "theorem eval_core_list_map_literal : ([1, 2, 3] : List Nat).map (· + 1) = [2, 3, 4] := by", "decide"),
    ("eval_core_list_mem_literal", ["list"], "证明：1 是列表 [1,2,3] 的元素。",
     "theorem eval_core_list_mem_literal : (1 : Nat) ∈ [1, 2, 3] := by", "decide"),
    ("eval_core_list_nil_length", ["list"], "证明：空列表的长度为 0。",
     "theorem eval_core_list_nil_length : ([] : List Nat).length = 0 := by", "rfl"),
    ("eval_core_list_cons_length", ["list"],
     "证明：对任意自然数 x 与列表 xs，x 与 xs 拼接成的列表长度等于 xs 长度加 1。",
     "theorem eval_core_list_cons_length (x : Nat) (xs : List Nat) : (x :: xs).length = xs.length + 1 := by",
     "rfl"),
    ("eval_core_option_map", ["list"], "证明：对 some x 做加 1 映射得到 some (x + 1)。",
     "theorem eval_core_option_map (x : Nat) : (some x).map (· + 1) = some (x + 1) := by", "rfl"),
    ("eval_core_string_length", ["list"], "证明：字符串 \"abc\" 的长度是 3。",
     'theorem eval_core_string_length : "abc".length = 3 := by', "decide"),
    ("eval_core_prod_fst", ["list"], "证明：对任意自然数 a、b，序对 (a, b) 的第一个分量是 a。",
     "theorem eval_core_prod_fst (a b : Nat) : (a, b).1 = a := by", "rfl"),
]

# 三个 Mathlib 集的新增题目：(id, nl, formal_statement, proof)
LOGIC_NEW = [
    ("eval_iff_self", "证明：对任意命题 p，p 当且仅当 p。",
     "theorem eval_iff_self (p : Prop) : p ↔ p := by", "tauto"),
    ("eval_or_assoc", "证明：对任意命题 p、q、r，(p 或 q) 或 r 与 p 或 (q 或 r) 等价。",
     "theorem eval_or_assoc (p q r : Prop) : (p ∨ q) ∨ r ↔ p ∨ (q ∨ r) := by", "tauto"),
    ("eval_imp_and", "证明：对任意命题 p、q、r，若 p 蕴含 q 且 p 蕴含 r，则由 p 可得 q 且 r。",
     "theorem eval_imp_and (p q r : Prop) : (p → q) → (p → r) → p → q ∧ r := by", "tauto"),
    ("eval_not_imp", "证明：对任意命题 p、q，p 蕴含 q 不成立 当且仅当 p 成立且 q 不成立。",
     "theorem eval_not_imp (p q : Prop) : ¬(p → q) ↔ p ∧ ¬q := by", "tauto"),
]

ARITH_NEW = [
    ("eval_nat_add_comm_ml", "证明：对任意自然数 m、n，有 m + n = n + m。",
     "theorem eval_nat_add_comm_ml (m n : Nat) : m + n = n + m := by", "omega"),
    ("eval_int_mul_comm", "证明：对任意整数 a、b，有 a × b = b × a。",
     "theorem eval_int_mul_comm (a b : Int) : a * b = b * a := by", "ring"),
    ("eval_real_sq_nonneg", "证明：对任意实数 x，有 x 的平方非负。",
     "theorem eval_real_sq_nonneg (x : ℝ) : 0 ≤ x ^ 2 := by", "positivity"),
    ("eval_int_abs_nonneg", "证明：对任意整数 x，x 的绝对值非负。",
     "theorem eval_int_abs_nonneg (x : Int) : 0 ≤ |x| := by", "positivity"),
]

SET_NEW = [
    ("eval_diff_empty", "证明：对任意有限集合 s，s 减去空集仍等于 s。",
     "theorem eval_diff_empty (s : Finset Nat) : s \\ ∅ = s := by", "simp"),
    ("eval_inter_subset_left", "证明：对任意有限集合 s、t，s 与 t 的交集是 s 的子集。",
     "theorem eval_inter_subset_left (s t : Finset Nat) : s ∩ t ⊆ s := by",
     "intro x hx\nsimp at hx\nexact hx.1"),
    ("eval_subset_union_left", "证明：对任意有限集合 s、t，s 是 s 与 t 的并集的子集。",
     "theorem eval_subset_union_left (s t : Finset Nat) : s ⊆ s ∪ t := by",
     "intro x hx\nsimp [hx]"),
]


def _lean_bin() -> str:
    p = shutil.which("lean") or shutil.which("lake")
    if p:
        return p
    cand = os.path.join(os.path.expanduser("~"), ".elan", "bin", "lean.exe")
    if os.path.exists(cand):
        return cand
    raise SystemExit("找不到 lean/lake，请把 %USERPROFILE%\\.elan\\bin 加入 PATH")


def _verify(name: str, header: str, items, use_lake: bool) -> bool:
    """把一组题目拼成一个文件编译，返回是否全部通过。"""
    def _indent(p: str) -> str:
        return "\n".join(("  " + ln) if ln.strip() else ln for ln in p.splitlines())

    body = header + "\n" + "\n\n".join(
        f"{stmt}\n{_indent(proof)}" for _, _, _, stmt, proof in items) + "\n"
    path = os.path.join(BASE, "_check_%s.lean" % name)
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(body)
    bin_ = _lean_bin()
    cmd = ["lake", "env", "lean", path] if use_lake else [bin_, path]
    print("  编译 %d 条 → %s ..." % (len(items), os.path.basename(path)))
    try:
        r = subprocess.run(cmd, cwd=WS, capture_output=True, text=True,
                           encoding="utf-8", errors="replace", timeout=2400)
    except subprocess.TimeoutExpired:
        print("  ✗ 超时")
        return False
    except FileNotFoundError:
        print("  ✗ 找不到命令：%s" % cmd[0])
        return False
    out = (r.stdout or "") + (r.stderr or "")
    if r.returncode == 0 and "error" not in out:
        print("  ✓ 全部通过")
        os.remove(path)
        return True
    print("  ✗ 编译失败：\n" + out[:4000])
    return False


def _append(fname: str, header: str, rows) -> int:
    """把新记录并入 jsonl（已存在的 id 跳过），返回新增条数。整文件重写，保证末尾有换行。"""
    path = os.path.join(BASE, fname)
    old = []
    if os.path.exists(path):
        with open(path, encoding="utf-8") as f:
            old = [json.loads(ln) for ln in f if ln.strip()]
    have = {r["id"] for r in old}
    fresh = [rec for rec in rows if rec["id"] not in have]
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        for rec in old + fresh:
            f.write(json.dumps(rec, ensure_ascii=False) + "\n")
    return len(fresh)


def main():
    ok = True

    core_rows = []
    for pid, tags, nl, stmt, _proof in CORE_NEW:
        core_rows.append({
            "id": pid, "benchmark": "SimpleCore", "split": "all", "nl": nl,
            "nl_proof": "", "nl_simplified": "", "formal_statement": stmt,
            "header": CORE_HEADER, "tags": tags,
            "source": "自建（Lean4 core，无需 Mathlib）", "file": "自建",
        })

    def ml_rows(items, bench):
        return [{"id": pid, "benchmark": bench, "split": "all", "nl": nl,
                 "formal_statement": stmt, "header": ML_HEADER}
                for pid, nl, stmt, _p in items]

    print("[1/4] SimpleCore")
    ok &= _verify("core", CORE_HEADER, CORE_NEW, use_lake=False)
    print("[2/4] SimpleLogic")
    ok &= _verify("logic", ML_HEADER, [(p, ["logic"], n, s, pr) for p, n, s, pr in LOGIC_NEW], use_lake=True)
    print("[3/4] SimpleArith")
    ok &= _verify("arith", ML_HEADER, [(p, ["arith"], n, s, pr) for p, n, s, pr in ARITH_NEW], use_lake=True)
    print("[4/4] SimpleSet")
    ok &= _verify("set", ML_HEADER, [(p, ["set"], n, s, pr) for p, n, s, pr in SET_NEW], use_lake=True)

    if not ok:
        raise SystemExit("有题目未通过编译，未写入 jsonl。")

    _append("simple_core.jsonl", CORE_HEADER, core_rows)
    _append("simple_logic.jsonl", ML_HEADER, ml_rows(LOGIC_NEW, "SimpleLogic"))
    _append("simple_arith.jsonl", ML_HEADER, ml_rows(ARITH_NEW, "SimpleArith"))
    _append("simple_set.jsonl", ML_HEADER, ml_rows(SET_NEW, "SimpleSet"))

    total = 0
    for f in ("simple_core.jsonl", "simple_logic.jsonl", "simple_arith.jsonl", "simple_set.jsonl"):
        with open(os.path.join(BASE, f), encoding="utf-8") as fh:
            n = sum(1 for ln in fh if ln.strip())
        total += n
        print("%-20s %4d 条" % (f, n))
    print("%-20s %4d 条" % ("自建验证集合计", total))


if __name__ == "__main__":
    main()

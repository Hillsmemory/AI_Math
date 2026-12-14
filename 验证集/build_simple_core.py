"""构建「验证集/simple_core.jsonl」：不依赖 Mathlib 的轻量评测集。

特点：
  - header 仅 `import Lean`，不加载 Mathlib / Aesop，编译速度极快；
  - 证明所需 tactic 全部来自 Lean4 core（intro/cases/constructor/exact/simp/omega/rfl 等）；
  - 覆盖命题逻辑（12 题）、自然数算术（14 题）、列表基础（6 题）三类；
  - 每条命题均已通过 `lake env lean` 实测编译（参考证明见仓库外 verify 脚本），
    判卷标准与主流程一致：编译通过且不含 sorry / admit。

用法：python build_simple_core.py

注意：本脚本只生成最初的 32 条。完整 72 条记录由 build_expand_100.py 维护，
      重新运行本脚本会把 simple_core.jsonl 覆盖回 32 条（新增题目的参考证明在 build_expand_100.py 里）。
"""

import json
import os

BASE = os.path.dirname(os.path.abspath(__file__))

HEADER = "import Lean\n"

# (id, tags, nl, formal_statement)
ITEMS = [
    # ---------- 命题逻辑 ----------
    ("eval_core_and_comm", ["logic"],
     "证明：对任意命题 p 和 q，若 p 且 q，则 q 且 p。",
     "theorem eval_core_and_comm (p q : Prop) : p ∧ q → q ∧ p := by"),
    ("eval_core_and_assoc", ["logic"],
     "证明：对任意命题 p、q、r，有 (p ∧ q) ∧ r 与 p ∧ (q ∧ r) 等价。",
     "theorem eval_core_and_assoc (p q r : Prop) : (p ∧ q) ∧ r ↔ p ∧ (q ∧ r) := by"),
    ("eval_core_or_comm", ["logic"],
     "证明：对任意命题 p 和 q，若 p 或 q，则 q 或 p。",
     "theorem eval_core_or_comm (p q : Prop) : p ∨ q → q ∨ p := by"),
    ("eval_core_not_or", ["logic"],
     "证明：对任意命题 p 和 q，若非(p 或 q)，则非 p 且非 q。",
     "theorem eval_core_not_or (p q : Prop) : ¬(p ∨ q) → ¬p ∧ ¬q := by"),
    ("eval_core_not_and", ["logic"],
     "证明：对任意命题 p 和 q，若非 p 或非 q，则非(p 且 q)。",
     "theorem eval_core_not_and (p q : Prop) : ¬p ∨ ¬q → ¬(p ∧ q) := by"),
    ("eval_core_contrapositive", ["logic"],
     "证明：对任意命题 p 和 q，若 p 蕴含 q，则非 q 蕴含非 p（逆否命题）。",
     "theorem eval_core_contrapositive (p q : Prop) : (p → q) → ¬q → ¬p := by"),
    ("eval_core_syllogism", ["logic"],
     "证明：对任意命题 p、q、r，若 p 蕴含 q 且 q 蕴含 r，则 p 蕴含 r（三段论）。",
     "theorem eval_core_syllogism (p q r : Prop) : (p → q) → (q → r) → p → r := by"),
    ("eval_core_and_or_distrib", ["logic"],
     "证明：对任意命题 p、q、r，若 p 且(q 或 r)，则(p 且 q)或(p 且 r)。",
     "theorem eval_core_and_or_distrib (p q r : Prop) : p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) := by"),
    ("eval_core_or_elim", ["logic"],
     "证明：对任意命题 p、q、r，若 p 或 q，且 p 蕴含 r、q 蕴含 r，则 r 成立（分情况讨论）。",
     "theorem eval_core_or_elim (p q r : Prop) : (p ∨ q) → (p → r) → (q → r) → r := by"),
    ("eval_core_not_not", ["logic"],
     "证明：对任意命题 p，若 p 成立，则非非 p 成立。",
     "theorem eval_core_not_not (p : Prop) : p → ¬¬p := by"),
    ("eval_core_dne", ["logic"],
     "证明：对任意命题 p，若非非 p，则 p 成立（双重否定消除，需经典逻辑）。",
     "theorem eval_core_dne (p : Prop) : ¬¬p → p := by"),
    ("eval_core_iff_refl", ["logic"],
     "证明：对任意命题 p，p 当且仅当 p。",
     "theorem eval_core_iff_refl (p : Prop) : p ↔ p := by"),
    # ---------- 自然数算术 ----------
    ("eval_core_nat_add_comm", ["arith"],
     "证明：对任意自然数 a、b，有 a + b = b + a。",
     "theorem eval_core_nat_add_comm (a b : Nat) : a + b = b + a := by"),
    ("eval_core_nat_add_assoc", ["arith"],
     "证明：对任意自然数 a、b、c，有 (a + b) + c = a + (b + c)。",
     "theorem eval_core_nat_add_assoc (a b c : Nat) : (a + b) + c = a + (b + c) := by"),
    ("eval_core_nat_add_zero", ["arith"],
     "证明：对任意自然数 a，有 a + 0 = a。",
     "theorem eval_core_nat_add_zero (a : Nat) : a + 0 = a := by"),
    ("eval_core_nat_zero_add", ["arith"],
     "证明：对任意自然数 a，有 0 + a = a。",
     "theorem eval_core_nat_zero_add (a : Nat) : 0 + a = a := by"),
    ("eval_core_nat_succ_add", ["arith"],
     "证明：对任意自然数 a、b，有 a + (b + 1) = (a + b) + 1。",
     "theorem eval_core_nat_succ_add (a b : Nat) : a + (b + 1) = (a + b) + 1 := by"),
    ("eval_core_one_plus_one", ["arith"],
     "证明：1 + 1 = 2。",
     "theorem eval_core_one_plus_one : (1 : Nat) + 1 = 2 := by"),
    ("eval_core_two_times_three", ["arith"],
     "证明：2 × 3 = 6。",
     "theorem eval_core_two_times_three : (2 : Nat) * 3 = 6 := by"),
    ("eval_core_nat_double", ["arith"],
     "证明：对任意自然数 a，有 2 × a = a + a。",
     "theorem eval_core_nat_double (a : Nat) : 2 * a = a + a := by"),
    ("eval_core_nat_le_trans", ["arith"],
     "证明：对任意自然数 a、b、c，若 a ≤ b 且 b ≤ c，则 a ≤ c（≤ 的传递性）。",
     "theorem eval_core_nat_le_trans (a b c : Nat) : a ≤ b → b ≤ c → a ≤ c := by"),
    ("eval_core_nat_lt_trans", ["arith"],
     "证明：对任意自然数 a、b、c，若 a < b 且 b < c，则 a < c（< 的传递性）。",
     "theorem eval_core_nat_lt_trans (a b c : Nat) : a < b → b < c → a < c := by"),
    ("eval_core_nat_lt_succ", ["arith"],
     "证明：对任意自然数 a、b，若 a + 1 ≤ b，则 a < b。",
     "theorem eval_core_nat_lt_succ (a b : Nat) : a + 1 ≤ b → a < b := by"),
    ("eval_core_nat_add_cancel", ["arith"],
     "证明：对任意自然数 a、b、c，若 a + b = a + c，则 b = c（加法消去律）。",
     "theorem eval_core_nat_add_cancel (a b c : Nat) : a + b = a + c → b = c := by"),
    ("eval_core_nat_even_add_two", ["arith"],
     "证明：对任意自然数 n，若 n 除以 2 余 0，则 n + 2 除以 2 也余 0（偶数加 2 仍是偶数）。",
     "theorem eval_core_nat_even_add_two (n : Nat) (h : n % 2 = 0) : (n + 2) % 2 = 0 := by"),
    ("eval_core_nat_odd_succ", ["arith"],
     "证明：对任意自然数 n，若 n 除以 2 余 0，则 n + 1 除以 2 余 1（偶数的后继是奇数）。",
     "theorem eval_core_nat_odd_succ (n : Nat) (h : n % 2 = 0) : (n + 1) % 2 = 1 := by"),
    # ---------- 列表基础 ----------
    ("eval_core_list_nil_append", ["list"],
     "证明：对任意列表 xs，空列表 [] 与 xs 拼接等于 xs。",
     "theorem eval_core_list_nil_append (xs : List Nat) : [] ++ xs = xs := by"),
    ("eval_core_list_append_nil", ["list"],
     "证明：对任意列表 xs，xs 与空列表 [] 拼接等于 xs。",
     "theorem eval_core_list_append_nil (xs : List Nat) : xs ++ [] = xs := by"),
    ("eval_core_list_append_assoc", ["list"],
     "证明：对任意列表 xs、ys、zs，(xs ++ ys) ++ zs = xs ++ (ys ++ zs)（拼接的结合律）。",
     "theorem eval_core_list_append_assoc (xs ys zs : List Nat) : (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by"),
    ("eval_core_list_length_append", ["list"],
     "证明：对任意列表 xs、ys，(xs ++ ys) 的长度等于 xs 的长度加 ys 的长度。",
     "theorem eval_core_list_length_append (xs ys : List Nat) : (xs ++ ys).length = xs.length + ys.length := by"),
    ("eval_core_list_map_id", ["list"],
     "证明：对任意列表 xs，用恒等函数 id 逐元素映射 xs 仍等于 xs。",
     "theorem eval_core_list_map_id (xs : List Nat) : xs.map id = xs := by"),
    ("eval_core_list_length_reverse", ["list"],
     "证明：对任意列表 xs，反转后的 xs 长度不变。",
     "theorem eval_core_list_length_reverse (xs : List Nat) : xs.reverse.length = xs.length := by"),
]


def main():
    path = os.path.join(BASE, "simple_core.jsonl")
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        for pid, tags, nl, stmt in ITEMS:
            rec = {
                "id": pid,
                "benchmark": "SimpleCore",
                "split": "all",
                "nl": nl,
                "nl_proof": "",
                "nl_simplified": "",
                "formal_statement": stmt,
                "header": HEADER,
                "tags": tags,
                "source": "自建（Lean4 core，无需 Mathlib）",
                "file": "自建",
            }
            f.write(json.dumps(rec, ensure_ascii=False) + "\n")
    print("simple_core.jsonl  %4d 条" % len(ITEMS))


if __name__ == "__main__":
    main()

"""构建 100 条标准验证集 Standard100（8 个领域，全部 Mathlib 基础题）。

流程：
  1. 每题在下方保存中文题干、Lean 陈述与参考证明（参考证明只用于验证，不写入 jsonl）；
  2. 按领域分成 8 组，每组拼成一个临时文件，用 `lake env lean` 一次编译；
  3. **全部 8 组都通过才写 standard100.jsonl**，任一题失败立即中止、不落盘。

用法：python build_standard100.py
"""

import json
import os
import re
import shutil
import subprocess

BASE = os.path.dirname(os.path.abspath(__file__))   # 验证集
WS = os.path.dirname(BASE)                          # lean-playground
HEADER = "import Mathlib\nimport Aesop\n"
BENCH = "Standard100"

# ---------------------------------------------------------------- 题目表
# (id, nl, formal_statement, proof)

ALG = [
    ("std_alg_01", "代数：对任意实数 a、b，有 (a+b)² = a² + 2ab + b²。",
     "theorem std_alg_01 (a b : ℝ) : (a + b)^2 = a^2 + 2*a*b + b^2 := by",
     "ring"),
    ("std_alg_02", "代数：任意实数的平方非负。",
     "theorem std_alg_02 (x : ℝ) : 0 ≤ x^2 := by",
     "positivity"),
    ("std_alg_03", "代数：实数绝对值的三角不等式 |a+b| ≤ |a| + |b|。",
     "theorem std_alg_03 (a b : ℝ) : |a + b| ≤ |a| + |b| := by",
     "exact abs_add_le a b"),
    ("std_alg_04", "代数：同分母分式可拆分为两个分式之和 (x+y)/a = x/a + y/a。",
     "theorem std_alg_04 (x y a : ℝ) : (x + y) / a = x / a + y / a := by",
     "exact add_div x y a"),
    ("std_alg_05", "代数：若 x 非负，则 x² 的算术平方根等于 x。",
     "theorem std_alg_05 (x : ℝ) (h : 0 ≤ x) : Real.sqrt (x^2) = x := by",
     "exact Real.sqrt_sq h"),
    ("std_alg_06", "代数：在自然数上同样有 (a+b)² = a² + 2ab + b²。",
     "theorem std_alg_06 (a b : Nat) : (a + b)^2 = a^2 + 2*a*b + b^2 := by",
     "ring"),
    ("std_alg_07", "代数：整数乘法对加法满足左分配律 a(b+c) = ab + ac。",
     "theorem std_alg_07 (a b c : Int) : a * (b + c) = a*b + a*c := by",
     "ring"),
    ("std_alg_08", "代数：有理数 x 的一半加一半等于 x 本身。",
     "theorem std_alg_08 (x : ℚ) : x/2 + x/2 = x := by",
     "ring"),
    ("std_alg_09", "代数：两边同乘非负数保持不等号（a ≤ b 且 0 ≤ c 时 ac ≤ bc）。",
     "theorem std_alg_09 (a b c : ℝ) (h : a ≤ b) (h2 : 0 ≤ c) : a * c ≤ b * c := by",
     "exact mul_le_mul_of_nonneg_right h h2"),
    ("std_alg_10", "代数：平方差公式 x² - y² = (x-y)(x+y)。",
     "theorem std_alg_10 (x y : ℝ) : x^2 - y^2 = (x-y)*(x+y) := by",
     "ring"),
    ("std_alg_11", "代数：立方差公式 a³ - b³ = (a-b)(a² + ab + b²)。",
     "theorem std_alg_11 (a b : ℝ) : a^3 - b^3 = (a-b)*(a^2 + a*b + b^2) := by",
     "ring"),
    ("std_alg_12", "代数：实数绝对值的乘法性质 |ab| = |a|·|b|。",
     "theorem std_alg_12 (a b : ℝ) : |a * b| = |a| * |b| := by",
     "exact abs_mul a b"),
    ("std_alg_13", "代数：差的绝对值与顺序无关 |a-b| = |b-a|。",
     "theorem std_alg_13 (a b : ℝ) : |a - b| = |b - a| := by",
     "exact abs_sub_comm a b"),
]

GEO = [
    ("std_geo_01", "几何：平面上两点距离对称，dist x y = dist y x。",
     "theorem std_geo_01 (x y : EuclideanSpace ℝ (Fin 2)) : dist x y = dist y x := by",
     "exact dist_comm x y"),
    ("std_geo_02", "几何：任意两点间的距离非负。",
     "theorem std_geo_02 (x y : EuclideanSpace ℝ (Fin 2)) : 0 ≤ dist x y := by",
     "exact dist_nonneg"),
    ("std_geo_03", "几何：点到自身的距离为零。",
     "theorem std_geo_03 (x : EuclideanSpace ℝ (Fin 2)) : dist x x = 0 := by",
     "exact dist_self x"),
    ("std_geo_04", "几何：欧氏距离满足三角不等式 dist x z ≤ dist x y + dist y z。",
     "theorem std_geo_04 (x y z : EuclideanSpace ℝ (Fin 2)) : "
     "dist x z ≤ dist x y + dist y z := by",
     "exact dist_triangle x y z"),
    ("std_geo_05", "几何：两点距离为零当且仅当两点重合。",
     "theorem std_geo_05 (x y : EuclideanSpace ℝ (Fin 2)) : dist x y = 0 ↔ x = y := by",
     "exact dist_eq_zero"),
    ("std_geo_06", "几何：线段的中点与其自身重合时即为该点，midpoint x x = x。",
     "theorem std_geo_06 (x : EuclideanSpace ℝ (Fin 2)) : midpoint ℝ x x = x := by",
     "exact midpoint_self ℝ x"),
    ("std_geo_07", "几何：线段中点的取法可交换，midpoint x y = midpoint y x。",
     "theorem std_geo_07 (x y : EuclideanSpace ℝ (Fin 2)) : "
     "midpoint ℝ x y = midpoint ℝ y x := by",
     "exact midpoint_comm x y"),
    ("std_geo_08", "几何：中点把线段平分，中点到端点的距离等于线段长的一半。",
     "theorem std_geo_08 (x y : EuclideanSpace ℝ (Fin 2)) : "
     "dist (midpoint ℝ x y) x = dist x y / 2 := by",
     "rw [dist_midpoint_left]\nnorm_num\nring"),
    ("std_geo_09", "几何：距离的三角不等式（左形式）dist x y ≤ dist z x + dist z y。",
     "theorem std_geo_09 (x y z : EuclideanSpace ℝ (Fin 2)) : "
     "dist x y ≤ dist z x + dist z y := by",
     "exact dist_triangle_left x y z"),
    ("std_geo_10", "几何：距离的三角不等式（右形式）dist x y ≤ dist x z + dist y z。",
     "theorem std_geo_10 (x y z : EuclideanSpace ℝ (Fin 2)) : "
     "dist x y ≤ dist x z + dist y z := by",
     "exact dist_triangle_right x y z"),
    ("std_geo_11", "几何：到同一点的两个距离之差不超过这两点间的距离。",
     "theorem std_geo_11 (x y z : EuclideanSpace ℝ (Fin 2)) : "
     "|dist x z - dist y z| ≤ dist x y := by",
     "exact abs_dist_sub_le x y z"),
    ("std_geo_12", "几何：以 y 为顶点、两条边分别指向 x 与 z 的夹角与端点交换无关。",
     "theorem std_geo_12 (x y z : EuclideanSpace ℝ (Fin 2)) : "
     "EuclideanGeometry.angle x y z = EuclideanGeometry.angle z y x := by",
     "exact EuclideanGeometry.angle_comm x y z"),
]

CALC = [
    ("std_calc_01", "微积分：常数函数的导数为零。",
     "theorem std_calc_01 (c x : ℝ) : deriv (fun _ : ℝ => c) x = 0 := by",
     "exact deriv_const x c"),
    ("std_calc_02", "微积分：恒等函数的导数为 1。",
     "theorem std_calc_02 (x : ℝ) : deriv (fun y : ℝ => y) x = 1 := by",
     "exact deriv_id x"),
    ("std_calc_03", "微积分：x² 在 x 处的导数为 2x。",
     "theorem std_calc_03 (x : ℝ) : deriv (fun y : ℝ => y^2) x = 2 * x := by",
     "simp"),
    ("std_calc_04", "微积分：函数 y·y 的导数为 2x（乘积法则的实例）。",
     "theorem std_calc_04 (x : ℝ) : deriv (fun y : ℝ => y * y) x = 2 * x := by",
     "simp\nring"),
    ("std_calc_05", "微积分：线性函数 3y 的导数处处为 3。",
     "theorem std_calc_05 (x : ℝ) : deriv (fun y : ℝ => 3 * y) x = 3 := by",
     "simp"),
    ("std_calc_06", "微积分：y + y 的导数为 2（导数的加法法则）。",
     "theorem std_calc_06 (x : ℝ) : deriv (fun y : ℝ => y + y) x = 2 := by",
     "simp\nnorm_num"),
    ("std_calc_07", "微积分：常数函数在任意点的导数为 0（HasDerivAt 形式）。",
     "theorem std_calc_07 (c x : ℝ) : HasDerivAt (fun _ : ℝ => c) 0 x := by",
     "exact hasDerivAt_const x c"),
    ("std_calc_08", "微积分：恒等函数在 x 处的导数为 1（HasDerivAt 形式）。",
     "theorem std_calc_08 (x : ℝ) : HasDerivAt (fun y : ℝ => y) 1 x := by",
     "exact hasDerivAt_id x"),
    ("std_calc_09", "微积分：恒等函数处处连续。",
     "theorem std_calc_09 : Continuous (fun x : ℝ => x) := by",
     "exact continuous_id"),
    ("std_calc_10", "微积分：常数函数处处连续。",
     "theorem std_calc_10 (c : ℝ) : Continuous (fun _ : ℝ => c) := by",
     "exact continuous_const"),
    ("std_calc_11", "微积分：平方函数 x² 处处连续。",
     "theorem std_calc_11 : Continuous (fun x : ℝ => x^2) := by",
     "exact continuous_id.pow 2"),
    ("std_calc_12", "微积分：常数函数沿任意滤子收敛到该常数。",
     "theorem std_calc_12 (c : ℝ) (l : Filter ℝ) : "
     "Filter.Tendsto (fun _ : ℝ => c) l (nhds c) := by",
     "exact tendsto_const_nhds"),
    ("std_calc_13", "微积分：函数 x ↦ x + c 单调递增。",
     "theorem std_calc_13 (c : ℝ) : Monotone (fun x : ℝ => x + c) := by",
     "exact monotone_id.add_const c"),
]

SET = [
    ("std_set_01", "集合论：交集运算可交换。",
     "theorem std_set_01 (s t : Set Nat) : s ∩ t = t ∩ s := by",
     "exact Set.inter_comm s t"),
    ("std_set_02", "集合论：并集运算可交换。",
     "theorem std_set_02 (s t : Set Nat) : s ∪ t = t ∪ s := by",
     "exact Set.union_comm s t"),
    ("std_set_03", "集合论：取两次补集回到原集合。",
     "theorem std_set_03 (s : Set Nat) : sᶜᶜ = s := by",
     "ext x\nsimp"),
    ("std_set_04", "集合论：任何集合都是它与另一集合之并的子集。",
     "theorem std_set_04 (s t : Set Nat) : s ⊆ s ∪ t := by",
     "exact Set.subset_union_left"),
    ("std_set_05", "集合论：两个集合的交集是其中第一个集合的子集。",
     "theorem std_set_05 (s t : Set Nat) : s ∩ t ⊆ s := by",
     "exact Set.inter_subset_left"),
    ("std_set_06", "集合论：若 s ⊆ t，则 s ∪ t = t。",
     "theorem std_set_06 (s t : Set Nat) (h : s ⊆ t) : s ∪ t = t := by",
     "exact Set.union_eq_right.mpr h"),
    ("std_set_07", "集合论：元素属于交集当且仅当同时属于两个集合。",
     "theorem std_set_07 (s t : Set Nat) (x : Nat) : "
     "x ∈ s ∩ t ↔ x ∈ s ∧ x ∈ t := by",
     "exact Set.mem_inter_iff x s t"),
    ("std_set_08", "集合论：用恒等映射取像不改变集合。",
     "theorem std_set_08 (s : Set Nat) : Set.image id s = s := by",
     "exact Set.image_id s"),
    ("std_set_09", "集合论：从集合中减去空集仍是原集合。",
     "theorem std_set_09 (s : Set Nat) : s \\ ∅ = s := by",
     "simp"),
    ("std_set_10", "集合论：集合与自身的交集等于自身（幂等性）。",
     "theorem std_set_10 (s : Set Nat) : s ∩ s = s := by",
     "exact Set.inter_self s"),
    ("std_set_11", "集合论：并集的补集等于两个补集的交集（德摩根律）。",
     "theorem std_set_11 (s t : Set Nat) : (s ∪ t)ᶜ = sᶜ ∩ tᶜ := by",
     "exact Set.compl_union s t"),
    ("std_set_12", "集合论：元素属于集合族的交集当且仅当属于族中每个集合。",
     "theorem std_set_12 (s : Nat → Set Nat) (x : Nat) : "
     "x ∈ ⋂ i, s i ↔ ∀ i, x ∈ s i := by",
     "exact Set.mem_iInter"),
]

LOGIC = [
    ("std_logic_01", "数理逻辑：命题 p 蕴含 q 不成立，当且仅当 p 成立而 q 不成立。",
     "theorem std_logic_01 (p q : Prop) : ¬(p → q) ↔ p ∧ ¬q := by",
     "exact not_imp"),
    ("std_logic_02", "数理逻辑：排中律，任意命题 p 或其否定成立。",
     "theorem std_logic_02 (p : Prop) : p ∨ ¬p := by",
     "exact Classical.em p"),
    ("std_logic_03", "数理逻辑：双重否定等价于原命题。",
     "theorem std_logic_03 (p : Prop) : ¬¬p ↔ p := by",
     "exact not_not"),
    ("std_logic_04", "数理逻辑：不存在满足 P 的数当且仅当所有数都不满足 P。",
     "theorem std_logic_04 (P : Nat → Prop) : ¬(∃ x, P x) ↔ ∀ x, ¬P x := by",
     "exact not_exists"),
    ("std_logic_05", "数理逻辑：并非所有自然数都满足 P，当且仅当存在不满足 P 的自然数。",
     "theorem std_logic_05 (P : Nat → Prop) : ¬(∀ x, P x) ↔ ∃ x, ¬P x := by",
     "exact not_forall"),
    ("std_logic_06", "数理逻辑：合取对析取的分配律 p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r)。",
     "theorem std_logic_06 (p q r : Prop) : "
     "p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by",
     "exact and_or_left"),
    ("std_logic_07", "数理逻辑：等价命题可拆为两个方向的蕴含。",
     "theorem std_logic_07 (p q : Prop) : (p ↔ q) ↔ (p → q) ∧ (q → p) := by",
     "exact iff_iff_implies_and_implies"),
    ("std_logic_08", "数理逻辑：(p ∨ q) 蕴含 r 等价于 p、q 分别蕴含 r。",
     "theorem std_logic_08 (p q r : Prop) : (p ∨ q) → r ↔ (p → r) ∧ (q → r) := by",
     "tauto"),
    ("std_logic_09", "数理逻辑：命题不能与其否定等价。",
     "theorem std_logic_09 (p : Prop) : ¬(p ↔ ¬p) := by",
     "tauto"),
    ("std_logic_10", "数理逻辑：p ∧ q 与 p 等价，当且仅当 p 蕴含 q。",
     "theorem std_logic_10 (p q : Prop) : (p ∧ q ↔ p) ↔ (p → q) := by",
     "tauto"),
    ("std_logic_11", "数理逻辑：析取对合取的分配律 p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r)。",
     "theorem std_logic_11 (p q r : Prop) : "
     "p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := by",
     "exact or_and_left"),
    ("std_logic_12", "数理逻辑：德摩根律 ¬(p ∧ q) ↔ ¬p ∨ ¬q。",
     "theorem std_logic_12 (p q : Prop) : ¬(p ∧ q) ↔ ¬p ∨ ¬q := by",
     "tauto"),
]

ABSALG = [
    ("std_absalg_01", "抽象代数：群中乘积的逆等于逆的反序乘积 (ab)⁻¹ = b⁻¹a⁻¹。",
     "theorem std_absalg_01 (G : Type) [Group G] (a b : G) : "
     "(a * b)⁻¹ = b⁻¹ * a⁻¹ := by",
     "exact mul_inv_rev a b"),
    ("std_absalg_02", "抽象代数：群中元素与其逆相乘等于单位元。",
     "theorem std_absalg_02 (G : Type) [Group G] (a : G) : a * a⁻¹ = 1 := by",
     "exact mul_inv_cancel a"),
    ("std_absalg_03", "抽象代数：群中幂的加法法则 a^(m+n) = a^m · a^n。",
     "theorem std_absalg_03 (G : Type) [Group G] (a : G) (m n : Nat) : "
     "a ^ (m + n) = a^m * a^n := by",
     "exact pow_add a m n"),
    ("std_absalg_04", "抽象代数：群中幂的乘法法则 (a^m)^n = a^(m·n)。",
     "theorem std_absalg_04 (G : Type) [Group G] (a : G) (m n : Nat) : "
     "(a^m)^n = a^(m*n) := by",
     "exact (pow_mul a m n).symm"),
    ("std_absalg_05", "抽象代数：模 5 剩余类中 2 + 2 = 4。",
     "theorem std_absalg_05 : (2 : ZMod 5) + 2 = 4 := by",
     "norm_num"),
    ("std_absalg_06", "抽象代数：幺半群同态把单位元映到单位元。",
     "theorem std_absalg_06 (M N : Type) [MulOneClass M] [MulOneClass N] "
     "(f : M →* N) : f 1 = 1 := by",
     "exact map_one f"),
    ("std_absalg_07", "抽象代数：群中任何元素都属于平凡子群（即整个群）。",
     "theorem std_absalg_07 (G : Type) [Group G] (x : G) : x ∈ (⊤ : Subgroup G) := by",
     "exact Subgroup.mem_top x"),
    ("std_absalg_08", "抽象代数：群中元素取两次逆回到自身。",
     "theorem std_absalg_08 (G : Type) [Group G] (a : G) : a⁻¹⁻¹ = a := by",
     "exact inv_inv a"),
    ("std_absalg_09", "抽象代数：群中元素与单位元相乘保持不变。",
     "theorem std_absalg_09 (G : Type) [Group G] (a : G) : a * 1 = a := by",
     "exact mul_one a"),
    ("std_absalg_10", "抽象代数：群中单位元的逆仍是单位元。",
     "theorem std_absalg_10 (G : Type) [Group G] : (1 : G)⁻¹ = 1 := by",
     "exact inv_one"),
    ("std_absalg_11", "抽象代数：模 6 剩余类中 3 + 4 = 1。",
     "theorem std_absalg_11 : (3 : ZMod 6) + 4 = 1 := by",
     "decide"),
    ("std_absalg_12", "抽象代数：群中除法即乘以逆元 a / b = a · b⁻¹。",
     "theorem std_absalg_12 (G : Type) [Group G] (a b : G) : a / b = a * b⁻¹ := by",
     "exact div_eq_mul_inv a b"),
    ("std_absalg_13", "抽象代数：群乘法的结合律 a·b·c = a·(b·c)。",
     "theorem std_absalg_13 (G : Type) [Group G] (a b c : G) : "
     "a * b * c = a * (b * c) := by",
     "exact mul_assoc a b c"),
]

GRAPH = [
    ("std_graph_01", "图论：简单图的邻接关系对称，G.Adj v w 等价于 G.Adj w v。",
     "theorem std_graph_01 (V : Type) (G : SimpleGraph V) (v w : V) : "
     "G.Adj v w ↔ G.Adj w v := by",
     "exact SimpleGraph.adj_comm G v w"),
    ("std_graph_02", "图论：简单图中顶点不与自身相邻（无自环）。",
     "theorem std_graph_02 (V : Type) (G : SimpleGraph V) (v : V) : ¬ G.Adj v v := by",
     "exact G.loopless.irrefl v"),
    ("std_graph_03", "图论：完全图中任意两不同顶点相邻。",
     "theorem std_graph_03 (V : Type) (v w : V) : (⊤ : SimpleGraph V).Adj v w ↔ v ≠ w := by",
     "exact SimpleGraph.top_adj v w"),
    ("std_graph_04", "图论：空图中不存在任何相邻关系。",
     "theorem std_graph_04 (V : Type) (v w : V) : (⊥ : SimpleGraph V).Adj v w ↔ False := by",
     "exact SimpleGraph.bot_adj v w"),
    ("std_graph_05", "图论：相邻的两个顶点必不相等。",
     "theorem std_graph_05 (V : Type) (G : SimpleGraph V) (v w : V) "
     "(h : G.Adj v w) : v ≠ w := by",
     "exact G.ne_of_adj h"),
    ("std_graph_06", "图论：两张图的并图中相邻，当且仅当在其中一张图中相邻。",
     "theorem std_graph_06 (V : Type) (G H : SimpleGraph V) (v w : V) : "
     "(G ⊔ H).Adj v w ↔ G.Adj v w ∨ H.Adj v w := by",
     "exact SimpleGraph.sup_adj G H v w"),
    ("std_graph_07", "图论：两张图的交图中相邻，当且仅当在两张图中都相邻。",
     "theorem std_graph_07 (V : Type) (G H : SimpleGraph V) (v w : V) : "
     "(G ⊓ H).Adj v w ↔ G.Adj v w ∧ H.Adj v w := by",
     "exact SimpleGraph.inf_adj G H v w"),
    ("std_graph_08", "图论：w 在 v 的邻域中当且仅当 v 与 w 相邻。",
     "theorem std_graph_08 (V : Type) (G : SimpleGraph V) (v w : V) : "
     "w ∈ G.neighborSet v ↔ G.Adj v w := by",
     "exact SimpleGraph.mem_neighborSet G v w"),
    ("std_graph_09", "图论：补图中 v 与 w 相邻，当且仅当两点不同且在原图中不相邻。",
     "theorem std_graph_09 (V : Type) (G : SimpleGraph V) (v w : V) : "
     "Gᶜ.Adj v w ↔ v ≠ w ∧ ¬G.Adj v w := by",
     "exact SimpleGraph.compl_adj G v w"),
    ("std_graph_10", "图论：图的子图关系具有自反性。",
     "theorem std_graph_10 (V : Type) (G : SimpleGraph V) : G ≤ G := by",
     "exact le_refl G"),
    ("std_graph_11", "图论：顶点不在自己的邻域中。",
     "theorem std_graph_11 (V : Type) (G : SimpleGraph V) (v : V) : "
     "v ∉ G.neighborSet v := by",
     "simp"),
    ("std_graph_12", "图论：若 G 是 H 的子图，则 G 中的相邻关系也是 H 中的相邻关系。",
     "theorem std_graph_12 (V : Type) (G H : SimpleGraph V) (h : G ≤ H) (v w : V) : "
     "G.Adj v w → H.Adj v w := by",
     "intro hvw\nexact h hvw"),
]

NT = [
    ("std_nt_01", "数论：2 是素数。",
     "theorem std_nt_01 : Nat.Prime 2 := by",
     "norm_num"),
    ("std_nt_02", "数论：3 是素数。",
     "theorem std_nt_02 : Nat.Prime 3 := by",
     "norm_num"),
    ("std_nt_03", "数论：5 是素数。",
     "theorem std_nt_03 : Nat.Prime 5 := by",
     "norm_num"),
    ("std_nt_04", "数论：7 是素数。",
     "theorem std_nt_04 : Nat.Prime 7 := by",
     "norm_num"),
    ("std_nt_05", "数论：任何自然数的两倍都是偶数。",
     "theorem std_nt_05 (n : Nat) : Even (2 * n) := by",
     "exact even_two_mul n"),
    ("std_nt_06", "数论：任何自然数的两倍加一是奇数。",
     "theorem std_nt_06 (n : Nat) : Odd (2 * n + 1) := by",
     "exact ⟨n, by ring⟩"),
    ("std_nt_07", "数论：两个偶数之和是偶数。",
     "theorem std_nt_07 (a b : Nat) (ha : Even a) (hb : Even b) : Even (a + b) := by",
     "exact Even.add ha hb"),
    ("std_nt_08", "数论：偶数与奇数之和是奇数。",
     "theorem std_nt_08 (a b : Nat) (ha : Even a) (hb : Odd b) : Odd (a + b) := by",
     "exact Even.add_odd ha hb"),
    ("std_nt_09", "数论：整除关系具有传递性。",
     "theorem std_nt_09 (a b c : Nat) (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by",
     "exact dvd_trans h1 h2"),
    ("std_nt_10", "数论：两个自然数的最大公约数整除第一个数。",
     "theorem std_nt_10 (a b : Nat) : Nat.gcd a b ∣ a := by",
     "exact Nat.gcd_dvd_left a b"),
    ("std_nt_11", "数论：互素关系是对称的。",
     "theorem std_nt_11 (a b : Nat) (h : Nat.Coprime a b) : Nat.Coprime b a := by",
     "exact h.symm"),
    ("std_nt_12", "数论：5 除以 3 的余数是 2。",
     "theorem std_nt_12 : (5 : Nat) % 3 = 2 := by",
     "norm_num"),
    ("std_nt_13", "数论：1 与任何自然数互素。",
     "theorem std_nt_13 (n : Nat) : Nat.Coprime 1 n := by",
     "exact Nat.coprime_one_left n"),
]

GROUPS = [
    ("algebra", ALG),
    ("geometry", GEO),
    ("calculus", CALC),
    ("set", SET),
    ("logic", LOGIC),
    ("absalg", ABSALG),
    ("graph", GRAPH),
    ("numtheory", NT),
]


# ---------------------------------------------------------------- 验证

def _lean_env():
    env = dict(os.environ)
    elan = os.path.join(os.path.expanduser("~"), ".elan", "bin")
    env["PATH"] = elan + os.pathsep + env.get("PATH", "")
    return env


def _indent(p: str) -> str:
    return "\n".join(("  " + ln) if ln.strip() else ln for ln in p.splitlines())


def _verify(name: str, items) -> bool:
    """把一组题目拼成一个临时 .lean 文件，用 lake env lean 一次编译。"""
    chunks, starts, line = [], [], len(HEADER.splitlines()) + 1
    for pid, _nl, stmt, proof in items:
        block = f"{stmt}\n{_indent(proof)}"
        starts.append((line, pid))
        chunks.append(block)
        line += len(block.splitlines()) + 1

    body = HEADER + "\n" + "\n\n".join(chunks) + "\n"
    path = os.path.join(BASE, "_check_std100_%s.lean" % name)
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(body)

    cmd = ["lake", "env", "lean", path]
    print("  [%s] 编译 %d 条 → %s ..." % (name, len(items), os.path.basename(path)), flush=True)
    try:
        r = subprocess.run(cmd, cwd=WS, capture_output=True, text=True,
                           encoding="utf-8", errors="replace", env=_lean_env(), timeout=3600)
    except subprocess.TimeoutExpired:
        print("  [%s] ✗ 超时" % name, flush=True)
        return False

    out = (r.stdout or "") + (r.stderr or "")
    if r.returncode == 0 and "error" not in out:
        print("  [%s] ✓ 全部 %d 条通过" % (name, len(items)), flush=True)
        os.remove(path)
        return True

    # 定位出错题目：把报错行号映射回题目 id
    bad = []
    for m in re.finditer(r"_check_std100_%s\.lean:(\d+):" % name, out):
        ln = int(m.group(1))
        cur = None
        for s, pid in starts:
            if s <= ln:
                cur = pid
        if cur and cur not in bad:
            bad.append(cur)
    print("  [%s] ✗ 编译失败，涉及题目：%s" % (name, ", ".join(bad) or "（无法定位）"), flush=True)
    print(out[:6000], flush=True)
    return False


def main():
    # 每组都要 import 一次 Mathlib（本机约 3 分钟），串行跑完 8 组太慢；
    # 用线程池并行编译（subprocess 不占 GIL），失败仍会中止、不落盘。
    from concurrent.futures import ThreadPoolExecutor

    with ThreadPoolExecutor(max_workers=4) as ex:
        results = list(ex.map(lambda g: (g[0], _verify(g[0], g[1])), GROUPS))
    ok = all(passed for _name, passed in results)
    for name, passed in results:
        print("  %-10s %s" % (name, "✓" if passed else "✗"), flush=True)
    if not ok:
        raise SystemExit("有题目未通过编译，已中止，未写入 jsonl。")

    rows = []
    for _name, items in GROUPS:
        for pid, nl, stmt, _proof in items:
            assert stmt.rstrip().endswith(":= by"), pid
            rows.append({
                "id": pid, "benchmark": BENCH, "split": "all",
                "nl": nl, "formal_statement": stmt, "header": HEADER,
            })

    path = os.path.join(BASE, "standard100.jsonl")
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        for rec in rows:
            f.write(json.dumps(rec, ensure_ascii=False) + "\n")

    print("\n已写入 %s" % path)
    for name, items in GROUPS:
        print("  %-10s %3d 条" % (name, len(items)))
    print("  %-10s %3d 条" % ("合计", len(rows)))


if __name__ == "__main__":
    main()

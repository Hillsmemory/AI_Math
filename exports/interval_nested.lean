import Mathlib

open Filter
open scoped Topology

-- 区间套定理：单调递增左端点与单调递减右端点的闭区间套，若长度趋于 0，则交集为单点。
theorem interval_nested
    {a b : ℕ → ℝ}
    (h_mono : Monotone a)
    (h_anti : Antitone b)
    (h_le : ∀ n, a n ≤ b n)
    (h_len : Tendsto (fun n => b n - a n) atTop (nhds 0)) :
    ∃ x : ℝ, (∀ n, x ∈ Set.Icc (a n) (b n)) ∧
      ∀ y : ℝ, (∀ n, y ∈ Set.Icc (a n) (b n)) → y = x := by
  -- 左端点序列有上界 b 0
  have h_bdd : BddAbove (Set.range a) := by
    refine ⟨b 0, ?_⟩
    rintro y ⟨n, rfl⟩
    exact le_trans (h_le n) (h_anti (Nat.zero_le n))
  -- 取左端点序列的上确界作为交集点
  let x : ℝ := sSup (Set.range a)
  have hx_mem : ∀ n, x ∈ Set.Icc (a n) (b n) := by
    intro n
    constructor
    · -- a n ≤ x
      exact le_csSup h_bdd ⟨n, rfl⟩
    · -- x ≤ b n
      apply csSup_le
      · exact ⟨a 0, ⟨0, rfl⟩⟩
      · rintro y ⟨m, rfl⟩
        by_cases hmn : m ≤ n
        · exact le_trans (h_mono hmn) (h_le n)
        · have hnm : n ≤ m := le_of_lt (not_le.mp hmn)
          exact le_trans (h_le m) (h_anti hnm)
  refine ⟨x, hx_mem, ?_⟩
  intro y hy_mem
  -- 任意两个交集点之间的距离不超过区间长度
  have hle_all : ∀ n, |x - y| ≤ b n - a n := by
    intro n
    have hx_n := hx_mem n
    have hy_n := hy_mem n
    rcases hx_n with ⟨hx_a, hx_b⟩
    rcases hy_n with ⟨hy_a, hy_b⟩
    rw [abs_le]
    constructor <;> linarith
  -- 区间长度趋于 0，所以 |x - y| ≤ 0
  have h_abs_le_zero : |x - y| ≤ 0 := by
    exact le_of_tendsto_of_tendsto tendsto_const_nhds h_len
      (Filter.Eventually.of_forall hle_all)
  have h_abs_eq_zero : |x - y| = 0 := le_antisymm h_abs_le_zero (abs_nonneg _)
  have hxy : x - y = 0 := abs_eq_zero.mp h_abs_eq_zero
  exact (sub_eq_zero.mp hxy).symm
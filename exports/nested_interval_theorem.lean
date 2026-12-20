import Mathlib

theorem nested_interval_theorem
    (a b : ℕ → ℝ)
    (ha : Monotone a) (hb : Antitone b)
    (hle : ∀ n, a n ≤ b n)
    (hdiff : Filter.Tendsto (fun n => b n - a n) Filter.atTop (nhds 0)) :
    ∃! x : ℝ, ∀ n, a n ≤ x ∧ x ≤ b n := by
  -- 令 x = sSup (range a)
  have hne : (Set.range a).Nonempty := ⟨a 0, 0, rfl⟩
  have hbdd : BddAbove (Set.range a) := by
    refine ⟨b 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact le_trans (hle n) (hb (Nat.zero_le n))
  -- a n ≤ sSup (range a)
  have hx_lo : ∀ n, a n ≤ sSup (Set.range a) := fun n =>
    le_csSup hbdd ⟨n, rfl⟩
  -- sSup (range a) ≤ b n
  have hx_hi : ∀ n, sSup (Set.range a) ≤ b n := by
    intro n
    apply csSup_le hne
    rintro _ ⟨m, rfl⟩
    rcases le_total m n with hmn | hmn
    · exact le_trans (ha hmn) (hle n)
    · exact le_trans (hle m) (hb hmn)
  -- 存在性
  refine ⟨sSup (Set.range a), fun n => ⟨hx_lo n, hx_hi n⟩, ?_⟩
  -- 唯一性
  intro y hy
  have hbound : ∀ n, |y - sSup (Set.range a)| ≤ b n - a n := by
    intro n
    rw [abs_le]
    constructor
    · linarith [hx_hi n, (hy n).1]
    · linarith [hx_lo n, (hy n).2]
  have hc : Filter.Tendsto (fun _ : ℕ => |y - sSup (Set.range a)|)
      Filter.atTop (nhds |y - sSup (Set.range a)|) := tendsto_const_nhds
  have habs : |y - sSup (Set.range a)| ≤ 0 :=
    le_of_tendsto_of_tendsto' hbound hc hdiff
  have habs_zero : |y - sSup (Set.range a)| = 0 :=
    le_antisymm habs (abs_nonneg _)
  have hsub : y - sSup (Set.range a) = 0 := abs_eq_zero.mp habs_zero
  linarith
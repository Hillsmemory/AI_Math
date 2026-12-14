import Mathlib

open Filter
open scoped Topology

theorem nested_interval_theorem
    (a b : ℕ → ℝ)
    (ha : Monotone a)
    (hb : Antitone b)
    (hle : ∀ n : ℕ, a n ≤ b n)
    (hlen : Tendsto (fun n : ℕ => b n - a n) atTop (𝓝 0)) :
    ∃! x : ℝ, ∀ n : ℕ, a n ≤ x ∧ x ≤ b n := by
  -- a_n 有上界 b_0
  have hBdd : BddAbove (Set.range a) := by
    refine ⟨b 0, ?_⟩
    rintro y ⟨n, rfl⟩
    exact le_trans (hle n) (hb (Nat.zero_le n))

  -- 取 x = sup_n a_n
  let x : ℝ := ⨆ n : ℕ, a n

  have hx_ge : ∀ n : ℕ, a n ≤ x := by
    intro n
    change a n ≤ ⨆ m : ℕ, a m
    exact le_ciSup hBdd n

  have hx_le : ∀ n : ℕ, x ≤ b n := by
    intro n
    change (⨆ m : ℕ, a m) ≤ b n
    apply ciSup_le
    intro m
    by_cases hmn : m ≤ n
    · exact le_trans (ha hmn) (hle n)
    · have hnm : n ≤ m := by omega
      exact le_trans (hle m) (hb hnm)

  refine ⟨x, ?_, ?_⟩
  · intro n
    exact ⟨hx_ge n, hx_le n⟩
  · intro y hy
    -- 对每个 n，x - y 与 y - x 都被区间长度控制
    have hxy_le : ∀ n : ℕ, x - y ≤ b n - a n := by
      intro n
      have hx_high : x ≤ b n := hx_le n
      have hy_low : a n ≤ y := (hy n).1
      linarith

    have hyx_le : ∀ n : ℕ, y - x ≤ b n - a n := by
      intro n
      have hy_high : y ≤ b n := (hy n).2
      have hx_low : a n ≤ x := hx_ge n
      linarith

    have hxy_nonpos : x - y ≤ 0 := by
      have hconst : Tendsto (fun _ : ℕ => x - y) atTop (𝓝 (x - y)) :=
        tendsto_const_nhds
      refine le_of_tendsto_of_tendsto hconst hlen ?_
      filter_upwards with n
      exact hxy_le n

    have hyx_nonpos : y - x ≤ 0 := by
      have hconst : Tendsto (fun _ : ℕ => y - x) atTop (𝓝 (y - x)) :=
        tendsto_const_nhds
      refine le_of_tendsto_of_tendsto hconst hlen ?_
      filter_upwards with n
      exact hyx_le n

    linarith
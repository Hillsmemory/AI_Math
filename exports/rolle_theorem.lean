import Mathlib

-- 罗尔定理：若 f 在 [a,b] 上连续，在 (a,b) 内可导，且 f a = f b，
-- 则存在 c ∈ (a,b)，使得 f'(c) = 0。
theorem rolle_theorem (f : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (h_cont : ContinuousOn f (Set.Icc a b))
    (_h_diff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f x)
    (h_eq : f a = f b) :
    ∃ c ∈ Set.Ioo a b, deriv f c = 0 := by
  exact exists_deriv_eq_zero hab h_cont h_eq
import Mathlib

theorem add_comm (a b : ℕ) : a + b = b + a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, Nat.add_succ]
    rw [ih]
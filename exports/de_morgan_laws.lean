import Mathlib

-- 德摩根定律（一）：¬(p ∧ q) ↔ ¬p ∨ ¬q
theorem de_morgan_and (p q : Prop) : ¬(p ∧ q) ↔ ¬p ∨ ¬q := by
  constructor
  · intro h
    -- 对 p 做分情况（经典逻辑）
    by_cases hp : p
    · -- 若 p 成立，则由 ¬(p ∧ q) 得 ¬q
      right
      intro hq
      exact h ⟨hp, hq⟩
    · left
      exact hp
  · -- 反向：¬p ∨ ¬q → ¬(p ∧ q)
    intro h hpq
    rcases h with hp | hq
    · exact hp hpq.1
    · exact hq hpq.2

-- 德摩根定律（二）：¬(p ∨ q) ↔ ¬p ∧ ¬q
theorem de_morgan_or (p q : Prop) : ¬(p ∨ q) ↔ ¬p ∧ ¬q := by
  constructor
  · intro h
    constructor
    · intro hp; exact h (Or.inl hp)
    · intro hq; exact h (Or.inr hq)
  · intro h hpq
    rcases h with ⟨hp, hq⟩
    rcases hpq with hp' | hq'
    · exact hp hp'
    · exact hq hq'

-- 使用 Mathlib4 内置引理的简洁版本
theorem de_morgan_and' (p q : Prop) : ¬(p ∧ q) ↔ ¬p ∨ ¬q := by
  rw [not_and_or]

theorem de_morgan_or' (p q : Prop) : ¬(p ∨ q) ↔ ¬p ∧ ¬q := by
  rw [not_or]
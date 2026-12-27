import OMAReductions.R_mo_320354_R1_H1_R1

-- Step mo-320354.R1.H1.R1.H1: hypothesis H1 of reduction mo-320354.R1.H1.R1
-- Credit: @jgsuresh
-- H1 := ∀ x : ℝ, x ≤ 0 → 0 < x → x < 1 → Irrational x →     (∃ a b c : ℤ, a ≠ 0 ∧ (a : ℝ) * x ^ 2 + (b : ℝ) * x + (c : ℝ) = 0) →     ∀ b : ℕ, 2 ≤ b → ∀ k : ℕ, 1 ≤ k → ∀ N : ℕ,       ∃ i : ℕ, N ≤ i ∧ Int.fract ((b : ℝ) ^ i * x) < 1 / (b : ℝ) ^ k

theorem OMA.solution : OMA.R_mo_320354_R1_H1_R1.H1 := by
  intro x hx hpos
  exact (not_lt_of_ge hx hpos).elim


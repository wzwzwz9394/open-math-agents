import OMAReductions.R_oeis_a219842_R1_H1_R2_H1_R1_H2_R1

-- Step oeis-a219842.R1.H1.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a219842.R1.H1.R2.H1.R1.H2.R1
-- Credit: @Stewasev
-- H1 := ∀ n : ℕ, 1 < n → n ≤ 301 → 1000000 < n → n <= 100000000 →     ∃ x y : ℕ, 0 < x ∧ x <= y ∧ n = x + y ∧ (2 * x * y + 1).Prime

theorem OMA.solution : OMA.R_oeis_a219842_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro n _ h2 h3 _
  omega


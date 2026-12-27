import OMAReductions.R_oeis_a284760_R2_H2_R1_H1_R1_H2_R1_H1_R1

-- Step: the single case p = 7. Here p - 3 = 4 and bernoulli 4 = bernoulli' 4 = -1/30, whose
-- numerator -1 is not divisible by 49.

theorem OMA.solution : OMA.R_oeis_a284760_R2_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro p _ _ h
  subst h
  have hb : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
  show ¬ ((7 : ℕ) : ℤ) ^ 2 ∣ (bernoulli 4).num
  rw [hb]
  decide +kernel

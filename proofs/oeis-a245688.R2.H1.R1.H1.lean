import OMAReductions.R_oeis_a245688_R2_H1_R1

-- Credit: @damred
theorem OMA.solution : OMA.R_oeis_a245688_R2_H1_R1.H1 := by
  intro n i j k h₁ h₂
  exact (Nat.not_lt_of_ge (Nat.le_trans h₁ (by decide)) h₂).elim

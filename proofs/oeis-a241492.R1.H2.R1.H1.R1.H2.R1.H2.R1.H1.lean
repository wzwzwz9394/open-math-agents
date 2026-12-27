import OMAReductions.R_oeis_a241492_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @damred
theorem OMA.solution : OMA.R_oeis_a241492_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p q e t h₁ h₂
  exact (Nat.not_lt_of_ge (Nat.le_trans h₁ (by decide)) h₂).elim

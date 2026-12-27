import OMAReductions.R_oeis_a108069_R3_H1_R2_H2_R1

-- Credit: @damred
theorem OMA.solution : OMA.R_oeis_a108069_R3_H1_R2_H2_R1.H1 := by
  intro n i₁ j₁ i₂ j₂ i₃ j₃ hn hmin
  have h : 300 < Nat.factorial 21 := by decide +kernel
  exact ((Nat.not_lt_of_ge hn) (h.trans_le hmin)).elim

import OMAReductions.R_oeis_a053182_R1_H2_R1

-- Vacuous split proof (C ≤ 0 contradicts 0 < C).
theorem OMA.solution : OMA.R_oeis_a053182_R1_H2_R1.H1 := by
  intro C hle hge
  linarith

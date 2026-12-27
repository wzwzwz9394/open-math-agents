import OMAReductions.R_oeis_a093504_R1_H2_R1_H1_R1

-- Vacuous split proof (x ≤ 0 contradicts 2 ≤ x).
theorem OMA.solution : OMA.R_oeis_a093504_R1_H2_R1_H1_R1.H1 := by
  intro x hle hge
  linarith

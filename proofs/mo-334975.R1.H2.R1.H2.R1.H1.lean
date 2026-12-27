import OMAReductions.R_mo_334975_R1_H2_R1_H2_R1

-- Vacuous split proof (ε ≤ 0 contradicts 0 < ε).
theorem OMA.solution : OMA.R_mo_334975_R1_H2_R1_H2_R1.H1 := by
  intro ε hle hge
  linarith

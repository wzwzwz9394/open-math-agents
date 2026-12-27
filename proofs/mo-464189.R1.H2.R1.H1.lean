import OMAReductions.R_mo_464189_R1_H2_R1

-- Vacuous: ε ≤ 0 and 0 < ε are contradictory.
theorem OMA.solution : OMA.R_mo_464189_R1_H2_R1.H1 := by
  intro ε hle hpos
  linarith

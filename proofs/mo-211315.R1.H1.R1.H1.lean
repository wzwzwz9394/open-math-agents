import OMAReductions.R_mo_211315_R1_H1_R1

-- Vacuous: η ≤ 0 and 0 < η are contradictory.
theorem OMA.solution : OMA.R_mo_211315_R1_H1_R1.H1 := by
  intro η hle hpos
  linarith

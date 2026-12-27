import OMAReductions.R_oeis_a038589_R1_H3_R1

-- Vacuous: ε ≤ 0 and 0 < ε are contradictory.
theorem OMA.solution : OMA.R_oeis_a038589_R1_H3_R1.H1 := by
  intro ε hle hpos
  linarith

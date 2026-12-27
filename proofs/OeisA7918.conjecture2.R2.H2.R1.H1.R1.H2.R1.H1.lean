import OMAReductions.R_OeisA7918_conjecture2_R2_H2_R1_H1_R1_H2_R1

-- Vacuous case: x ≤ 0 contradicts 100000000 ≤ x.
theorem OMA.solution : OMA.R_OeisA7918_conjecture2_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro x hle hge
  linarith

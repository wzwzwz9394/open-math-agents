import OMAReductions.R_Bugeaud61_problem_10_61_R1_H2_R1_H2_R1

-- Vacuous: α ≤ 0 and 2 < α are contradictory.
theorem OMA.solution : OMA.R_Bugeaud61_problem_10_61_R1_H2_R1_H2_R1.H1 := by
  intro α hle _ h2
  linarith

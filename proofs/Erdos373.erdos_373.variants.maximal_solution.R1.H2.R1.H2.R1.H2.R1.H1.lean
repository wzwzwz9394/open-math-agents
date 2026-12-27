import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R1_H2_R1

-- Credit: @damred
theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn l hmin
  exact ((Nat.not_lt_of_ge hn) (Nat.lt_of_lt_of_le (by decide) hmin)).elim

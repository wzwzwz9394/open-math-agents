import OMAReductions.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1_H1_R1.H1
  intro x h1 h2
  exfalso
  have := Real.exp_pos 1
  linarith

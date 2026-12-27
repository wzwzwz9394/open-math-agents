import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R3_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R3_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R3_H1_R1_H2_R1.H1
  intro x h1 h2
  exfalso
  have := Real.exp_pos 40
  linarith

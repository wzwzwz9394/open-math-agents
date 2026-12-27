import OMAReductions.R_Erdos774_erdos_774_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos774_erdos_774_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos774_erdos_774_R1_H2_R1_H2_R1.H1
  intro x h1 h2
  exfalso
  have := Real.exp_pos 1
  linarith

import OMAReductions.R_Erdos886_erdos_886_R1_H2_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos886_erdos_886_R1_H2_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos886_erdos_886_R1_H2_R1_H1_R1_H2_R1.H1
  intro x h1 h2
  exfalso
  have := Real.exp_pos 40
  linarith

import OMAReductions.R_Erdos643_erdos_643_parts_ii_R4_H1_R1

theorem OMA.solution : OMA.R_Erdos643_erdos_643_parts_ii_R4_H1_R1.H1 := by
  unfold OMA.R_Erdos643_erdos_643_parts_ii_R4_H1_R1.H1
  intro x h1 h2
  exfalso
  have := Real.exp_pos 40
  linarith

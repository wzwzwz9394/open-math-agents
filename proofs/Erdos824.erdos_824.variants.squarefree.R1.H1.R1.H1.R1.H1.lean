import OMAReductions.R_Erdos824_erdos_824_variants_squarefree_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos824_erdos_824_variants_squarefree_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos824_erdos_824_variants_squarefree_R1_H1_R1_H1_R1.H1
  intro x h1 h2
  exfalso
  have := Real.exp_pos 1
  linarith

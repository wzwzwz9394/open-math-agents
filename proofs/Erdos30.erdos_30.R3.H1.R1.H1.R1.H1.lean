import OMAReductions.R_Erdos30_erdos_30_R3_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R3_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos30_erdos_30_R3_H1_R1_H1_R1.H1
  intro d h1 h2
  exact absurd h2 (not_lt.mpr h1)

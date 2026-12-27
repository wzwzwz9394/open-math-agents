import OMAReductions.R_OeisA2407_conjecture_R2_H2_R1

theorem OMA.solution : OMA.R_OeisA2407_conjecture_R2_H2_R1.H1 := by
  unfold OMA.R_OeisA2407_conjecture_R2_H2_R1.H1
  intro x h1 h2
  exfalso
  have := Real.exp_pos 1
  linarith

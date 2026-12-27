import OMAReductions.R_OeisA135508_conjecture_R2_H1_R1_H2_R1

-- Credit: @SultanovIlnur

theorem OMA.solution : OMA.R_OeisA135508_conjecture_R2_H1_R1_H2_R1.H1 := by
  intro q hq _ hq1
  subst hq1
  exact absurd hq (by norm_num)

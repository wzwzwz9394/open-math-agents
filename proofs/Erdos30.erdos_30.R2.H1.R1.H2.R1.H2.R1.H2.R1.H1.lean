-- Credit: @kenanwienberg
-- Source: https://www.erdosproblems.com/30

import OMAReductions.R_Erdos30_erdos_30_R2_H1_R1_H2_R1_H2_R1_H2_R1

/-! The first two hypotheses give incompatible real bounds. -/

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x h0 h1
  exfalso
  linarith

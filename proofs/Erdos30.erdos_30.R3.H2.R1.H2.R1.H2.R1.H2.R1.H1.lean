-- Credit: @kenanwienberg
-- Source: https://www.erdosproblems.com/30
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos30.erdos_30.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.lean (via sibling transfer)

import OMAReductions.R_Erdos30_erdos_30_R3_H2_R1_H2_R1_H2_R1_H2_R1

/-! The first two hypotheses give incompatible real bounds. -/

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x h0 h1
  exfalso
  linarith

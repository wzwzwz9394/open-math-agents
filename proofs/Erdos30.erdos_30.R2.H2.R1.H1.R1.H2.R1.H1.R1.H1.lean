import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro δ hnonpos hlarge
  exact ((not_lt_of_ge hnonpos) (lt_trans (by norm_num) hlarge)).elim

import OMAReductions.R_Erdos687_erdos_687_parts_iii_R4_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R4_H2_R1_H2_R1.H1 := by
  intro x hx h
  exact (not_lt_of_ge hx h).elim

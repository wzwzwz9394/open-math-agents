import OMAReductions.R_Erdos357_erdos_357_parts_i_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_Erdos357_erdos_357_parts_i_R1_H1_R1_H2_R1.H1 := by
  intro x hx h
  exact (not_lt_of_ge hx h).elim

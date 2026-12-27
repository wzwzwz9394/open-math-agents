import OMAReductions.R_Erdos864_erdos_864_R2_H1_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_Erdos864_erdos_864_R2_H1_R1.H1 := by
  intro x hx h
  exact (not_lt_of_ge hx h).elim

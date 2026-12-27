import OMAReductions.R_mo_121961_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_mo_121961_R1_H2_R1.H1 := by
  intro x hx h
  exact (not_lt_of_ge hx h).elim

import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1_H2_R1.H1 := by
  intro t ht h
  exact (not_lt_of_ge ht (lt_of_lt_of_le (Real.exp_pos 40) h)).elim

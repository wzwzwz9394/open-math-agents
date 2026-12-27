import OMAReductions.R_oeis_a263979_R2_H2_R1_H2_R2_H2_R2_H1_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_oeis_a263979_R2_H2_R1_H2_R2_H2_R2_H1_R1.H1 := by
  intro x hx h
  exact (not_lt_of_ge hx (lt_of_lt_of_le (by norm_num) h)).elim

import OMAReductions.R_oeis_a399898_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_oeis_a399898_R1_H1_R1.H2 := by
  intro g hlarge hg
  have h : g 0 0 = 2 := (ParallelA399898.first_pairs g hg 0).1
  omega

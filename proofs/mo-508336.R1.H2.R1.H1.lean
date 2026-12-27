import OMAReductions.R_mo_508336_R1_H2_R1
-- Credit: @perturbedmuffin (note #576143)
-- Source: https://mathoverflow.net/q/508336
import Mathlib

theorem OMA.solution : OMA.R_mo_508336_R1_H2_R1.H1 := by
  intro ε hε hε'
  exact False.elim ((not_lt_of_ge hε) hε')

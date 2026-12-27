import OMAReductions.R_oeis_a269737_R1_H2_R1_H1_R1
-- Credit: @eltociear
-- Source: https://oeis.org/A269737
import Mathlib

theorem OMA.solution : OMA.R_oeis_a269737_R1_H2_R1_H1_R1.H1 := by
  intro ε hε hε'
  exact False.elim ((not_lt_of_ge hε) hε')

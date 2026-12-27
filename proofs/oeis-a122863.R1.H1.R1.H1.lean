import OMAReductions.R_oeis_a122863_R1_H1_R1
-- Credit: @Interne52105110, @perturbedmuffin
-- Source: https://oeis.org/A122863
import Mathlib

theorem OMA.solution : OMA.R_oeis_a122863_R1_H1_R1.H1 := by
  intro ε hε hε'
  exact False.elim ((not_lt_of_ge hε) hε')

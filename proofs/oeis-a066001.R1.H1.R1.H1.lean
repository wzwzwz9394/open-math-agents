-- Credit: @William7743
-- Credit: Sudharsan Rajendiran
-- Source: https://oeis.org/A066001

import OMAReductions.R_oeis_a066001_R1_H1_R1

/-! Contradictory bounds on epsilon. -/

theorem OMA.solution : OMA.R_oeis_a066001_R1_H1_R1.H1 := by
  intro ε h₁ h₂
  exact False.elim ((not_lt_of_ge h₁) h₂)

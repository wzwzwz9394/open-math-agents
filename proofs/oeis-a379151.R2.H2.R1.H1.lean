-- Credit: @wwise657
-- Credit: @Zihanbubu
-- Credit: @max-otc
-- Source: https://oeis.org/A379151

import OMAReductions.R_oeis_a379151_R2_H2_R1

/-! Contradictory bounds on epsilon. -/

theorem OMA.solution : OMA.R_oeis_a379151_R2_H2_R1.H1 := by
  intro ε h₁ h₂
  exact False.elim ((not_lt_of_ge h₁) h₂)

-- Source: https://oeis.org/A005843

import OMAReductions.R_oeis_a005843_R2_H2_R2_H1_R1

theorem OMA.solution : OMA.R_oeis_a005843_R2_H2_R2_H1_R1.H1 := by
  intro n hn he
  subst n
  exact ⟨43, by decide, by norm_num, by decide +kernel⟩

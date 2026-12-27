import OMAReductions.R_OeisA7406_conjecture_R2_H2_R1_H1_R1

/-!
Proof of `OMA.R_OeisA7406_conjecture_R2_H2_R1_H1_R1.H1`.

This case is vacuous because the hypotheses require both `p ≤ 300` and `2047 < p`.
-/

theorem OMA.solution : OMA.R_OeisA7406_conjecture_R2_H2_R1_H1_R1.H1 := by
  intro p t r hle _ hgt _ _ _ _ _
  omega

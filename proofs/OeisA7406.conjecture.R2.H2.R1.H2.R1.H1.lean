import OMAReductions.R_OeisA7406_conjecture_R2_H2_R1_H2_R1

-- Credit: @damred
theorem OMA.solution : OMA.R_OeisA7406_conjecture_R2_H2_R1_H2_R1.H1 := by
  intro p h₁ _ t r h₂
  exact (Nat.not_lt_of_ge (Nat.le_trans h₁ (by decide)) h₂).elim

import OMAReductions.R_OeisA234642_conjecture_R2_H1_R1_H2_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA234642_conjecture_R2_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro x r hlo hhi
  exact (Nat.not_le_of_gt (lt_of_le_of_lt hlo (by decide : 300 < 4000)) hhi).elim

import OMAReductions.R_OeisA135508_conjecture_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA135508_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 :=
  fun _ _ hq _ h => (Nat.not_lt_of_ge (hq.trans (by decide : 300 ≤ 1000000)) h).elim

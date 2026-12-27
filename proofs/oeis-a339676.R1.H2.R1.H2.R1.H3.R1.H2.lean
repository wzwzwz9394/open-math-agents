import OMAReductions.R_oeis_a339676_R1_H2_R1_H2_R1_H3_R1

theorem OMA.solution : OMA.R_oeis_a339676_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro n k h _ hn
  exact (not_lt_of_ge (by decide : 40 ≤ 300) (lt_of_lt_of_le h hn)).elim

import OMAReductions.R_oeis_a356037_R2_H2_R1

theorem OMA.solution : OMA.R_oeis_a356037_R2_H2_R1.H1 :=
  fun _ _ a b => ((by decide : ¬ 7023 ≤ 300) (b.trans a)).elim

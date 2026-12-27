import OMAReductions.R_oeis_a024451_R1_H3_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a024451_R1_H3_R1_H1_R1.H1 :=
  fun _ _ hr _ h => ((by decide : ¬ 1201 ≤ 300) (Nat.le_trans h hr)).elim

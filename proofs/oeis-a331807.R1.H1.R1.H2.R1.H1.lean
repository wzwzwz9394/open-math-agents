import OMAReductions.R_oeis_a331807_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a331807_R1_H1_R1_H2_R1.H1 := by
  intro n _ _
  interval_cases n <;> norm_num <;> first
    | · use 81; norm_num | · use 189; norm_num | · use 21; norm_num
    | · use 63; norm_num | use 9; norm_num

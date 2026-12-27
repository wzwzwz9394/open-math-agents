import OMAReductions.R_oeis_a087942_R1_H2_R1_H3_R1

theorem OMA.solution : OMA.R_oeis_a087942_R1_H2_R1_H3_R1.H1 := by
  rintro m _ ⟨k, _⟩ _ -
  interval_cases m <;> first
    | omega
    | use 3; norm_num; done
    | use 5; norm_num; done
    | use 7; norm_num; done
    | use 11; norm_num; done
    | use 13; norm_num; done
    | use 19; norm_num; done
    | use 23; norm_num; done
    | use 2; norm_num

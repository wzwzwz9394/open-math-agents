import OMAReductions.R_oeis_a096291_R1

-- Credit: @qwe75983

theorem OMA.solution : OMA.R_oeis_a096291_R1.H1 := by
  change OMA.S_oeis_a096291.a 8 = OMA.S_oeis_a096291.a 9
  decide +kernel

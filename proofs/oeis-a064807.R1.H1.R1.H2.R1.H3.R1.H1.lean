import OMAReductions.R_oeis_a064807_R1_H1_R1_H2_R1_H3_R1

theorem OMA.solution : OMA.R_oeis_a064807_R1_H1_R1_H2_R1_H3_R1.H1 := by
  unfold OMA.R_oeis_a064807_R1_H1_R1_H2_R1_H3_R1.H1
  intro n _ _ hn
  subst hn
  rw [ArithmeticFunction.sigma_one_apply]
  decide

import OMAReductions.R_oeis_a190638_R1_H1_R1_H2_R1

-- Credit: @bear20252026
-- Source: https://oeis.org/A190638

theorem OMA.solution : OMA.R_oeis_a190638_R1_H1_R1_H2_R1.H1 := by
  intro m _ hm he
  subst m
  have h : (4 : ℕ).primeFactors.card = 1 := by decide +kernel
  omega

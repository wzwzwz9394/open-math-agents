import OMAReductions.R_mo_300962_R1_H2_R1

-- Step mo-300962.R1.H2.R1.H1: vacuous, since for n = 2 we have 4 n + 1 = 9 and 9 % 5 = 4.

theorem OMA.solution : OMA.R_mo_300962_R1_H2_R1.H1 := by
  intro n _ h2 _ h4
  subst h4
  omega

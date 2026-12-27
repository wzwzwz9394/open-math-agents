-- Credit: @science-prince (parent reduction)
-- Credit: @romechenko (center-two array)
-- Source: https://oeis.org/A006018
import OMAReductions.R_oeis_a006018_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a006018_R1_H2_R1_H1_R1.H2 := by
  intro C hlarge hC
  have hzero : C 0 0 = 2 := by simpa using (hC.1 0).1
  omega

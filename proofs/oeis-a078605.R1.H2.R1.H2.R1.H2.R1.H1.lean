import OMAReductions.R_oeis_a078605_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_oeis_a078605_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b c hc h
  have hb : 0 < b := by linarith
  have hd : (a-b)^2 ≤ 2*((a-c)^2 + (b-c)^2) := by
    nlinarith [sq_nonneg (a+b-2*c)]
  have hcb : c^2 ≤ 4*b^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 2*b-c by linarith) (show 0 ≤ 2*b+c by linarith)]
  rw [div_sub_one hb.ne', div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (2*((a-c)^2 + (b-c)^2)) * (4*b^2) :=
      mul_le_mul hd hcb (sq_nonneg _) (by positivity)
    _ = _ := by ring

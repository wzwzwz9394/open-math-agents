import OMAReductions.R_oeis_a000705_R1_H2_R3_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-- At this scale a base whose ε-th power is two exceeds 2^20. -/
private lemma base_gt_two_pow_twenty {x ε : ℝ} (hx : 1 < x)
    (hε : ε < 1 / 20) (h : x ^ ε = 2) : (2 : ℝ) ^ 20 < x := by
  have hmul : ε * (20 : ℕ) < (1 : ℝ) := by
    norm_num
    linarith
  calc
    (2 : ℝ) ^ 20 = (x ^ ε) ^ 20 := by rw [h]
    _ = x ^ (ε * (20 : ℕ)) := (Real.rpow_mul_natCast (by linarith : 0 ≤ x) ε 20).symm
    _ < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hx hmul
    _ = x := Real.rpow_one x

theorem OMA.solution : OMA.R_oeis_a000705_R1_H2_R3_H2_R1_H1_R1.H1 := by
  intro p q b hbound hp _ _ _ ε _ hε _ h
  have hx : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hsmall : (p : ℝ) ≤ 300 := by exact_mod_cast hbound
  exact False.elim ((not_lt_of_ge (hsmall.trans (by norm_num : (300 : ℝ) ≤ 2 ^ 20)))
    (base_gt_two_pow_twenty hx hε h))

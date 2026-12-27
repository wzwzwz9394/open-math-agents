-- Credit: @Zihanbubu; @wwise657
-- Source: https://oeis.org/A379151

import OMAReductions.R_oeis_a379151_R2_H1_R1_H1_R1
open Finset
private theorem key (f : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Icc 1 n, ∑ j ∈ range (2*k), Real.sin (f k j))^2 ≤
    (n : ℝ) * (∑ k ∈ Icc 1 n, ∑ j ∈ range (2*k), ∑ l ∈ range (2*k),
       Real.cos (f k j - f k l)) := by
  have row (k : ℕ) :
      (∑ j ∈ range (2*k), Real.sin (f k j))^2 ≤
      ∑ j ∈ range (2*k), ∑ l ∈ range (2*k), Real.cos (f k j - f k l) := by
    simp_rw [Real.cos_sub]
    simp_rw [Finset.sum_add_distrib]
    rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum]
    nlinarith [sq_nonneg (∑ j ∈ range (2*k), Real.cos (f k j))]
  have h := sq_sum_le_card_mul_sum_sq (s := Icc 1 n)
    (f := fun k => ∑ j ∈ range (2*k), Real.sin (f k j))
  have hc : (Icc 1 n).card = n := by simp
  rw [hc] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => row k) (Nat.cast_nonneg _))

theorem OMA.solution : OMA.R_oeis_a379151_R2_H1_R1_H1_R1.H1 := key

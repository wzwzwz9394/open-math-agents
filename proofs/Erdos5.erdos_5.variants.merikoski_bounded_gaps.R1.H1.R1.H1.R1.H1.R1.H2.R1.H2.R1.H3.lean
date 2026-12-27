import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Split a logarithmic divisor sum into a truncated sum and its tail. -/

-- Credit: @bigdegenenergy

open Finset OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro u n hn hu0
  have hzero : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) = 0 := by
    rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply_ne (by omega)]
    norm_num
  have hsum := ArithmeticFunction.sum_moebius_mul_log_eq (n := n)
  have hfull : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (u / d)) =
      ArithmeticFunction.vonMangoldt n := by
    calc
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (u / d) =
          ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * (Real.log u - Real.log d) := by
        apply sum_congr rfl
        intro d hd
        have hd0 : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
        rw [Real.log_div hu0.ne' hd0.ne']
      _ = ArithmeticFunction.vonMangoldt n := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hzero, zero_mul, zero_sub]
        simpa only [ArithmeticFunction.log_apply, neg_neg] using congrArg Neg.neg hsum
  have hsplit :
      (∑ d ∈ n.divisors, if (d : ℝ) ≤ u then
        (ArithmeticFunction.moebius d : ℝ) * Real.log (u / d) else 0) -
        (∑ d ∈ n.divisors, if u < (d : ℝ) then
          (ArithmeticFunction.moebius d : ℝ) * Real.log ((d : ℝ) / u) else 0) =
        ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (u / d) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro d hd
    by_cases hdu : (d : ℝ) ≤ u
    · simp only [if_pos hdu, if_neg (not_lt_of_ge hdu), sub_zero]
    · simp only [if_neg hdu, if_pos (lt_of_not_ge hdu)]
      have hd0 : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
      rw [Real.log_div hd0.ne' hu0.ne', Real.log_div hu0.ne' hd0.ne']
      ring
  exact (sub_eq_iff_eq_add.mp (hsplit.trans hfull))

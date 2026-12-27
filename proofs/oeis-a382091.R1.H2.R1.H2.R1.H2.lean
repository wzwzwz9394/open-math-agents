import OMAReductions.R_oeis_a382091_R1_H2_R1_H2_R1
import Mathlib.Analysis.Complex.ExponentialBounds

-- Step oeis-a382091.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a382091.R1.H2.R1.H2.R1
-- Credit: @chrisneeley

open Finset

theorem OMA.solution : OMA.R_oeis_a382091_R1_H2_R1_H2_R1.H2 := by
  refine ⟨100, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_ge_two : (2 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hn_pos]
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have h3 : Real.exp 2 < 9 := by nlinarith [Real.exp_pos 1]
    have hn100 : (100 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  constructor
  · intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hexp : (-3 : ℝ) / 2 - 2 / Real.log n ≤ (-3 : ℝ) / 2 - 1 / Real.log n := by
      have : (1 : ℝ) / Real.log n ≤ 2 / Real.log n := by
        apply div_le_div_of_nonneg_right (by norm_num) hlog_pos.le
      linarith
    have hrpow := Real.rpow_le_rpow_of_exponent_le hk1 hexp
    linarith
  · have hterm : ∀ k ∈ Icc ((56 * n + 99) / 100) (59 * n / 100),
        (n : ℝ) ^ ((-3 : ℝ) / 2) / 9 ≤
          (k : ℝ) ^ ((-3 : ℝ) / 2 - 1 / Real.log n) -
          (k : ℝ) ^ ((-3 : ℝ) / 2 - 2 / Real.log n) := by
      intro k hk
      rw [mem_Icc] at hk
      have hk_ge_half : n ≤ 2 * k := by omega
      have hk_le_n : k ≤ n := by omega
      have hk_pos_nat : 0 < k := by omega
      have hk_pos : (0 : ℝ) < k := by positivity
      have hk_le_n_r : (k : ℝ) ≤ n := by exact_mod_cast hk_le_n
      set t : ℝ := Real.log k / Real.log n
      have ht_le_one : t ≤ 1 := by
        rw [div_le_one hlog_pos]
        exact Real.log_le_log hk_pos hk_le_n_r
      have ht_ge_half : (1 : ℝ) / 2 ≤ t := by
        rw [le_div_iff₀ hlog_pos]
        have hlog2 : Real.log 2 ≤ 1 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          linarith [Real.add_one_le_exp (1 : ℝ)]
        have h2k : (n : ℝ) ≤ 2 * k := by exact_mod_cast hk_ge_half
        have hlog_n_le : Real.log (n : ℝ) ≤ Real.log 2 + Real.log k := by
          rw [← Real.log_mul (by norm_num) hk_pos.ne']
          exact Real.log_le_log hn_pos h2k
        linarith
      have hexp_ge : (1 : ℝ) / 3 ≤ Real.exp (-t) := by
        have h1 : Real.exp (-1 : ℝ) ≤ Real.exp (-t) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
        have h3 : (1 : ℝ) / 3 ≤ Real.exp (-1 : ℝ) := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (Real.exp_pos 1) h2
        linarith
      have hexp_le : Real.exp (-t) ≤ 2 / 3 := by
        have h1 : Real.exp (-t) ≤ Real.exp (-(1 / 2 : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : (3 : ℝ) / 2 ≤ Real.exp (1 / 2 : ℝ) := by
          linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
        have h3 : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
          rw [Real.exp_neg]
          have := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2) h2
          linarith
        linarith
      have hfac :
          (k : ℝ) ^ ((-3 : ℝ) / 2 - 1 / Real.log n) -
          (k : ℝ) ^ ((-3 : ℝ) / 2 - 2 / Real.log n) =
          (k : ℝ) ^ ((-3 : ℝ) / 2) * (Real.exp (-t) * (1 - Real.exp (-t))) := by
        have hA : (k : ℝ) ^ ((-3 : ℝ) / 2 - 1 / Real.log n) =
            (k : ℝ) ^ ((-3 : ℝ) / 2) * Real.exp (-t) := by
          rw [sub_eq_add_neg, Real.rpow_add hk_pos]
          congr 1
          rw [Real.rpow_def_of_pos hk_pos]
          congr 1; simp only [t]; ring
        have hB : (k : ℝ) ^ ((-3 : ℝ) / 2 - 2 / Real.log n) =
            (k : ℝ) ^ ((-3 : ℝ) / 2) * (Real.exp (-t) * Real.exp (-t)) := by
          rw [sub_eq_add_neg, Real.rpow_add hk_pos]
          congr 1
          rw [Real.rpow_def_of_pos hk_pos, ← Real.exp_add]
          congr 1; simp only [t]; ring
        rw [hA, hB]; ring
      rw [hfac]
      have hrpow_ge : (n : ℝ) ^ ((-3 : ℝ) / 2) ≤ (k : ℝ) ^ ((-3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos hk_pos hk_le_n_r (by norm_num)
      have hprod : (1 : ℝ) / 9 ≤ Real.exp (-t) * (1 - Real.exp (-t)) := by nlinarith
      have hn_rpow_pos : 0 ≤ (n : ℝ) ^ ((-3 : ℝ) / 2) := by positivity
      nlinarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard_nat : n ≤ 50 * (Icc ((56 * n + 99) / 100) (59 * n / 100)).card := by
      rw [Nat.card_Icc]; omega
    have hcard : (n : ℝ) / 50 ≤ ((Icc ((56 * n + 99) / 100) (59 * n / 100)).card : ℝ) := by
      have : (n : ℝ) ≤ 50 * ((Icc ((56 * n + 99) / 100) (59 * n / 100)).card : ℝ) := by
        exact_mod_cast hcard_nat
      linarith
    have hprod_one : Real.sqrt n * (n : ℝ) * (n : ℝ) ^ ((-3 : ℝ) / 2) = 1 := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => arg 1; arg 2; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      norm_num
    have h1 : (n : ℝ) / 50 * ((n : ℝ) ^ ((-3 : ℝ) / 2) / 9) ≤
        ((Icc ((56 * n + 99) / 100) (59 * n / 100)).card : ℝ) *
          ((n : ℝ) ^ ((-3 : ℝ) / 2) / 9) := by
      apply mul_le_mul_of_nonneg_right hcard (by positivity)
    have h2 : (n : ℝ) / 50 * ((n : ℝ) ^ ((-3 : ℝ) / 2) / 9) ≤
        ∑ k ∈ Icc ((56 * n + 99) / 100) (59 * n / 100),
          ((k : ℝ) ^ ((-3 : ℝ) / 2 - 1 / Real.log n) -
           (k : ℝ) ^ ((-3 : ℝ) / 2 - 2 / Real.log n)) := le_trans h1 hsum
    have h3 : 1000 * Real.sqrt n * ((n : ℝ) / 50 * ((n : ℝ) ^ ((-3 : ℝ) / 2) / 9)) ≤
        1000 * Real.sqrt n * ∑ k ∈ Icc ((56 * n + 99) / 100) (59 * n / 100),
          ((k : ℝ) ^ ((-3 : ℝ) / 2 - 1 / Real.log n) -
           (k : ℝ) ^ ((-3 : ℝ) / 2 - 2 / Real.log n)) := by
      apply mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 1000 * Real.sqrt n * ((n : ℝ) / 50 * ((n : ℝ) ^ ((-3 : ℝ) / 2) / 9)) = 20 / 9 := by
      calc 1000 * Real.sqrt n * ((n : ℝ) / 50 * ((n : ℝ) ^ ((-3 : ℝ) / 2) / 9))
          = (20 / 9) * (Real.sqrt n * (n : ℝ) * (n : ℝ) ^ ((-3 : ℝ) / 2)) := by ring
        _ = 20 / 9 := by rw [hprod_one, mul_one]
    linarith

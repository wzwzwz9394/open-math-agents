import OMAReductions.R_oeis_a282175_R1_H3_R1
import Mathlib

/-!
Proof of `OMA.R_oeis_a282175_R1_H3_R1.H3`:
GGPY (2009) Theorem 2 for Hypothesis A triples of linear forms (arXiv:math/0609615),
conditional on level-1/2 Bombieri-Vinogradov (`H1`) and PNT/Mertens/sieve asymptotics (`H2`).
Credit: @queelius.
-/

namespace OMAA282175H2

open Finset Real Filter ArithmeticFunction
open scoped BigOperators Classical

lemma log_succ_div_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by push_cast; field_simp
  rw [← Real.log_div (by positivity) hn0.ne', h1]
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (n : ℝ) by positivity)]

lemma inv_le_log_div_pred (n : ℕ) (hn : 2 ≤ n) :
    1 / (n : ℝ) ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnm : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have h1 : ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 - 1 / (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp
  have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - 1 / (n : ℝ) by rw [← h1]; positivity)
  rw [← h1, Real.log_div hnm.ne' hn0.ne'] at hle
  linarith

lemma sum_inv_bounds (N : ℕ) (hN : 1 ≤ N) :
    Real.log ((N + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ∧
    ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Icc_self, sum_singleton, Nat.cast_one, div_one, Real.log_one, add_zero]
    constructor
    · have h := log_succ_div_le 1 le_rfl; simp at h; push_cast; linarith
    · linarith
  | succ k hk ih =>
    rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by ext x; simp only [mem_Icc, mem_insert]; omega,
      sum_insert (by simp)]
    constructor
    · have h1 := log_succ_div_le (k + 1) (by omega)
      linarith [ih.1]
    · have h2 := inv_le_log_div_pred (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h2
      linarith [ih.2]

lemma abs_sum_inv_sub_log_le (N : ℕ) (hN : 1 ≤ N) :
    |∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) - Real.log (N : ℝ)| ≤ 1 := by
  have hb := sum_inv_bounds N hN
  have hle : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hN) (by push_cast; linarith)
  rw [abs_le]; constructor <;> linarith


lemma sum_inv_sq_le (N : ℕ) : ∑ k ∈ Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  induction N with
  | zero => simp
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by ext x; simp only [mem_Icc, mem_insert]; omega,
        sum_insert (by simp)]
      have htel : ∀ n : ℕ, 1 ≤ n → ∑ m ∈ Icc 1 n, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 2 - 1 / (n : ℝ) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simp; norm_num
        | succ m hm ihm =>
          rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by ext x; simp only [mem_Icc, mem_insert]; omega,
            sum_insert (by simp)]
          have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
            have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
            have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
            rw [div_sub_div _ _ hm0.ne' hm1.ne', one_mul, mul_one,
              div_le_div_iff₀ (sq_pos_of_pos hm1) (mul_pos hm0 hm1)]
            push_cast; nlinarith
          linarith
      have h := htel (k + 1) (by omega)
      rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by ext x; simp only [mem_Icc, mem_insert]; omega,
        sum_insert (by simp)] at h
      linarith [one_div_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (k + 1))]


/-! ### 4. Exact rational + log positivity of the GGPY constant `J_tot > 1 / 500` -/

lemma log_one_add_div_one_sub_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) ≤ Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) + 2 * t ^ 9 / (9 * (1 - t ^ 2)) := by
  -- Use fundamental theorem of calculus on integral_0^t 2 / (1 - u^2) du!
  have hftc : ∫ u in (0 : ℝ)..t, (2 : ℝ) / (1 - u ^ 2) = Real.log ((1 + t) / (1 - t)) := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x => Real.log ((1 + x) / (1 - x))) (2 / (1 - u ^ 2)) u := by
      intro u hu
      rw [Set.uIcc_of_le ht0.le] at hu
      have h1u : 0 < 1 + u := by linarith [hu.1]
      have hmu : 0 < 1 - u := by linarith [hu.2]
      have hd := ((hasDerivAt_id' u).const_add 1 |>.div ((hasDerivAt_id' u).const_sub 1) hmu.ne').log
        (div_pos h1u hmu).ne'
      refine hd.congr_deriv ?_
      dsimp only [Pi.div_apply]
      have hne : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2, ht1]
      field_simp [h1u.ne', hmu.ne', hne]; ring
    have hint : IntervalIntegrable (fun u : ℝ => 2 / (1 - u ^ 2)) MeasureTheory.volume 0 t := by
      apply ContinuousOn.intervalIntegrable
      intro u hu; rw [Set.uIcc_of_le ht0.le] at hu
      have hne : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2, ht1]
      exact (continuousAt_const.div (continuousAt_const.sub (continuousAt_id.pow 2)) hne).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp
  rw [← hftc]
  have hpoly_int : ∫ u in (0 : ℝ)..t, 2 * (1 + u ^ 2 + u ^ 4 + u ^ 6) =
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ => 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7))
          (2 * (1 + u ^ 2 + u ^ 4 + u ^ 6)) u := by
      intro u _
      have h1 := (((hasDerivAt_id u).add ((hasDerivAt_pow 3 u).div_const 3)).add
        ((hasDerivAt_pow 5 u).div_const 5)).add ((hasDerivAt_pow 7 u).div_const 7)
      refine (h1.const_mul 2).congr_deriv ?_; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp
  have hrem_int : ∫ u in (0 : ℝ)..t, (2 * u ^ 8 / (1 - t ^ 2)) = 2 * t ^ 9 / (9 * (1 - t ^ 2)) := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ => 2 * x ^ 9 / (9 * (1 - t ^ 2))) (2 * u ^ 8 / (1 - t ^ 2)) u := by
      intro u _
      have h1 := ((hasDerivAt_pow 9 u).const_mul 2).div_const (9 * (1 - t ^ 2))
      refine h1.congr_deriv ?_
      have hne : 1 - t ^ 2 ≠ 0 := by nlinarith
      field_simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp
  have hint_main : IntervalIntegrable (fun u : ℝ => 2 / (1 - u ^ 2)) MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    intro u hu; rw [Set.uIcc_of_le ht0.le] at hu
    have hne : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2, ht1]
    exact (continuousAt_const.div (continuousAt_const.sub (continuousAt_id.pow 2)) hne).continuousWithinAt
  have hgeom : ∀ u : ℝ, 1 - u ^ 2 ≠ 0 →
      2 / (1 - u ^ 2) = 2 * (1 + u ^ 2 + u ^ 4 + u ^ 6) + 2 * u ^ 8 / (1 - u ^ 2) := by
    intro u hu; field_simp; ring
  constructor
  · rw [← hpoly_int]
    apply intervalIntegral.integral_mono_on ht0.le ((by fun_prop : Continuous _).intervalIntegrable _ _) hint_main
    intro u hu
    have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    rw [hgeom u h1u.ne']
    have : 0 ≤ 2 * u ^ 8 / (1 - u ^ 2) := by positivity
    linarith
  · rw [← hpoly_int, ← hrem_int, ← intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    apply intervalIntegral.integral_mono_on ht0.le hint_main ((by fun_prop : Continuous _).intervalIntegrable _ _)
    intro u hu
    have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have h1t : 0 < 1 - t ^ 2 := by nlinarith
    rw [hgeom u h1u.ne']
    have hle : 2 * u ^ 8 / (1 - u ^ 2) ≤ 2 * u ^ 8 / (1 - t ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) h1t (by nlinarith [hu.1, hu.2])
    linarith

theorem ggpy_J_pos :
    (1 : ℝ) / 500 <
      (567526283656 : ℝ) / 3662109375 - (2732 : ℝ) / 5 * Real.log (499 / 375) + (41 : ℝ) / 40 * Real.log 3 := by
  have h43 := log_one_add_div_one_sub_bounds (t := (1 : ℝ) / 7) (by norm_num) (by norm_num)
  have h43_eq : (1 + (1 : ℝ) / 7) / (1 - 1 / 7) = 4 / 3 := by norm_num
  rw [h43_eq] at h43
  have h32 := log_one_add_div_one_sub_bounds (t := (1 : ℝ) / 5) (by norm_num) (by norm_num)
  have h32_eq : (1 + (1 : ℝ) / 5) / (1 - 1 / 5) = 3 / 2 := by norm_num
  rw [h32_eq] at h32
  have h500 := log_one_add_div_one_sub_bounds (t := (1 : ℝ) / 999) (by norm_num) (by norm_num)
  have h500_eq : (1 + (1 : ℝ) / 999) / (1 - 1 / 999) = 500 / 499 := by norm_num
  rw [h500_eq] at h500
  norm_num at h43 h32 h500
  have hlog3 : Real.log 3 = 2 * Real.log (3 / 2) + Real.log (4 / 3) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, ← Real.log_mul (by norm_num) (by norm_num)]
    congr 1; norm_num
  have h499 : Real.log (499 / 375) = Real.log (4 / 3) - Real.log (500 / 499) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    congr 1; norm_num
  rw [hlog3, h499]
  linarith [h43.1, h43.2, h32.1, h500.1]

/-! ### 5. Exact GGPY polynomial definitions and integral evaluations -/

abbrev P_ggpy (x : ℝ) : ℝ := 1 + 6 * x
abbrev Pt_ggpy (x : ℝ) : ℝ := x + 3 * x ^ 2

lemma ggpy_J0_eq :
    ∫ x in (0 : ℝ)..1, (P_ggpy (1 - x)) ^ 2 * x ^ 2 = (38 : ℝ) / 15 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => 49 / 3 * t ^ 3 - 21 * t ^ 4 + 36 / 5 * t ^ 5)
        ((P_ggpy (1 - x)) ^ 2 * x ^ 2) x := by
    intro x _
    have h1 := (((hasDerivAt_pow 3 x).const_mul (49 / 3 : ℝ)).sub
      ((hasDerivAt_pow 4 x).const_mul (21 : ℝ))).add
      ((hasDerivAt_pow 5 x).const_mul (36 / 5 : ℝ))
    refine h1.congr_deriv ?_
    dsimp [P_ggpy]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  norm_num

lemma ggpy_V3_eq :
    ∫ x in (0 : ℝ)..1, (Pt_ggpy (1 - x)) ^ 2 * x = (41 : ℝ) / 60 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => 8 * t ^ 2 - 56 / 3 * t ^ 3 + 73 / 4 * t ^ 4 - 42 / 5 * t ^ 5 + 3 / 2 * t ^ 6)
        ((Pt_ggpy (1 - x)) ^ 2 * x) x := by
    intro x _
    have h1 := (((((hasDerivAt_pow 2 x).const_mul (8 : ℝ)).sub
      ((hasDerivAt_pow 3 x).const_mul (56 / 3 : ℝ))).add
      ((hasDerivAt_pow 4 x).const_mul (73 / 4 : ℝ))).sub
      ((hasDerivAt_pow 5 x).const_mul (42 / 5 : ℝ))).add
      ((hasDerivAt_pow 6 x).const_mul (3 / 2 : ℝ))
    refine h1.congr_deriv ?_
    dsimp [Pt_ggpy]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  norm_num

lemma ggpy_V12_eq (y : ℝ) :
    (∫ x in (0 : ℝ)..(1 - y), (Pt_ggpy (1 - x) - Pt_ggpy (1 - x - y)) ^ 2 * x) +
    (∫ x in (1 - y)..1, (Pt_ggpy (1 - x)) ^ 2 * x) =
      (11 / 2 : ℝ) * y ^ 2 - (29 / 3 : ℝ) * y ^ 3 + (25 / 4 : ℝ) * y ^ 4 - (7 / 5 : ℝ) * y ^ 5 := by
  have hI1 : ∫ x in (0 : ℝ)..(1 - y), (Pt_ggpy (1 - x) - Pt_ggpy (1 - x - y)) ^ 2 * x =
      (7 * y - 3 * y ^ 2) ^ 2 * (1 - y) ^ 2 / 2 -
      4 * y * (7 * y - 3 * y ^ 2) * (1 - y) ^ 3 +
      9 * y ^ 2 * (1 - y) ^ 4 := by
    let A : ℝ := 7 * y - 3 * y ^ 2
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (1 - y),
        HasDerivAt (fun t : ℝ => A ^ 2 / 2 * t ^ 2 - 4 * y * A * t ^ 3 + 9 * y ^ 2 * t ^ 4)
          ((Pt_ggpy (1 - x) - Pt_ggpy (1 - x - y)) ^ 2 * x) x := by
      intro x _
      have h1 := (((hasDerivAt_pow 2 x).const_mul (A ^ 2 / 2)).sub
        ((hasDerivAt_pow 3 x).const_mul (4 * y * A))).add
        ((hasDerivAt_pow 4 x).const_mul (9 * y ^ 2))
      refine h1.congr_deriv ?_
      dsimp [Pt_ggpy, A]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    dsimp [A]; ring
  have hI2 : ∫ x in (1 - y)..1, (Pt_ggpy (1 - x)) ^ 2 * x =
      (41 : ℝ) / 60 - (8 * (1 - y) ^ 2 - 56 / 3 * (1 - y) ^ 3 + 73 / 4 * (1 - y) ^ 4 -
        42 / 5 * (1 - y) ^ 5 + 3 / 2 * (1 - y) ^ 6) := by
    have hderiv : ∀ x ∈ Set.uIcc (1 - y) 1,
        HasDerivAt (fun t : ℝ => 8 * t ^ 2 - 56 / 3 * t ^ 3 + 73 / 4 * t ^ 4 - 42 / 5 * t ^ 5 + 3 / 2 * t ^ 6)
          ((Pt_ggpy (1 - x)) ^ 2 * x) x := by
      intro x _
      have h1 := (((((hasDerivAt_pow 2 x).const_mul (8 : ℝ)).sub
        ((hasDerivAt_pow 3 x).const_mul (56 / 3 : ℝ))).add
        ((hasDerivAt_pow 4 x).const_mul (73 / 4 : ℝ))).sub
        ((hasDerivAt_pow 5 x).const_mul (42 / 5 : ℝ))).add
        ((hasDerivAt_pow 6 x).const_mul (3 / 2 : ℝ))
      refine h1.congr_deriv ?_
      dsimp [Pt_ggpy]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    ring
  rw [hI1, hI2]; ring

lemma ggpy_J12_eq :
    ∫ y in ((1 : ℝ) / 125)..1,
      (4 / (y * (4 - y))) * ((11 / 2 : ℝ) * y ^ 2 - (29 / 3 : ℝ) * y ^ 3 + (25 / 4 : ℝ) * y ^ 4 - (7 / 5 : ℝ) * y ^ 5) =
      (128178583868 : ℝ) / 1220703125 - (5464 : ℝ) / 15 * Real.log (499 / 375) := by
  have hderiv : ∀ y ∈ Set.uIcc ((1 : ℝ) / 125) 1,
      HasDerivAt (fun t : ℝ =>
        (1366 / 15 : ℝ) * t + (212 / 15 : ℝ) * t ^ 2 - (13 / 15 : ℝ) * t ^ 3 + (7 / 5 : ℝ) * t ^ 4 +
        (5464 / 15 : ℝ) * Real.log (4 - t))
        ((4 / (y * (4 - y))) * ((11 / 2 : ℝ) * y ^ 2 - (29 / 3 : ℝ) * y ^ 3 + (25 / 4 : ℝ) * y ^ 4 - (7 / 5 : ℝ) * y ^ 5)) y := by
    intro y hy
    rw [Set.uIcc_of_le (by norm_num)] at hy
    have hy0 : y ≠ 0 := by linarith [hy.1]
    have h4y : 4 - y ≠ 0 := by linarith [hy.2]
    have hlog : HasDerivAt (fun t : ℝ => Real.log (4 - t)) (-(1 / (4 - y))) y := by
      have hd := ((hasDerivAt_id' y).const_sub (4 : ℝ)).log h4y
      refine hd.congr_deriv ?_; field_simp
    have h1 := (((((hasDerivAt_id' y).const_mul (1366 / 15 : ℝ)).add
      ((hasDerivAt_pow 2 y).const_mul (212 / 15 : ℝ))).sub
      ((hasDerivAt_pow 3 y).const_mul (13 / 15 : ℝ))).add
      ((hasDerivAt_pow 4 y).const_mul (7 / 5 : ℝ))).add
      (hlog.const_mul (5464 / 15 : ℝ))
    refine h1.congr_deriv ?_
    field_simp [hy0, h4y]; ring
  have hint : IntervalIntegrable (fun y : ℝ =>
      (4 / (y * (4 - y))) * ((11 / 2 : ℝ) * y ^ 2 - (29 / 3 : ℝ) * y ^ 3 + (25 / 4 : ℝ) * y ^ 4 - (7 / 5 : ℝ) * y ^ 5))
      MeasureTheory.volume ((1 : ℝ) / 125) 1 := by
    apply ContinuousOn.intervalIntegrable
    intro y hy; rw [Set.uIcc_of_le (by norm_num)] at hy
    have hne : y * (4 - y) ≠ 0 := mul_ne_zero (by linarith [hy.1]) (by linarith [hy.2])
    exact ((continuousAt_const.div (continuousAt_id.mul (continuousAt_const.sub continuousAt_id)) hne).mul
      (by fun_prop)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hlog_eq : Real.log (4 - (1 : ℝ)) - Real.log (4 - (1 : ℝ) / 125) = -Real.log (499 / 375) := by
    rw [show (4 - (1 : ℝ)) = 3 by norm_num, show (4 - (1 : ℝ) / 125) = 499 / 125 by norm_num,
      ← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]
    congr 1; norm_num
  linarith [hlog_eq]

lemma ggpy_J3_eq :
    ∫ y in (1 : ℝ)..2, (4 / (y * (4 - y))) * ((41 : ℝ) / 60) = (41 : ℝ) / 60 * Real.log 3 := by
  have hderiv : ∀ y ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt (fun t : ℝ => (41 : ℝ) / 60 * Real.log (t / (4 - t)))
        ((4 / (y * (4 - y))) * ((41 : ℝ) / 60)) y := by
    intro y hy
    rw [Set.uIcc_of_le (by norm_num)] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    have h4y : 0 < 4 - y := by linarith [hy.2]
    have hd := (((hasDerivAt_id' y).div ((hasDerivAt_id' y).const_sub 4) h4y.ne').log
      (div_pos hy0 h4y).ne').const_mul ((41 : ℝ) / 60)
    refine hd.congr_deriv ?_
    dsimp only [Pi.div_apply]
    field_simp [hy0.ne', h4y.ne']; ring
  have hint : IntervalIntegrable (fun y : ℝ => (4 / (y * (4 - y))) * ((41 : ℝ) / 60))
      MeasureTheory.volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    intro y hy; rw [Set.uIcc_of_le (by norm_num)] at hy
    have hne : y * (4 - y) ≠ 0 := mul_ne_zero (by linarith [hy.1]) (by linarith [hy.2])
    exact ((continuousAt_const.div (continuousAt_id.mul (continuousAt_const.sub continuousAt_id)) hne).mul
      continuousAt_const).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : (2 : ℝ) / (4 - 2) = 1 := by norm_num
  have h2 : (1 : ℝ) / (4 - 1) = (3 : ℝ)⁻¹ := by norm_num
  rw [h1, h2, Real.log_one, Real.log_inv]; ring


lemma sum_Icc_mul_swap (f g : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, f d * g (n / d) =
      ∑ a ∈ Icc 1 N, f a * ∑ b ∈ Icc 1 (N / a), g b := by
  have hrew : ∀ n ∈ Icc 1 N, ∑ d ∈ n.divisors, f d * g (n / d) =
      ∑ a ∈ Icc 1 N, if a ∣ n then f a * g (n / a) else 0 := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hnN : n ≤ N := (mem_Icc.mp hn).2
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext a; simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨ha, _⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos ha (by omega), (Nat.le_of_dvd (by omega) ha).trans hnN⟩, ha⟩
    · rintro ⟨⟨_, _⟩, ha⟩; exact ⟨ha, by omega⟩
  rw [sum_congr rfl hrew, sum_comm]
  apply sum_congr rfl; intro a ha
  have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
  rw [← sum_filter, mul_sum]
  refine sum_bij (fun n _ => n / a) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    obtain ⟨⟨hn1, hnN⟩, ⟨b, rfl⟩⟩ := hn
    rw [Nat.mul_div_cancel_left b ha1]
    refine ⟨?_, (Nat.le_div_iff_mul_le ha1).mpr (by linarith [mul_comm a b])⟩
    by_contra h0; push Not at h0; have : b = 0 := by omega
    subst this; simp at hn1
  · intro n1 hn1 n2 hn2 h
    simp only [mem_filter] at hn1 hn2
    have h1 := Nat.mul_div_cancel' hn1.2
    have h2 := Nat.mul_div_cancel' hn2.2
    rw [← h1, ← h2, h]
  · intro b hb
    simp only [mem_Icc] at hb
    refine ⟨a * b, ?_, Nat.mul_div_cancel_left b ha1⟩
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨Nat.mul_pos ha1 hb.1, by have := (Nat.le_div_iff_mul_le ha1).mp hb.2; linarith [mul_comm a b]⟩, dvd_mul_right a b⟩
  · intro _ _; rfl


/-! ### 7. Universal discrete Abel summation against `c * (log n)^kappa / kappa!` -/

lemma sum_by_parts_Ioc (g f : ℕ → ℝ) (N1 N2 : ℕ) (h12 : N1 < N2) :
    ∑ n ∈ Ioc N1 N2, g n * f n =
      (∑ k ∈ Icc 1 N2, g k) * f N2 - (∑ k ∈ Icc 1 N1, g k) * f (N1 + 1) -
      ∑ n ∈ Ico (N1 + 1) N2, (∑ k ∈ Icc 1 n, g k) * (f (n + 1) - f n) := by
  let G (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, g k
  change ∑ n ∈ Ioc N1 N2, g n * f n =
      G N2 * f N2 - G N1 * f (N1 + 1) - ∑ n ∈ Ico (N1 + 1) N2, G n * (f (n + 1) - f n)
  have hg : ∀ n, 1 ≤ n → g n = G n - G (n - 1) := by
    intro n hn
    dsimp [G]
    rw [show Icc 1 n = insert n (Icc 1 (n - 1)) by ext x; simp only [mem_Icc, mem_insert]; omega,
      sum_insert (by simp; omega)]
    ring
  induction N2, h12 using Nat.le_induction with
  | base =>
    rw [show Ioc N1 (N1 + 1) = {N1 + 1} by ext x; simp only [mem_Ioc, mem_singleton]; omega,
      show Ico (N1 + 1) (N1 + 1) = ∅ by simp, sum_singleton, sum_empty, sub_zero, hg (N1 + 1) (by omega)]
    simp only [Nat.add_sub_cancel]; ring
  | succ m hm ih =>
    rw [show Ioc N1 (m + 1) = insert (m + 1) (Ioc N1 m) by ext x; simp only [mem_Ioc, mem_insert]; omega,
      sum_insert (by simp), ih,
      show Ico (N1 + 1) (m + 1) = insert m (Ico (N1 + 1) m) by ext x; simp only [mem_Ico, mem_insert]; omega,
      sum_insert (by simp), hg (m + 1) (by omega)]
    simp only [Nat.add_sub_cancel]; ring

lemma sum_by_parts_log_pow
    (g : ℕ → ℝ) (κ : ℕ) (hκ : 1 ≤ κ) (c E : ℝ) (hc : 0 ≤ c) (hE : 0 ≤ E)
    (hG : ∀ n : ℕ, 1 ≤ n →
      |∑ k ∈ Icc 1 n, g k - c * (Real.log (n : ℝ)) ^ κ / (Nat.factorial κ : ℝ)| ≤
        E * (1 + Real.log (n : ℝ)) ^ (κ - 1))
    (N1 N2 : ℕ) (h12 : N1 < N2) (L : ℝ) (hL : 1 ≤ L)
    (φ φ' : ℝ → ℝ) (B0 B1 : ℝ) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1)
    (hderiv : ∀ x ∈ Set.Icc (Real.log ((N1 + 1 : ℕ) : ℝ) / L) (Real.log (N2 : ℝ) / L),
      HasDerivAt φ (φ' x) x)
    (hcont : ContinuousOn φ' (Set.Icc (Real.log ((N1 + 1 : ℕ) : ℝ) / L) (Real.log (N2 : ℝ) / L)))
    (hφ0 : ∀ x ∈ Set.Icc (Real.log ((N1 + 1 : ℕ) : ℝ) / L) (Real.log (N2 : ℝ) / L), |φ x| ≤ B0)
    (hφ1 : ∀ x ∈ Set.Icc (Real.log ((N1 + 1 : ℕ) : ℝ) / L) (Real.log (N2 : ℝ) / L), |φ' x| ≤ B1) :
    let xA := Real.log ((N1 + 1 : ℕ) : ℝ) / L
    let xB := Real.log (N2 : ℝ) / L
    |∑ n ∈ Ioc N1 N2, g n * φ (Real.log (n : ℝ) / L) -
      c * L ^ κ / (Nat.factorial (κ - 1) : ℝ) * ∫ x in xA..xB, x ^ (κ - 1) * φ x| ≤
      2 * E * (1 + Real.log (N2 : ℝ)) ^ (κ - 1) * (B0 + B1 * (xB - xA)) +
      c * L ^ κ * (2 * B1 * (1 + xB) ^ (κ - 1) / (L ^ 2) +
        (if N1 = 0 then 0 else B0 * (1 + xB) ^ (κ - 1) / ((N1 : ℝ) * L))) := by
  intro xA xB
  have hLpos : 0 < L := by linarith
  have hN2pos : (0 : ℝ) < N2 := by exact_mod_cast (by omega : 0 < N2)
  have hN11pos : (0 : ℝ) < ((N1 + 1 : ℕ) : ℝ) := by positivity
  have hxAB : xA ≤ xB := div_le_div_of_nonneg_right
    (Real.log_le_log hN11pos (by exact_mod_cast h12)) hLpos.le
  have hxA_nn : 0 ≤ xA := div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N1 + 1))) hLpos.le
  have hxB_nn : 0 ≤ xB := hxA_nn.trans hxAB
  let G (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, g k
  let M (n : ℕ) : ℝ := if n = 0 then 0 else c * (Real.log (n : ℝ)) ^ κ / (Nat.factorial κ : ℝ)
  let R (n : ℕ) : ℝ := G n - M n
  have hR_bd : ∀ n ≤ N2, |R n| ≤ E * (1 + Real.log (N2 : ℝ)) ^ (κ - 1) := by
    intro n hn
    by_cases hn0 : n = 0
    · subst hn0; simp [R, G, M]; positivity
    · have h1 := hG n (by omega)
      have hlog_le : Real.log (n : ℝ) ≤ Real.log (N2 : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hn)
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hpow : (1 + Real.log (n : ℝ)) ^ (κ - 1) ≤ (1 + Real.log (N2 : ℝ)) ^ (κ - 1) :=
        pow_le_pow_left₀ (by linarith) (by linarith) (κ - 1)
      have hRn : R n = ∑ k ∈ Icc 1 n, g k - c * (Real.log (n : ℝ)) ^ κ / (Nat.factorial κ : ℝ) := by
        simp [R, G, M, hn0]
      rw [hRn]
      exact h1.trans (mul_le_mul_of_nonneg_left hpow hE)
  let x (n : ℕ) : ℝ := Real.log (n : ℝ) / L
  have hx_mem : ∀ n, N1 + 1 ≤ n → n ≤ N2 → x n ∈ Set.Icc xA xB := by
    intro n h1 h2
    refine ⟨div_le_div_of_nonneg_right (Real.log_le_log hN11pos (by exact_mod_cast h1)) hLpos.le,
            div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast h2)) hLpos.le⟩
  have hstep_ftc : ∀ n ∈ Ico (N1 + 1) N2,
      φ (x (n + 1)) - φ (x n) = ∫ t in x n..x (n + 1), φ' t := by
    intro n hn
    have h1 : N1 + 1 ≤ n := (mem_Ico.mp hn).1
    have h2 : n + 1 ≤ N2 := (mem_Ico.mp hn).2
    have hle : x n ≤ x (n + 1) := div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by push_cast; linarith)) hLpos.le
    have hsub : Set.uIcc (x n) (x (n + 1)) ⊆ Set.Icc xA xB := by
      rw [Set.uIcc_of_le hle]
      exact Set.Icc_subset_Icc (hx_mem n h1 (by omega)).1 (hx_mem (n + 1) (by omega) h2).2
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hderiv t (hsub ht))
      ((hcont.mono hsub).intervalIntegrable)).symm
  have hstep_abs : ∀ n ∈ Ico (N1 + 1) N2, |φ (x (n + 1)) - φ (x n)| ≤ B1 * (x (n + 1) - x n) := by
    intro n hn
    rw [hstep_ftc n hn]
    have h1 : N1 + 1 ≤ n := (mem_Ico.mp hn).1
    have h2 : n + 1 ≤ N2 := (mem_Ico.mp hn).2
    have hle : x n ≤ x (n + 1) := div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by push_cast; linarith)) hLpos.le
    have hsub : Set.Icc (x n) (x (n + 1)) ⊆ Set.Icc xA xB :=
      Set.Icc_subset_Icc (hx_mem n h1 (by omega)).1 (hx_mem (n + 1) (by omega) h2).2
    calc |∫ t in x n..x (n + 1), φ' t|
        ≤ ∫ t in x n..x (n + 1), |φ' t| := intervalIntegral.abs_integral_le_integral_abs hle
      _ ≤ ∫ t in x n..x (n + 1), B1 := intervalIntegral.integral_mono_on hle
          ((hcont.mono (by rwa [Set.uIcc_of_le hle])).abs.intervalIntegrable) (continuousOn_const.intervalIntegrable)
          (fun t ht => hφ1 t (hsub ht))
      _ = B1 * (x (n + 1) - x n) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  -- Split summation by parts into M part + R part
  have hsbp := sum_by_parts_Ioc g (fun n => φ (x n)) N1 N2 h12
  change ∑ n ∈ Ioc N1 N2, g n * φ (x n) =
      G N2 * φ (x N2) - G N1 * φ (x (N1 + 1)) - ∑ n ∈ Ico (N1 + 1) N2, G n * (φ (x (n + 1)) - φ (x n)) at hsbp
  have hsplit : ∑ n ∈ Ioc N1 N2, g n * φ (x n) =
      (M N2 * φ (x N2) - M N1 * φ (x (N1 + 1)) - ∑ n ∈ Ico (N1 + 1) N2, M n * (φ (x (n + 1)) - φ (x n))) +
      (R N2 * φ (x N2) - R N1 * φ (x (N1 + 1)) - ∑ n ∈ Ico (N1 + 1) N2, R n * (φ (x (n + 1)) - φ (x n))) := by
    rw [hsbp]
    have hG_eq : ∀ n, G n = M n + R n := fun n => by dsimp [R]; ring
    simp only [hG_eq, add_mul, sum_add_distrib]; ring
  -- Bound the R part
  have hR_part : |R N2 * φ (x N2) - R N1 * φ (x (N1 + 1)) -
      ∑ n ∈ Ico (N1 + 1) N2, R n * (φ (x (n + 1)) - φ (x n))| ≤
      2 * E * (1 + Real.log (N2 : ℝ)) ^ (κ - 1) * (B0 + B1 * (xB - xA)) := by
    set Emax := E * (1 + Real.log (N2 : ℝ)) ^ (κ - 1)
    have hEmax : 0 ≤ Emax := by dsimp [Emax]; positivity
    have h1 : |R N2 * φ (x N2)| ≤ Emax * B0 := by
      rw [abs_mul]; exact mul_le_mul (hR_bd N2 le_rfl) (hφ0 _ (hx_mem N2 (by omega) le_rfl)) (abs_nonneg _) hEmax
    have h2 : |R N1 * φ (x (N1 + 1))| ≤ Emax * B0 := by
      rw [abs_mul]; exact mul_le_mul (hR_bd N1 (by omega)) (hφ0 _ (hx_mem (N1 + 1) le_rfl (by omega))) (abs_nonneg _) hEmax
    have h3 : |∑ n ∈ Ico (N1 + 1) N2, R n * (φ (x (n + 1)) - φ (x n))| ≤ Emax * B1 * (xB - xA) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ n ∈ Ico (N1 + 1) N2, |R n * (φ (x (n + 1)) - φ (x n))|
          ≤ ∑ n ∈ Ico (N1 + 1) N2, Emax * (B1 * (x (n + 1) - x n)) := by
            apply sum_le_sum; intro n hn
            rw [abs_mul]
            exact mul_le_mul (hR_bd n (by have := (mem_Ico.mp hn).2; omega)) (hstep_abs n hn) (abs_nonneg _) hEmax
        _ = Emax * B1 * ∑ n ∈ Ico (N1 + 1) N2, (x (n + 1) - x n) := by
            rw [mul_sum]; apply sum_congr rfl; intro n _; ring
        _ = Emax * B1 * (xB - xA) := by
            congr 1
            have htel : ∀ a b : ℕ, a ≤ b → ∑ n ∈ Ico a b, (x (n + 1) - x n) = x b - x a := by
              intro a b hab
              induction b, hab using Nat.le_induction with
              | base => simp
              | succ m hm ihm =>
                rw [show Ico a (m + 1) = insert m (Ico a m) by ext y; simp only [mem_Ico, mem_insert]; omega,
                  sum_insert (by simp), ihm]; ring
            exact htel (N1 + 1) N2 h12
    have ht1 := abs_sub (R N2 * φ (x N2) - R N1 * φ (x (N1 + 1))) (∑ n ∈ Ico (N1 + 1) N2, R n * (φ (x (n + 1)) - φ (x n)))
    have ht2 := abs_sub (R N2 * φ (x N2)) (R N1 * φ (x (N1 + 1)))
    have hEmaxB1 : 0 ≤ Emax * B1 * (xB - xA) := mul_nonneg (mul_nonneg hEmax hB1) (sub_nonneg.mpr hxAB)
    nlinarith
  -- Evaluate the M part via FTC on t^κ / κ! * φ(t)
  have hM_eq : ∀ n : ℕ, 1 ≤ n → M n = c * L ^ κ * ((x n) ^ κ / (Nat.factorial κ : ℝ)) := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    simp only [M, hn0, ↓reduceIte, x, div_pow]
    have hLne : L ^ κ ≠ 0 := pow_ne_zero κ hLpos.ne'
    field_simp [hLne]
  have hfact_κ : (Nat.factorial κ : ℝ) = (κ : ℝ) * (Nat.factorial (κ - 1) : ℝ) := by
    cases κ with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  have hM_ftc : (xB ^ κ / (Nat.factorial κ : ℝ)) * φ xB - (xA ^ κ / (Nat.factorial κ : ℝ)) * φ xA =
      (1 / (Nat.factorial (κ - 1) : ℝ)) * (∫ t in xA..xB, t ^ (κ - 1) * φ t) +
      ∫ t in xA..xB, (t ^ κ / (Nat.factorial κ : ℝ)) * φ' t := by
    have hphi_cont : ContinuousOn φ (Set.Icc xA xB) :=
      fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    have hint1 : IntervalIntegrable (fun t : ℝ => t ^ (κ - 1) * φ t) MeasureTheory.volume xA xB := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hxAB]
      exact ((continuous_pow (κ - 1)).continuousOn.mul hphi_cont).integrableOn_Icc
    have hint2 : IntervalIntegrable (fun t : ℝ => t ^ κ / (Nat.factorial κ : ℝ) * φ' t) MeasureTheory.volume xA xB := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hxAB]
      exact ((((continuous_pow κ).div_const _).continuousOn).mul hcont).integrableOn_Icc
    have hprod_d : ∀ t ∈ Set.uIcc xA xB,
        HasDerivAt (fun u : ℝ => u ^ κ / (Nat.factorial κ : ℝ) * φ u)
          ((1 / (Nat.factorial (κ - 1) : ℝ)) * (t ^ (κ - 1) * φ t) +
            t ^ κ / (Nat.factorial κ : ℝ) * φ' t) t := by
      intro t ht
      rw [Set.uIcc_of_le hxAB] at ht
      have hd1 : HasDerivAt (fun u : ℝ => u ^ κ / (Nat.factorial κ : ℝ))
          ((1 / (Nat.factorial (κ - 1) : ℝ)) * t ^ (κ - 1)) t := by
        have h := (hasDerivAt_pow κ t).div_const (Nat.factorial κ : ℝ)
        refine h.congr_deriv ?_
        have hfac0 : (Nat.factorial (κ - 1) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (κ - 1)
        have hκ0 : (κ : ℝ) ≠ 0 := by exact_mod_cast (by omega : κ ≠ 0)
        rw [hfact_κ]; field_simp [hfac0, hκ0]
      exact (hd1.mul (hderiv t ht)).congr_deriv (by ring)
    have hint_sum := (hint1.const_mul (1 / (Nat.factorial (κ - 1) : ℝ))).add hint2
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hint1.const_mul _) hint2]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_d hint_sum).symm
  -- Split integral_{xA}^{xB} (t^κ / κ!) * φ'(t) dt across steps [x n, x (n+1)]
  have hint_split : ∫ t in xA..xB, (t ^ κ / (Nat.factorial κ : ℝ)) * φ' t =
      ∑ n ∈ Ico (N1 + 1) N2, ∫ t in x n..x (n + 1), (t ^ κ / (Nat.factorial κ : ℝ)) * φ' t := by
    have hgen : ∀ m, N1 + 1 ≤ m → m ≤ N2 →
        ∫ t in x (N1 + 1)..x m, (t ^ κ / (Nat.factorial κ : ℝ)) * φ' t =
        ∑ n ∈ Ico (N1 + 1) m, ∫ t in x n..x (n + 1), (t ^ κ / (Nat.factorial κ : ℝ)) * φ' t := by
      intro m hm1 hm2
      induction m, hm1 using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [show Ico (N1 + 1) (k + 1) = insert k (Ico (N1 + 1) k) by ext y; simp only [mem_Ico, mem_insert]; omega,
          sum_insert (by simp), ← ih (by omega)]
        have hle1 : x (N1 + 1) ≤ x k := (hx_mem k hk (by omega)).1
        have hle2 : x k ≤ x (k + 1) := div_le_div_of_nonneg_right
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by push_cast; linarith)) hLpos.le
        have hsub1 : Set.uIcc (x (N1 + 1)) (x k) ⊆ Set.Icc xA xB := by
          rw [Set.uIcc_of_le hle1]; exact Set.Icc_subset_Icc le_rfl (hx_mem k hk (by omega)).2
        have hsub2 : Set.uIcc (x k) (x (k + 1)) ⊆ Set.Icc xA xB := by
          rw [Set.uIcc_of_le hle2]; exact Set.Icc_subset_Icc (hx_mem k hk (by omega)).1 (hx_mem (k + 1) (by omega) hm2).2
        have hi1 : IntervalIntegrable (fun t : ℝ => t ^ κ / (Nat.factorial κ : ℝ) * φ' t)
            MeasureTheory.volume (x (N1 + 1)) (x k) :=
          ((((continuous_pow κ).div_const _).continuousOn).mul (hcont.mono hsub1)).intervalIntegrable
        have hi2 : IntervalIntegrable (fun t : ℝ => t ^ κ / (Nat.factorial κ : ℝ) * φ' t)
            MeasureTheory.volume (x k) (x (k + 1)) :=
          ((((continuous_pow κ).div_const _).continuousOn).mul (hcont.mono hsub2)).intervalIntegrable
        exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm.trans (add_comm _ _)
    exact hgen N2 h12 le_rfl
  -- Bound step discrepancy between (x n)^κ and t^κ on [x n, x (n+1)]
  have hpow_lip : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ xB →
      v ^ κ - u ^ κ ≤ (κ : ℝ) * (1 + xB) ^ (κ - 1) * (v - u) := by
    intro u v hu huv hv
    have hderiv_p : ∀ t ∈ Set.uIcc u v, HasDerivAt (fun w : ℝ => w ^ κ) ((κ : ℝ) * t ^ (κ - 1)) t :=
      fun t _ => hasDerivAt_pow κ t
    have hftc_p := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_p
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
    rw [← hftc_p]
    calc ∫ t in u..v, (κ : ℝ) * t ^ (κ - 1)
        ≤ ∫ t in u..v, (κ : ℝ) * (1 + xB) ^ (κ - 1) := by
          apply intervalIntegral.integral_mono_on huv
            ((by fun_prop : Continuous _).intervalIntegrable _ _) (continuousOn_const.intervalIntegrable)
          intro t ht
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg κ)
          exact pow_le_pow_left₀ (hu.trans ht.1) (by linarith [ht.2]) (κ - 1)
      _ = (κ : ℝ) * (1 + xB) ^ (κ - 1) * (v - u) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hstep_disc : |∑ n ∈ Ico (N1 + 1) N2,
      (∫ t in x n..x (n + 1), (t ^ κ / (Nat.factorial κ : ℝ) - (x n) ^ κ / (Nat.factorial κ : ℝ)) * φ' t)| ≤
      2 * B1 * (1 + xB) ^ (κ - 1) / (L ^ 2) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Ico (N1 + 1) N2, |∫ t in x n..x (n + 1),
            (t ^ κ / (Nat.factorial κ : ℝ) - (x n) ^ κ / (Nat.factorial κ : ℝ)) * φ' t|
        ≤ ∑ n ∈ Ico (N1 + 1) N2, (B1 * (1 + xB) ^ (κ - 1) / (L ^ 2)) * (1 / ((n : ℝ) ^ 2)) := by
          apply sum_le_sum; intro n hn
          have h1 : N1 + 1 ≤ n := (mem_Ico.mp hn).1
          have h2 : n + 1 ≤ N2 := (mem_Ico.mp hn).2
          have hn1 : 1 ≤ n := by omega
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
          have hle : x n ≤ x (n + 1) := div_le_div_of_nonneg_right
            (Real.log_le_log hn0 (by push_cast; linarith)) hLpos.le
          have hsub : Set.Icc (x n) (x (n + 1)) ⊆ Set.Icc xA xB :=
            Set.Icc_subset_Icc (hx_mem n h1 (by omega)).1 (hx_mem (n + 1) (by omega) h2).2
          have hdx : x (n + 1) - x n ≤ 1 / ((n : ℝ) * L) := by
            dsimp [x]; rw [← sub_div]
            calc (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / L
                ≤ (1 / (n : ℝ)) / L := div_le_div_of_nonneg_right (log_succ_div_le n hn1) hLpos.le
              _ = 1 / ((n : ℝ) * L) := by ring
          have hfac_ge : (κ : ℝ) / (Nat.factorial κ : ℝ) ≤ 1 := by
            rw [hfact_κ]
            have hfac1 : (1 : ℝ) ≤ (Nat.factorial (κ - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (κ - 1)
            have hκ0 : (0 : ℝ) < κ := by exact_mod_cast hκ
            rw [div_le_one (by positivity)]; nlinarith
          have hcont_d : ContinuousOn (fun t : ℝ => (t ^ κ / (Nat.factorial κ : ℝ) - (x n) ^ κ / (Nat.factorial κ : ℝ)) * φ' t)
              (Set.uIcc (x n) (x (n + 1))) := by
            rw [Set.uIcc_of_le hle]
            exact ((((continuous_pow κ).div_const _).sub continuous_const).continuousOn).mul (hcont.mono hsub)
          calc |∫ t in x n..x (n + 1), (t ^ κ / (Nat.factorial κ : ℝ) - (x n) ^ κ / (Nat.factorial κ : ℝ)) * φ' t|
              ≤ ∫ t in x n..x (n + 1), |(t ^ κ / (Nat.factorial κ : ℝ) - (x n) ^ κ / (Nat.factorial κ : ℝ)) * φ' t| :=
                intervalIntegral.abs_integral_le_integral_abs hle
            _ ≤ ∫ t in x n..x (n + 1), (1 + xB) ^ (κ - 1) * (1 / ((n : ℝ) * L)) * B1 := by
                apply intervalIntegral.integral_mono_on hle hcont_d.abs.intervalIntegrable (continuousOn_const.intervalIntegrable)
                intro t ht
                rw [abs_mul, ← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr
                  (pow_le_pow_left₀ (hxA_nn.trans (hx_mem n h1 (by omega)).1) ht.1 κ)) (Nat.cast_nonneg _))]
                have hpl := hpow_lip (x n) t (hxA_nn.trans (hx_mem n h1 (by omega)).1) ht.1 ((hsub ht).2)
                have htdx : t - x n ≤ 1 / ((n : ℝ) * L) := (sub_le_sub_right ht.2 (x n)).trans hdx
                have htnn : 0 ≤ t - x n := sub_nonneg.mpr ht.1
                have hpl2 : (t ^ κ - (x n) ^ κ) / (Nat.factorial κ : ℝ) ≤
                    (1 + xB) ^ (κ - 1) * (1 / ((n : ℝ) * L)) := by
                  calc (t ^ κ - (x n) ^ κ) / (Nat.factorial κ : ℝ)
                      ≤ ((κ : ℝ) * (1 + xB) ^ (κ - 1) * (t - x n)) / (Nat.factorial κ : ℝ) :=
                        div_le_div_of_nonneg_right hpl (Nat.cast_nonneg _)
                    _ = ((κ : ℝ) / (Nat.factorial κ : ℝ)) * ((1 + xB) ^ (κ - 1) * (t - x n)) := by ring
                    _ ≤ 1 * ((1 + xB) ^ (κ - 1) * (1 / ((n : ℝ) * L))) :=
                        mul_le_mul hfac_ge (mul_le_mul_of_nonneg_left htdx (by positivity))
                          (mul_nonneg (by positivity) htnn) zero_le_one
                    _ = (1 + xB) ^ (κ - 1) * (1 / ((n : ℝ) * L)) := one_mul _
                exact mul_le_mul hpl2 (hφ1 t (hsub ht)) (abs_nonneg _) (by positivity)
            _ = (1 + xB) ^ (κ - 1) * (1 / ((n : ℝ) * L)) * B1 * (x (n + 1) - x n) := by
                rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
            _ ≤ (1 + xB) ^ (κ - 1) * (1 / ((n : ℝ) * L)) * B1 * (1 / ((n : ℝ) * L)) :=
                mul_le_mul_of_nonneg_left hdx (by positivity)
            _ = (B1 * (1 + xB) ^ (κ - 1) / (L ^ 2)) * (1 / ((n : ℝ) ^ 2)) := by ring
      _ = (B1 * (1 + xB) ^ (κ - 1) / (L ^ 2)) * ∑ n ∈ Ico (N1 + 1) N2, (1 : ℝ) / ((n : ℝ) ^ 2) := (mul_sum _ _ _).symm
      _ ≤ (B1 * (1 + xB) ^ (κ - 1) / (L ^ 2)) * ∑ n ∈ Icc 1 N2, (1 : ℝ) / ((n : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact sum_le_sum_of_subset_of_nonneg (fun n hn => by simp only [mem_Ico, mem_Icc] at hn ⊢; omega)
            (fun _ _ _ => by positivity)
      _ ≤ (B1 * (1 + xB) ^ (κ - 1) / (L ^ 2)) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le N2) (by positivity)
      _ = 2 * B1 * (1 + xB) ^ (κ - 1) / (L ^ 2) := by ring
  -- Bound boundary discrepancy |M (N1 + 1) - M N1| * |φ (x (N1 + 1))|
  have hbd_disc : |(M (N1 + 1) - M N1) * φ (x (N1 + 1))| ≤
      c * L ^ κ * (if N1 = 0 then 0 else B0 * (1 + xB) ^ (κ - 1) / ((N1 : ℝ) * L)) := by
    by_cases hN10 : N1 = 0
    · subst hN10
      have hM1 : M 1 = 0 := by simp [M, Real.log_one, zero_pow (by omega : κ ≠ 0)]
      have hM0 : M 0 = 0 := by simp [M]
      simp [hM1, hM0]
    · simp only [hN10, ↓reduceIte]
      have hN1_1 : 1 ≤ N1 := by omega
      rw [hM_eq (N1 + 1) (by omega), hM_eq N1 hN1_1, ← mul_sub, mul_assoc, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ c * L ^ κ)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [abs_mul, ← sub_div]
      have hxN1_le : x N1 ≤ x (N1 + 1) := div_le_div_of_nonneg_right
        (Real.log_le_log (by exact_mod_cast hN1_1) (by push_cast; linarith)) hLpos.le
      have hxN1_nn : 0 ≤ x N1 := div_nonneg (Real.log_nonneg (by exact_mod_cast hN1_1)) hLpos.le
      rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hxN1_nn hxN1_le κ)) (Nat.cast_nonneg _))]
      have hpl := hpow_lip (x N1) (x (N1 + 1)) hxN1_nn hxN1_le hxAB
      have hdx : x (N1 + 1) - x N1 ≤ 1 / ((N1 : ℝ) * L) := by
        dsimp [x]; rw [← sub_div]
        calc (Real.log ((N1 + 1 : ℕ) : ℝ) - Real.log (N1 : ℝ)) / L
            ≤ (1 / (N1 : ℝ)) / L := div_le_div_of_nonneg_right (log_succ_div_le N1 hN1_1) hLpos.le
          _ = 1 / ((N1 : ℝ) * L) := by ring
      have hfac_ge : (κ : ℝ) / (Nat.factorial κ : ℝ) ≤ 1 := by
        rw [hfact_κ]
        have hfac1 : (1 : ℝ) ≤ (Nat.factorial (κ - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (κ - 1)
        have hκ0 : (0 : ℝ) < κ := by exact_mod_cast hκ
        rw [div_le_one (by positivity)]; nlinarith
      have h1 : ((x (N1 + 1)) ^ κ - (x N1) ^ κ) / (Nat.factorial κ : ℝ) ≤
          (1 + xB) ^ (κ - 1) / ((N1 : ℝ) * L) := by
        calc ((x (N1 + 1)) ^ κ - (x N1) ^ κ) / (Nat.factorial κ : ℝ)
            ≤ ((κ : ℝ) * (1 + xB) ^ (κ - 1) * (x (N1 + 1) - x N1)) / (Nat.factorial κ : ℝ) :=
              div_le_div_of_nonneg_right hpl (Nat.cast_nonneg _)
          _ = ((κ : ℝ) / (Nat.factorial κ : ℝ)) * ((1 + xB) ^ (κ - 1) * (x (N1 + 1) - x N1)) := by ring
          _ ≤ 1 * ((1 + xB) ^ (κ - 1) * (1 / ((N1 : ℝ) * L))) :=
              mul_le_mul hfac_ge (mul_le_mul_of_nonneg_left hdx (by positivity)) (by positivity) zero_le_one
          _ = (1 + xB) ^ (κ - 1) / ((N1 : ℝ) * L) := by ring
      calc _ ≤ ((1 + xB) ^ (κ - 1) / ((N1 : ℝ) * L)) * B0 :=
            mul_le_mul h1 (hφ0 _ (hx_mem (N1 + 1) le_rfl (by omega))) (abs_nonneg _) (by positivity)
        _ = B0 * (1 + xB) ^ (κ - 1) / ((N1 : ℝ) * L) := by ring
  -- Combine M part identity and all bounds
  have hM_diff : (M N2 * φ (x N2) - M N1 * φ (x (N1 + 1)) -
      ∑ n ∈ Ico (N1 + 1) N2, M n * (φ (x (n + 1)) - φ (x n))) -
      c * L ^ κ / (Nat.factorial (κ - 1) : ℝ) * ∫ t in xA..xB, t ^ (κ - 1) * φ t =
      (M (N1 + 1) - M N1) * φ (x (N1 + 1)) +
      c * L ^ κ * ∑ n ∈ Ico (N1 + 1) N2,
        ∫ t in x n..x (n + 1), (t ^ κ / (Nat.factorial κ : ℝ) - (x n) ^ κ / (Nat.factorial κ : ℝ)) * φ' t := by
    have hstep_rewrite : ∑ n ∈ Ico (N1 + 1) N2, M n * (φ (x (n + 1)) - φ (x n)) =
        c * L ^ κ * ∑ n ∈ Ico (N1 + 1) N2, ∫ t in x n..x (n + 1), ((x n) ^ κ / (Nat.factorial κ : ℝ)) * φ' t := by
      rw [mul_sum]
      apply sum_congr rfl; intro n hn
      rw [hM_eq n (by have := (mem_Ico.mp hn).1; omega), hstep_ftc n hn, mul_assoc,
        ← intervalIntegral.integral_const_mul]
    rw [hstep_rewrite]
    have hsub_int : ∑ n ∈ Ico (N1 + 1) N2,
        ∫ t in x n..x (n + 1), (t ^ κ / (Nat.factorial κ : ℝ) - (x n) ^ κ / (Nat.factorial κ : ℝ)) * φ' t =
        (∫ t in xA..xB, (t ^ κ / (Nat.factorial κ : ℝ)) * φ' t) -
        ∑ n ∈ Ico (N1 + 1) N2, ∫ t in x n..x (n + 1), ((x n) ^ κ / (Nat.factorial κ : ℝ)) * φ' t := by
      rw [hint_split, ← sum_sub_distrib]
      apply sum_congr rfl; intro n hn
      have h1 : N1 + 1 ≤ n := (mem_Ico.mp hn).1
      have h2 : n + 1 ≤ N2 := (mem_Ico.mp hn).2
      have hle : x n ≤ x (n + 1) := div_le_div_of_nonneg_right
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by push_cast; linarith)) hLpos.le
      have hsub : Set.uIcc (x n) (x (n + 1)) ⊆ Set.Icc xA xB := by
        rw [Set.uIcc_of_le hle]; exact Set.Icc_subset_Icc (hx_mem n h1 (by omega)).1 (hx_mem (n + 1) (by omega) h2).2
      have hi1 : IntervalIntegrable (fun t : ℝ => t ^ κ / (Nat.factorial κ : ℝ) * φ' t)
          MeasureTheory.volume (x n) (x (n + 1)) :=
        ((((continuous_pow κ).div_const _).continuousOn).mul (hcont.mono hsub)).intervalIntegrable
      have hi2 : IntervalIntegrable (fun t : ℝ => (x n) ^ κ / (Nat.factorial κ : ℝ) * φ' t)
          MeasureTheory.volume (x n) (x (n + 1)) :=
        (continuousOn_const.mul (hcont.mono hsub)).intervalIntegrable
      rw [← intervalIntegral.integral_sub hi1 hi2]
      apply intervalIntegral.integral_congr; intro t _; ring
    rw [hsub_int, hM_eq N2 (by omega), hM_eq (N1 + 1) (by omega)]
    have hMftc_mul := congrArg (fun z => c * L ^ κ * z) hM_ftc
    change (c * L ^ κ * (xB ^ κ / (Nat.factorial κ : ℝ)) * φ xB - M N1 * φ xA -
        c * L ^ κ * ∑ n ∈ Ico (N1 + 1) N2, ∫ t in x n..x (n + 1), (x n) ^ κ / (Nat.factorial κ : ℝ) * φ' t) -
        c * L ^ κ / (Nat.factorial (κ - 1) : ℝ) * ∫ t in xA..xB, t ^ (κ - 1) * φ t =
        (c * L ^ κ * (xA ^ κ / (Nat.factorial κ : ℝ)) - M N1) * φ xA +
        c * L ^ κ * ((∫ t in xA..xB, t ^ κ / (Nat.factorial κ : ℝ) * φ' t) -
          ∑ n ∈ Ico (N1 + 1) N2, ∫ t in x n..x (n + 1), (x n) ^ κ / (Nat.factorial κ : ℝ) * φ' t)
    ring_nf at hMftc_mul ⊢
    linarith [hMftc_mul]
  rw [hsplit]
  have htot : ((M N2 * φ (x N2) - M N1 * φ (x (N1 + 1)) -
      ∑ n ∈ Ico (N1 + 1) N2, M n * (φ (x (n + 1)) - φ (x n))) +
      (R N2 * φ (x N2) - R N1 * φ (x (N1 + 1)) -
      ∑ n ∈ Ico (N1 + 1) N2, R n * (φ (x (n + 1)) - φ (x n)))) -
      c * L ^ κ / (Nat.factorial (κ - 1) : ℝ) * ∫ t in xA..xB, t ^ (κ - 1) * φ t =
      ((M (N1 + 1) - M N1) * φ (x (N1 + 1)) +
      c * L ^ κ * ∑ n ∈ Ico (N1 + 1) N2,
        ∫ t in x n..x (n + 1), (t ^ κ / (Nat.factorial κ : ℝ) - (x n) ^ κ / (Nat.factorial κ : ℝ)) * φ' t) +
      (R N2 * φ (x N2) - R N1 * φ (x (N1 + 1)) -
      ∑ n ∈ Ico (N1 + 1) N2, R n * (φ (x (n + 1)) - φ (x n))) := by
    linarith [hM_diff]
  rw [htot]
  have ht1 := abs_add_le
    ((M (N1 + 1) - M N1) * φ (x (N1 + 1)) +
      c * L ^ κ * ∑ n ∈ Ico (N1 + 1) N2,
        ∫ t in x n..x (n + 1), (t ^ κ / (Nat.factorial κ : ℝ) - (x n) ^ κ / (Nat.factorial κ : ℝ)) * φ' t)
    (R N2 * φ (x N2) - R N1 * φ (x (N1 + 1)) -
      ∑ n ∈ Ico (N1 + 1) N2, R n * (φ (x (n + 1)) - φ (x n)))
  have ht2 := abs_add_le ((M (N1 + 1) - M N1) * φ (x (N1 + 1)))
    (c * L ^ κ * ∑ n ∈ Ico (N1 + 1) N2,
      ∫ t in x n..x (n + 1), (t ^ κ / (Nat.factorial κ : ℝ) - (x n) ^ κ / (Nat.factorial κ : ℝ)) * φ' t)
  have hsc : |c * L ^ κ * ∑ n ∈ Ico (N1 + 1) N2,
      ∫ t in x n..x (n + 1), (t ^ κ / (Nat.factorial κ : ℝ) - (x n) ^ κ / (Nat.factorial κ : ℝ)) * φ' t| ≤
      c * L ^ κ * (2 * B1 * (1 + xB) ^ (κ - 1) / (L ^ 2)) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hstep_disc (by positivity)
  linarith

end OMAA282175H2

namespace OMAA282175H2

open Finset Real Filter ArithmeticFunction
open scoped BigOperators Classical
noncomputable section

/-! ### 8. Elementary Dirichlet convolution and multiplicative functions -/

def dconv (f g : ℕ → ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisors, f d * g (n / d)

def IsMul (f : ℕ → ℝ) : Prop :=
  f 0 = 0 ∧ f 1 = 1 ∧ ∀ a b : ℕ, a.Coprime b → f (a * b) = f a * f b

lemma dconv_zero (f g : ℕ → ℝ) : dconv f g 0 = 0 := by simp [dconv]

lemma dconv_one (f g : ℕ → ℝ) : dconv f g 1 = f 1 * g 1 := by simp [dconv]


lemma dconv_isMul {f g : ℕ → ℝ} (hf : IsMul f) (hg : IsMul g) : IsMul (dconv f g) := by
  refine ⟨dconv_zero f g, by rw [dconv_one, hf.2.1, hg.2.1, mul_one], fun a b hcop => ?_⟩
  by_cases ha0 : a = 0
  · subst ha0; simp [dconv]
  by_cases hb0 : b = 0
  · subst hb0; simp [dconv]
  unfold dconv
  rw [sum_mul]
  have hprod : ∑ d1 ∈ a.divisors, (f d1 * g (a / d1)) * ∑ d2 ∈ b.divisors, f d2 * g (b / d2) =
      ∑ p ∈ a.divisors ×ˢ b.divisors, f (p.1 * p.2) * g ((a * b) / (p.1 * p.2)) := by
    rw [sum_product]
    apply sum_congr rfl; intro d1 hd1
    rw [mul_sum]
    apply sum_congr rfl; intro d2 hd2
    have h1 : d1 ∣ a := (Nat.mem_divisors.mp hd1).1
    have h2 : d2 ∣ b := (Nat.mem_divisors.mp hd2).1
    have hcop12 : d1.Coprime d2 := hcop.coprime_dvd_left h1 |>.coprime_dvd_right h2
    have hcop_q : (a / d1).Coprime (b / d2) :=
      hcop.coprime_dvd_left (Nat.div_dvd_of_dvd h1) |>.coprime_dvd_right (Nat.div_dvd_of_dvd h2)
    have hdiv_eq : (a * b) / (d1 * d2) = (a / d1) * (b / d2) := by
      have hd1p : 0 < d1 := Nat.pos_of_dvd_of_pos h1 (Nat.pos_of_ne_zero ha0)
      have hd2p : 0 < d2 := Nat.pos_of_dvd_of_pos h2 (Nat.pos_of_ne_zero hb0)
      obtain ⟨x, hx⟩ := h1
      obtain ⟨y, hy⟩ := h2
      rw [hx, hy, Nat.mul_div_cancel_left x hd1p, Nat.mul_div_cancel_left y hd2p]
      have : d1 * x * (d2 * y) = (d1 * d2) * (x * y) := by ring
      rw [this, Nat.mul_div_cancel_left _ (Nat.mul_pos hd1p hd2p)]
    rw [hdiv_eq, hf.2.2 d1 d2 hcop12, hg.2.2 (a / d1) (b / d2) hcop_q]; ring
  rw [hprod]
  symm
  refine sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_product, Nat.mem_divisors] at hp ⊢
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero ha0 hb0⟩
  · intro p1 hp1 p2 hp2 heq
    simp only [mem_product, Nat.mem_divisors] at hp1 hp2
    have h1 : p1.1 ∣ p2.1 := by
      have hcop1 : p1.1.Coprime p2.2 := (hcop.coprime_dvd_left hp1.1.1).coprime_dvd_right hp2.2.1
      exact hcop1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right p1.1 p1.2)
    have h2 : p2.1 ∣ p1.1 := by
      have hcop2 : p2.1.Coprime p1.2 := (hcop.coprime_dvd_left hp2.1.1).coprime_dvd_right hp1.2.1
      exact hcop2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right p2.1 p2.2)
    have hfst : p1.1 = p2.1 := Nat.dvd_antisymm h1 h2
    have hp1p : 0 < p1.1 := Nat.pos_of_dvd_of_pos hp1.1.1 (Nat.pos_of_ne_zero ha0)
    have hsnd : p1.2 = p2.2 := Nat.eq_of_mul_eq_mul_left hp1p (hfst ▸ heq)
    exact Prod.ext hfst hsnd
  · intro d hd
    simp only [Nat.mem_divisors] at hd
    have hda : Nat.gcd d a ∣ a := Nat.gcd_dvd_right d a
    have hdb : Nat.gcd d b ∣ b := Nat.gcd_dvd_right d b
    have hprod_d : Nat.gcd d a * Nat.gcd d b = d := by
      have h1 := Nat.Coprime.gcd_mul_left_cancel_right d hcop
      have hcop_g : (Nat.gcd d a).Coprime (Nat.gcd d b) :=
        (hcop.coprime_dvd_left hda).coprime_dvd_right hdb
      have hd1 : Nat.gcd d a * Nat.gcd d b ∣ d := hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
      have hd2 : d ∣ Nat.gcd d a * Nat.gcd d b := by
        have hga_dvd : Nat.gcd d a ∣ d := Nat.gcd_dvd_left d a
        have hga_pos : 0 < Nat.gcd d a := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha0)
        have hcop_q : (d / Nat.gcd d a).Coprime (a / Nat.gcd d a) := Nat.coprime_div_gcd_div_gcd hga_pos
        have hdvd_ab : d / Nat.gcd d a ∣ (a / Nat.gcd d a) * b := by
          obtain ⟨k, hk⟩ := hd.1
          refine ⟨k, ?_⟩
          have h1 := Nat.mul_div_cancel' hga_dvd
          have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)
          have hmul : Nat.gcd d a * (d / Nat.gcd d a * k) = Nat.gcd d a * (a / Nat.gcd d a * b) := by
            calc _ = (Nat.gcd d a * (d / Nat.gcd d a)) * k := by ring
              _ = d * k := by rw [h1]
              _ = a * b := hk.symm
              _ = (Nat.gcd d a * (a / Nat.gcd d a)) * b := by rw [h2]
              _ = Nat.gcd d a * (a / Nat.gcd d a * b) := by ring
          exact (Nat.eq_of_mul_eq_mul_left hga_pos hmul).symm
        have hdvd_b : d / Nat.gcd d a ∣ b := hcop_q.dvd_of_dvd_mul_left hdvd_ab
        have hdvd_gb : d / Nat.gcd d a ∣ Nat.gcd d b := Nat.dvd_gcd (Nat.div_dvd_of_dvd hga_dvd) hdvd_b
        have hmul_dvd := mul_dvd_mul_left (Nat.gcd d a) hdvd_gb
        rwa [Nat.mul_div_cancel' hga_dvd] at hmul_dvd
      exact Nat.dvd_antisymm hd1 hd2
    refine ⟨(Nat.gcd d a, Nat.gcd d b), ?_, hprod_d⟩
    simp only [mem_product, Nat.mem_divisors]
    exact ⟨⟨hda, ha0⟩, ⟨hdb, hb0⟩⟩
  · intro _ _; rfl


lemma isMul_eq_prod_primeFactors {f : ℕ → ℝ} (hf : IsMul f) (n : ℕ) (hn : 1 ≤ n) :
    f n = ∏ p ∈ n.primeFactors, f (p ^ n.factorization p) := by
  induction n using Nat.strong_induction_on with
  | h m ih =>
    rcases eq_or_lt_of_le hn with rfl | hm1
    · simp [hf.2.1]
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpm : p ∣ m := Nat.minFac_dvd m
      let e := m.factorization p
      have he1 : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpm
      let q := m / p ^ e
      have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
      have hmul : p ^ e * q = m := Nat.mul_div_cancel' hpe_dvd
      have hcop : (p ^ e).Coprime q := by
        refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left e
        intro hdp
        have hpe1 : p ^ (e + 1) ∣ m := by
          obtain ⟨k, hk⟩ := hdp
          refine ⟨k, ?_⟩
          rw [← hmul, hk]; ring
        have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpe1
        omega
      have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) (pow_pos hp.pos e)
      have hqlt : q < m := by
        have hpe2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        nlinarith
      rw [← hmul, hf.2.2 (p ^ e) q hcop, ih q hqlt hq1]
      have hpf : (p ^ e * q).primeFactors = insert p q.primeFactors := by
        rw [Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) (by omega),
            Nat.primeFactors_pow p (by omega), hp.primeFactors]
        ext x; simp
      have hp_not_q : p ∉ q.primeFactors := by
        intro hmem
        have hcop_pq : p.Coprime q := hcop.coprime_dvd_left (dvd_pow_self p (by omega))
        exact hp.not_dvd_one (hcop_pq.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hmem))
      rw [hpf, prod_insert hp_not_q]
      have hfac_p : (p ^ e * q).factorization p = e := by rw [hmul]
      rw [hfac_p]
      congr 1
      apply prod_congr rfl; intro r hr
      have hrp : r ≠ p := fun heq => hp_not_q (heq ▸ hr)
      have hrf : (p ^ e * q).factorization r = q.factorization r := by
        rw [Nat.factorization_mul (pow_ne_zero e hp.ne_zero) (by omega), Finsupp.add_apply,
            hp.factorization_pow, Finsupp.single_eq_of_ne hrp, zero_add]
      rw [hrf]


def g1 (A0 n : ℕ) : ℝ :=
  if Squarefree n ∧ n.Coprime A0 then (1 : ℝ) / (n.totient : ℝ) else 0

def g2 (A0 n : ℕ) : ℝ :=
  if Squarefree n ∧ n.Coprime A0 then ∏ p ∈ n.primeFactors, (2 : ℝ) / ((p : ℝ) - 3) else 0

def g3 (A0 n : ℕ) : ℝ :=
  if Squarefree n ∧ n.Coprime A0 then ∏ p ∈ n.primeFactors, (3 : ℝ) / ((p : ℝ) - 3) else 0


lemma g1_isMul (A0 : ℕ) : IsMul (g1 A0) := by
  refine ⟨by simp [g1], by simp [g1], fun a b hcop => ?_⟩
  by_cases ha0 : a = 0
  · subst ha0; simp [g1]
  by_cases hb0 : b = 0
  · subst hb0; simp [g1]
  simp only [g1, Nat.squarefree_mul hcop, Nat.coprime_mul_iff_left]
  by_cases h : (Squarefree a ∧ Squarefree b) ∧ (a.Coprime A0 ∧ b.Coprime A0)
  · rw [if_pos h, if_pos ⟨h.1.1, h.2.1⟩, if_pos ⟨h.1.2, h.2.2⟩, Nat.totient_mul hcop, Nat.cast_mul]; ring
  · rw [if_neg h]
    split_ifs with h1 h2
    · exact absurd ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩ h
    · ring
    · ring
    · ring

lemma g2_isMul (A0 : ℕ) : IsMul (g2 A0) := by
  refine ⟨by simp [g2], by simp [g2], fun a b hcop => ?_⟩
  by_cases ha0 : a = 0
  · subst ha0; simp [g2]
  by_cases hb0 : b = 0
  · subst hb0; simp [g2]
  simp only [g2, Nat.squarefree_mul hcop, Nat.coprime_mul_iff_left]
  by_cases h : (Squarefree a ∧ Squarefree b) ∧ (a.Coprime A0 ∧ b.Coprime A0)
  · rw [if_pos h, if_pos ⟨h.1.1, h.2.1⟩, if_pos ⟨h.1.2, h.2.2⟩,
        Nat.primeFactors_mul ha0 hb0, Finset.prod_union hcop.disjoint_primeFactors]
  · rw [if_neg h]
    split_ifs with h1 h2
    · exact absurd ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩ h
    · ring
    · ring
    · ring

lemma g3_isMul (A0 : ℕ) : IsMul (g3 A0) := by
  refine ⟨by simp [g3], by simp [g3], fun a b hcop => ?_⟩
  by_cases ha0 : a = 0
  · subst ha0; simp [g3]
  by_cases hb0 : b = 0
  · subst hb0; simp [g3]
  simp only [g3, Nat.squarefree_mul hcop, Nat.coprime_mul_iff_left]
  by_cases h : (Squarefree a ∧ Squarefree b) ∧ (a.Coprime A0 ∧ b.Coprime A0)
  · rw [if_pos h, if_pos ⟨h.1.1, h.2.1⟩, if_pos ⟨h.1.2, h.2.2⟩,
        Nat.primeFactors_mul ha0 hb0, Finset.prod_union hcop.disjoint_primeFactors]
  · rw [if_neg h]
    split_ifs with h1 h2
    · exact absurd ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩ h
    · ring
    · ring
    · ring

lemma g1_prime_pow (A0 : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    g1 A0 (p ^ e) = if e = 0 then 1 else if e = 1 ∧ ¬ p ∣ A0 then 1 / ((p : ℝ) - 1) else 0 := by
  match e with
  | 0 => simp [g1]
  | 1 =>
    by_cases h : p ∣ A0 <;>
      simp [g1, hp.squarefree, hp.coprime_iff_not_dvd, h, Nat.totient_prime hp, Nat.cast_sub hp.one_le]
  | e + 2 =>
    have hnot : ¬ Squarefree (p ^ (e + 2)) := fun hsf => hp.not_isUnit (hsf p ⟨p ^ e, by ring⟩)
    simp [g1, hnot]

lemma g2_prime_pow (A0 : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    g2 A0 (p ^ e) = if e = 0 then 1 else if e = 1 ∧ ¬ p ∣ A0 then 2 / ((p : ℝ) - 3) else 0 := by
  match e with
  | 0 => simp [g2]
  | 1 =>
    simp only [pow_one, g2, hp.squarefree, true_and, hp.coprime_iff_not_dvd, show (1 : ℕ) ≠ 0 by decide,
      ↓reduceIte, hp.primeFactors, prod_singleton]
  | e + 2 =>
    have hnot : ¬ Squarefree (p ^ (e + 2)) := fun hsf => hp.not_isUnit (hsf p ⟨p ^ e, by ring⟩)
    simp [g2, hnot]

lemma g3_prime_pow (A0 : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    g3 A0 (p ^ e) = if e = 0 then 1 else if e = 1 ∧ ¬ p ∣ A0 then 3 / ((p : ℝ) - 3) else 0 := by
  match e with
  | 0 => simp [g3]
  | 1 =>
    simp only [pow_one, g3, hp.squarefree, true_and, hp.coprime_iff_not_dvd, show (1 : ℕ) ≠ 0 by decide,
      ↓reduceIte, hp.primeFactors, prod_singleton]
  | e + 2 =>
    have hnot : ¬ Squarefree (p ^ (e + 2)) := fun hsf => hp.not_isUnit (hsf p ⟨p ^ e, by ring⟩)
    simp [g3, hnot]

lemma prime_ge_five_of_not_dvd_six {A0 p : ℕ} (h6 : 6 ∣ A0) (hp : p.Prime) (hnd : ¬ p ∣ A0) : 5 ≤ p := by
  have hp2 : 2 ≤ p := hp.two_le
  by_contra hlt
  have hcases : p = 2 ∨ p = 3 ∨ p = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact hnd ((by decide : 2 ∣ 6).trans h6)
  · exact hnd ((by decide : 3 ∣ 6).trans h6)
  · exact absurd hp (by decide)


lemma sum_inv_totient_divisors_eq {q : ℕ} (hq : Squarefree q) :
    ∑ d ∈ q.divisors, (1 : ℝ) / (d.totient : ℝ) = (q : ℝ) / (q.totient : ℝ) := by
  have hqpos : 0 < q := Nat.pos_of_ne_zero hq.ne_zero
  induction q using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simp
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hpm : p ∣ m := Nat.minFac_dvd m
      let r := m / p
      have hmul : p * r = m := Nat.mul_div_cancel' hpm
      have hcop : p.Coprime r := by
        refine hp.coprime_iff_not_dvd.mpr fun hd => hp.not_isUnit (hq p ?_)
        obtain ⟨k, hk⟩ := hd; exact ⟨k, by rw [← hmul, hk]; ring⟩
      have hr_sf : Squarefree r := (Nat.squarefree_mul hcop).mp (hmul.symm ▸ hq) |>.2
      have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_sf.ne_zero
      have hr_lt : r < m := by have := hp.two_le; nlinarith
      have hih := ih r hr_lt hr_sf hr_pos
      have hdiv_prod : ∑ d ∈ (p * r).divisors, (1 : ℝ) / (d.totient : ℝ) =
          (1 + 1 / (p.totient : ℝ)) * ∑ d ∈ r.divisors, (1 : ℝ) / (d.totient : ℝ) := by
        have hf : IsMul (fun n => if n = 0 then 0 else (1 : ℝ) / (n.totient : ℝ)) := by
          refine ⟨by simp, by simp, fun a b hc => ?_⟩
          by_cases ha : a = 0
          · subst ha; simp
          by_cases hb : b = 0
          · subst hb; simp
          simp only [mul_eq_zero, ha, hb, or_self, ↓reduceIte, Nat.totient_mul hc, Nat.cast_mul]; ring
        have h1 : IsMul (fun n => if n = 0 then 0 else (1 : ℝ)) :=
          ⟨by simp, by simp, fun a b _ => by by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]⟩
        have hconv := (dconv_isMul hf h1).2.2 p r hcop
        have heq : ∀ n, 1 ≤ n → dconv (fun k => if k = 0 then 0 else (1 : ℝ) / (k.totient : ℝ))
            (fun k => if k = 0 then 0 else (1 : ℝ)) n = ∑ d ∈ n.divisors, (1 : ℝ) / (d.totient : ℝ) := by
          intro n hn
          unfold dconv; apply sum_congr rfl; intro d hd
          have hdvd := (Nat.mem_divisors.mp hd).1
          have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdvd hn).ne'
          have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hdvd) (Nat.pos_of_ne_zero hd0)).ne'
          simp [hd0, hq0]
        rw [heq (p * r) (Nat.mul_pos hp.pos hr_pos), heq p hp.pos, heq r hr_pos] at hconv
        rw [hconv, hp.divisors, sum_pair hp.ne_one.symm]; simp
      rw [← hmul, hdiv_prod, hih, Nat.totient_mul hcop, Nat.totient_prime hp]
      push_cast [Nat.cast_sub hp.one_le]
      have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have hr_tot0 : (r.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr_pos).ne'
      field_simp [hp1, hr_tot0]; ring


end
end OMAA282175H2


namespace OMAA282175H2

open Finset Real Filter ArithmeticFunction Topology
open scoped BigOperators Classical
noncomputable section

abbrev H1_200 : Prop :=
  let F (t : ℕ) (p : ℕ → Prop) := (((Icc 1 t).filter p).card : ℝ)
  (∃ C > (0 : ℝ), ∃ K > (0 : ℝ), ∀ X : ℕ, 16 ≤ X → ∃ M : ℕ → ℝ,
    (∀ q ∈ Icc 1 ⌊(X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log X) ^ C⌋₊, ∀ a : ℕ, a.Coprime q → ∀ t ≤ X,
      |F t (fun p => p.Prime ∧ p % q = a % q) - (Nat.primeCounting t : ℝ) / q.totient| ≤ M q) ∧
    ∑ q ∈ Icc 1 ⌊(X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log X) ^ C⌋₊, M q ≤ K * X / (Real.log X) ^ (200 : ℝ)) ∧
  (∃ C > (0 : ℝ), ∃ K > (0 : ℝ), ∀ X Y S : ℕ, 16 ≤ X → (X : ℝ) ^ ((1 : ℝ) / 1000) ≤ Y → Y ≤ S → S * S ≤ X →
    let e2 (n : ℕ) := ∃ p ∈ Ioc Y S, p.Prime ∧ p ∣ n ∧ (n / p).Prime ∧ S < n / p
    let Q := min S ⌊(X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log X) ^ C⌋₊
    ∃ M : ℕ → ℝ, (∀ q ∈ Icc 1 Q, ∀ a : ℕ, a.Coprime q → ∀ t ≤ X,
      |F t (fun n => e2 n ∧ n % q = a % q) - F t (fun n => e2 n ∧ n.Coprime q) / q.totient| ≤ M q) ∧
    ∑ q ∈ Icc 1 Q, M q ≤ K * X / (Real.log X) ^ (200 : ℝ))

def c2OfH2 (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) (A0 : ℕ) : ℝ :=
  if h : 1 ≤ A0 ∧ 6 ∣ A0 then (hH2.2.2 A0 h.1 h.2).choose else 0

def c3OfH2 (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) (A0 : ℕ) : ℝ :=
  if h : 1 ≤ A0 ∧ 6 ∣ A0 then (hH2.2.2 A0 h.1 h.2).choose_spec.choose else 0

lemma pnt_of_H2 (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) :
    Tendsto (fun X : ℕ => (Nat.primeCounting X : ℝ) * Real.log (X : ℝ) / (X : ℝ)) atTop (𝓝 1) :=
  hH2.1

lemma mertens_of_H2 (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) :
    ∃ C_M > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      |∑ p ∈ (Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) - Real.log (N : ℝ)| ≤ C_M :=
  hH2.2.1

lemma h2_pack_of_H2 (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) {A0 : ℕ} (hA0 : 1 ≤ A0) (h6 : 6 ∣ A0) :
    c3OfH2 hH2 A0 = ((A0.totient : ℝ) / (A0 : ℝ)) * c2OfH2 hH2 A0 ∧
    ((A0.totient : ℝ) / (A0 : ℝ)) ^ 3 ≤ c3OfH2 hH2 A0 ∧
    (∃ C > (0 : ℝ),
      (∀ N : ℕ, 1 ≤ N → |∑ n ∈ Icc 1 N, g2 A0 n - c2OfH2 hH2 A0 * (Real.log (N : ℝ)) ^ 2 / 2| ≤ C * (1 + Real.log (N : ℝ))) ∧
      (∀ N : ℕ, 1 ≤ N → |∑ n ∈ Icc 1 N, g3 A0 n - c3OfH2 hH2 A0 * (Real.log (N : ℝ)) ^ 3 / 6| ≤ C * (1 + Real.log (N : ℝ)) ^ 2) ∧
      (∀ q : ℕ, Squarefree q → q.Coprime A0 → ∀ N : ℕ, 1 ≤ N →
        |((q : ℝ) / (q.totient : ℝ)) * (∑ m ∈ (Icc 1 N).filter (fun m => m.Coprime q), g1 A0 m) -
          ((A0.totient : ℝ) / (A0 : ℝ)) * Real.log (N : ℝ)| ≤
          ((q : ℝ) / (q.totient : ℝ)) * (C + ∑ p ∈ q.primeFactors, Real.log (p : ℝ) / (p : ℝ)))) := by
  have hspec := (hH2.2.2 A0 hA0 h6).choose_spec.choose_spec
  obtain ⟨C, hC, h3eq, h3lb, hg2, hg3, hg1c⟩ := hspec
  have hc2 : c2OfH2 hH2 A0 = (hH2.2.2 A0 hA0 h6).choose := dif_pos ⟨hA0, h6⟩
  have hc3 : c3OfH2 hH2 A0 = (hH2.2.2 A0 hA0 h6).choose_spec.choose := dif_pos ⟨hA0, h6⟩
  rw [hc2, hc3]
  exact ⟨h3eq, h3lb, C, hC, hg2, hg3, hg1c⟩

end
end OMAA282175H2

namespace OMAA282175H2

open Finset Real Filter ArithmeticFunction
open scoped BigOperators Classical
noncomputable section

/-! ### 14. `H^omega(q)` moment bound and Cauchy-Schwarz BV wrappers (`L:Lemma3`, `L:Lemma4`) -/

def tauPow : ℕ → ℕ → ℕ
  | 0, n => if n = 1 then 1 else 0
  | m + 1, n => ∑ d ∈ n.divisors, tauPow m (n / d)

lemma tauPow_zero_n (m : ℕ) : tauPow m 0 = 0 := by
  cases m <;> simp [tauPow]

lemma tauPow_one_n (m : ℕ) : tauPow m 1 = 1 := by
  induction m with
  | zero => simp [tauPow]
  | succ k ih => simp [tauPow, ih]

lemma tauPow_isMul (m : ℕ) : IsMul (fun n => (tauPow m n : ℝ)) := by
  induction m with
  | zero =>
    refine ⟨by simp [tauPow], by simp [tauPow], fun a b _ => ?_⟩
    by_cases ha : a = 1
    · subst ha; simp [tauPow]
    · by_cases hb : b = 1
      · subst hb; simp [tauPow]
      · have hab : a * b ≠ 1 := by intro h; exact ha (mul_eq_one.mp h).1
        simp [tauPow, ha, hb, hab]
  | succ k ih =>
    have h1 : IsMul (fun n => if n = 0 then (0 : ℝ) else 1) :=
      ⟨by simp, by simp, fun a b _ => by by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]⟩
    have hconv := dconv_isMul h1 ih
    have heq : (fun n => (tauPow (k + 1) n : ℝ)) = dconv (fun n => if n = 0 then (0 : ℝ) else 1) (fun n => (tauPow k n : ℝ)) := by
      ext n
      by_cases hn0 : n = 0
      · subst hn0; simp [tauPow, dconv]
      · simp only [tauPow, dconv, Nat.cast_sum]
        apply sum_congr rfl; intro d hd
        have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hn0)).ne'
        simp [hd0]
    rw [heq]; exact hconv

lemma tauPow_prime (m : ℕ) {p : ℕ} (hp : p.Prime) : tauPow m p = m := by
  induction m with
  | zero => simp [tauPow, hp.ne_one]
  | succ k ih =>
    simp only [tauPow, hp.divisors, sum_pair hp.ne_one.symm, Nat.div_one, Nat.div_self hp.pos,
      tauPow_one_n, ih]

lemma tauPow_eq_pow_omega_of_squarefree (m : ℕ) {q : ℕ} (hq : Squarefree q) :
    (tauPow m q : ℝ) = (m : ℝ) ^ q.primeFactors.card := by
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq.ne_zero
  have hprod := isMul_eq_prod_primeFactors (tauPow_isMul m) q hq1
  rw [hprod]
  have hfac : ∀ p ∈ q.primeFactors, (tauPow m (p ^ q.factorization p) : ℝ) = (m : ℝ) := by
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    have he1 : q.factorization p = 1 := by
      have hge1 : 1 ≤ q.factorization p := hp_pr.factorization_pos_of_dvd hq.ne_zero hp_dvd
      have hle1 : q.factorization p ≤ 1 := by
        by_contra hgt
        have h2 : p ^ 2 ∣ q := (hp_pr.pow_dvd_iff_le_factorization hq.ne_zero).mpr (by omega)
        exact hp_pr.not_isUnit (hq p (by simpa [sq] using h2))
      omega
    rw [he1, pow_one, tauPow_prime m hp_pr]
  rw [prod_congr rfl hfac, prod_const]

lemma sum_tauPow_div_le (m Q : ℕ) (hQ : 1 ≤ Q) :
    ∑ q ∈ Icc 1 Q, (tauPow m q : ℝ) / (q : ℝ) ≤ (1 + Real.log (Q : ℝ)) ^ m := by
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
  induction m generalizing Q with
  | zero =>
    have h1 : (1 : ℕ) ∈ Icc 1 Q := mem_Icc.mpr ⟨le_rfl, hQ⟩
    rw [Finset.sum_eq_single 1]
    · simp [tauPow]
    · intro q _ hq1; simp [tauPow, hq1]
    · intro h; exact absurd h1 h
  | succ k ih =>
    have hrew : ∑ q ∈ Icc 1 Q, (tauPow (k + 1) q : ℝ) / (q : ℝ) =
        ∑ d ∈ Icc 1 Q, ((1 : ℝ) / (d : ℝ)) * ∑ b ∈ Icc 1 (Q / d), (tauPow k b : ℝ) / (b : ℝ) := by
      rw [← sum_Icc_mul_swap]
      apply sum_congr rfl; intro n hn
      simp only [tauPow, Nat.cast_sum, sum_div]
      apply sum_congr rfl; intro d hd
      have hdvd := (Nat.mem_divisors.mp hd).1
      have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
      rw [← hmul]; ring
    rw [hrew]
    calc ∑ d ∈ Icc 1 Q, ((1 : ℝ) / (d : ℝ)) * ∑ b ∈ Icc 1 (Q / d), (tauPow k b : ℝ) / (b : ℝ)
        ≤ ∑ d ∈ Icc 1 Q, ((1 : ℝ) / (d : ℝ)) * (1 + Real.log (Q : ℝ)) ^ k := by
          apply sum_le_sum; intro d hd
          have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
          have hdQ : d ≤ Q := (mem_Icc.mp hd).2
          have hq1 : 1 ≤ Q / d := Nat.div_pos hdQ hd1
          have hlog_le : Real.log ((Q / d : ℕ) : ℝ) ≤ Real.log (Q : ℝ) :=
            Real.log_le_log (by exact_mod_cast hq1) (by exact_mod_cast Nat.div_le_self Q d)
          have hlogqd_nn : 0 ≤ Real.log ((Q / d : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hq1)
          have hsub := (ih (Q / d) hq1 hlogqd_nn).trans (pow_le_pow_left₀ (add_nonneg zero_le_one hlogqd_nn) (add_le_add le_rfl hlog_le) k)
          exact mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = (∑ d ∈ Icc 1 Q, (1 : ℝ) / (d : ℝ)) * (1 + Real.log (Q : ℝ)) ^ k := (sum_mul _ _ _).symm
      _ ≤ (1 + Real.log (Q : ℝ)) * (1 + Real.log (Q : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_right (sum_inv_bounds Q hQ).2 (by positivity)
      _ = (1 + Real.log (Q : ℝ)) ^ (k + 1) := by rw [pow_succ']

lemma div_totient_le_pow_two_div_self {q : ℕ} (hq : Squarefree q) :
    (1 : ℝ) / (q.totient : ℝ) ≤ (2 : ℝ) ^ q.primeFactors.card / (q : ℝ) := by
  have hqpos : 0 < q := Nat.pos_of_ne_zero hq.ne_zero
  have htot_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hqpos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqpos
  rw [div_le_div_iff₀ htot_pos hq0, one_mul]
  have htot := Nat.totient_eq_mul_prod_factors q
  have hqR : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
    have h1 := congrArg (fun x : ℚ => (x : ℝ)) htot
    simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv, Rat.cast_natCast, one_div] using h1
  have hprod : (2 : ℝ) ^ q.primeFactors.card * (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ))) ≥ 1 := by
    rw [← prod_const, ← prod_mul_distrib]
    refine Finset.prod_induction (fun p : ℕ => (2 : ℝ) * (1 - 1 / (p : ℝ))) (fun x => 1 ≤ x)
      (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have h1 : 1 / (p : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hp2
    linarith
  rw [hqR]; nlinarith

lemma sum_pow_omega_div_totient_le (H Q : ℕ) (hQ : 1 ≤ Q) :
    ∑ q ∈ Icc 1 Q, (if Squarefree q then (H : ℝ) ^ q.primeFactors.card / (q.totient : ℝ) else 0) ≤
      (1 + Real.log (Q : ℝ)) ^ (2 * H) := by
  calc ∑ q ∈ Icc 1 Q, (if Squarefree q then (H : ℝ) ^ q.primeFactors.card / (q.totient : ℝ) else 0)
      ≤ ∑ q ∈ Icc 1 Q, (tauPow (2 * H) q : ℝ) / (q : ℝ) := by
        apply sum_le_sum; intro q _
        by_cases hq : Squarefree q
        · rw [if_pos hq, tauPow_eq_pow_omega_of_squarefree (2 * H) hq]
          have h1 := div_totient_le_pow_two_div_self hq
          have h2 : (H : ℝ) ^ q.primeFactors.card / (q.totient : ℝ) =
              (H : ℝ) ^ q.primeFactors.card * (1 / (q.totient : ℝ)) := by ring
          rw [h2]
          calc (H : ℝ) ^ q.primeFactors.card * (1 / (q.totient : ℝ))
              ≤ (H : ℝ) ^ q.primeFactors.card * ((2 : ℝ) ^ q.primeFactors.card / (q : ℝ)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (((2 * H : ℕ) : ℝ) ^ q.primeFactors.card) / (q : ℝ) := by
                push_cast; rw [mul_pow]; ring
        · rw [if_neg hq]; positivity
    _ ≤ (1 + Real.log (Q : ℝ)) ^ (2 * H) := sum_tauPow_div_le (2 * H) Q hQ

lemma cauchy_schwarz_omega_bv (H Q : ℕ) (hQ : 1 ≤ Q) (X Btriv Esum : ℝ)
    (hX : 0 ≤ X) (hB : 0 ≤ Btriv) (hE : 0 ≤ Esum)
    (M : ℕ → ℝ) (hM_nn : ∀ q ∈ Icc 1 Q, 0 ≤ M q)
    (hM_triv : ∀ q ∈ Icc 1 Q, M q ≤ Btriv * X / (q.totient : ℝ))
    (hM_sum : ∑ q ∈ Icc 1 Q, M q ≤ Esum) :
    ∑ q ∈ Icc 1 Q, (if Squarefree q then (H : ℝ) ^ q.primeFactors.card * M q else 0) ≤
      Real.sqrt (Btriv * X * (1 + Real.log (Q : ℝ)) ^ (2 * H * H)) * Real.sqrt Esum := by
  have hcs : (∑ q ∈ Icc 1 Q, (if Squarefree q then (H : ℝ) ^ q.primeFactors.card * M q else 0)) ^ 2 ≤
      (∑ q ∈ Icc 1 Q, (if Squarefree q then ((H : ℝ) ^ q.primeFactors.card) ^ 2 * M q else 0)) *
      (∑ q ∈ Icc 1 Q, M q) := by
    let u (q : ℕ) : ℝ := if Squarefree q then (H : ℝ) ^ q.primeFactors.card * Real.sqrt (M q) else 0
    let v (q : ℕ) : ℝ := Real.sqrt (M q)
    have hprod : ∑ q ∈ Icc 1 Q, (if Squarefree q then (H : ℝ) ^ q.primeFactors.card * M q else 0) =
        ∑ q ∈ Icc 1 Q, u q * v q := by
      apply sum_congr rfl; intro q hq
      dsimp [u, v]
      split_ifs
      · rw [mul_assoc, Real.mul_self_sqrt (hM_nn q hq)]
      · ring
    have hu2 : ∑ q ∈ Icc 1 Q, (u q) ^ 2 =
        ∑ q ∈ Icc 1 Q, (if Squarefree q then ((H : ℝ) ^ q.primeFactors.card) ^ 2 * M q else 0) := by
      apply sum_congr rfl; intro q hq
      dsimp [u]; split_ifs
      · rw [mul_pow, Real.sq_sqrt (hM_nn q hq)]
      · simp
    have hv2 : ∑ q ∈ Icc 1 Q, (v q) ^ 2 = ∑ q ∈ Icc 1 Q, M q := by
      apply sum_congr rfl; intro q hq
      dsimp [v]; exact Real.sq_sqrt (hM_nn q hq)
    rw [hprod, ← hu2, ← hv2]
    exact Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 Q) u v
  have hfirst : ∑ q ∈ Icc 1 Q, (if Squarefree q then ((H : ℝ) ^ q.primeFactors.card) ^ 2 * M q else 0) ≤
      Btriv * X * (1 + Real.log (Q : ℝ)) ^ (2 * H * H) := by
    calc ∑ q ∈ Icc 1 Q, (if Squarefree q then ((H : ℝ) ^ q.primeFactors.card) ^ 2 * M q else 0)
        ≤ ∑ q ∈ Icc 1 Q, (Btriv * X) * (if Squarefree q then ((H * H : ℕ) : ℝ) ^ q.primeFactors.card / (q.totient : ℝ) else 0) := by
          apply sum_le_sum; intro q hq
          by_cases hsf : Squarefree q
          · rw [if_pos hsf, if_pos hsf]
            have hpow : ((H : ℝ) ^ q.primeFactors.card) ^ 2 = ((H * H : ℕ) : ℝ) ^ q.primeFactors.card := by
              push_cast; rw [mul_pow, sq]
            rw [hpow]
            calc ((H * H : ℕ) : ℝ) ^ q.primeFactors.card * M q
                ≤ ((H * H : ℕ) : ℝ) ^ q.primeFactors.card * (Btriv * X / (q.totient : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hM_triv q hq) (by positivity)
              _ = Btriv * X * (((H * H : ℕ) : ℝ) ^ q.primeFactors.card / (q.totient : ℝ)) := by ring
          · rw [if_neg hsf, if_neg hsf, mul_zero]
      _ = Btriv * X * ∑ q ∈ Icc 1 Q, (if Squarefree q then ((H * H : ℕ) : ℝ) ^ q.primeFactors.card / (q.totient : ℝ) else 0) :=
          (mul_sum _ _ _).symm
      _ ≤ Btriv * X * (1 + Real.log (Q : ℝ)) ^ (2 * (H * H)) :=
          mul_le_mul_of_nonneg_left (sum_pow_omega_div_totient_le (H * H) Q hQ) (by positivity)
      _ = Btriv * X * (1 + Real.log (Q : ℝ)) ^ (2 * H * H) := by rw [show 2 * (H * H) = 2 * H * H by ring]
  have hsq_le : (∑ q ∈ Icc 1 Q, (if Squarefree q then (H : ℝ) ^ q.primeFactors.card * M q else 0)) ^ 2 ≤
      (Real.sqrt (Btriv * X * (1 + Real.log (Q : ℝ)) ^ (2 * H * H)) * Real.sqrt Esum) ^ 2 := by
    have hnn1 : 0 ≤ Btriv * X * (1 + Real.log (Q : ℝ)) ^ (2 * H * H) := by
      have : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
      positivity
    rw [mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hE]
    exact hcs.trans (mul_le_mul hfirst hM_sum (sum_nonneg hM_nn) hnn1)
  have hlhs_nn : 0 ≤ ∑ q ∈ Icc 1 Q, (if Squarefree q then (H : ℝ) ^ q.primeFactors.card * M q else 0) :=
    sum_nonneg fun q hq => by
      split_ifs
      · exact mul_nonneg (by positivity) (hM_nn q hq)
      · exact le_rfl
  nlinarith [mul_nonneg (Real.sqrt_nonneg (Btriv * X * (1 + Real.log (Q : ℝ)) ^ (2 * H * H))) (Real.sqrt_nonneg Esum)]

/-! ### 15. Exact Selberg sieve algebra (`y_r`, `lambda_d`, `y_r^*`, `S0_diag`, `lam_bound`, `L:Tdelta`) -/

def fSieve (d : ℕ) : ℝ := (d : ℝ) / (3 : ℝ) ^ d.primeFactors.card
def f1Sieve (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, ((p : ℝ) - 3) / 3
def fStarSieve (d : ℕ) : ℝ := (d.totient : ℝ) / (2 : ℝ) ^ d.primeFactors.card
def f1StarSieve (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, ((p : ℝ) - 3) / 2

lemma fSieve_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    fSieve (a * b) = fSieve a * fSieve b := by
  unfold fSieve
  rw [Nat.cast_mul, Nat.primeFactors_mul ha hb, card_union_of_disjoint hcop.disjoint_primeFactors, pow_add]
  ring

lemma f1Sieve_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    f1Sieve (a * b) = f1Sieve a * f1Sieve b := by
  unfold f1Sieve
  rw [Nat.primeFactors_mul ha hb, prod_union hcop.disjoint_primeFactors]

lemma fStarSieve_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    fStarSieve (a * b) = fStarSieve a * fStarSieve b := by
  unfold fStarSieve
  rw [Nat.totient_mul hcop, Nat.cast_mul, Nat.primeFactors_mul ha hb,
      card_union_of_disjoint hcop.disjoint_primeFactors, pow_add]
  ring

lemma f1StarSieve_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    f1StarSieve (a * b) = f1StarSieve a * f1StarSieve b := by
  unfold f1StarSieve
  rw [Nat.primeFactors_mul ha hb, prod_union hcop.disjoint_primeFactors]

lemma f1Sieve_pos {A0 d : ℕ} (h6 : 6 ∣ A0) (hd : Squarefree d) (hdA : d.Coprime A0) :
    0 < f1Sieve d := by
  unfold f1Sieve
  refine Finset.prod_pos fun p hp => ?_
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  have hp_nd : ¬ p ∣ A0 := fun h => hp_pr.not_dvd_one (hdA.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h)
  have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast prime_ge_five_of_not_dvd_six h6 hp_pr hp_nd
  linarith

lemma f1StarSieve_pos {A0 d : ℕ} (h6 : 6 ∣ A0) (hd : Squarefree d) (hdA : d.Coprime A0) :
    0 < f1StarSieve d := by
  unfold f1StarSieve
  refine Finset.prod_pos fun p hp => ?_
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  have hp_nd : ¬ p ∣ A0 := fun h => hp_pr.not_dvd_one (hdA.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h)
  have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast prime_ge_five_of_not_dvd_six h6 hp_pr hp_nd
  linarith

lemma inv_f1Sieve_eq_g3 {A0 d : ℕ} (hd : Squarefree d) (hdA : d.Coprime A0) :
    1 / f1Sieve d = g3 A0 d := by
  unfold f1Sieve g3
  rw [if_pos ⟨hd, hdA⟩, one_div, ← prod_inv_distrib]
  apply prod_congr rfl; intro p _; rw [inv_div]

lemma inv_f1StarSieve_eq_g2 {A0 d : ℕ} (hd : Squarefree d) (hdA : d.Coprime A0) :
    1 / f1StarSieve d = g2 A0 d := by
  unfold f1StarSieve g2
  rw [if_pos ⟨hd, hdA⟩, one_div, ← prod_inv_distrib]
  apply prod_congr rfl; intro p _; rw [inv_div]

lemma sum_divisors_mul_squarefree {f : ℕ → ℝ} (hf1 : f 1 = 1)
    (hfmul : ∀ a b, a ≠ 0 → b ≠ 0 → a.Coprime b → f (a * b) = f a * f b)
    {n : ℕ} (hn : Squarefree n) :
    ∑ d ∈ n.divisors, f d = ∏ p ∈ n.primeFactors, (1 + f p) := by
  induction n using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simp [hf1]
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hpm : p ∣ m := Nat.minFac_dvd m
      let r := m / p
      have hmul : p * r = m := Nat.mul_div_cancel' hpm
      have hcop : p.Coprime r := hp.coprime_iff_not_dvd.mpr fun hd => hp.not_isUnit (hn p (by obtain ⟨k, hk⟩ := hd; exact ⟨k, by rw [← hmul, hk]; ring⟩))
      have hr_sf : Squarefree r := (Nat.squarefree_mul hcop).mp (hmul.symm ▸ hn) |>.2
      have hr_lt : r < m := by have := hp.two_le; have := Nat.pos_of_ne_zero hr_sf.ne_zero; nlinarith
      have hpf : m.primeFactors = insert p r.primeFactors := by
        rw [← hmul, Nat.primeFactors_mul hp.ne_zero hr_sf.ne_zero, hp.primeFactors]; ext x; simp
      have hp_not_r : p ∉ r.primeFactors := fun hm =>
        hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hm))
      rw [hpf, prod_insert hp_not_r, ← ih r hr_lt hr_sf]
      have hdiv_split : m.divisors = r.divisors ∪ r.divisors.image (fun d => p * d) := by
        ext d; simp only [Nat.mem_divisors, mem_union, mem_image]
        constructor
        · rintro ⟨hdm, _⟩
          by_cases hpd : p ∣ d
          · right
            obtain ⟨e, rfl⟩ := hpd
            exact ⟨e, ⟨(mul_dvd_mul_iff_left hp.ne_zero).mp (hmul.symm ▸ hdm), hr_sf.ne_zero⟩, rfl⟩
          · left
            exact ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left (hmul.symm ▸ hdm), hr_sf.ne_zero⟩
        · rintro (⟨hdr, _⟩ | ⟨e, ⟨her, _⟩, rfl⟩)
          · exact ⟨hdr.trans (hmul ▸ dvd_mul_left r p), hn.ne_zero⟩
          · exact ⟨hmul ▸ mul_dvd_mul_left p her, hn.ne_zero⟩
      have hdisj : Disjoint r.divisors (r.divisors.image (fun d => p * d)) := by
        rw [disjoint_left]; intro d hdr him
        obtain ⟨e, _, rfl⟩ := mem_image.mp him
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl ((dvd_mul_right p e).trans (Nat.mem_divisors.mp hdr).1))
      rw [hdiv_split, sum_union hdisj, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
      have hterm : ∀ d ∈ r.divisors, f (p * d) = f p * f d := fun d hd =>
        hfmul p d hp.ne_zero (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hr_sf.ne_zero)).ne'
          (hcop.coprime_dvd_right (Nat.mem_divisors.mp hd).1)
      rw [sum_congr rfl hterm, ← mul_sum]; ring

lemma sum_divisors_f1Sieve_eq_fSieve {n : ℕ} (hn : Squarefree n) :
    ∑ r ∈ n.divisors, f1Sieve r = fSieve n := by
  rw [sum_divisors_mul_squarefree (by simp [f1Sieve]) (fun a b ha hb hc => f1Sieve_mul_coprime ha hb hc) hn]
  have hprod : ∏ p ∈ n.primeFactors, (1 + f1Sieve p) = ∏ p ∈ n.primeFactors, (p : ℝ) / 3 := by
    apply prod_congr rfl; intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    unfold f1Sieve; rw [hp_pr.primeFactors, prod_singleton]; ring
  rw [hprod, prod_div_distrib, prod_const, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]
  rfl

lemma sum_divisors_f1StarSieve_coprime_p {n p : ℕ} (hn : Squarefree n) (hp : p.Prime) :
    ∑ r ∈ n.divisors.filter (fun r => ¬ p ∣ r), f1StarSieve r =
      fStarSieve (if p ∣ n then n / p else n) := by
  let m := if p ∣ n then n / p else n
  have hm_sf : Squarefree m := by
    dsimp [m]; split_ifs with h
    · exact hn.squarefree_of_dvd (Nat.div_dvd_of_dvd h)
    · exact hn
  have hfil : n.divisors.filter (fun r => ¬ p ∣ r) = m.divisors := by
    ext r; simp only [mem_filter, Nat.mem_divisors]
    dsimp [m]; split_ifs with hpn
    · have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpn
      have hcop : p.Coprime (n / p) := hp.coprime_iff_not_dvd.mpr fun hd =>
        hp.not_isUnit (hn p (by obtain ⟨k, hk⟩ := hd; exact ⟨k, by rw [← hmul, hk]; ring⟩))
      constructor
      · rintro ⟨⟨hrn, _⟩, hpr⟩
        exact ⟨(hp.coprime_iff_not_dvd.mpr hpr).symm.dvd_of_dvd_mul_left (hmul.symm ▸ hrn), by simpa [m, hpn] using hm_sf.ne_zero⟩
      · rintro ⟨hrm, _⟩
        refine ⟨⟨hrm.trans (Nat.div_dvd_of_dvd hpn), hn.ne_zero⟩, fun hpr => ?_⟩
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (hpr.trans hrm))
    · constructor
      · rintro ⟨⟨hrn, hn0⟩, _⟩; exact ⟨hrn, hn0⟩
      · rintro ⟨hrn, hn0⟩; exact ⟨⟨hrn, hn0⟩, fun hpr => hpn (hpr.trans hrn)⟩
  rw [hfil, sum_divisors_mul_squarefree (by simp [f1StarSieve]) (fun a b ha hb hc => f1StarSieve_mul_coprime ha hb hc) hm_sf]
  have hprod : ∏ q ∈ m.primeFactors, (1 + f1StarSieve q) = ∏ q ∈ m.primeFactors, ((q : ℝ) - 1) / 2 := by
    apply prod_congr rfl; intro q hq
    have hq_pr := Nat.prime_of_mem_primeFactors hq
    unfold f1StarSieve; rw [hq_pr.primeFactors, prod_singleton]; ring
  rw [hprod, prod_div_distrib, prod_const]
  unfold fStarSieve
  congr 1
  have htot_sf : ∀ k : ℕ, Squarefree k → (k.totient : ℝ) = ∏ q ∈ k.primeFactors, ((q : ℝ) - 1) := by
    intro k hk
    have h1 := Nat.totient_eq_mul_prod_factors k
    have h2 : (k.totient : ℝ) = (k : ℝ) * ∏ q ∈ k.primeFactors, (1 - 1 / (q : ℝ)) := by
      have hq := congrArg (fun x : ℚ => (x : ℝ)) h1
      simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv, Rat.cast_natCast, one_div] using hq
    have hpf_k : (k : ℝ) = ∏ q ∈ k.primeFactors, (q : ℝ) := by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hk]
    rw [h2, hpf_k, ← prod_mul_distrib]
    apply prod_congr rfl; intro q hq
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero
    field_simp [hq0]
  exact (htot_sf m hm_sf).symm

-- Exact Selberg weights for fixed A0, R
def yWeight (A0 R r : ℕ) : ℝ :=
  if r ∈ Ico 1 R ∧ Squarefree r ∧ r.Coprime A0 then
    P_ggpy (Real.log ((R : ℝ) / (r : ℝ)) / Real.log (R : ℝ))
  else 0

def lamWeight (A0 R d : ℕ) : ℝ :=
  if d ∈ Ico 1 R ∧ Squarefree d ∧ d.Coprime A0 then
    ((ArithmeticFunction.moebius d : ℤ) : ℝ) * fSieve d *
      ∑ r ∈ (Ico 1 R).filter (fun r => d ∣ r), yWeight A0 R r / f1Sieve r
  else 0

def yStarWeight (A0 R r : ℕ) : ℝ :=
  if r ∈ Ico 1 R ∧ Squarefree r ∧ r.Coprime A0 then
    ((r : ℝ) / (r.totient : ℝ)) *
      ∑ m ∈ (Ico 1 R).filter (fun m => m * r < R ∧ m.Coprime r), g1 A0 m * yWeight A0 R (m * r)
  else 0

lemma lamWeight_eq_zero_of_not_good {A0 R d : ℕ} (h : ¬ (d ∈ Ico 1 R ∧ Squarefree d ∧ d.Coprime A0)) :
    lamWeight A0 R d = 0 := by unfold lamWeight; rw [if_neg h]

lemma lam_inversion {A0 R r : ℕ} (h6 : 6 ∣ A0) (hr : r ∈ Ico 1 R) (hr_sf : Squarefree r) (hrA : r.Coprime A0) :
    ((ArithmeticFunction.moebius r : ℤ) : ℝ) * f1Sieve r *
      ∑ d ∈ (Ico 1 R).filter (fun d => r ∣ d), lamWeight A0 R d / fSieve d = yWeight A0 R r := by
  have hsum : ∑ d ∈ (Ico 1 R).filter (fun d => r ∣ d), lamWeight A0 R d / fSieve d =
      ∑ t ∈ ((Ico 1 R).filter (fun t => r ∣ t)).filter Squarefree, (yWeight A0 R t / f1Sieve t) *
        ∑ d ∈ t.divisors.filter (fun d => r ∣ d), ((ArithmeticFunction.moebius d : ℤ) : ℝ) := by
    have h1 : ∀ d ∈ (Ico 1 R).filter (fun d => r ∣ d), lamWeight A0 R d / fSieve d =
        ∑ t ∈ ((Ico 1 R).filter (fun t => r ∣ t)).filter Squarefree,
          if d ∣ t then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (yWeight A0 R t / f1Sieve t) else 0 := by
      intro d hd
      have hd_mem := (mem_filter.mp hd).1
      have hrd := (mem_filter.mp hd).2
      by_cases hgd : Squarefree d ∧ d.Coprime A0
      · have hf_ne : fSieve d ≠ 0 := by
          unfold fSieve
          exact div_ne_zero (by exact_mod_cast hgd.1.ne_zero) (pow_ne_zero _ (by norm_num))
        rw [lamWeight, if_pos ⟨hd_mem, hgd.1, hgd.2⟩]
        rw [mul_div_right_comm, mul_div_cancel_right₀ _ hf_ne, mul_sum, ← sum_filter]
        have hdrop : ∑ t ∈ (Ico 1 R).filter (fun t => d ∣ t), ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (yWeight A0 R t / f1Sieve t) =
            ∑ t ∈ ((Ico 1 R).filter (fun t => d ∣ t)).filter Squarefree,
              ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (yWeight A0 R t / f1Sieve t) := by
          symm
          refine sum_subset (filter_subset _ _) fun t ht hnot => ?_
          have hnsf : ¬ Squarefree t := fun h => hnot (mem_filter.mpr ⟨ht, h⟩)
          simp [yWeight, hnsf]
        rw [hdrop]
        refine sum_congr ?_ (fun _ _ => rfl)
        ext t; simp only [mem_filter]
        constructor
        · rintro ⟨⟨ht, hdt⟩, hsf⟩; exact ⟨⟨⟨ht, hrd.trans hdt⟩, hsf⟩, hdt⟩
        · rintro ⟨⟨⟨ht, _⟩, hsf⟩, hdt⟩; exact ⟨⟨ht, hdt⟩, hsf⟩
      · have hlam0 : lamWeight A0 R d = 0 := lamWeight_eq_zero_of_not_good (fun h => hgd ⟨h.2.1, h.2.2⟩)
        rw [hlam0, zero_div]
        symm
        apply sum_eq_zero; intro t ht
        split_ifs with hdt
        · by_cases hgt : Squarefree t ∧ t.Coprime A0
          · exact absurd ⟨hgt.1.squarefree_of_dvd hdt, hgt.2.coprime_dvd_left hdt⟩ hgd
          · rw [yWeight, if_neg (fun h => hgt ⟨h.2.1, h.2.2⟩), zero_div, mul_zero]
        · rfl
    rw [sum_congr rfl h1, sum_comm]
    apply sum_congr rfl; intro t ht
    have ht_mem := (mem_filter.mp (mem_filter.mp ht).1).1
    have ht1 : 1 ≤ t := (mem_Ico.mp ht_mem).1
    have htR : t < R := (mem_Ico.mp ht_mem).2
    rw [← sum_filter, mul_sum]
    refine sum_congr ?_ (fun _ _ => by ring)
    ext d; simp only [mem_filter, mem_Ico, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨hd1, _⟩, hrd⟩, hdt⟩; exact ⟨⟨hdt, by omega⟩, hrd⟩
    · rintro ⟨⟨hdt, _⟩, hrd⟩
      exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hdt (by omega), (Nat.le_of_dvd (by omega) hdt).trans_lt htR⟩, hrd⟩, hdt⟩
  rw [hsum]
  have hmob_eval : ∀ t ∈ ((Ico 1 R).filter (fun t => r ∣ t)).filter Squarefree,
      ∑ d ∈ t.divisors.filter (fun d => r ∣ d), ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
      if t = r then ((ArithmeticFunction.moebius r : ℤ) : ℝ) else 0 := by
    intro t ht
    have hsf_t : Squarefree t := (mem_filter.mp ht).2
    have hrt : r ∣ t := (mem_filter.mp (mem_filter.mp ht).1).2
    have ht1 : 1 ≤ t := (mem_Ico.mp (mem_filter.mp (mem_filter.mp ht).1).1).1
    have hr1 : 1 ≤ r := (mem_Ico.mp hr).1
    let q := t / r
    have hmul : r * q = t := Nat.mul_div_cancel' hrt
    have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd ht1 hrt) hr1
    by_cases htr : t = r
    · subst htr
      have hfil : t.divisors.filter (fun d => t ∣ d) = {t} := by
        ext d; simp only [mem_filter, Nat.mem_divisors, mem_singleton]
        constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact Nat.dvd_antisymm h1 h2
        · rintro rfl; exact ⟨⟨dvd_rfl, by omega⟩, dvd_rfl⟩
      rw [hfil, sum_singleton, if_pos rfl]
    · rw [if_neg htr]
      have hq_ne1 : q ≠ 1 := fun h1 => htr (by rw [← hmul, h1, mul_one])
      have hcop_rq : r.Coprime q := Nat.coprime_of_dvd fun p hp hpr hpq =>
        hp.not_isUnit (hsf_t p (by obtain ⟨a, ha⟩ := hpr; obtain ⟨b, hb⟩ := hpq; exact ⟨a * b, by rw [← hmul, ha, hb]; ring⟩))
      have hbij : ∑ d ∈ t.divisors.filter (fun d => r ∣ d), ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
          ((ArithmeticFunction.moebius r : ℤ) : ℝ) * ∑ e ∈ q.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) := by
        rw [mul_sum]; symm
        refine sum_bij (fun e _ => r * e) ?_ ?_ ?_ ?_
        · intro e he
          simp only [mem_filter, Nat.mem_divisors] at he ⊢
          exact ⟨⟨hmul ▸ mul_dvd_mul_left r he.1, by omega⟩, dvd_mul_right r e⟩
        · intro e1 _ e2 _ h; exact Nat.eq_of_mul_eq_mul_left hr1 h
        · intro d hd
          simp only [mem_filter, Nat.mem_divisors] at hd
          obtain ⟨e, rfl⟩ := hd.2
          exact ⟨e, Nat.mem_divisors.mpr ⟨(mul_dvd_mul_iff_left (by omega : r ≠ 0)).mp (hmul.symm ▸ hd.1.1), by omega⟩, rfl⟩
        · intro e he
          have hcop_re : r.Coprime e := hcop_rq.coprime_dvd_right (Nat.mem_divisors.mp he).1
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_re, Int.cast_mul]
      rw [hbij]
      have hmob0 : ∑ e ∈ q.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) = 0 := by
        rw [← Int.cast_sum]
        have h := congrArg (fun f : ArithmeticFunction ℤ => f q) ArithmeticFunction.moebius_mul_coe_zeta
        simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply, hq_ne1, ↓reduceIte] at h
        have hq0 : 0 < q := by omega
        have heq : ∑ e ∈ q.divisors, (ArithmeticFunction.moebius e : ℤ) = 0 := by
          rw [← h]
          refine sum_bij (fun e _ => (e, q / e)) ?_ ?_ ?_ ?_
          · intro e he; exact Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' (Nat.mem_divisors.mp he).1, hq0.ne'⟩
          · intro a _ b _ hab; exact (Prod.mk.injEq .. |>.mp hab).1
          · intro x hx
            obtain ⟨hxm, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
            have hx1 : x.1 ≠ 0 := fun h0 => by simp [h0] at hxm; omega
            exact ⟨x.1, Nat.mem_divisors.mpr ⟨⟨x.2, hxm.symm⟩, hq0.ne'⟩,
              Prod.ext rfl (Nat.eq_div_of_mul_eq_right hx1 hxm).symm⟩
          · intro e he
            have he1 : 0 < e := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 hq0
            have hqe : q / e ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hq0 (Nat.mem_divisors.mp he).1) he1).ne'
            simp [ArithmeticFunction.zeta_apply, hqe]
        rw [heq, Int.cast_zero]
      rw [hmob0, mul_zero]
  have hmem_r : r ∈ ((Ico 1 R).filter (fun t => r ∣ t)).filter Squarefree :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hr, dvd_rfl⟩, hr_sf⟩
  rw [sum_congr rfl (fun t ht => by rw [hmob_eval t ht]), Finset.sum_eq_single r]
  · rw [if_pos rfl]
    have hmu2 : ((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hr_sf]
      push_cast; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hf1_ne : f1Sieve r ≠ 0 := (f1Sieve_pos h6 hr_sf hrA).ne'
    calc ((ArithmeticFunction.moebius r : ℤ) : ℝ) * f1Sieve r *
          (yWeight A0 R r / f1Sieve r * ((ArithmeticFunction.moebius r : ℤ) : ℝ))
        = ((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 * (f1Sieve r * (yWeight A0 R r / f1Sieve r)) := by ring
      _ = yWeight A0 R r := by rw [hmu2, one_mul, mul_div_cancel₀ _ hf1_ne]
  · intro t _ htr; simp [htr]
  · intro h; exact absurd hmem_r h

theorem S0_diag {A0 R : ℕ} (h6 : 6 ∣ A0) :
    ∑ d ∈ Ico 1 R, ∑ e ∈ Ico 1 R, lamWeight A0 R d * lamWeight A0 R e / fSieve (Nat.lcm d e) =
      ∑ r ∈ Ico 1 R, g3 A0 r * (yWeight A0 R r) ^ 2 := by
  have hlcm : ∀ d ∈ Ico 1 R, ∀ e ∈ Ico 1 R,
      lamWeight A0 R d * lamWeight A0 R e / fSieve (Nat.lcm d e) =
      ∑ r ∈ Ico 1 R, if r ∣ d ∧ r ∣ e then f1Sieve r * (lamWeight A0 R d / fSieve d) * (lamWeight A0 R e / fSieve e) else 0 := by
    intro d hd e he
    by_cases hgd : Squarefree d ∧ d.Coprime A0
    · by_cases hge : Squarefree e ∧ e.Coprime A0
      · have hd0 : d ≠ 0 := hgd.1.ne_zero
        have he0 : e ≠ 0 := hge.1.ne_zero
        have hg_sf : Squarefree (Nat.gcd d e) := hgd.1.squarefree_of_dvd (Nat.gcd_dvd_left d e)
        have hfg : fSieve d * fSieve e = fSieve (Nat.lcm d e) * fSieve (Nat.gcd d e) := by
          unfold fSieve
          have hmul_nat : (d : ℝ) * (e : ℝ) = (Nat.lcm d e : ℝ) * (Nat.gcd d e : ℝ) := by
            exact_mod_cast (Nat.gcd_mul_lcm d e).symm |>.trans (mul_comm _ _)
          have hpf_lcm : (Nat.lcm d e).primeFactors = d.primeFactors ∪ e.primeFactors := by
            ext p; simp only [Nat.mem_primeFactors, mem_union]
            constructor
            · rintro ⟨hp, hp_dvd, _⟩
              have hmul_dvd : p ∣ d * e := hp_dvd.trans (Nat.lcm_dvd_mul d e)
              rcases hp.dvd_mul.mp hmul_dvd with h | h
              · left; exact ⟨hp, h, hd0⟩
              · right; exact ⟨hp, h, he0⟩
            · rintro (⟨hp, h, _⟩ | ⟨hp, h, _⟩)
              · exact ⟨hp, h.trans (Nat.dvd_lcm_left d e), Nat.lcm_ne_zero hd0 he0⟩
              · exact ⟨hp, h.trans (Nat.dvd_lcm_right d e), Nat.lcm_ne_zero hd0 he0⟩
          have hpf_gcd : (Nat.gcd d e).primeFactors = d.primeFactors ∩ e.primeFactors := by
            ext p; simp only [Nat.mem_primeFactors, mem_inter]
            constructor
            · rintro ⟨hp, hp_dvd, _⟩
              exact ⟨⟨hp, hp_dvd.trans (Nat.gcd_dvd_left d e), hd0⟩, ⟨hp, hp_dvd.trans (Nat.gcd_dvd_right d e), he0⟩⟩
            · rintro ⟨⟨hp, h1, _⟩, ⟨_, h2, _⟩⟩
              exact ⟨hp, Nat.dvd_gcd h1 h2, (Nat.gcd_pos_of_pos_left e (Nat.pos_of_ne_zero hd0)).ne'⟩
          have hcard : d.primeFactors.card + e.primeFactors.card =
              (Nat.lcm d e).primeFactors.card + (Nat.gcd d e).primeFactors.card := by
            rw [hpf_lcm, hpf_gcd, card_union_add_card_inter]
          have hpow : (3 : ℝ) ^ d.primeFactors.card * (3 : ℝ) ^ e.primeFactors.card =
              (3 : ℝ) ^ (Nat.lcm d e).primeFactors.card * (3 : ℝ) ^ (Nat.gcd d e).primeFactors.card := by
            rw [← pow_add, ← pow_add, hcard]
          have h3ne1 : (3 : ℝ) ^ d.primeFactors.card ≠ 0 := pow_ne_zero _ (by norm_num)
          have h3ne2 : (3 : ℝ) ^ e.primeFactors.card ≠ 0 := pow_ne_zero _ (by norm_num)
          have h3ne3 : (3 : ℝ) ^ (Nat.lcm d e).primeFactors.card ≠ 0 := pow_ne_zero _ (by norm_num)
          have h3ne4 : (3 : ℝ) ^ (Nat.gcd d e).primeFactors.card ≠ 0 := pow_ne_zero _ (by norm_num)
          calc (d : ℝ) / (3 : ℝ) ^ d.primeFactors.card * ((e : ℝ) / (3 : ℝ) ^ e.primeFactors.card)
              = ((d : ℝ) * (e : ℝ)) / ((3 : ℝ) ^ d.primeFactors.card * (3 : ℝ) ^ e.primeFactors.card) := by ring
            _ = ((Nat.lcm d e : ℝ) * (Nat.gcd d e : ℝ)) /
                ((3 : ℝ) ^ (Nat.lcm d e).primeFactors.card * (3 : ℝ) ^ (Nat.gcd d e).primeFactors.card) := by rw [hmul_nat, hpow]
            _ = _ := by ring
        have hfd0 : fSieve d ≠ 0 := div_ne_zero (by exact_mod_cast hd0) (pow_ne_zero _ (by norm_num))
        have hfe0 : fSieve e ≠ 0 := div_ne_zero (by exact_mod_cast he0) (pow_ne_zero _ (by norm_num))
        have hfl0 : fSieve (Nat.lcm d e) ≠ 0 := div_ne_zero (by exact_mod_cast Nat.lcm_ne_zero hd0 he0) (pow_ne_zero _ (by norm_num))
        have hinv : 1 / fSieve (Nat.lcm d e) = fSieve (Nat.gcd d e) / (fSieve d * fSieve e) := by
          field_simp [hfd0, hfe0, hfl0]; linarith
        rw [div_eq_mul_inv, ← one_div, hinv, ← sum_divisors_f1Sieve_eq_fSieve hg_sf, ← sum_filter]
        have hset : (Ico 1 R).filter (fun r => r ∣ d ∧ r ∣ e) = (Nat.gcd d e).divisors := by
          ext r; simp only [mem_filter, mem_Ico, Nat.mem_divisors]
          have hdR : d < R := (mem_Ico.mp hd).2
          constructor
          · rintro ⟨⟨_, _⟩, ⟨hrd, hre⟩⟩
            exact ⟨Nat.dvd_gcd hrd hre, hg_sf.ne_zero⟩
          · rintro ⟨hrg, _⟩
            have hrd : r ∣ d := hrg.trans (Nat.gcd_dvd_left d e)
            have hre : r ∣ e := hrg.trans (Nat.gcd_dvd_right d e)
            exact ⟨⟨Nat.pos_of_dvd_of_pos hrd (Nat.pos_of_ne_zero hd0), (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hrd).trans_lt hdR⟩, ⟨hrd, hre⟩⟩
        rw [hset, sum_div, mul_sum]
        apply sum_congr rfl; intro r _; ring
      · have h0 : lamWeight A0 R e = 0 := lamWeight_eq_zero_of_not_good (fun h => hge ⟨h.2.1, h.2.2⟩)
        simp [h0]
    · have h0 : lamWeight A0 R d = 0 := lamWeight_eq_zero_of_not_good (fun h => hgd ⟨h.2.1, h.2.2⟩)
      simp [h0]
  have hswap : ∑ d ∈ Ico 1 R, ∑ e ∈ Ico 1 R, lamWeight A0 R d * lamWeight A0 R e / fSieve (Nat.lcm d e) =
      ∑ r ∈ Ico 1 R, f1Sieve r * (∑ d ∈ (Ico 1 R).filter (fun d => r ∣ d), lamWeight A0 R d / fSieve d) ^ 2 := by
    calc ∑ d ∈ Ico 1 R, ∑ e ∈ Ico 1 R, lamWeight A0 R d * lamWeight A0 R e / fSieve (Nat.lcm d e)
        = ∑ d ∈ Ico 1 R, ∑ e ∈ Ico 1 R, ∑ r ∈ Ico 1 R,
            if r ∣ d ∧ r ∣ e then f1Sieve r * (lamWeight A0 R d / fSieve d) * (lamWeight A0 R e / fSieve e) else 0 :=
          sum_congr rfl fun d hd => sum_congr rfl fun e he => hlcm d hd e he
      _ = ∑ d ∈ Ico 1 R, ∑ r ∈ Ico 1 R, ∑ e ∈ Ico 1 R,
            if r ∣ d ∧ r ∣ e then f1Sieve r * (lamWeight A0 R d / fSieve d) * (lamWeight A0 R e / fSieve e) else 0 :=
          sum_congr rfl fun _ _ => sum_comm
      _ = ∑ r ∈ Ico 1 R, ∑ d ∈ Ico 1 R, ∑ e ∈ Ico 1 R,
            if r ∣ d ∧ r ∣ e then f1Sieve r * (lamWeight A0 R d / fSieve d) * (lamWeight A0 R e / fSieve e) else 0 :=
          sum_comm
      _ = ∑ r ∈ Ico 1 R, f1Sieve r * (∑ d ∈ (Ico 1 R).filter (fun d => r ∣ d), lamWeight A0 R d / fSieve d) ^ 2 := by
          apply sum_congr rfl; intro r _
          rw [sq, sum_mul, mul_sum]
          have h1 : ∀ d ∈ Ico 1 R, (∑ e ∈ Ico 1 R,
              if r ∣ d ∧ r ∣ e then f1Sieve r * (lamWeight A0 R d / fSieve d) * (lamWeight A0 R e / fSieve e) else 0) =
              if r ∣ d then f1Sieve r * ((lamWeight A0 R d / fSieve d) *
                ∑ e ∈ (Ico 1 R).filter (fun e => r ∣ e), lamWeight A0 R e / fSieve e) else 0 := by
            intro d _
            by_cases hrd : r ∣ d
            · simp only [hrd, true_and, ↓reduceIte, ← sum_filter, mul_sum]
              apply sum_congr rfl; intro e _; ring
            · simp [hrd]
          rw [sum_congr rfl h1, ← sum_filter]
  rw [hswap]
  apply sum_congr rfl; intro r hr
  by_cases hgr : Squarefree r ∧ r.Coprime A0
  · have hinv := lam_inversion h6 hr hgr.1 hgr.2
    have hmu2 : ((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hgr.1]
      push_cast; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hf1_pos : 0 < f1Sieve r := f1Sieve_pos h6 hgr.1 hgr.2
    have hsq := congrArg (fun z : ℝ => z ^ 2) hinv
    rw [mul_pow, mul_pow, hmu2, one_mul] at hsq
    rw [← inv_f1Sieve_eq_g3 hgr.1 hgr.2]
    field_simp [hf1_pos.ne']
    linarith [hsq]
  · have h0 : ∑ d ∈ (Ico 1 R).filter (fun d => r ∣ d), lamWeight A0 R d / fSieve d = 0 := by
      apply sum_eq_zero; intro d hd
      have hrd := (mem_filter.mp hd).2
      have hbad : ¬ (d ∈ Ico 1 R ∧ Squarefree d ∧ d.Coprime A0) :=
        fun h => hgr ⟨h.2.1.squarefree_of_dvd hrd, h.2.2.coprime_dvd_left hrd⟩
      simp [lamWeight_eq_zero_of_not_good hbad]
    have hy0 : yWeight A0 R r = 0 := by
      rw [yWeight, if_neg (fun h => hgr ⟨h.2.1, h.2.2⟩)]
    simp [h0, hy0]

lemma lamWeight_bound (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) {A0 : ℕ} (hA0 : 1 ≤ A0) (h6 : 6 ∣ A0) :
    ∃ C_lam > (0 : ℝ), ∀ R : ℕ, 2 ≤ R → ∀ d : ℕ, |lamWeight A0 R d| ≤ C_lam * (1 + Real.log (R : ℝ)) ^ 3 := by
  obtain ⟨_, hpos, C3, hC3, _, hG3, _⟩ := h2_pack_of_H2 hH2 hA0 h6
  let c3 := c3OfH2 hH2 A0
  have hc3_nn : 0 ≤ c3 := by
    exact le_trans (by positivity) hpos
  refine ⟨7 * (c3 / 6 + C3) + 1, by positivity, fun R hR d => ?_⟩
  by_cases hgd : d ∈ Ico 1 R ∧ Squarefree d ∧ d.Coprime A0
  · rw [lamWeight, if_pos hgd]
    have hd_sf := hgd.2.1
    have hdA := hgd.2.2
    have hd1 : 1 ≤ d := (mem_Ico.mp hgd.1).1
    have hf_nn : 0 ≤ fSieve d := by unfold fSieve; positivity
    have hmu1 : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hd_sf]; push_cast; simp
    have hy_le : ∀ r ∈ (Ico 1 R).filter (fun r => d ∣ r), |yWeight A0 R r| ≤ 7 := by
      intro r hr
      by_cases hgr : r ∈ Ico 1 R ∧ Squarefree r ∧ r.Coprime A0
      · rw [yWeight, if_pos hgr]; dsimp [P_ggpy]
        have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (mem_Ico.mp hgr.1).1
        have hrR : (r : ℝ) ≤ R := by exact_mod_cast (mem_Ico.mp hgr.1).2.le
        have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
        have hLpos : 0 < Real.log (R : ℝ) := Real.log_pos (by linarith)
        have hratio_ge1 : 1 ≤ (R : ℝ) / (r : ℝ) := (one_le_div (by linarith)).mpr hrR
        have hratio_leR : (R : ℝ) / (r : ℝ) ≤ R := div_le_self (by linarith) hr1
        have harg_nn : 0 ≤ Real.log ((R : ℝ) / (r : ℝ)) / Real.log (R : ℝ) :=
          div_nonneg (Real.log_nonneg hratio_ge1) hLpos.le
        have harg_le1 : Real.log ((R : ℝ) / (r : ℝ)) / Real.log (R : ℝ) ≤ 1 :=
          (div_le_one hLpos).mpr (Real.log_le_log (by positivity) hratio_leR)
        rw [abs_of_nonneg (by linarith)]; linarith
      · rw [yWeight, if_neg hgr, abs_zero]; norm_num
    have hsum_le : fSieve d * |∑ r ∈ (Ico 1 R).filter (fun r => d ∣ r), yWeight A0 R r / f1Sieve r| ≤
        7 * ∑ n ∈ Icc 1 R, g3 A0 n := by
      have h1 : |∑ r ∈ (Ico 1 R).filter (fun r => d ∣ r), yWeight A0 R r / f1Sieve r| ≤
          7 * ∑ m ∈ ((Ico 1 R).filter (fun m => d * m < R ∧ m.Coprime d)), g3 A0 (d * m) := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have hdrop : ∑ r ∈ (Ico 1 R).filter (fun r => d ∣ r), |yWeight A0 R r / f1Sieve r| =
            ∑ r ∈ ((Ico 1 R).filter (fun r => d ∣ r)).filter (fun r => Squarefree r ∧ r.Coprime A0),
              |yWeight A0 R r| * g3 A0 r := by
          symm; rw [sum_filter]
          apply sum_congr rfl; intro r hr
          by_cases hgr : Squarefree r ∧ r.Coprime A0
          · rw [if_pos hgr, abs_div, abs_of_pos (f1Sieve_pos h6 hgr.1 hgr.2), div_eq_mul_one_div, inv_f1Sieve_eq_g3 hgr.1 hgr.2]
          · rw [if_neg hgr]
            have : yWeight A0 R r = 0 := by rw [yWeight, if_neg (fun h => hgr ⟨h.2.1, h.2.2⟩)]
            simp [this]
        rw [hdrop]
        calc ∑ r ∈ ((Ico 1 R).filter (fun r => d ∣ r)).filter (fun r => Squarefree r ∧ r.Coprime A0), |yWeight A0 R r| * g3 A0 r
            ≤ ∑ r ∈ ((Ico 1 R).filter (fun r => d ∣ r)).filter (fun r => Squarefree r ∧ r.Coprime A0), 7 * g3 A0 r := by
              apply sum_le_sum; intro r hr
              have hgr := (mem_filter.mp hr).2
              have hg3_nn : 0 ≤ g3 A0 r := by rw [← inv_f1Sieve_eq_g3 hgr.1 hgr.2]; exact div_nonneg zero_le_one (f1Sieve_pos h6 hgr.1 hgr.2).le
              exact mul_le_mul_of_nonneg_right (hy_le r (mem_filter.mp hr).1) hg3_nn
          _ = 7 * ∑ r ∈ ((Ico 1 R).filter (fun r => d ∣ r)).filter (fun r => Squarefree r ∧ r.Coprime A0), g3 A0 r := (mul_sum _ _ _).symm
          _ ≤ 7 * ∑ m ∈ (Ico 1 R).filter (fun m => d * m < R ∧ m.Coprime d), g3 A0 (d * m) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              have hbij : ∑ r ∈ ((Ico 1 R).filter (fun r => d ∣ r)).filter (fun r => Squarefree r ∧ r.Coprime A0), g3 A0 r =
                  ∑ m ∈ ((Ico 1 R).filter (fun m => d * m < R ∧ m.Coprime d)).filter (fun m => Squarefree m ∧ m.Coprime A0), g3 A0 (d * m) := by
                symm
                refine sum_bij (fun m _ => d * m) ?_ ?_ ?_ (fun _ _ => rfl)
                · intro m hm
                  simp only [mem_filter, mem_Ico] at hm ⊢
                  refine ⟨⟨⟨Nat.mul_pos hd1 hm.1.1.1, hm.1.2.1⟩, dvd_mul_right d m⟩,
                    (Nat.squarefree_mul hm.1.2.2.symm).mpr ⟨hd_sf, hm.2.1⟩, hdA.mul_left hm.2.2⟩
                · intro m1 _ m2 _ h; exact Nat.eq_of_mul_eq_mul_left hd1 h
                · intro r hr
                  simp only [mem_filter, mem_Ico] at hr
                  let m := r / d
                  have hmul : d * m = r := Nat.mul_div_cancel' hr.1.2
                  have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hr.1.1.1 hr.1.2) hd1
                  have hmR : m < R := (Nat.div_le_self r d).trans_lt hr.1.1.2
                  have hcop_md : m.Coprime d := Nat.coprime_of_dvd fun p hp hpm hpd =>
                    hp.not_isUnit (hr.2.1 p (by obtain ⟨a, ha⟩ := hpd; obtain ⟨b, hb⟩ := hpm; exact ⟨a * b, by rw [← hmul, ha, hb]; ring⟩))
                  have hsf_m : Squarefree m := hr.2.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hr.1.2)
                  have hmA : m.Coprime A0 := hr.2.2.coprime_dvd_left (Nat.div_dvd_of_dvd hr.1.2)
                  exact ⟨m, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hm1, hmR⟩, ⟨hmul.symm ▸ hr.1.1.2, hcop_md⟩⟩, ⟨hsf_m, hmA⟩⟩, hmul⟩
              rw [hbij]
              exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun m _ _ => by
                dsimp [g3]; split_ifs with hm
                · exact prod_nonneg fun p hp => by
                    have hp_pr := Nat.prime_of_mem_primeFactors hp
                    have hp_nd : ¬ p ∣ A0 := fun h => hp_pr.not_dvd_one (hm.2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h)
                    have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast prime_ge_five_of_not_dvd_six h6 hp_pr hp_nd
                    exact div_nonneg (by norm_num) (by linarith)
                · exact le_rfl)
      have hratio_eq : fSieve d * g3 A0 d = ∑ t ∈ d.divisors, g3 A0 t := by
        rw [← inv_f1Sieve_eq_g3 hd_sf hdA, ← sum_divisors_f1Sieve_eq_fSieve hd_sf, mul_one_div, sum_div]
        have hterm : ∀ t ∈ d.divisors, f1Sieve t / f1Sieve d = g3 A0 (d / t) := by
          intro t ht
          have htd := (Nat.mem_divisors.mp ht).1
          have hmul : t * (d / t) = d := Nat.mul_div_cancel' htd
          have hcop : t.Coprime (d / t) := Nat.coprime_of_dvd fun p hp h1 h2 =>
            hp.not_isUnit (hd_sf p (by obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2; exact ⟨a * b, by rw [← hmul, congrArg₂ (· * ·) ha hb]; ring⟩))
          have hq_sf : Squarefree (d / t) := hd_sf.squarefree_of_dvd (Nat.div_dvd_of_dvd htd)
          have hqA : (d / t).Coprime A0 := hdA.coprime_dvd_left (Nat.div_dvd_of_dvd htd)
          have ht0 : t ≠ 0 := (Nat.pos_of_dvd_of_pos htd hd1).ne'
          conv_lhs => rw [← hmul]
          rw [f1Sieve_mul_coprime ht0 hq_sf.ne_zero hcop, ← inv_f1Sieve_eq_g3 hq_sf hqA]
          have hft0 : f1Sieve t ≠ 0 := (f1Sieve_pos h6 (hd_sf.squarefree_of_dvd htd) (hdA.coprime_dvd_left htd)).ne'
          field_simp [hft0]
        rw [sum_congr rfl hterm]
        refine sum_bij (fun t _ => d / t) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro t ht; exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp ht).1, (Nat.mem_divisors.mp ht).2⟩
        · intro a ha b hb h
          have ha1 := Nat.mem_divisors.mp ha; have hb1 := Nat.mem_divisors.mp hb
          rw [← Nat.div_div_self ha1.1 ha1.2, ← Nat.div_div_self hb1.1 hb1.2, h]
        · intro t ht
          have ht1 := Nat.mem_divisors.mp ht
          exact ⟨d / t, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd ht1.1, ht1.2⟩, Nat.div_div_self ht1.1 ht1.2⟩
      have hprod_le : fSieve d * ∑ m ∈ (Ico 1 R).filter (fun m => d * m < R ∧ m.Coprime d), g3 A0 (d * m) ≤
          ∑ n ∈ Icc 1 R, g3 A0 n := by
        have hfac : fSieve d * ∑ m ∈ (Ico 1 R).filter (fun m => d * m < R ∧ m.Coprime d), g3 A0 (d * m) =
            (∑ t ∈ d.divisors, g3 A0 t) * ∑ m ∈ (Ico 1 R).filter (fun m => d * m < R ∧ m.Coprime d), g3 A0 m := by
          rw [← hratio_eq, mul_assoc]
          congr 1; rw [mul_sum]
          apply sum_congr rfl; intro m hm
          have hcop_dm : d.Coprime m := (mem_filter.mp hm).2.2.symm
          rw [(g3_isMul A0).2.2 d m hcop_dm]
        rw [hfac, sum_mul_sum, ← Finset.sum_product']
        have hmap : ∑ x ∈ d.divisors ×ˢ (Ico 1 R).filter (fun m => d * m < R ∧ m.Coprime d), g3 A0 x.1 * g3 A0 x.2 =
            ∑ n ∈ (d.divisors ×ˢ (Ico 1 R).filter (fun m => d * m < R ∧ m.Coprime d)).image (fun x => x.1 * x.2), g3 A0 n := by
          rw [Finset.sum_image]
          · apply sum_congr rfl; intro x hx
            simp only [mem_product, Nat.mem_divisors, mem_filter] at hx
            have hcop : x.1.Coprime x.2 := (hx.2.2.2.coprime_dvd_right hx.1.1).symm
            exact ((g3_isMul A0).2.2 x.1 x.2 hcop).symm
          · rintro ⟨t1, m1⟩ h1 ⟨t2, m2⟩ h2 heq
            dsimp only at heq
            simp only [mem_coe, mem_product, Nat.mem_divisors, mem_filter, mem_Ico] at h1 h2
            have ht1 : t1 = Nat.gcd (t1 * m1) d := by
              rw [Nat.Coprime.gcd_mul_right_cancel t1 h1.2.2.2, Nat.gcd_eq_left h1.1.1]
            have ht2 : t2 = Nat.gcd (t2 * m2) d := by
              rw [Nat.Coprime.gcd_mul_right_cancel t2 h2.2.2.2, Nat.gcd_eq_left h2.1.1]
            have ht : t1 = t2 := by rw [ht1, heq, ← ht2]
            subst ht
            have htpos : 0 < t1 := Nat.pos_of_dvd_of_pos h1.1.1 hd1
            exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left htpos heq)
        rw [hmap]
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => by
          dsimp [g3]; split_ifs with hn
          · exact prod_nonneg fun p hp => by
              have hp_pr := Nat.prime_of_mem_primeFactors hp
              have hp_nd : ¬ p ∣ A0 := fun h => hp_pr.not_dvd_one (hn.2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h)
              have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast prime_ge_five_of_not_dvd_six h6 hp_pr hp_nd
              exact div_nonneg (by norm_num) (by linarith)
          · exact le_rfl)
        intro n hn
        obtain ⟨⟨t, m⟩, hx, rfl⟩ := mem_image.mp hn
        simp only [mem_product, Nat.mem_divisors, mem_filter, mem_Ico] at hx
        have ht1 : 1 ≤ t := Nat.pos_of_dvd_of_pos hx.1.1 hd1
        have htd : t ≤ d := Nat.le_of_dvd hd1 hx.1.1
        exact mem_Icc.mpr ⟨Nat.mul_pos ht1 hx.2.1.1, (Nat.mul_le_mul_right m htd).trans hx.2.2.1.le⟩
      calc fSieve d * |∑ r ∈ (Ico 1 R).filter (fun r => d ∣ r), yWeight A0 R r / f1Sieve r|
          ≤ fSieve d * (7 * ∑ m ∈ (Ico 1 R).filter (fun m => d * m < R ∧ m.Coprime d), g3 A0 (d * m)) :=
            mul_le_mul_of_nonneg_left h1 hf_nn
        _ = 7 * (fSieve d * ∑ m ∈ (Ico 1 R).filter (fun m => d * m < R ∧ m.Coprime d), g3 A0 (d * m)) := by ring
        _ ≤ 7 * ∑ n ∈ Icc 1 R, g3 A0 n := mul_le_mul_of_nonneg_left hprod_le (by norm_num)
    have hG3R := hG3 R (by omega)
    rw [abs_le] at hG3R
    have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R))
    have hG3_ub : ∑ n ∈ Icc 1 R, g3 A0 n ≤ (c3 / 6 + C3) * (1 + Real.log (R : ℝ)) ^ 3 := by
      have h1 : (Real.log (R : ℝ)) ^ 3 ≤ (1 + Real.log (R : ℝ)) ^ 3 := pow_le_pow_left₀ hlogR_nn (by linarith) 3
      have h2 : (1 + Real.log (R : ℝ)) ^ 2 ≤ (1 + Real.log (R : ℝ)) ^ 3 := by
        have : 1 ≤ 1 + Real.log (R : ℝ) := by linarith
        nlinarith [sq_nonneg (1 + Real.log (R : ℝ))]
      nlinarith [hG3R.2]
    rw [abs_mul, abs_mul, abs_of_nonneg hf_nn]
    calc |((ArithmeticFunction.moebius d : ℤ) : ℝ)| * fSieve d *
          |∑ r ∈ (Ico 1 R).filter (fun r => d ∣ r), yWeight A0 R r / f1Sieve r|
        ≤ 1 * fSieve d * |∑ r ∈ (Ico 1 R).filter (fun r => d ∣ r), yWeight A0 R r / f1Sieve r| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmu1 hf_nn) (abs_nonneg _)
      _ = fSieve d * |∑ r ∈ (Ico 1 R).filter (fun r => d ∣ r), yWeight A0 R r / f1Sieve r| := by ring
      _ ≤ 7 * ∑ n ∈ Icc 1 R, g3 A0 n := hsum_le
      _ ≤ 7 * ((c3 / 6 + C3) * (1 + Real.log (R : ℝ)) ^ 3) := mul_le_mul_of_nonneg_left hG3_ub (by norm_num)
      _ ≤ (7 * (c3 / 6 + C3) + 1) * (1 + Real.log (R : ℝ)) ^ 3 := by
          have : 0 ≤ (1 + Real.log (R : ℝ)) ^ 3 := by positivity
          nlinarith
  · simp only [lamWeight, hgd, ↓reduceIte, abs_zero]
    have : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R))
    positivity

-- Exact Selberg diagonalization of T_p (GGPY Lemma L:Tdelta for delta = p)!
def TpWeight (A0 R p : ℕ) : ℝ :=
  ∑ d ∈ Ico 1 R, ∑ e ∈ Ico 1 R,
    lamWeight A0 R d * lamWeight A0 R e /
      fStarSieve (if p ∣ Nat.lcm d e then Nat.lcm d e / p else Nat.lcm d e)

theorem Tp_diag {A0 R p : ℕ} (h6 : 6 ∣ A0) (hp : p.Prime) (hpA : ¬ p ∣ A0) :
    TpWeight A0 R p =
      ∑ r ∈ (Ico 1 R).filter (fun r => ¬ p ∣ r), g2 A0 r * (yStarWeight A0 R r - yStarWeight A0 R (r * p)) ^ 2 := by
  let gStar (n : ℕ) : ℝ := fStarSieve (if p ∣ n then n / p else n)
  have hgStar_mul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → a.Coprime b → gStar (a * b) = gStar a * gStar b := by
    intro a b ha hb hcop
    dsimp [gStar]
    by_cases hpa : p ∣ a
    · have hpb : ¬ p ∣ b := fun h => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa h)
      have hpab : p ∣ a * b := hpa.trans (dvd_mul_right a b)
      rw [if_pos hpab, if_pos hpa, if_neg hpb, mul_comm a b, Nat.mul_div_assoc _ hpa, mul_comm b (a / p)]
      exact fStarSieve_mul_coprime (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hpa) hp.pos).ne' hb
        (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hpa))
    · by_cases hpb : p ∣ b
      · have hpab : p ∣ a * b := hpb.trans (dvd_mul_left b a)
        rw [if_pos hpab, if_neg hpa, if_pos hpb, Nat.mul_div_assoc _ hpb]
        exact fStarSieve_mul_coprime ha (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hpb) hp.pos).ne'
          (hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hpb))
      · have hpab : ¬ p ∣ a * b := fun h => by rcases hp.dvd_mul.mp h with h1 | h2 <;> [exact hpa h1; exact hpb h2]
        rw [if_neg hpab, if_neg hpa, if_neg hpb]
        exact fStarSieve_mul_coprime ha hb hcop
  have hgStar_pos : ∀ n, Squarefree n → 0 < gStar n := fun n hn => by
    dsimp [gStar, fStarSieve]
    split_ifs with hpn
    · have hq : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn.ne_zero) hpn) hp.pos
      have : (0 : ℝ) < (n / p).totient := by exact_mod_cast Nat.totient_pos.mpr hq
      positivity
    · have : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn.ne_zero)
      positivity
  -- Step 1: Rewrite TpWeight as sum_{r < R, p \nmid r} f1StarSieve r * (sum_{r | d} lam d / gStar d)^2
  have hlcm : ∀ d ∈ Ico 1 R, ∀ e ∈ Ico 1 R,
      lamWeight A0 R d * lamWeight A0 R e / gStar (Nat.lcm d e) =
      ∑ r ∈ (Ico 1 R).filter (fun r => ¬ p ∣ r),
        if r ∣ d ∧ r ∣ e then f1StarSieve r * (lamWeight A0 R d / gStar d) * (lamWeight A0 R e / gStar e) else 0 := by
    intro d hd e he
    by_cases hgd : Squarefree d ∧ d.Coprime A0
    · by_cases hge : Squarefree e ∧ e.Coprime A0
      · have hd0 : d ≠ 0 := hgd.1.ne_zero
        have he0 : e ≠ 0 := hge.1.ne_zero
        have hg_sf : Squarefree (Nat.gcd d e) := hgd.1.squarefree_of_dvd (Nat.gcd_dvd_left d e)
        have hfg : gStar d * gStar e = gStar (Nat.lcm d e) * gStar (Nat.gcd d e) := by
          -- Both sides are products over primes q != p in primeFactors of d, e vs lcm, gcd!
          have hg_eq_prod : ∀ n, Squarefree n → gStar n = ∏ q ∈ n.primeFactors.filter (fun q => q ≠ p), ((q : ℝ) - 1) / 2 := by
            intro n hn
            let m := if p ∣ n then n / p else n
            have hm_sf : Squarefree m := by dsimp [m]; split_ifs with h; exact hn.squarefree_of_dvd (Nat.div_dvd_of_dvd h); exact hn
            have hm_pf : m.primeFactors = n.primeFactors.filter (fun q => q ≠ p) := by
              ext q; simp only [Nat.mem_primeFactors, mem_filter]
              dsimp [m]; split_ifs with hpn
              · have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpn
                have hcop : p.Coprime (n / p) := hp.coprime_iff_not_dvd.mpr fun h =>
                  hp.not_isUnit (hn p (by obtain ⟨k, hk⟩ := h; exact ⟨k, by rw [← hmul, hk]; ring⟩))
                constructor
                · rintro ⟨hq, hqm, _⟩
                  refine ⟨⟨hq, hqm.trans (Nat.div_dvd_of_dvd hpn), hn.ne_zero⟩, fun hqp => ?_⟩
                  subst hqp; exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hqm)
                · rintro ⟨⟨hq, hqn, _⟩, hqp⟩
                  have hcop_qp : q.Coprime p := (Nat.coprime_primes hq hp).mpr hqp
                  exact ⟨hq, hcop_qp.dvd_of_dvd_mul_left (hmul.symm ▸ hqn), by simpa [m, hpn] using hm_sf.ne_zero⟩
              · constructor
                · rintro ⟨hq, hqn, _⟩; exact ⟨⟨hq, hqn, hn.ne_zero⟩, fun hqp => hpn (hqp ▸ hqn)⟩
                · rintro ⟨⟨hq, hqn, _⟩, _⟩; exact ⟨hq, hqn, hn.ne_zero⟩
            dsimp [gStar]; change fStarSieve m = _
            rw [← sum_divisors_f1StarSieve_coprime_p hn hp]
            have hm_eq : n.divisors.filter (fun r => ¬ p ∣ r) = m.divisors := by
              ext r; simp only [mem_filter, Nat.mem_divisors]
              dsimp [m]; split_ifs with hpn
              · have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpn
                have hcop : p.Coprime (n / p) := hp.coprime_iff_not_dvd.mpr fun h =>
                  hp.not_isUnit (hn p (by obtain ⟨k, hk⟩ := h; exact ⟨k, by rw [← hmul, hk]; ring⟩))
                constructor
                · rintro ⟨⟨hrn, _⟩, hpr⟩; exact ⟨(hp.coprime_iff_not_dvd.mpr hpr).symm.dvd_of_dvd_mul_left (hmul.symm ▸ hrn), by simpa [m, hpn] using hm_sf.ne_zero⟩
                · rintro ⟨hrm, _⟩; exact ⟨⟨hrm.trans (Nat.div_dvd_of_dvd hpn), hn.ne_zero⟩, fun hpr => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (hpr.trans hrm))⟩
              · exact ⟨fun h => h.1, fun h => ⟨h, fun hpr => hpn (hpr.trans h.1)⟩⟩
            rw [hm_eq, sum_divisors_mul_squarefree (by simp [f1StarSieve]) (fun a b ha hb hc => f1StarSieve_mul_coprime ha hb hc) hm_sf, hm_pf]
            apply prod_congr rfl; intro q hq
            have hq_pr := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
            unfold f1StarSieve; rw [hq_pr.primeFactors, prod_singleton]; ring
          have hlcm_sf : Squarefree (Nat.lcm d e) := by
            -- lcm of two squarefree numbers is squarefree!
            intro k hk
            have hk_dvd : k * k ∣ d * e := hk.trans (Nat.lcm_dvd_mul d e)
            by_contra hnu
            obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 from fun h1 => hnu (h1 ▸ isUnit_one))
            have hq2_lcm : q ^ 2 ∣ Nat.lcm d e := by
              have : q * q ∣ k * k := mul_dvd_mul hqk hqk
              simpa [sq] using this.trans hk
            -- Since q is prime and q^2 | lcm d e, q^2 | d or q^2 | e!
            have hfac : (Nat.lcm d e).factorization q = max (d.factorization q) (e.factorization q) := by
              rw [Nat.factorization_lcm hd0 he0, Finsupp.sup_apply]
            have hge2 : 2 ≤ (Nat.lcm d e).factorization q :=
              (hq.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hd0 he0)).mp hq2_lcm
            rw [hfac] at hge2
            rcases le_max_iff.mp hge2 with h1 | h2
            · exact hq.not_isUnit (hgd.1 q (by simpa [sq] using (hq.pow_dvd_iff_le_factorization hd0).mpr h1))
            · exact hq.not_isUnit (hge.1 q (by simpa [sq] using (hq.pow_dvd_iff_le_factorization he0).mpr h2))
          rw [hg_eq_prod d hgd.1, hg_eq_prod e hge.1, hg_eq_prod (Nat.lcm d e) hlcm_sf, hg_eq_prod (Nat.gcd d e) hg_sf]
          have hpf_lcm : (Nat.lcm d e).primeFactors.filter (fun q => q ≠ p) =
              d.primeFactors.filter (fun q => q ≠ p) ∪ e.primeFactors.filter (fun q => q ≠ p) := by
            ext q; simp only [mem_filter, Nat.mem_primeFactors, mem_union]
            constructor
            · rintro ⟨⟨hq, hql, _⟩, hqp⟩
              rcases hq.dvd_mul.mp (hql.trans (Nat.lcm_dvd_mul d e)) with h | h
              · left; exact ⟨⟨hq, h, hd0⟩, hqp⟩
              · right; exact ⟨⟨hq, h, he0⟩, hqp⟩
            · rintro (⟨⟨hq, h, _⟩, hqp⟩ | ⟨⟨hq, h, _⟩, hqp⟩)
              · exact ⟨⟨hq, h.trans (Nat.dvd_lcm_left d e), Nat.lcm_ne_zero hd0 he0⟩, hqp⟩
              · exact ⟨⟨hq, h.trans (Nat.dvd_lcm_right d e), Nat.lcm_ne_zero hd0 he0⟩, hqp⟩
          have hpf_gcd : (Nat.gcd d e).primeFactors.filter (fun q => q ≠ p) =
              d.primeFactors.filter (fun q => q ≠ p) ∩ e.primeFactors.filter (fun q => q ≠ p) := by
            ext q; simp only [mem_filter, Nat.mem_primeFactors, mem_inter]
            constructor
            · rintro ⟨⟨hq, hqg, _⟩, hqp⟩
              exact ⟨⟨⟨hq, hqg.trans (Nat.gcd_dvd_left d e), hd0⟩, hqp⟩, ⟨⟨hq, hqg.trans (Nat.gcd_dvd_right d e), he0⟩, hqp⟩⟩
            · rintro ⟨⟨⟨hq, h1, _⟩, hqp⟩, ⟨⟨_, h2, _⟩, _⟩⟩
              exact ⟨⟨hq, Nat.dvd_gcd h1 h2, (Nat.gcd_pos_of_pos_left e (Nat.pos_of_ne_zero hd0)).ne'⟩, hqp⟩
          rw [hpf_lcm, hpf_gcd, Finset.prod_union_inter]
        have hgd_pos := hgStar_pos d hgd.1
        have hge_pos := hgStar_pos e hge.1
        have hgl_pos : 0 < gStar (Nat.lcm d e) := by
          have : 0 < gStar (Nat.gcd d e) := hgStar_pos (Nat.gcd d e) hg_sf
          nlinarith [mul_pos hgd_pos hge_pos]
        have hinv : 1 / gStar (Nat.lcm d e) = gStar (Nat.gcd d e) / (gStar d * gStar e) := by
          field_simp [hgd_pos.ne', hge_pos.ne', hgl_pos.ne']; linarith
        rw [div_eq_mul_inv, ← one_div, hinv, show gStar (Nat.gcd d e) = ∑ r ∈ (Nat.gcd d e).divisors.filter (fun r => ¬ p ∣ r), f1StarSieve r from (sum_divisors_f1StarSieve_coprime_p hg_sf hp).symm, ← sum_filter]
        have hset : ((Ico 1 R).filter (fun r => ¬ p ∣ r)).filter (fun r => r ∣ d ∧ r ∣ e) =
            (Nat.gcd d e).divisors.filter (fun r => ¬ p ∣ r) := by
          ext r; simp only [mem_filter, mem_Ico, Nat.mem_divisors]
          have hdR : d < R := (mem_Ico.mp hd).2
          constructor
          · rintro ⟨⟨⟨_, _⟩, hpr⟩, ⟨hrd, hre⟩⟩; exact ⟨⟨Nat.dvd_gcd hrd hre, hg_sf.ne_zero⟩, hpr⟩
          · rintro ⟨⟨hrg, _⟩, hpr⟩
            have hrd : r ∣ d := hrg.trans (Nat.gcd_dvd_left d e)
            have hre : r ∣ e := hrg.trans (Nat.gcd_dvd_right d e)
            exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hrd (Nat.pos_of_ne_zero hd0), (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hrd).trans_lt hdR⟩, hpr⟩, ⟨hrd, hre⟩⟩
        rw [hset, sum_div, mul_sum]
        apply sum_congr rfl; intro r _; ring
      · have h0 : lamWeight A0 R e = 0 := lamWeight_eq_zero_of_not_good (fun h => hge ⟨h.2.1, h.2.2⟩)
        simp [h0]
    · have h0 : lamWeight A0 R d = 0 := lamWeight_eq_zero_of_not_good (fun h => hgd ⟨h.2.1, h.2.2⟩)
      simp [h0]
  have hswap : TpWeight A0 R p =
      ∑ r ∈ (Ico 1 R).filter (fun r => ¬ p ∣ r), f1StarSieve r *
        (∑ d ∈ (Ico 1 R).filter (fun d => r ∣ d), lamWeight A0 R d / gStar d) ^ 2 := by
    unfold TpWeight
    change ∑ d ∈ Ico 1 R, ∑ e ∈ Ico 1 R, lamWeight A0 R d * lamWeight A0 R e / gStar (Nat.lcm d e) = _
    calc ∑ d ∈ Ico 1 R, ∑ e ∈ Ico 1 R, lamWeight A0 R d * lamWeight A0 R e / gStar (Nat.lcm d e)
        = ∑ d ∈ Ico 1 R, ∑ e ∈ Ico 1 R, ∑ r ∈ (Ico 1 R).filter (fun r => ¬ p ∣ r),
            if r ∣ d ∧ r ∣ e then f1StarSieve r * (lamWeight A0 R d / gStar d) * (lamWeight A0 R e / gStar e) else 0 :=
          sum_congr rfl fun d hd => sum_congr rfl fun e he => hlcm d hd e he
      _ = ∑ d ∈ Ico 1 R, ∑ r ∈ (Ico 1 R).filter (fun r => ¬ p ∣ r), ∑ e ∈ Ico 1 R,
            if r ∣ d ∧ r ∣ e then f1StarSieve r * (lamWeight A0 R d / gStar d) * (lamWeight A0 R e / gStar e) else 0 :=
          sum_congr rfl fun _ _ => sum_comm
      _ = ∑ r ∈ (Ico 1 R).filter (fun r => ¬ p ∣ r), ∑ d ∈ Ico 1 R, ∑ e ∈ Ico 1 R,
            if r ∣ d ∧ r ∣ e then f1StarSieve r * (lamWeight A0 R d / gStar d) * (lamWeight A0 R e / gStar e) else 0 :=
          sum_comm
      _ = ∑ r ∈ (Ico 1 R).filter (fun r => ¬ p ∣ r), f1StarSieve r *
            (∑ d ∈ (Ico 1 R).filter (fun d => r ∣ d), lamWeight A0 R d / gStar d) ^ 2 := by
          apply sum_congr rfl; intro r _
          rw [sq, sum_mul, mul_sum]
          have h1 : ∀ d ∈ Ico 1 R, (∑ e ∈ Ico 1 R,
              if r ∣ d ∧ r ∣ e then f1StarSieve r * (lamWeight A0 R d / gStar d) * (lamWeight A0 R e / gStar e) else 0) =
              if r ∣ d then f1StarSieve r * ((lamWeight A0 R d / gStar d) *
                ∑ e ∈ (Ico 1 R).filter (fun e => r ∣ e), lamWeight A0 R e / gStar e) else 0 := by
            intro d _
            by_cases hrd : r ∣ d
            · simp only [hrd, true_and, ↓reduceIte, ← sum_filter, mul_sum]
              apply sum_congr rfl; intro e _; ring
            · simp [hrd]
          rw [sum_congr rfl h1, ← sum_filter]
  rw [hswap]
  -- Step 2: For each r with p \nmid r, evaluate w_r^* = mu(r) f1StarSieve r * sum_{r | d} lam d / gStar d = yStar r - yStar (r * p)!
  apply sum_congr rfl; intro r hr
  have hr_mem : r ∈ Ico 1 R := (mem_filter.mp hr).1
  have hpr : ¬ p ∣ r := (mem_filter.mp hr).2
  by_cases hgr : Squarefree r ∧ r.Coprime A0
  · have hw_eq : ((ArithmeticFunction.moebius r : ℤ) : ℝ) * f1StarSieve r *
        ∑ d ∈ (Ico 1 R).filter (fun d => r ∣ d), lamWeight A0 R d / gStar d =
        yStarWeight A0 R r - yStarWeight A0 R (r * p) := by
      have hr1 : 1 ≤ r := (mem_Ico.mp hr_mem).1
      -- Expand lamWeight A0 R (r * d') and swap sum to m = d' * t
      have hinner_eval : ∀ m : ℕ, Squarefree m → m.Coprime A0 →
          ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * fSieve d / gStar d =
            (f1Sieve m / (m.totient : ℝ)) * (if p ∣ m then 1 - (p : ℝ) else 1) := by
        intro m hm hmA
        have hfmul : ∀ a b, a ≠ 0 → b ≠ 0 → a.Coprime b →
            ((ArithmeticFunction.moebius (a * b) : ℤ) : ℝ) * fSieve (a * b) / gStar (a * b) =
            (((ArithmeticFunction.moebius a : ℤ) : ℝ) * fSieve a / gStar a) *
            (((ArithmeticFunction.moebius b : ℤ) : ℝ) * fSieve b / gStar b) := by
          intro a b ha hb hc
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc, Int.cast_mul,
              fSieve_mul_coprime ha hb hc, hgStar_mul a b ha hb hc]; ring
        rw [sum_divisors_mul_squarefree (by simp [fSieve, gStar, fStarSieve, hp.not_dvd_one]) hfmul hm]
        have htot_sf : (m.totient : ℝ) = ∏ q ∈ m.primeFactors, ((q : ℝ) - 1) := by
          have h1 := Nat.totient_eq_mul_prod_factors m
          have hq := congrArg (fun x : ℚ => (x : ℝ)) h1
          simp only [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv, Rat.cast_natCast, one_div] at hq
          have hpf_m : (m : ℝ) = ∏ q ∈ m.primeFactors, (q : ℝ) := by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hm]
          rw [hq, hpf_m, ← prod_mul_distrib]
          apply prod_congr rfl; intro q hq'
          have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq').ne_zero
          field_simp [hq0]
        rw [htot_sf, show f1Sieve m = ∏ q ∈ m.primeFactors, ((q : ℝ) - 3) / 3 from rfl, ← prod_div_distrib]
        have hfac : ∀ q ∈ m.primeFactors,
            1 + ((ArithmeticFunction.moebius q : ℤ) : ℝ) * fSieve q / gStar q =
            (((q : ℝ) - 3) / 3 / ((q : ℝ) - 1)) * (if q = p then 1 - (p : ℝ) else 1) := by
          intro q hq
          have hq_pr := Nat.prime_of_mem_primeFactors hq
          have hq_nd : ¬ q ∣ A0 := fun h => hq_pr.not_dvd_one (hmA.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) h)
          have hq5 : (5 : ℝ) ≤ q := by exact_mod_cast prime_ge_five_of_not_dvd_six h6 hq_pr hq_nd
          have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
          rw [ArithmeticFunction.moebius_apply_prime hq_pr]
          unfold fSieve; rw [hq_pr.primeFactors, card_singleton, pow_one]
          by_cases hqp : q = p
          · subst hqp
            have hgp : gStar q = 1 := by simp [gStar, fStarSieve, Nat.div_self hq_pr.pos]
            rw [if_pos rfl, hgp]; push_cast; field_simp [hq1]; ring
          · have hgp : gStar q = ((q : ℝ) - 1) / 2 := by
              have hnd : ¬ p ∣ q := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp hq_pr).mp h).symm
              simp only [gStar, hnd, ↓reduceIte, fStarSieve, hq_pr.primeFactors, card_singleton, pow_one,
                Nat.totient_prime hq_pr, Nat.cast_sub hq_pr.one_le, Nat.cast_one]
            rw [if_neg hqp, hgp]; push_cast; field_simp [hq1]; ring
        rw [prod_congr rfl hfac, prod_mul_distrib]
        congr 1
        by_cases hpm : p ∣ m
        · have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne_zero⟩
          rw [if_pos hpm, Finset.prod_eq_single p]
          · simp
          · intro q _ hqp; simp [hqp]
          · intro h; exact absurd hmem h
        · rw [if_neg hpm]
          apply Finset.prod_eq_one; intro q hq
          have hqp : q ≠ p := fun h => hpm (h ▸ Nat.dvd_of_mem_primeFactors hq)
          simp [hqp]
      -- Swap sum_{r | d} lam d / gStar d = (mu(r) f(r) / (gStar r * f1(r))) * sum_{m} (y(m*r) / f1(m)) * sum_{d | m} mu(d) f(d) / gStar(d)
      have hratio_r : f1StarSieve r * fSieve r / (gStar r * f1Sieve r) = (r : ℝ) / (r.totient : ℝ) := by
        have hgr_eq : gStar r = fStarSieve r := by simp [gStar, hpr]
        rw [hgr_eq]
        unfold f1StarSieve f1Sieve fSieve fStarSieve
        have hpf_ratio : (∏ q ∈ r.primeFactors, ((q : ℝ) - 3) / 2) / (∏ q ∈ r.primeFactors, ((q : ℝ) - 3) / 3) =
            (3 : ℝ) ^ r.primeFactors.card / (2 : ℝ) ^ r.primeFactors.card := by
          rw [← prod_div_distrib, ← prod_const, ← prod_const, ← prod_div_distrib]
          apply prod_congr rfl; intro q hq
          have hq_pr := Nat.prime_of_mem_primeFactors hq
          have hq_nd : ¬ q ∣ A0 := fun h => hq_pr.not_dvd_one (hgr.2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) h)
          have hq5 : (5 : ℝ) ≤ q := by exact_mod_cast prime_ge_five_of_not_dvd_six h6 hq_pr hq_nd
          have hqm3 : (q : ℝ) - 3 ≠ 0 := by linarith
          field_simp [hqm3]
        have hf1_ne : ∏ q ∈ r.primeFactors, ((q : ℝ) - 3) / 3 ≠ 0 := (f1Sieve_pos h6 hgr.1 hgr.2).ne'
        have htot_ne : (r.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hgr.1.ne_zero)).ne'
        have h2ne : (2 : ℝ) ^ r.primeFactors.card ≠ 0 := pow_ne_zero _ (by norm_num)
        have h3ne : (3 : ℝ) ^ r.primeFactors.card ≠ 0 := pow_ne_zero _ (by norm_num)
        have hrew : (∏ q ∈ r.primeFactors, ((q : ℝ) - 3) / 2) * ((r : ℝ) / (3 : ℝ) ^ r.primeFactors.card) /
            ((r.totient : ℝ) / (2 : ℝ) ^ r.primeFactors.card * ∏ q ∈ r.primeFactors, ((q : ℝ) - 3) / 3) =
            ((∏ q ∈ r.primeFactors, ((q : ℝ) - 3) / 2) / (∏ q ∈ r.primeFactors, ((q : ℝ) - 3) / 3)) *
            ((2 : ℝ) ^ r.primeFactors.card / (3 : ℝ) ^ r.primeFactors.card) * ((r : ℝ) / (r.totient : ℝ)) := by
          field_simp [hf1_ne, htot_ne, h2ne, h3ne]
        rw [hrew, hpf_ratio]; field_simp [h2ne, h3ne]
      -- Expand sum_{r | d} lam d / gStar d and reindex t = m * r
      have hexpand : ((ArithmeticFunction.moebius r : ℤ) : ℝ) * f1StarSieve r *
          ∑ d ∈ (Ico 1 R).filter (fun d => r ∣ d), lamWeight A0 R d / gStar d =
          ((r : ℝ) / (r.totient : ℝ)) *
          ∑ m ∈ (Ico 1 R).filter (fun m => m * r < R ∧ m.Coprime r),
            g1 A0 m * yWeight A0 R (m * r) * (if p ∣ m then 1 - (p : ℝ) else 1) := by
        have hmu2 : ((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hgr.1]
          push_cast; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        have hswap2 : ∑ d ∈ (Ico 1 R).filter (fun d => r ∣ d), lamWeight A0 R d / gStar d =
            ∑ m ∈ ((Ico 1 R).filter (fun m => m * r < R ∧ m.Coprime r)).filter (fun m => Squarefree m ∧ m.Coprime A0),
              (((ArithmeticFunction.moebius r : ℤ) : ℝ) * fSieve r / (gStar r * f1Sieve r)) *
              (yWeight A0 R (m * r) / f1Sieve m) *
              (∑ d' ∈ m.divisors, ((ArithmeticFunction.moebius d' : ℤ) : ℝ) * fSieve d' / gStar d') := by
          have h1 : ∀ d ∈ (Ico 1 R).filter (fun d => r ∣ d), lamWeight A0 R d / gStar d =
              ∑ m ∈ ((Ico 1 R).filter (fun m => m * r < R ∧ m.Coprime r)).filter (fun m => Squarefree m ∧ m.Coprime A0),
                if d ∣ m * r then
                  (((ArithmeticFunction.moebius r : ℤ) : ℝ) * fSieve r / (gStar r * f1Sieve r)) *
                  (yWeight A0 R (m * r) / f1Sieve m) *
                  (((ArithmeticFunction.moebius (d / r) : ℤ) : ℝ) * fSieve (d / r) / gStar (d / r))
                else 0 := by
            intro d hd
            have hd_mem := (mem_filter.mp hd).1
            have hrd := (mem_filter.mp hd).2
            by_cases hgd : Squarefree d ∧ d.Coprime A0
            · let d' := d / r
              have hmul_d : r * d' = d := Nat.mul_div_cancel' hrd
              have hcop_rd : r.Coprime d' := Nat.coprime_of_dvd fun q hq h1 h2 =>
                hq.not_isUnit (hgd.1 q (by obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2; exact ⟨a * b, by rw [← hmul_d, ha, hb]; ring⟩))
              have hd'_sf : Squarefree d' := hgd.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hrd)
              rw [lamWeight, if_pos ⟨hd_mem, hgd.1, hgd.2⟩]
              have hdrop : ∑ t ∈ (Ico 1 R).filter (fun t => d ∣ t), yWeight A0 R t / f1Sieve t =
                  ∑ t ∈ ((Ico 1 R).filter (fun t => d ∣ t)).filter (fun t => Squarefree t ∧ t.Coprime A0),
                    yWeight A0 R t / f1Sieve t := by
                symm; refine sum_subset (filter_subset _ _) fun t ht hnot => ?_
                have : ¬ (Squarefree t ∧ t.Coprime A0) := fun h => hnot (mem_filter.mpr ⟨ht, h⟩)
                rw [yWeight, if_neg (fun h => this ⟨h.2.1, h.2.2⟩), zero_div]
              rw [hdrop, mul_sum, sum_div, ← sum_filter]
              symm
              refine sum_bij (fun m _ => m * r) ?_ ?_ ?_ ?_
              · intro m hm
                simp only [mem_filter, mem_Ico] at hm ⊢
                refine ⟨⟨⟨Nat.mul_pos hm.1.1.1.1 hr1, hm.1.1.2.1⟩, hm.2⟩,
                  (Nat.squarefree_mul hm.1.1.2.2).mpr ⟨hm.1.2.1, hgr.1⟩, hm.1.2.2.mul_left hgr.2⟩
              · intro m1 _ m2 _ h; exact Nat.eq_of_mul_eq_mul_right hr1 h
              · intro t ht
                simp only [mem_filter, mem_Ico] at ht
                have hrt : r ∣ t := hrd.trans ht.1.2
                let m := t / r
                have hmul_t : m * r = t := by rw [mul_comm]; exact Nat.mul_div_cancel' hrt
                have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd ht.1.1.1 hrt) hr1
                have hmR : m < R := (Nat.div_le_self t r).trans_lt ht.1.1.2
                have hcop_mr : m.Coprime r := Nat.coprime_of_dvd fun q hq h1 h2 =>
                  hq.not_isUnit (ht.2.1 q (by obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2; exact ⟨a * b, by rw [← hmul_t, ha, hb]; ring⟩))
                refine ⟨m, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hm1, hmR⟩,
                  ⟨hmul_t.symm ▸ ht.1.1.2, hcop_mr⟩⟩, ⟨ht.2.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hrt),
                  ht.2.2.coprime_dvd_left (Nat.div_dvd_of_dvd hrt)⟩⟩, hmul_t.symm ▸ ht.1.2⟩, hmul_t⟩
              · intro m hm
                simp only [mem_filter] at hm
                have hcop_mr := hm.1.1.2.2
                have hm0 : m ≠ 0 := hm.1.2.1.ne_zero
                rw [← hmul_d, Nat.mul_div_cancel_left d' hr1,
                    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_rd, Int.cast_mul,
                    fSieve_mul_coprime hgr.1.ne_zero hd'_sf.ne_zero hcop_rd,
                    hgStar_mul r d' hgr.1.ne_zero hd'_sf.ne_zero hcop_rd,
                    f1Sieve_mul_coprime hm0 hgr.1.ne_zero hcop_mr]
                ring
            · have hlam0 : lamWeight A0 R d = 0 := lamWeight_eq_zero_of_not_good (fun h => hgd ⟨h.2.1, h.2.2⟩)
              rw [hlam0, zero_div]; symm
              apply sum_eq_zero; intro m hm
              split_ifs with hdmr
              · simp only [mem_filter] at hm
                have hmr_sf : Squarefree (m * r) := (Nat.squarefree_mul hm.1.2.2).mpr ⟨hm.2.1, hgr.1⟩
                have hmrA : (m * r).Coprime A0 := hm.2.2.mul_left hgr.2
                exact absurd ⟨hmr_sf.squarefree_of_dvd hdmr, hmrA.coprime_dvd_left hdmr⟩ hgd
              · rfl
          rw [sum_congr rfl h1, sum_comm]
          apply sum_congr rfl; intro m hm
          rw [← sum_filter, mul_sum]
          have hmrR : m * r < R := (mem_filter.mp (mem_filter.mp hm).1).2.1
          have hm0 : m ≠ 0 := (mem_filter.mp hm).2.1.ne_zero
          refine sum_bij (fun d _ => d / r) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro d hd
            simp only [mem_filter] at hd
            have hrd := hd.1.2
            have hmul_d : r * (d / r) = d := Nat.mul_div_cancel' hrd
            have hd_dvd_m : d / r ∣ m := (mul_dvd_mul_iff_left hgr.1.ne_zero).mp (by rw [hmul_d, mul_comm]; exact hd.2)
            exact Nat.mem_divisors.mpr ⟨hd_dvd_m, hm0⟩
          · intro d1 hd1 d2 hd2 heq
            have h1 := Nat.mul_div_cancel' (mem_filter.mp (mem_filter.mp hd1).1).2
            have h2 := Nat.mul_div_cancel' (mem_filter.mp (mem_filter.mp hd2).1).2
            rw [← h1, ← h2, heq]
          · intro d' hd'
            have hd'm := (Nat.mem_divisors.mp hd').1
            have hd'1 : 1 ≤ d' := Nat.pos_of_dvd_of_pos hd'm (Nat.pos_of_ne_zero hm0)
            have hd'le : d' ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd'm
            refine ⟨r * d', ?_, Nat.mul_div_cancel_left d' hr1⟩
            simp only [mem_filter, mem_Ico]
            exact ⟨⟨⟨Nat.mul_pos hr1 hd'1, (Nat.mul_le_mul_left r hd'le).trans_lt (mul_comm r m ▸ hmrR)⟩, dvd_mul_right r d'⟩,
              mul_comm m r ▸ mul_dvd_mul_left r hd'm⟩
        rw [hswap2, mul_sum]
        have hdrop2 : ∑ m ∈ (Ico 1 R).filter (fun m => m * r < R ∧ m.Coprime r),
            g1 A0 m * yWeight A0 R (m * r) * (if p ∣ m then 1 - (p : ℝ) else 1) =
            ∑ m ∈ ((Ico 1 R).filter (fun m => m * r < R ∧ m.Coprime r)).filter (fun m => Squarefree m ∧ m.Coprime A0),
              g1 A0 m * yWeight A0 R (m * r) * (if p ∣ m then 1 - (p : ℝ) else 1) := by
          symm; refine sum_subset (filter_subset _ _) fun m hm hnot => ?_
          have hbad : ¬ (Squarefree m ∧ m.Coprime A0) := fun h => hnot (mem_filter.mpr ⟨hm, h⟩)
          simp [g1, hbad]
        rw [hdrop2, mul_sum]
        apply sum_congr rfl; intro m hm
        have hgm := (mem_filter.mp hm).2
        rw [hinner_eval m hgm.1 hgm.2]
        have hf1m : f1Sieve m ≠ 0 := (f1Sieve_pos h6 hgm.1 hgm.2).ne'
        have hg1m : g1 A0 m = 1 / (m.totient : ℝ) := by simp [g1, hgm.1, hgm.2]
        rw [hg1m, ← hratio_r]
        have hgr0 : gStar r ≠ 0 := (hgStar_pos r hgr.1).ne'
        have hf1r : f1Sieve r ≠ 0 := (f1Sieve_pos h6 hgr.1 hgr.2).ne'
        calc ((ArithmeticFunction.moebius r : ℤ) : ℝ) * f1StarSieve r *
              (((ArithmeticFunction.moebius r : ℤ) : ℝ) * fSieve r / (gStar r * f1Sieve r) *
                (yWeight A0 R (m * r) / f1Sieve m) *
                (f1Sieve m / (m.totient : ℝ) * (if p ∣ m then 1 - (p : ℝ) else 1)))
            = ((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 *
              (f1StarSieve r * fSieve r / (gStar r * f1Sieve r) *
                (1 / (m.totient : ℝ) * yWeight A0 R (m * r) * (if p ∣ m then 1 - (p : ℝ) else 1))) := by
              field_simp [hf1m, hgr0, hf1r]
          _ = _ := by rw [hmu2, one_mul]
      -- Split `1 - p` into `yStar r - yStar (r * p)`!
      rw [hexpand]
      have hsplit_p : ((r : ℝ) / (r.totient : ℝ)) *
          ∑ m ∈ (Ico 1 R).filter (fun m => m * r < R ∧ m.Coprime r),
            g1 A0 m * yWeight A0 R (m * r) * (if p ∣ m then 1 - (p : ℝ) else 1) =
          yStarWeight A0 R r -
          ((r : ℝ) / (r.totient : ℝ)) *
            ∑ m ∈ ((Ico 1 R).filter (fun m => m * r < R ∧ m.Coprime r)).filter (fun m => p ∣ m),
              (p : ℝ) * g1 A0 m * yWeight A0 R (m * r) := by
        have hterm : ∀ m ∈ (Ico 1 R).filter (fun m => m * r < R ∧ m.Coprime r),
            g1 A0 m * yWeight A0 R (m * r) * (if p ∣ m then 1 - (p : ℝ) else 1) =
            g1 A0 m * yWeight A0 R (m * r) - if p ∣ m then (p : ℝ) * g1 A0 m * yWeight A0 R (m * r) else 0 := by
          intro m _; split_ifs <;> ring
        rw [sum_congr rfl hterm, sum_sub_distrib, ← sum_filter, mul_sub]
        rw [yStarWeight, if_pos ⟨hr_mem, hgr.1, hgr.2⟩]
      rw [hsplit_p]; congr 1
      -- Match second sum to yStarWeight A0 R (r * p)!
      have hcop_rp : r.Coprime p := (hp.coprime_iff_not_dvd.mpr hpr).symm
      have hrp_sf : Squarefree (r * p) := (Nat.squarefree_mul hcop_rp).mpr ⟨hgr.1, hp.squarefree⟩
      have hrpA : (r * p).Coprime A0 := hgr.2.mul_left (hp.coprime_iff_not_dvd.mpr hpA)
      by_cases hrpR : r * p < R
      · have hrp_mem : r * p ∈ Ico 1 R := mem_Ico.mpr ⟨Nat.mul_pos hr1 hp.pos, hrpR⟩
        rw [yStarWeight, if_pos ⟨hrp_mem, hrp_sf, hrpA⟩]
        rw [Nat.totient_mul hcop_rp, Nat.cast_mul, Nat.cast_mul, mul_sum, mul_sum]
        have hdrop3 : ∑ m ∈ ((Ico 1 R).filter (fun m => m * r < R ∧ m.Coprime r)).filter (fun m => p ∣ m),
            ((r : ℝ) / (r.totient : ℝ)) * ((p : ℝ) * g1 A0 m * yWeight A0 R (m * r)) =
            ∑ m ∈ (((Ico 1 R).filter (fun m => m * r < R ∧ m.Coprime r)).filter (fun m => p ∣ m)).filter Squarefree,
              ((r : ℝ) / (r.totient : ℝ)) * ((p : ℝ) * g1 A0 m * yWeight A0 R (m * r)) := by
          symm; refine sum_subset (filter_subset _ _) fun m hm hnot => ?_
          have hnsf : ¬ Squarefree m := fun h => hnot (mem_filter.mpr ⟨hm, h⟩)
          simp [g1, hnsf]
        have hdrop4 : ∑ m' ∈ (Ico 1 R).filter (fun m' => m' * (r * p) < R ∧ m'.Coprime (r * p)),
            ((r : ℝ) * (p : ℝ) / ((r.totient : ℝ) * (p.totient : ℝ))) * (g1 A0 m' * yWeight A0 R (m' * (r * p))) =
            ∑ m' ∈ ((Ico 1 R).filter (fun m' => m' * (r * p) < R ∧ m'.Coprime (r * p))).filter Squarefree,
              ((r : ℝ) * (p : ℝ) / ((r.totient : ℝ) * (p.totient : ℝ))) * (g1 A0 m' * yWeight A0 R (m' * (r * p))) := by
          symm; refine sum_subset (filter_subset _ _) fun m' hm' hnot => ?_
          have hnsf : ¬ Squarefree m' := fun h => hnot (mem_filter.mpr ⟨hm', h⟩)
          simp [g1, hnsf]
        rw [hdrop3, hdrop4]
        symm
        refine sum_bij (fun m' _ => m' * p) ?_ ?_ ?_ ?_
        · intro m' hm'
          simp only [mem_filter, mem_Ico] at hm' ⊢
          have hcop_m'p : m'.Coprime p := hm'.1.2.2.coprime_dvd_right (dvd_mul_left p r)
          have hcop_m'r : m'.Coprime r := hm'.1.2.2.coprime_dvd_right (dvd_mul_right r p)
          have hlt1 : m' * p * r < R := by linarith [hm'.1.2.1, show m' * p * r = m' * (r * p) by ring]
          have hlt2 : m' * p < R := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hr1) hlt1
          exact ⟨⟨⟨⟨Nat.mul_pos hm'.1.1.1 hp.pos, hlt2⟩, ⟨hlt1, hcop_m'r.mul_left hcop_rp.symm⟩⟩, dvd_mul_left p m'⟩,
            (Nat.squarefree_mul hcop_m'p).mpr ⟨hm'.2, hp.squarefree⟩⟩
        · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_right hp.pos h
        · intro m hm
          simp only [mem_filter, mem_Ico] at hm
          let m' := m / p
          have hmul : m' * p = m := by rw [mul_comm]; exact Nat.mul_div_cancel' hm.1.2
          have hm'1 : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd hm.1.1.1.1 hm.1.2) hp.pos
          have hm'R : m' < R := (Nat.div_le_self m p).trans_lt hm.1.1.1.2
          have hcop_m'p : m'.Coprime p := Nat.coprime_of_dvd fun q hq h1 h2 =>
            hq.not_isUnit (hm.2 q (by obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2; exact ⟨a * b, by rw [← hmul, ha, hb]; ring⟩))
          have hcop_m'r : m'.Coprime r := hm.1.1.2.2.coprime_dvd_left (Nat.div_dvd_of_dvd hm.1.2)
          have hlt : m' * (r * p) < R := by rw [show m' * (r * p) = m' * p * r by ring, hmul]; exact hm.1.1.2.1
          exact ⟨m', mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hm'1, hm'R⟩, ⟨hlt, hcop_m'r.mul_right hcop_m'p⟩⟩,
            hm.2.squarefree_of_dvd (Nat.div_dvd_of_dvd hm.1.2)⟩, hmul⟩
        · intro m' hm'
          simp only [mem_filter] at hm'
          have hcop_m'p : m'.Coprime p := hm'.1.2.2.coprime_dvd_right (dvd_mul_left p r)
          have hg1p : g1 A0 p = 1 / (p.totient : ℝ) := by simp [g1, hp.squarefree, hp.coprime_iff_not_dvd.mpr hpA]
          rw [(g1_isMul A0).2.2 m' p hcop_m'p, hg1p, show m' * p * r = m' * (r * p) by ring]
          ring
      · have hnot_mem : ¬ (r * p ∈ Ico 1 R ∧ Squarefree (r * p) ∧ (r * p).Coprime A0) :=
          fun h => hrpR (mem_Ico.mp h.1).2
        simp only [yStarWeight, hnot_mem, ↓reduceIte]
        have hemp : ((Ico 1 R).filter (fun m => m * r < R ∧ m.Coprime r)).filter (fun m => p ∣ m) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro m hm
          simp only [mem_filter, mem_Ico] at hm
          have hpm_le : p ≤ m := Nat.le_of_dvd hm.1.1.1 hm.2
          have : r * p ≤ m * r := by rw [mul_comm r p]; exact Nat.mul_le_mul_right r hpm_le
          omega
        rw [hemp, sum_empty, mul_zero]
    have hmu2 : ((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hgr.1]
      push_cast; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hf1s_pos : 0 < f1StarSieve r := f1StarSieve_pos h6 hgr.1 hgr.2
    have hsq := congrArg (fun z : ℝ => z ^ 2) hw_eq
    rw [mul_pow, mul_pow, hmu2, one_mul] at hsq
    rw [← inv_f1StarSieve_eq_g2 hgr.1 hgr.2]
    field_simp [hf1s_pos.ne']
    linarith [hsq]
  · have h0 : ∑ d ∈ (Ico 1 R).filter (fun d => r ∣ d), lamWeight A0 R d / gStar d = 0 := by
      apply sum_eq_zero; intro d hd
      have hrd := (mem_filter.mp hd).2
      have hbad : ¬ (d ∈ Ico 1 R ∧ Squarefree d ∧ d.Coprime A0) :=
        fun h => hgr ⟨h.2.1.squarefree_of_dvd hrd, h.2.2.coprime_dvd_left hrd⟩
      simp [lamWeight_eq_zero_of_not_good hbad]
    have hg20 : g2 A0 r = 0 := by simp [g2, hgr]
    simp [h0, hg20]

end
end OMAA282175H2



namespace OMAA282175H2

open Finset Real Filter ArithmeticFunction
open scoped BigOperators Classical
noncomputable section

lemma coprime_not_dvd_both {a b p : ℕ} (h : a.Coprime b) (hp : p.Prime) (ha : p ∣ a) (hb : p ∣ b) : False :=
  hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd ha hb)

/-! ### 16. Hypothesis A CRT, `S0` reduction, and `L:Lemma5` -/

lemma card_Ioc_mod_bound (N m r : ℕ) (hm : 1 ≤ m) :
    |(((Ioc N (2 * N)).filter (fun n => n % m = r % m)).card : ℝ) - (N : ℝ) / (m : ℝ)| ≤ 1 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  -- Exact count of multiples in (N, 2N]: each block of m consecutive integers has exactly 1!
  have hblock : ∀ a : ℕ, ((Ioc a (a + m)).filter (fun n => n % m = r % m)).card = 1 := by
    intro a
    let t := (r + m - (a + 1) % m) % m
    have ht_lt : t < m := Nat.mod_lt _ hm
    have hmem : a + 1 + t ∈ (Ioc a (a + m)).filter (fun n => n % m = r % m) := by
      simp only [mem_filter, mem_Ioc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have h1 : (a + 1 + t) % m = ((a + 1) % m + t) % m := by rw [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl]
      rw [h1]
      dsimp [t]
      rw [Nat.add_mod_mod, show (a + 1) % m + (r + m - (a + 1) % m) = r + m by
        have := Nat.mod_lt (a + 1) hm; omega, Nat.add_mod_right]
    rw [Finset.card_eq_one]
    refine ⟨a + 1 + t, ?_⟩
    ext x; simp only [mem_filter, mem_Ioc, mem_singleton]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hmod⟩
      have hmem' := mem_filter.mp hmem
      have hmod2 : x % m = (a + 1 + t) % m := hmod.trans hmem'.2.symm
      have hlo : a + 1 ≤ x := by omega
      have hlo2 : a + 1 ≤ a + 1 + t := by omega
      have hhi2 : a + 1 + t ≤ a + m := (mem_Ioc.mp hmem'.1).2
      by_cases hle : x ≤ a + 1 + t
      · have hdiff : (a + 1 + t - x) % m = 0 := by
          have : (a + 1 + t - x + x) % m = x % m := by rw [Nat.sub_add_cancel hle, ← hmod2]
          have h2 : ((a + 1 + t - x) % m + x % m) % m = x % m := by rw [← Nat.add_mod, this]
          have hlt1 := Nat.mod_lt (a + 1 + t - x) hm
          have hlt2 := Nat.mod_lt x hm
          by_contra hne
          have hpos : 0 < (a + 1 + t - x) % m := by omega
          by_cases hsum : (a + 1 + t - x) % m + x % m < m
          · rw [Nat.mod_eq_of_lt hsum] at h2; omega
          · have : ((a + 1 + t - x) % m + x % m) % m = (a + 1 + t - x) % m + x % m - m := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [this] at h2; omega
        have hlt : a + 1 + t - x < m := by omega
        rw [Nat.mod_eq_of_lt hlt] at hdiff; omega
      · have hdiff : (x - (a + 1 + t)) % m = 0 := by
          have : (x - (a + 1 + t) + (a + 1 + t)) % m = (a + 1 + t) % m := by rw [Nat.sub_add_cancel (by omega), hmod2]
          have h2 : ((x - (a + 1 + t)) % m + (a + 1 + t) % m) % m = (a + 1 + t) % m := by rw [← Nat.add_mod, this]
          have hlt1 := Nat.mod_lt (x - (a + 1 + t)) hm
          have hlt2 := Nat.mod_lt (a + 1 + t) hm
          by_contra hne
          by_cases hsum : (x - (a + 1 + t)) % m + (a + 1 + t) % m < m
          · rw [Nat.mod_eq_of_lt hsum] at h2; omega
          · have : ((x - (a + 1 + t)) % m + (a + 1 + t) % m) % m = (x - (a + 1 + t)) % m + (a + 1 + t) % m - m := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [this] at h2; omega
        have hlt : x - (a + 1 + t) < m := by omega
        rw [Nat.mod_eq_of_lt hlt] at hdiff; omega
    · rintro rfl; exact ⟨mem_Ioc.mp (mem_filter.mp hmem).1, (mem_filter.mp hmem).2⟩
  -- By induction on q = N / m, count in (N, N + q*m] is q, and remaining interval has length < m so count is 0 or 1!
  have hmul_cnt : ∀ q : ℕ, ((Ioc N (N + q * m)).filter (fun n => n % m = r % m)).card = q := by
    intro q
    induction q with
    | zero => simp
    | succ k ih =>
      have hsp : Ioc N (N + (k + 1) * m) = Ioc N (N + k * m) ∪ Ioc (N + k * m) (N + k * m + m) := by
        ext x; simp only [mem_Ioc, mem_union]; rw [add_mul, one_mul]; omega
      have hdj : Disjoint (Ioc N (N + k * m)) (Ioc (N + k * m) (N + k * m + m)) := by
        rw [disjoint_left]; intro x h1 h2; simp only [mem_Ioc] at h1 h2; omega
      rw [hsp, filter_union, card_union_of_disjoint (disjoint_filter_filter hdj), ih, hblock]
  let q := N / m
  have hq_lo : N + q * m ≤ 2 * N := by have := Nat.div_mul_le_self N m; dsimp [q]; omega
  have hq_hi : 2 * N ≤ N + (q + 1) * m := by
    have := Nat.lt_div_mul_add (a := N) hm; dsimp [q]; rw [add_mul, one_mul]; omega
  have hc_lo : q ≤ ((Ioc N (2 * N)).filter (fun n => n % m = r % m)).card := by
    rw [← hmul_cnt q]
    exact card_le_card (filter_subset_filter _ fun x hx => by simp only [mem_Ioc] at hx ⊢; omega)
  have hc_hi : ((Ioc N (2 * N)).filter (fun n => n % m = r % m)).card ≤ q + 1 := by
    rw [← hmul_cnt (q + 1)]
    exact card_le_card (filter_subset_filter _ fun x hx => by simp only [mem_Ioc] at hx ⊢; omega)
  have hdiv_lo : (q : ℝ) ≤ (N : ℝ) / (m : ℝ) := Nat.cast_div_le
  have hdiv_hi : (N : ℝ) / (m : ℝ) ≤ (q : ℝ) + 1 := by
    rw [div_le_iff₀ hm0]
    have hlt : (N : ℝ) < ((q : ℕ) : ℝ) * (m : ℝ) + (m : ℝ) := by exact_mod_cast Nat.lt_div_mul_add (a := N) hm
    linarith
  have hc_loR : (q : ℝ) ≤ ((Ioc N (2 * N)).filter (fun n => n % m = r % m)).card := by exact_mod_cast hc_lo
  have hc_hiR : (((Ioc N (2 * N)).filter (fun n => n % m = r % m)).card : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast hc_hi
  rw [abs_le]; constructor <;> linarith

lemma card_Ioc_shift_bound (A B D : ℕ) (P : ℕ → Prop) [DecidablePred P] (hAB : A ≤ B) :
    |(((Ioc (A + D) (B + D)).filter P).card : ℝ) - (((Ioc A B).filter P).card : ℝ)| ≤ 2 * (D : ℝ) := by
  have h1 : (Ioc (A + D) (B + D)).filter P ⊆ (Ioc A B).filter P ∪ Ioc B (B + D) := by
    intro x hx; simp only [mem_filter, mem_Ioc, mem_union] at hx ⊢
    by_cases h : x ≤ B
    · left; exact ⟨⟨by omega, h⟩, hx.2⟩
    · right; exact ⟨by omega, hx.1.2⟩
  have h2 : (Ioc A B).filter P ⊆ (Ioc (A + D) (B + D)).filter P ∪ Ioc A (A + D) := by
    intro x hx; simp only [mem_filter, mem_Ioc, mem_union] at hx ⊢
    by_cases h : A + D < x
    · left; exact ⟨⟨h, by omega⟩, hx.2⟩
    · right; exact ⟨hx.1.1, by omega⟩
  have hc1 : ((Ioc (A + D) (B + D)).filter P).card ≤ ((Ioc A B).filter P).card + D := by
    have := (card_le_card h1).trans (card_union_le _ _)
    rw [Nat.card_Ioc, show B + D - B = D by omega] at this; exact this
  have hc2 : ((Ioc A B).filter P).card ≤ ((Ioc (A + D) (B + D)).filter P).card + D := by
    have := (card_le_card h2).trans (card_union_le _ _)
    rw [Nat.card_Ioc, show A + D - A = D by omega] at this; exact this
  have h1R : (((Ioc (A + D) (B + D)).filter P).card : ℝ) ≤ ((Ioc A B).filter P).card + D := by exact_mod_cast hc1
  have h2R : (((Ioc A B).filter P).card : ℝ) ≤ ((Ioc (A + D) (B + D)).filter P).card + D := by exact_mod_cast hc2
  rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) D]

lemma exists_unique_mod_affine {a b m : ℕ} (hm : 1 ≤ m) (hcop : a.Coprime m) :
    ∃ r : ℕ, ∀ n : ℕ, m ∣ a * n + b ↔ n % m = r % m := by
  have : NeZero m := ⟨by omega⟩
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime a hcop
  let z : ZMod m := -(u⁻¹ : (ZMod m)ˣ) * (b : ZMod m)
  refine ⟨z.val, fun n => ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val]
  push_cast
  have hu : (a : ZMod m) = (u : ZMod m) := (ZMod.coe_unitOfCoprime a hcop).symm
  constructor
  · intro h
    have h1 : (u : ZMod m) * (n : ZMod m) = -(b : ZMod m) := by rw [← hu]; exact eq_neg_of_add_eq_zero_left h
    have h2 := congrArg (fun x : ZMod m => ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * x) h1
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at h2
    rw [h2]; dsimp [z]; ring
  · intro h
    rw [h, hu]; dsimp [z]
    calc (u : ZMod m) * (-(u⁻¹ : (ZMod m)ˣ) * (b : ZMod m)) + (b : ZMod m)
        = -(((u : ZMod m) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m)) * (b : ZMod m)) + (b : ZMod m) := by ring
      _ = 0 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, neg_add_cancel]

lemma exists_unique_crt2 {m1 m2 r1 r2 : ℕ} (h1 : 1 ≤ m1) (h2 : 1 ≤ m2) (hcop : m1.Coprime m2) :
    ∃ r : ℕ, ∀ n : ℕ, (n % m1 = r1 % m1 ∧ n % m2 = r2 % m2) ↔ n % (m1 * m2) = r % (m1 * m2) := by
  let c := Nat.chineseRemainder hcop r1 r2
  refine ⟨c.val, fun n => ?_⟩
  change (n ≡ r1 [MOD m1] ∧ n ≡ r2 [MOD m2]) ↔ n ≡ c.val [MOD m1 * m2]
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
  exact ⟨fun ⟨ha, hb⟩ => ⟨ha.trans c.property.1.symm, hb.trans c.property.2.symm⟩,
         fun ⟨ha, hb⟩ => ⟨ha.trans c.property.1, hb.trans c.property.2⟩⟩

-- Hypothesis A package for a triple (a, b)
structure HypATriple where
  a : Fin 3 → ℕ
  b : Fin 3 → ℕ
  hpos : ∀ i, 0 < a i ∧ 0 < b i
  hpf : ∀ i j, (a i).primeFactors = (a j).primeFactors
  hcop : ∀ i, Nat.Coprime (a i) (b i)
  h23 : ∀ p : ℕ, p.Prime → p ≤ 3 → p ∣ a 0
  hdet : ∀ i j : Fin 3, i ≠ j →
    (a i : ℤ) * (b j : ℤ) ≠ (a j : ℤ) * (b i : ℤ) ∧
    ∀ p : ℕ, p.Prime →
      (p : ℤ) ∣ (a i : ℤ) * (b j : ℤ) - (a j : ℤ) * (b i : ℤ) → p ∣ a 0

namespace HypATriple

variable (T : HypATriple)

def A0 : ℕ := T.a 0
def Lform (i : Fin 3) (n : ℕ) : ℕ := T.a i * n + T.b i
def Pform (n : ℕ) : ℕ := T.Lform 0 n * T.Lform 1 n * T.Lform 2 n

lemma A0_pos : 1 ≤ T.A0 := (T.hpos 0).1

lemma six_dvd_A0 : 6 ∣ T.A0 :=
  (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd
    (T.h23 2 Nat.prime_two (by decide)) (T.h23 3 Nat.prime_three (by decide))

lemma coprime_a_of_coprime_A0 {u : ℕ} (hu : u.Coprime T.A0) (i : Fin 3) : u.Coprime (T.a i) := by
  refine Nat.coprime_of_dvd fun p hp hpu hpai => ?_
  have hmem : p ∈ (T.a i).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpai, (T.hpos i).1.ne'⟩
  rw [T.hpf i 0] at hmem
  exact coprime_not_dvd_both hu hp hpu (Nat.dvd_of_mem_primeFactors hmem)

lemma totient_div_eq_A0 (j : Fin 3) :
    (T.a j : ℝ) / ((T.a j).totient : ℝ) = (T.A0 : ℝ) / (T.A0.totient : ℝ) := by
  have htot : ∀ m : ℕ, 1 ≤ m → ((m.totient : ℝ) / (m : ℝ)) = ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ)) := by
    intro m hm
    have h1 := Nat.totient_eq_mul_prod_factors m
    have hq := congrArg (fun x : ℚ => (x : ℝ)) h1
    simp only [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv, Rat.cast_natCast, one_div] at hq
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    rw [hq, mul_div_cancel_left₀ _ hm0]; simp only [one_div]
  have h1 := htot (T.a j) (T.hpos j).1
  have h2 := htot T.A0 T.A0_pos
  have heq : ((T.a j).totient : ℝ) / (T.a j : ℝ) = (T.A0.totient : ℝ) / (T.A0 : ℝ) := by
    rw [h1, h2, T.hpf j 0]; rfl
  have hinv := congrArg Inv.inv heq
  simpa [inv_div] using hinv

lemma coprime_forms_at_u {u : ℕ} (hu : u.Coprime T.A0) (n : ℕ) {i j : Fin 3} (hij : i ≠ j) :
    (Nat.gcd u (T.Lform i n)).Coprime (Nat.gcd u (T.Lform j n)) := by
  refine Nat.coprime_of_dvd fun p hp h1 h2 => ?_
  have hpu : p ∣ u := h1.trans (Nat.gcd_dvd_left _ _)
  have hpi : p ∣ T.Lform i n := h1.trans (Nat.gcd_dvd_right _ _)
  have hpj : p ∣ T.Lform j n := h2.trans (Nat.gcd_dvd_right _ _)
  have hdet_dvd : (p : ℤ) ∣ (T.a i : ℤ) * (T.b j : ℤ) - (T.a j : ℤ) * (T.b i : ℤ) := by
    have hpiZ : (p : ℤ) ∣ (T.a i : ℤ) * (n : ℤ) + (T.b i : ℤ) := by exact_mod_cast hpi
    have hpjZ : (p : ℤ) ∣ (T.a j : ℤ) * (n : ℤ) + (T.b j : ℤ) := by exact_mod_cast hpj
    have hcomb : (T.a i : ℤ) * ((T.a j : ℤ) * (n : ℤ) + (T.b j : ℤ)) -
        (T.a j : ℤ) * ((T.a i : ℤ) * (n : ℤ) + (T.b i : ℤ)) =
        (T.a i : ℤ) * (T.b j : ℤ) - (T.a j : ℤ) * (T.b i : ℤ) := by ring
    rw [← hcomb]
    exact dvd_sub (dvd_mul_of_dvd_right hpjZ _) (dvd_mul_of_dvd_right hpiZ _)
  have hpA : p ∣ T.A0 := (T.hdet i j hij).2 p hp hdet_dvd
  exact coprime_not_dvd_both hu hp hpu hpA

-- Factorizations of a squarefree u into 3 ordered factors (u0, u1, u2) with u0 * u1 * u2 = u
def tripleFacts (u : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (u.divisors ×ˢ (u.divisors ×ˢ u.divisors)).filter (fun t => t.1 * t.2.1 * t.2.2 = u)

lemma card_tripleFacts {u : ℕ} (hu : Squarefree u) :
    (tripleFacts u).card = 3 ^ u.primeFactors.card := by
  -- Bijection with maps `u.primeFactors → Fin 3` (each prime picks factor 0, 1, or 2)!
  let Φ : (u.primeFactors → Fin 3) → ℕ × ℕ × ℕ := fun f =>
    (∏ p ∈ u.primeFactors.attach.filter (fun p => f p = 0), p.1,
     ∏ p ∈ u.primeFactors.attach.filter (fun p => f p = 1), p.1,
     ∏ p ∈ u.primeFactors.attach.filter (fun p => f p = 2), p.1)
  have hbij : (tripleFacts u).card = Fintype.card (u.primeFactors → Fin 3) := by
    symm
    refine Finset.card_bij (fun f _ => Φ f) ?_ ?_ ?_
    · intro f _
      simp only [tripleFacts, mem_filter, mem_product, Nat.mem_divisors, Φ]
      have hprod : (∏ p ∈ u.primeFactors.attach.filter (fun p => f p = 0), p.1) *
          (∏ p ∈ u.primeFactors.attach.filter (fun p => f p = 1), p.1) *
          (∏ p ∈ u.primeFactors.attach.filter (fun p => f p = 2), p.1) = u := by
        have hdj01 : Disjoint (u.primeFactors.attach.filter (fun p => f p = 0))
            (u.primeFactors.attach.filter (fun p => f p = 1)) := by
          rw [disjoint_left]; intro p h0 h1; simp only [mem_filter] at h0 h1; rw [h0.2] at h1; exact absurd h1.2 (by decide)
        have hdj012 : Disjoint (u.primeFactors.attach.filter (fun p => f p = 0) ∪
            u.primeFactors.attach.filter (fun p => f p = 1))
            (u.primeFactors.attach.filter (fun p => f p = 2)) := by
          rw [disjoint_left]; intro p h01 h2; simp only [mem_union, mem_filter] at h01 h2
          rcases h01 with h0 | h1 <;> [rw [h0.2] at h2; rw [h1.2] at h2] <;> exact absurd h2.2 (by decide)
        have hunion : u.primeFactors.attach.filter (fun p => f p = 0) ∪
            u.primeFactors.attach.filter (fun p => f p = 1) ∪
            u.primeFactors.attach.filter (fun p => f p = 2) = u.primeFactors.attach := by
          ext p; simp only [mem_union, mem_filter, mem_attach, true_and, iff_true]
          match h : f p with | 0 => simp [h] | 1 => simp [h] | 2 => simp [h]
        rw [← prod_union hdj01, ← prod_union hdj012, hunion, Finset.prod_attach u.primeFactors (fun x => x)]
        exact Nat.prod_primeFactors_of_squarefree hu
      refine ⟨⟨⟨?_, hu.ne_zero⟩, ⟨?_, hu.ne_zero⟩, ⟨?_, hu.ne_zero⟩⟩, hprod⟩
      · exact (dvd_mul_of_dvd_left (dvd_mul_right _ _) _).trans hprod.dvd
      · exact (dvd_mul_of_dvd_left (dvd_mul_left _ _) _).trans hprod.dvd
      · exact (dvd_mul_left _ _).trans hprod.dvd
    · intro f1 _ f2 _ heq
      funext p
      have hp_pr := Nat.prime_of_mem_primeFactors p.2
      have hdvd_iff : ∀ (f : u.primeFactors → Fin 3) (k : Fin 3),
          p.1 ∣ (∏ q ∈ u.primeFactors.attach.filter (fun q => f q = k), q.1) ↔ f p = k := by
        intro f k
        constructor
        · intro hd
          obtain ⟨q, hq, hqp⟩ := (hp_pr.prime.dvd_finset_prod_iff _).mp hd
          have hq_pr := Nat.prime_of_mem_primeFactors q.2
          have hpeq : p = q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hqp)
          rw [hpeq]; exact (mem_filter.mp hq).2
        · intro hfk
          exact Finset.dvd_prod_of_mem (fun q : {x // x ∈ u.primeFactors} => q.1)
            (mem_filter.mpr ⟨mem_attach _ p, hfk⟩)
      have h0 : f1 p = 0 ↔ f2 p = 0 := by rw [← hdvd_iff f1 0, ← hdvd_iff f2 0]; exact iff_of_eq (congrArg (fun t => p.1 ∣ t.1) heq)
      have h1 : f1 p = 1 ↔ f2 p = 1 := by rw [← hdvd_iff f1 1, ← hdvd_iff f2 1]; exact iff_of_eq (congrArg (fun t => p.1 ∣ t.2.1) heq)
      have h2 : f1 p = 2 ↔ f2 p = 2 := by rw [← hdvd_iff f1 2, ← hdvd_iff f2 2]; exact iff_of_eq (congrArg (fun t => p.1 ∣ t.2.2) heq)
      rcases (show f1 p = 0 ∨ f1 p = 1 ∨ f1 p = 2 by omega) with ha | ha | ha <;>
      rcases (show f2 p = 0 ∨ f2 p = 1 ∨ f2 p = 2 by omega) with hb | hb | hb <;>
      simp_all
    · intro ⟨u0, u1, u2⟩ ht
      simp only [tripleFacts, mem_filter, mem_product, Nat.mem_divisors] at ht
      have hmul := ht.2
      have hsf0 : Squarefree u0 := hu.squarefree_of_dvd ht.1.1.1
      have hsf1 : Squarefree u1 := hu.squarefree_of_dvd ht.1.2.1.1
      have hsf2 : Squarefree u2 := hu.squarefree_of_dvd ht.1.2.2.1
      let f : u.primeFactors → Fin 3 := fun p =>
        if p.1 ∣ u0 then 0 else if p.1 ∣ u1 then 1 else 2
      refine ⟨f, mem_univ f, ?_⟩
      have hcop01 : u0.Coprime u1 := Nat.coprime_of_dvd fun p hp h0 h1 =>
        hp.not_isUnit (hu p (by obtain ⟨a, ha⟩ := h0; obtain ⟨b, hb⟩ := h1; exact ⟨a * b * u2, by rw [← hmul, ha, hb]; ring⟩))
      have hcop02 : u0.Coprime u2 := Nat.coprime_of_dvd fun p hp h0 h2 =>
        hp.not_isUnit (hu p (by obtain ⟨a, ha⟩ := h0; obtain ⟨b, hb⟩ := h2; exact ⟨a * b * u1, by rw [← hmul, ha, hb]; ring⟩))
      have hcop12 : u1.Coprime u2 := Nat.coprime_of_dvd fun p hp h1 h2 =>
        hp.not_isUnit (hu p (by obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2; exact ⟨a * b * u0, by rw [← hmul, ha, hb]; ring⟩))
      have heq0 : ∏ p ∈ u.primeFactors.attach.filter (fun p => f p = 0), p.1 = u0 := by
        rw [← Nat.prod_primeFactors_of_squarefree hsf0]
        refine Finset.prod_bij (fun p _ => p.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
        · intro p hp
          have hp0 : p.1 ∣ u0 := by dsimp [f] at hp; have := (mem_filter.mp hp).2; split_ifs at this with h0 h1 <;> [exact h0; exact absurd this (by decide); exact absurd this (by decide)]
          exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors p.2, hp0, hsf0.ne_zero⟩
        · intro q hq
          have hq_u : q ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, (Nat.dvd_of_mem_primeFactors hq).trans ht.1.1.1, hu.ne_zero⟩
          refine ⟨⟨q, hq_u⟩, mem_filter.mpr ⟨mem_attach _ _, ?_⟩, rfl⟩
          simp [f, Nat.dvd_of_mem_primeFactors hq]
      have heq1 : ∏ p ∈ u.primeFactors.attach.filter (fun p => f p = 1), p.1 = u1 := by
        rw [← Nat.prod_primeFactors_of_squarefree hsf1]
        refine Finset.prod_bij (fun p _ => p.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
        · intro p hp
          have hp1 : p.1 ∣ u1 := by dsimp [f] at hp; have := (mem_filter.mp hp).2; split_ifs at this with h0 h1 <;> [exact absurd this (by decide); exact h1; exact absurd this (by decide)]
          exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors p.2, hp1, hsf1.ne_zero⟩
        · intro q hq
          have hq_pr := Nat.prime_of_mem_primeFactors hq
          have hq1 := Nat.dvd_of_mem_primeFactors hq
          have hq_not0 : ¬ q ∣ u0 := fun h0 => coprime_not_dvd_both hcop01 hq_pr h0 hq1
          have hq_u : q ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_pr, hq1.trans ht.1.2.1.1, hu.ne_zero⟩
          refine ⟨⟨q, hq_u⟩, mem_filter.mpr ⟨mem_attach _ _, ?_⟩, rfl⟩
          simp [f, hq_not0, hq1]
      have heq2 : ∏ p ∈ u.primeFactors.attach.filter (fun p => f p = 2), p.1 = u2 := by
        rw [← Nat.prod_primeFactors_of_squarefree hsf2]
        refine Finset.prod_bij (fun p _ => p.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
        · intro p hp
          have hp_pr := Nat.prime_of_mem_primeFactors p.2
          have hp_u := Nat.dvd_of_mem_primeFactors p.2
          have h01 : ¬ p.1 ∣ u0 ∧ ¬ p.1 ∣ u1 := by
            dsimp [f] at hp; have := (mem_filter.mp hp).2; split_ifs at this with h0 h1 <;> [exact absurd this (by decide); exact absurd this (by decide); exact ⟨h0, h1⟩]
          have hp2 : p.1 ∣ u2 := by
            have hp_u' : p.1 ∣ u0 * u1 * u2 := by rw [hmul]; exact hp_u
            rcases hp_pr.dvd_mul.mp hp_u' with h01' | h2
            · rcases hp_pr.dvd_mul.mp h01' with h0 | h1
              · exact absurd h0 h01.1
              · exact absurd h1 h01.2
            · exact h2
          exact Nat.mem_primeFactors.mpr ⟨hp_pr, hp2, hsf2.ne_zero⟩
        · intro q hq
          have hq_pr := Nat.prime_of_mem_primeFactors hq
          have hq2 := Nat.dvd_of_mem_primeFactors hq
          have hq_not0 : ¬ q ∣ u0 := fun h0 => coprime_not_dvd_both hcop02 hq_pr h0 hq2
          have hq_not1 : ¬ q ∣ u1 := fun h1 => coprime_not_dvd_both hcop12 hq_pr h1 hq2
          have hq_u : q ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_pr, hq2.trans ht.1.2.2.1, hu.ne_zero⟩
          refine ⟨⟨q, hq_u⟩, mem_filter.mpr ⟨mem_attach _ _, ?_⟩, rfl⟩
          simp [f, hq_not0, hq_not1]
      exact Prod.ext heq0 (Prod.ext heq1 heq2)
  rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

lemma dvd_Pform_iff_unique_triple {u : ℕ} (hu : Squarefree u) (huA : u.Coprime T.A0) (n : ℕ) :
    u ∣ T.Pform n ↔
      ∃ t ∈ tripleFacts u, t.1 ∣ T.Lform 0 n ∧ t.2.1 ∣ T.Lform 1 n ∧ t.2.2 ∣ T.Lform 2 n := by
  constructor
  · intro hd
    let u0 := Nat.gcd u (T.Lform 0 n)
    let u1 := Nat.gcd u (T.Lform 1 n)
    let u2 := Nat.gcd u (T.Lform 2 n)
    have hcop01 : u0.Coprime u1 := T.coprime_forms_at_u huA n (by decide)
    have hcop02 : u0.Coprime u2 := T.coprime_forms_at_u huA n (by decide)
    have hcop12 : u1.Coprime u2 := T.coprime_forms_at_u huA n (by decide)
    have hprod_dvd : u0 * u1 * u2 ∣ u :=
      (hcop02.mul_left hcop12).mul_dvd_of_dvd_of_dvd
        (hcop01.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        (Nat.gcd_dvd_left _ _)
    have hu_dvd_prod : u ∣ u0 * u1 * u2 := by
      rw [← Nat.prod_primeFactors_of_squarefree hu]
      refine Finset.prod_primes_dvd (u0 * u1 * u2) (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) fun p hp => ?_
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hpu := Nat.dvd_of_mem_primeFactors hp
      have hpp : p ∣ T.Lform 0 n * T.Lform 1 n * T.Lform 2 n := hpu.trans hd
      rcases hp_pr.dvd_mul.mp hpp with h01 | h2
      · rcases hp_pr.dvd_mul.mp h01 with h0 | h1
        · exact (Nat.dvd_gcd hpu h0).trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
        · exact (Nat.dvd_gcd hpu h1).trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      · exact (Nat.dvd_gcd hpu h2).trans (dvd_mul_left _ _)
    have hmul : u0 * u1 * u2 = u := Nat.dvd_antisymm hprod_dvd hu_dvd_prod
    refine ⟨(u0, u1, u2), ?_, Nat.gcd_dvd_right _ _, Nat.gcd_dvd_right _ _, Nat.gcd_dvd_right _ _⟩
    simp only [tripleFacts, mem_filter, mem_product, Nat.mem_divisors]
    exact ⟨⟨⟨Nat.gcd_dvd_left _ _, hu.ne_zero⟩, ⟨Nat.gcd_dvd_left _ _, hu.ne_zero⟩, ⟨Nat.gcd_dvd_left _ _, hu.ne_zero⟩⟩, hmul⟩
  · rintro ⟨⟨u0, u1, u2⟩, ht, h0, h1, h2⟩
    have hmul := (mem_filter.mp ht).2
    rw [← hmul]; exact mul_dvd_mul (mul_dvd_mul h0 h1) h2

lemma triple_unique_at_n {u : ℕ} (hu : Squarefree u) (huA : u.Coprime T.A0) (n : ℕ)
    {t1 t2 : ℕ × ℕ × ℕ} (ht1 : t1 ∈ tripleFacts u) (ht2 : t2 ∈ tripleFacts u)
    (h1 : t1.1 ∣ T.Lform 0 n ∧ t1.2.1 ∣ T.Lform 1 n ∧ t1.2.2 ∣ T.Lform 2 n)
    (h2 : t2.1 ∣ T.Lform 0 n ∧ t2.2.1 ∣ T.Lform 1 n ∧ t2.2.2 ∣ T.Lform 2 n) :
    t1 = t2 := by
  have heq_gcd : ∀ t ∈ tripleFacts u,
      (t.1 ∣ T.Lform 0 n ∧ t.2.1 ∣ T.Lform 1 n ∧ t.2.2 ∣ T.Lform 2 n) →
      t = (Nat.gcd u (T.Lform 0 n), Nat.gcd u (T.Lform 1 n), Nat.gcd u (T.Lform 2 n)) := by
    intro ⟨u0, u1, u2⟩ ht ⟨d0, d1, d2⟩
    simp only [tripleFacts, mem_filter, mem_product, Nat.mem_divisors] at ht
    have hmul := ht.2
    have h0_le : u0 ∣ Nat.gcd u (T.Lform 0 n) := Nat.dvd_gcd ht.1.1.1 d0
    have h1_le : u1 ∣ Nat.gcd u (T.Lform 1 n) := Nat.dvd_gcd ht.1.2.1.1 d1
    have h2_le : u2 ∣ Nat.gcd u (T.Lform 2 n) := Nat.dvd_gcd ht.1.2.2.1 d2
    have hcop01 := T.coprime_forms_at_u huA n (show (0 : Fin 3) ≠ 1 by decide)
    have hcop02 := T.coprime_forms_at_u huA n (show (0 : Fin 3) ≠ 2 by decide)
    have hcop12 := T.coprime_forms_at_u huA n (show (1 : Fin 3) ≠ 2 by decide)
    have hprod_dvd : Nat.gcd u (T.Lform 0 n) * Nat.gcd u (T.Lform 1 n) * Nat.gcd u (T.Lform 2 n) ∣ u :=
      (hcop02.mul_left hcop12).mul_dvd_of_dvd_of_dvd
        (hcop01.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        (Nat.gcd_dvd_left _ _)
    have hprod_eq : Nat.gcd u (T.Lform 0 n) * Nat.gcd u (T.Lform 1 n) * Nat.gcd u (T.Lform 2 n) = u0 * u1 * u2 := by
      have hge : u0 * u1 * u2 ∣ Nat.gcd u (T.Lform 0 n) * Nat.gcd u (T.Lform 1 n) * Nat.gcd u (T.Lform 2 n) :=
        mul_dvd_mul (mul_dvd_mul h0_le h1_le) h2_le
      exact Nat.dvd_antisymm (hmul ▸ hprod_dvd) hge
    have hp0 : 0 < u0 := Nat.pos_of_dvd_of_pos ht.1.1.1 (Nat.pos_of_ne_zero hu.ne_zero)
    have hp1 : 0 < u1 := Nat.pos_of_dvd_of_pos ht.1.2.1.1 (Nat.pos_of_ne_zero hu.ne_zero)
    have hp2 : 0 < u2 := Nat.pos_of_dvd_of_pos ht.1.2.2.1 (Nat.pos_of_ne_zero hu.ne_zero)
    have hl0 := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hu.ne_zero)) h0_le
    have hl1 := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hu.ne_zero)) h1_le
    have hl2 := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hu.ne_zero)) h2_le
    have hp0' : 0 < Nat.gcd u (T.Lform 0 n) := Nat.lt_of_lt_of_le hp0 hl0
    have hp1' : 0 < Nat.gcd u (T.Lform 1 n) := Nat.lt_of_lt_of_le hp1 hl1
    have he0 : u0 = Nat.gcd u (T.Lform 0 n) := by
      by_contra hne; have hlt : u0 < Nat.gcd u (T.Lform 0 n) := lt_of_le_of_ne hl0 hne
      have : u0 * u1 * u2 < Nat.gcd u (T.Lform 0 n) * Nat.gcd u (T.Lform 1 n) * Nat.gcd u (T.Lform 2 n) :=
        Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_le' hlt hl1 hp1) hl2 hp2
      omega
    have he1 : u1 = Nat.gcd u (T.Lform 1 n) := by
      by_contra hne; have hlt : u1 < Nat.gcd u (T.Lform 1 n) := lt_of_le_of_ne hl1 hne
      have : u0 * u1 * u2 < Nat.gcd u (T.Lform 0 n) * Nat.gcd u (T.Lform 1 n) * Nat.gcd u (T.Lform 2 n) :=
        Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_le_of_lt hl0 hlt hp0') hl2 hp2
      omega
    have he2 : u2 = Nat.gcd u (T.Lform 2 n) := by
      by_contra hne; have hlt : u2 < Nat.gcd u (T.Lform 2 n) := lt_of_le_of_ne hl2 hne
      have h01_le : u0 * u1 ≤ Nat.gcd u (T.Lform 0 n) * Nat.gcd u (T.Lform 1 n) := Nat.mul_le_mul hl0 hl1
      have : u0 * u1 * u2 < Nat.gcd u (T.Lform 0 n) * Nat.gcd u (T.Lform 1 n) * Nat.gcd u (T.Lform 2 n) :=
        Nat.mul_lt_mul_of_le_of_lt h01_le hlt (Nat.mul_pos hp0' hp1')
      omega
    exact Prod.ext he0 (Prod.ext he1 he2)
  rw [heq_gcd t1 ht1 h1, heq_gcd t2 ht2 h2]

lemma S0_u_count {u : ℕ} (hu : Squarefree u) (huA : u.Coprime T.A0) (N : ℕ) :
    |(((Ioc N (2 * N)).filter (fun n => u ∣ T.Pform n)).card : ℝ) - (N : ℝ) / fSieve u| ≤
      (3 : ℝ) ^ u.primeFactors.card := by
  -- Partition (Ioc N (2*N)).filter (u | Pform n) over t in tripleFacts u!
  have hpart : (((Ioc N (2 * N)).filter (fun n => u ∣ T.Pform n)).card : ℝ) =
      ∑ t ∈ tripleFacts u,
        (((Ioc N (2 * N)).filter (fun n => t.1 ∣ T.Lform 0 n ∧ t.2.1 ∣ T.Lform 1 n ∧ t.2.2 ∣ T.Lform 2 n)).card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    have hdisj : Set.PairwiseDisjoint (tripleFacts u : Set (ℕ × ℕ × ℕ))
        (fun t => (Ioc N (2 * N)).filter (fun n => t.1 ∣ T.Lform 0 n ∧ t.2.1 ∣ T.Lform 1 n ∧ t.2.2 ∣ T.Lform 2 n)) := by
      intro t1 ht1 t2 ht2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro n hn1 hn2
      exact hne (T.triple_unique_at_n hu huA n ht1 ht2 (mem_filter.mp hn1).2 (mem_filter.mp hn2).2)
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext n
    simp only [mem_filter, mem_biUnion]
    rw [T.dvd_Pform_iff_unique_triple hu huA n]
    tauto
  have hmain_eq : (N : ℝ) / fSieve u = ∑ _t ∈ tripleFacts u, (N : ℝ) / (u : ℝ) := by
    rw [sum_const, nsmul_eq_mul, card_tripleFacts hu]
    unfold fSieve; push_cast; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
  rw [hpart, hmain_eq, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ t ∈ tripleFacts u,
        |(((Ioc N (2 * N)).filter (fun n => t.1 ∣ T.Lform 0 n ∧ t.2.1 ∣ T.Lform 1 n ∧ t.2.2 ∣ T.Lform 2 n)).card : ℝ) - (N : ℝ) / (u : ℝ)|
      ≤ ∑ _t ∈ tripleFacts u, (1 : ℝ) := by
        apply sum_le_sum; intro ⟨u0, u1, u2⟩ ht
        simp only [tripleFacts, mem_filter, mem_product, Nat.mem_divisors] at ht
        have hmul := ht.2
        have hp0 : 1 ≤ u0 := Nat.pos_of_dvd_of_pos ht.1.1.1 (Nat.pos_of_ne_zero hu.ne_zero)
        have hp1 : 1 ≤ u1 := Nat.pos_of_dvd_of_pos ht.1.2.1.1 (Nat.pos_of_ne_zero hu.ne_zero)
        have hp2 : 1 ≤ u2 := Nat.pos_of_dvd_of_pos ht.1.2.2.1 (Nat.pos_of_ne_zero hu.ne_zero)
        have hcop01 : u0.Coprime u1 := Nat.coprime_of_dvd fun p hp h0 h1 =>
          hp.not_isUnit (hu p (by obtain ⟨a, ha⟩ := h0; obtain ⟨b, hb⟩ := h1; exact ⟨a * b * u2, by rw [← hmul, ha, hb]; ring⟩))
        have hcop02 : u0.Coprime u2 := Nat.coprime_of_dvd fun p hp h0 h2 =>
          hp.not_isUnit (hu p (by obtain ⟨a, ha⟩ := h0; obtain ⟨b, hb⟩ := h2; exact ⟨a * b * u1, by rw [← hmul, ha, hb]; ring⟩))
        have hcop12 : u1.Coprime u2 := Nat.coprime_of_dvd fun p hp h1 h2 =>
          hp.not_isUnit (hu p (by obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2; exact ⟨a * b * u0, by rw [← hmul, ha, hb]; ring⟩))
        obtain ⟨r0, hr0⟩ := exists_unique_mod_affine (b := T.b 0) hp0 ((T.coprime_a_of_coprime_A0 huA 0).coprime_dvd_left ht.1.1.1).symm
        obtain ⟨r1, hr1⟩ := exists_unique_mod_affine (b := T.b 1) hp1 ((T.coprime_a_of_coprime_A0 huA 1).coprime_dvd_left ht.1.2.1.1).symm
        obtain ⟨r2, hr2⟩ := exists_unique_mod_affine (b := T.b 2) hp2 ((T.coprime_a_of_coprime_A0 huA 2).coprime_dvd_left ht.1.2.2.1).symm
        obtain ⟨r01, hr01⟩ := exists_unique_crt2 hp0 hp1 hcop01 (r1 := r0) (r2 := r1)
        obtain ⟨r, hr⟩ := exists_unique_crt2 (Nat.mul_pos hp0 hp1) hp2 (hcop02.mul_left hcop12) (r1 := r01) (r2 := r2)
        have hfil_eq : (Ioc N (2 * N)).filter (fun n => u0 ∣ T.Lform 0 n ∧ u1 ∣ T.Lform 1 n ∧ u2 ∣ T.Lform 2 n) =
            (Ioc N (2 * N)).filter (fun n => n % u = r % u) := by
          ext n; simp only [Finset.mem_filter]; dsimp only [Lform]
          exact and_congr_right fun _ => by rw [hr0 n, hr1 n, hr2 n, ← and_assoc, hr01 n, hr n, hmul]
        rw [hfil_eq]
        exact card_Ioc_mod_bound N u r (Nat.pos_of_ne_zero hu.ne_zero)
    _ = (3 : ℝ) ^ u.primeFactors.card := by rw [sum_const, nsmul_eq_mul, mul_one, card_tripleFacts hu]; push_cast; rfl

-- S0 reduction: sum_{N < n <= 2N} (sum_{d | P_L(n)} lam d)^2 = N * sum_{r < R} g3 A0 r * (y r)^2 + O(R^2 * (1 + log R)^15)
def S0Sum (R N : ℕ) : ℝ :=
  ∑ n ∈ Ioc N (2 * N), (∑ d ∈ (Ico 1 R).filter (fun d => d ∣ T.Pform n), lamWeight T.A0 R d) ^ 2

theorem S0_reduction (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) :
    ∃ C_err > (0 : ℝ), ∀ R N : ℕ, 2 ≤ R →
      |T.S0Sum R N - (N : ℝ) * ∑ r ∈ Ico 1 R, g3 T.A0 r * (yWeight T.A0 R r) ^ 2| ≤
        C_err * (R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ 15 := by
  obtain ⟨C_lam, hC_lam, hlam_bd⟩ := lamWeight_bound hH2 T.A0_pos T.six_dvd_A0
  refine ⟨C_lam ^ 2 * 4, by positivity, fun R N hR => ?_⟩
  -- Expand square and swap sums
  have hexp : T.S0Sum R N = ∑ d ∈ Ico 1 R, ∑ e ∈ Ico 1 R,
      lamWeight T.A0 R d * lamWeight T.A0 R e *
        (((Ioc N (2 * N)).filter (fun n => Nat.lcm d e ∣ T.Pform n)).card : ℝ) := by
    unfold S0Sum
    have hsq : ∀ n ∈ Ioc N (2 * N),
        (∑ d ∈ (Ico 1 R).filter (fun d => d ∣ T.Pform n), lamWeight T.A0 R d) ^ 2 =
        ∑ d ∈ Ico 1 R, ∑ e ∈ Ico 1 R,
          if Nat.lcm d e ∣ T.Pform n then lamWeight T.A0 R d * lamWeight T.A0 R e else 0 := by
      intro n _
      rw [sq, sum_filter, sum_mul]
      apply sum_congr rfl; intro d _
      rw [mul_sum]
      apply sum_congr rfl; intro e _
      by_cases hd : d ∣ T.Pform n
      · by_cases he : e ∣ T.Pform n
        · simp [hd, he, Nat.lcm_dvd hd he]
        · simp [hd, he, show ¬ Nat.lcm d e ∣ T.Pform n from fun h => he ((Nat.dvd_lcm_right d e).trans h)]
      · simp [hd, show ¬ Nat.lcm d e ∣ T.Pform n from fun h => hd ((Nat.dvd_lcm_left d e).trans h)]
    rw [sum_congr rfl hsq, sum_comm]
    apply sum_congr rfl; intro d _
    rw [sum_comm]
    apply sum_congr rfl; intro e _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [hexp, ← S0_diag T.six_dvd_A0, mul_sum]
  have hrew : ∑ d ∈ Ico 1 R, (N : ℝ) * ∑ e ∈ Ico 1 R, lamWeight T.A0 R d * lamWeight T.A0 R e / fSieve (Nat.lcm d e) =
      ∑ d ∈ Ico 1 R, ∑ e ∈ Ico 1 R, lamWeight T.A0 R d * lamWeight T.A0 R e * ((N : ℝ) / fSieve (Nat.lcm d e)) := by
    apply sum_congr rfl; intro d _; rw [mul_sum]
    apply sum_congr rfl; intro e _; ring
  rw [hrew, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R))
  have hbd_inner : ∑ d ∈ Ico 1 R,
      |∑ e ∈ Ico 1 R, lamWeight T.A0 R d * lamWeight T.A0 R e * (((Ioc N (2 * N)).filter (fun n => Nat.lcm d e ∣ T.Pform n)).card : ℝ) -
       ∑ e ∈ Ico 1 R, lamWeight T.A0 R d * lamWeight T.A0 R e * ((N : ℝ) / fSieve (Nat.lcm d e))| ≤
      (C_lam * (1 + Real.log (R : ℝ)) ^ 3) ^ 2 *
        (∑ d ∈ Ico 1 R, (tauPow 3 d : ℝ)) * (∑ e ∈ Ico 1 R, (tauPow 3 e : ℝ)) := by
    have hstep : ∀ d ∈ Ico 1 R,
        |∑ e ∈ Ico 1 R, lamWeight T.A0 R d * lamWeight T.A0 R e * (((Ioc N (2 * N)).filter (fun n => Nat.lcm d e ∣ T.Pform n)).card : ℝ) -
         ∑ e ∈ Ico 1 R, lamWeight T.A0 R d * lamWeight T.A0 R e * ((N : ℝ) / fSieve (Nat.lcm d e))| ≤
        (C_lam * (1 + Real.log (R : ℝ)) ^ 3) ^ 2 * (tauPow 3 d : ℝ) * ∑ e ∈ Ico 1 R, (tauPow 3 e : ℝ) := by
      intro d hd
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum]
      apply sum_le_sum; intro e he
      rw [← mul_sub, abs_mul, abs_mul]
      by_cases hgd : Squarefree d ∧ d.Coprime T.A0
      · by_cases hge : Squarefree e ∧ e.Coprime T.A0
        · have hd0 := hgd.1.ne_zero
          have he0 := hge.1.ne_zero
          have hl_sf : Squarefree (Nat.lcm d e) := by
            intro k hk; by_contra hnu
            obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 from fun h1 => hnu (h1 ▸ isUnit_one))
            have hq2 : q ^ 2 ∣ Nat.lcm d e := by simpa [sq] using (mul_dvd_mul hqk hqk).trans hk
            have hge2 := (hq.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hd0 he0)).mp hq2
            rw [Nat.factorization_lcm hd0 he0, Finsupp.sup_apply] at hge2
            rcases le_max_iff.mp hge2 with h1 | h2
            · exact hq.not_isUnit (hgd.1 q (by simpa [sq] using (hq.pow_dvd_iff_le_factorization hd0).mpr h1))
            · exact hq.not_isUnit (hge.1 q (by simpa [sq] using (hq.pow_dvd_iff_le_factorization he0).mpr h2))
          have hlA : (Nat.lcm d e).Coprime T.A0 := (hgd.2.mul_left hge.2).coprime_dvd_left (Nat.lcm_dvd_mul d e)
          have hcnt := T.S0_u_count hl_sf hlA N
          have hcard_le : (Nat.lcm d e).primeFactors.card ≤ d.primeFactors.card + e.primeFactors.card := by
            have hsub : (Nat.lcm d e).primeFactors ⊆ d.primeFactors ∪ e.primeFactors := by
              intro p hp; simp only [Nat.mem_primeFactors, mem_union] at hp ⊢
              rcases hp.1.dvd_mul.mp (hp.2.1.trans (Nat.lcm_dvd_mul d e)) with h | h
              · left; exact ⟨hp.1, h, hd0⟩
              · right; exact ⟨hp.1, h, he0⟩
            exact (card_le_card hsub).trans (card_union_le _ _)
          have h3le : (3 : ℝ) ^ (Nat.lcm d e).primeFactors.card ≤ (tauPow 3 d : ℝ) * (tauPow 3 e : ℝ) := by
            rw [tauPow_eq_pow_omega_of_squarefree 3 hgd.1, tauPow_eq_pow_omega_of_squarefree 3 hge.1, ← pow_add]
            exact pow_le_pow_right₀ (by norm_num) hcard_le
          have hl1 := hlam_bd R hR d
          have hl2 := hlam_bd R hR e
          calc |lamWeight T.A0 R d| * |lamWeight T.A0 R e| *
                |(((Ioc N (2 * N)).filter (fun n => Nat.lcm d e ∣ T.Pform n)).card : ℝ) - (N : ℝ) / fSieve (Nat.lcm d e)|
              ≤ (C_lam * (1 + Real.log (R : ℝ)) ^ 3) * (C_lam * (1 + Real.log (R : ℝ)) ^ 3) *
                ((tauPow 3 d : ℝ) * (tauPow 3 e : ℝ)) :=
                mul_le_mul (mul_le_mul hl1 hl2 (abs_nonneg _) (by positivity)) (hcnt.trans h3le) (abs_nonneg _) (by positivity)
            _ = (C_lam * (1 + Real.log (R : ℝ)) ^ 3) ^ 2 * (tauPow 3 d : ℝ) * (tauPow 3 e : ℝ) := by ring
        · have h0 := lamWeight_eq_zero_of_not_good (A0 := T.A0) (R := R) (d := e) (fun h => hge ⟨h.2.1, h.2.2⟩)
          rw [h0, abs_zero, mul_zero, zero_mul]; positivity
      · have h0 := lamWeight_eq_zero_of_not_good (A0 := T.A0) (R := R) (d := d) (fun h => hgd ⟨h.2.1, h.2.2⟩)
        rw [h0, abs_zero, zero_mul, zero_mul]; positivity
    calc _ ≤ ∑ d ∈ Ico 1 R, (C_lam * (1 + Real.log (R : ℝ)) ^ 3) ^ 2 * (tauPow 3 d : ℝ) * ∑ e ∈ Ico 1 R, (tauPow 3 e : ℝ) :=
          sum_le_sum hstep
      _ = (C_lam * (1 + Real.log (R : ℝ)) ^ 3) ^ 2 * (∑ d ∈ Ico 1 R, (tauPow 3 d : ℝ)) * ∑ e ∈ Ico 1 R, (tauPow 3 e : ℝ) := by
          rw [← sum_mul, ← mul_sum]
  have htau3_R : ∑ d ∈ Ico 1 R, (tauPow 3 d : ℝ) ≤ (R : ℝ) * (1 + Real.log (R : ℝ)) ^ 3 := by
    calc ∑ d ∈ Ico 1 R, (tauPow 3 d : ℝ)
        ≤ ∑ d ∈ Icc 1 R, (R : ℝ) * ((tauPow 3 d : ℝ) / (d : ℝ)) := by
          have hsub : Ico 1 R ⊆ Icc 1 R := fun d hd => by simp only [mem_Ico, mem_Icc] at hd ⊢; omega
          refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
          apply sum_le_sum; intro d hd
          have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
          have hdR : (d : ℝ) ≤ R := by exact_mod_cast (mem_Icc.mp hd).2
          rw [mul_div_assoc', le_div_iff₀ hd0]
          rw [mul_comm (R : ℝ)]; exact mul_le_mul_of_nonneg_left hdR (Nat.cast_nonneg _)
      _ = (R : ℝ) * ∑ d ∈ Icc 1 R, (tauPow 3 d : ℝ) / (d : ℝ) := (mul_sum _ _ _).symm
      _ ≤ (R : ℝ) * (1 + Real.log (R : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_left (sum_tauPow_div_le 3 R (by omega)) (Nat.cast_nonneg _)
  have hprod_R : (∑ d ∈ Ico 1 R, (tauPow 3 d : ℝ)) * (∑ e ∈ Ico 1 R, (tauPow 3 e : ℝ)) ≤
      (R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ 6 := by
    calc _ ≤ ((R : ℝ) * (1 + Real.log (R : ℝ)) ^ 3) * ((R : ℝ) * (1 + Real.log (R : ℝ)) ^ 3) :=
          mul_le_mul htau3_R htau3_R (sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
      _ = (R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ 6 := by ring
  have h12_15 : (1 + Real.log (R : ℝ)) ^ 12 ≤ (1 + Real.log (R : ℝ)) ^ 15 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  calc _ ≤ (C_lam * (1 + Real.log (R : ℝ)) ^ 3) ^ 2 * ((R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ 6) := by
          rw [mul_assoc] at hbd_inner
          exact hbd_inner.trans (mul_le_mul_of_nonneg_left hprod_R (by positivity))
    _ = C_lam ^ 2 * (R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ 12 := by ring
    _ ≤ C_lam ^ 2 * 4 * (R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ 15 := by
          have h1 : C_lam ^ 2 * (R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ 12 ≤
              C_lam ^ 2 * (R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ 15 :=
            mul_le_mul_of_nonneg_left h12_15 (by positivity)
          have h2 : 0 ≤ C_lam ^ 2 * (R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ 15 := by positivity
          linarith

/-! ### 16b. `L:Lemma5` and `S_{1,j}` reduction via level-1/2 maximal BV -/

def e2Pred (Y S m : ℕ) : Prop :=
  ∃ p₁ ∈ Ioc Y S, p₁.Prime ∧ p₁ ∣ m ∧ (m / p₁).Prime ∧ S < m / p₁

def piFlat (aj N p : ℕ) : ℕ :=
  Nat.primeCounting (2 * aj * N / p) - Nat.primeCounting (aj * N / p)

def S1Sum (j : Fin 3) (R N Y S : ℕ) : ℝ :=
  ∑ n ∈ (Ioc N (2 * N)).filter (fun n => e2Pred Y S (T.Lform j n)),
    (∑ d ∈ (Ico 1 R).filter (fun d => d ∣ T.Pform n), lamWeight T.A0 R d) ^ 2

lemma e2Pred_unique_p1 {Y S m p1 q1 : ℕ}
    (hp1 : p1 ∈ Ioc Y S) (hp1p : p1.Prime) (hp1d : p1 ∣ m) (hp2p : (m / p1).Prime) (hp2S : S < m / p1)
    (hq1 : q1 ∈ Ioc Y S) (hq1p : q1.Prime) (hq1d : q1 ∣ m) : q1 = p1 := by
  have hmul : p1 * (m / p1) = m := Nat.mul_div_cancel' hp1d
  rcases hq1p.dvd_mul.mp (hmul ▸ hq1d) with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hq1p hp1p).mp h
  · have hEq := (Nat.prime_dvd_prime_iff_eq hq1p hp2p).mp h
    have hqle : q1 ≤ S := (mem_Ioc.mp hq1).2
    omega

lemma primeCounting_Ioc_eq (A B : ℕ) (hAB : A ≤ B) :
    ((Ioc A B).filter Nat.Prime).card = Nat.primeCounting B - Nat.primeCounting A := by
  have hcc : ∀ X : ℕ, ((Icc 1 X).filter Nat.Prime).card = Nat.primeCounting X := by
    intro X
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1; ext p; simp only [mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨_, hpX⟩, hpp⟩; exact ⟨by omega, hpp⟩
    · rintro ⟨hpX, hpp⟩; exact ⟨⟨hpp.pos, by omega⟩, hpp⟩
  have hsp : Icc 1 B = Icc 1 A ∪ Ioc A B := by
    ext x; simp only [mem_Icc, mem_Ioc, mem_union]; omega
  have hdj : Disjoint (Icc 1 A) (Ioc A B) := by
    rw [disjoint_left]; intro x h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
  have hcard : ((Icc 1 B).filter Nat.Prime).card =
      ((Icc 1 A).filter Nat.Prime).card + ((Ioc A B).filter Nat.Prime).card := by
    rw [hsp, filter_union, card_union_of_disjoint (disjoint_filter_filter hdj)]
  rw [hcc A, hcc B] at hcard; omega

lemma card_e2_Ioc_coprime (j : Fin 3) {N Y S u : ℕ}
    (hYS : Y ≤ S) (hS2 : S * S ≤ N) (hA0Y : T.A0 < Y) (huS : T.a j * u ≤ S) (hu1 : 1 ≤ u) :
    ((Ioc (T.a j * N) (2 * T.a j * N)).filter (fun m => e2Pred Y S m ∧ m.Coprime (T.a j * u))).card =
      ∑ p ∈ ((Ioc Y S).filter Nat.Prime).filter (fun p => ¬ p ∣ u), piFlat (T.a j) N p := by
  have haj1 : 1 ≤ T.a j := (T.hpos j).1
  let Pset := ((Ioc Y S).filter Nat.Prime).filter (fun p => ¬ p ∣ u)
  let fiber (p : ℕ) := (Ioc (T.a j * N) (2 * T.a j * N)).filter
    (fun m => e2Pred Y S m ∧ m.Coprime (T.a j * u) ∧ p ∣ m)
  have hdisj : Set.PairwiseDisjoint (Pset : Set ℕ) fiber := by
    intro p hp q hq hpq
    rw [Function.onFun, Finset.disjoint_left]; intro m hm1 hm2
    simp only [fiber, mem_filter] at hm1 hm2
    simp only [Pset, mem_coe, mem_filter] at hp hq
    obtain ⟨p1, hp1, hp1p, hp1d, hp2p, hp2S⟩ := hm1.2.1
    have h1 := e2Pred_unique_p1 hp1 hp1p hp1d hp2p hp2S hp.1.1 hp.1.2 hm1.2.2.2
    have h2 := e2Pred_unique_p1 hp1 hp1p hp1d hp2p hp2S hq.1.1 hq.1.2 hm2.2.2.2
    exact hpq (h1.trans h2.symm)
  have hunion : Pset.biUnion fiber =
      (Ioc (T.a j * N) (2 * T.a j * N)).filter (fun m => e2Pred Y S m ∧ m.Coprime (T.a j * u)) := by
    ext m; simp only [mem_biUnion, Pset, fiber, mem_filter]
    constructor
    · rintro ⟨p, _, hm, he2, hcop, _⟩; exact ⟨hm, he2, hcop⟩
    · rintro ⟨hm, he2, hcop⟩
      rcases he2 with ⟨p1, hp1, hp1p, hp1d, hp2p, hp2S⟩
      have hp1_not_u : ¬ p1 ∣ u := fun hd =>
        coprime_not_dvd_both hcop hp1p hp1d (hd.trans (dvd_mul_left u (T.a j)))
      exact ⟨p1, ⟨⟨hp1, hp1p⟩, hp1_not_u⟩, hm, ⟨p1, hp1, hp1p, hp1d, hp2p, hp2S⟩, hcop, hp1d⟩
  rw [← hunion, Finset.card_biUnion hdisj]
  apply sum_congr rfl; intro p hp
  simp only [Pset, mem_filter, mem_Ioc] at hp
  have hpY : Y < p := hp.1.1.1
  have hpS : p ≤ S := hp.1.1.2
  have hpp : p.Prime := hp.1.2
  have hp_not_u : ¬ p ∣ u := hp.2
  have hle_div : T.a j * N / p ≤ 2 * T.a j * N / p := Nat.div_le_div_right (by nlinarith)
  rw [piFlat, ← primeCounting_Ioc_eq _ _ hle_div]
  refine Finset.card_bij (fun m _ => m / p) ?_ ?_ ?_
  · intro m hm
    simp only [fiber, mem_filter, mem_Ioc] at hm ⊢
    obtain ⟨p1, hp1, hp1p, hp1d, hp2p, hp2S⟩ := hm.2.1
    have hpeq : p = p1 := e2Pred_unique_p1 hp1 hp1p hp1d hp2p hp2S (mem_Ioc.mpr hp.1.1) hpp hm.2.2.2
    subst hpeq
    have hmul : p * (m / p) = m := Nat.mul_div_cancel' hp1d
    have hlo : T.a j * N / p < m / p := by
      have h1 : p * (T.a j * N / p) ≤ T.a j * N := Nat.mul_div_le (T.a j * N) p
      nlinarith
    have hhi : m / p ≤ 2 * T.a j * N / p := Nat.div_le_div_right hm.1.2
    exact ⟨⟨hlo, hhi⟩, hp2p⟩
  · intro m1 hm1 m2 hm2 heq
    have h1 := Nat.mul_div_cancel' (mem_filter.mp hm1).2.2.2
    have h2 := Nat.mul_div_cancel' (mem_filter.mp hm2).2.2.2
    rw [← h1, ← h2, heq]
  · intro p2 hp2
    simp only [mem_filter, mem_Ioc] at hp2
    have hlo : T.a j * N < p * p2 := by
      have h1 := Nat.lt_div_mul_add (a := T.a j * N) hpp.pos
      nlinarith [hp2.1.1]
    have hhi : p * p2 ≤ 2 * T.a j * N := by
      have h1 := Nat.mul_div_le (2 * T.a j * N) p
      nlinarith [hp2.1.2]
    have hp2S : S < p2 := by
      have h1 : p * S ≤ T.a j * N := by
        calc p * S ≤ S * S := Nat.mul_le_mul_right S hpS
          _ ≤ N := hS2
          _ ≤ T.a j * N := Nat.le_mul_of_pos_left N haj1
      nlinarith
    have hp_not_aj : ¬ p ∣ T.a j := by
      intro hd
      have hmem : p ∈ (T.a j).primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hd, (T.hpos j).1.ne'⟩
      rw [T.hpf j 0] at hmem
      have hle := Nat.le_of_dvd T.A0_pos (Nat.dvd_of_mem_primeFactors hmem)
      omega
    have hcop_p : p.Coprime (T.a j * u) :=
      (hpp.coprime_iff_not_dvd.mpr hp_not_aj).mul_right (hpp.coprime_iff_not_dvd.mpr hp_not_u)
    have hcop_p2 : p2.Coprime (T.a j * u) :=
      hp2.2.coprime_iff_not_dvd.mpr fun hd => by
        have hpos : 0 < T.a j * u := Nat.mul_pos haj1 hu1
        have hle := Nat.le_of_dvd hpos hd
        omega
    refine ⟨p * p2, ?_, Nat.mul_div_cancel_left p2 hpp.pos⟩
    simp only [fiber, mem_filter, mem_Ioc]
    refine ⟨⟨hlo, hhi⟩, ⟨p, mem_Ioc.mpr hp.1.1, hpp, dvd_mul_right p p2,
      by simpa [Nat.mul_div_cancel_left p2 hpp.pos] using hp2.2, by simpa [Nat.mul_div_cancel_left p2 hpp.pos] using hp2S⟩,
      hcop_p.mul_left hcop_p2, dvd_mul_right p p2⟩

def tripleComp (j : Fin 3) (t : ℕ × ℕ × ℕ) : ℕ :=
  match j with
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2

def tripleRest (j : Fin 3) (t : ℕ × ℕ × ℕ) : ℕ :=
  match j with
  | 0 => t.2.1 * t.2.2
  | 1 => t.1 * t.2.2
  | 2 => t.1 * t.2.1

lemma tripleComp_mul_rest (j : Fin 3) {u : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ tripleFacts u) :
    tripleComp j t * tripleRest j t = u := by
  have hmul : t.1 * t.2.1 * t.2.2 = u := (mem_filter.mp ht).2
  fin_cases j <;> dsimp [tripleComp, tripleRest] <;> linarith

lemma card_tripleFacts_comp_eq (j : Fin 3) {u d : ℕ} (hu : Squarefree u) (hd : d ∣ u) :
    ((tripleFacts u).filter (fun t => tripleComp j t = d)).card = 2 ^ (u / d).primeFactors.card := by
  have hu0 : u ≠ 0 := hu.ne_zero
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hu0)
  let u' := u / d
  have hmul : d * u' = u := Nat.mul_div_cancel' hd
  have hu'_sf : Squarefree u' := hu.squarefree_of_dvd (Nat.div_dvd_of_dvd hd)
  let mkT (a b : ℕ) : ℕ × ℕ × ℕ :=
    match j with
    | 0 => (d, a, b)
    | 1 => (a, d, b)
    | 2 => (a, b, d)
  let Φ : (u'.primeFactors → Fin 2) → ℕ × ℕ × ℕ := fun f =>
    mkT (∏ p ∈ u'.primeFactors.attach.filter (fun p => f p = 0), p.1)
        (∏ p ∈ u'.primeFactors.attach.filter (fun p => f p = 1), p.1)
  have hbij : ((tripleFacts u).filter (fun t => tripleComp j t = d)).card =
      Fintype.card (u'.primeFactors → Fin 2) := by
    symm
    refine Finset.card_bij (fun f _ => Φ f) ?_ ?_ ?_
    · intro f _
      set a := ∏ p ∈ u'.primeFactors.attach.filter (fun p => f p = 0), p.1
      set b := ∏ p ∈ u'.primeFactors.attach.filter (fun p => f p = 1), p.1
      have hab : a * b = u' := by
        have hdj : Disjoint (u'.primeFactors.attach.filter (fun p => f p = 0))
            (u'.primeFactors.attach.filter (fun p => f p = 1)) := by
          rw [disjoint_left]; intro p h0 h1; simp only [mem_filter] at h0 h1; rw [h0.2] at h1; exact absurd h1.2 (by decide)
        have hunion : u'.primeFactors.attach.filter (fun p => f p = 0) ∪
            u'.primeFactors.attach.filter (fun p => f p = 1) = u'.primeFactors.attach := by
          ext p; simp only [mem_union, mem_filter, mem_attach, true_and, iff_true]; match h : f p with | 0 => simp [h] | 1 => simp [h]
        rw [← prod_union hdj, hunion, Finset.prod_attach u'.primeFactors (fun x => x)]
        exact Nat.prod_primeFactors_of_squarefree hu'_sf
      have ha_dvd : a ∣ u := (hab ▸ dvd_mul_right a b).trans (Nat.div_dvd_of_dvd hd)
      have hb_dvd : b ∣ u := (hab ▸ dvd_mul_left b a).trans (Nat.div_dvd_of_dvd hd)
      have hdab : d * (a * b) = u := by rw [hab, hmul]
      simp only [tripleFacts, mem_filter, mem_product, Nat.mem_divisors, Φ]
      fin_cases j <;> dsimp [mkT, tripleComp]
      · exact ⟨⟨⟨⟨hd, hu0⟩, ⟨ha_dvd, hu0⟩, ⟨hb_dvd, hu0⟩⟩, by rw [mul_assoc, hab, hmul]⟩, rfl⟩
      · exact ⟨⟨⟨⟨ha_dvd, hu0⟩, ⟨hd, hu0⟩, ⟨hb_dvd, hu0⟩⟩, by rw [mul_comm a d, mul_assoc, hab, hmul]⟩, rfl⟩
      · exact ⟨⟨⟨⟨ha_dvd, hu0⟩, ⟨hb_dvd, hu0⟩, ⟨hd, hu0⟩⟩, by rw [mul_comm (a * b) d, hab, hmul]⟩, rfl⟩
    · intro f1 _ f2 _ heq
      have hproj : (∏ p ∈ u'.primeFactors.attach.filter (fun p => f1 p = 0), p.1) =
          (∏ p ∈ u'.primeFactors.attach.filter (fun p => f2 p = 0), p.1) := by
        fin_cases j <;> dsimp [Φ, mkT] at heq
        · exact congrArg (fun t => t.2.1) heq
        · exact congrArg (fun t => t.1) heq
        · exact congrArg (fun t => t.1) heq
      funext p
      have hp_pr := Nat.prime_of_mem_primeFactors p.2
      have hdvd0 : ∀ f : u'.primeFactors → Fin 2,
          p.1 ∣ (∏ q ∈ u'.primeFactors.attach.filter (fun q => f q = 0), q.1) ↔ f p = 0 := by
        intro f; constructor
        · intro h
          obtain ⟨q, hq, hqp⟩ := (hp_pr.prime.dvd_finset_prod_iff _).mp h
          have hpeq : p = q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq hp_pr (Nat.prime_of_mem_primeFactors q.2)).mp hqp)
          rw [hpeq]; exact (mem_filter.mp hq).2
        · intro hf0
          exact Finset.dvd_prod_of_mem (fun q : {x // x ∈ u'.primeFactors} => q.1) (mem_filter.mpr ⟨mem_attach _ p, hf0⟩)
      have h0 : f1 p = 0 ↔ f2 p = 0 := by rw [← hdvd0 f1, ← hdvd0 f2, hproj]
      rcases (show f1 p = 0 ∨ f1 p = 1 by omega) with ha | ha <;>
      rcases (show f2 p = 0 ∨ f2 p = 1 by omega) with hb | hb <;>
      simp_all
    · intro t ht
      simp only [tripleFacts, mem_filter, mem_product, Nat.mem_divisors] at ht
      rcases t with ⟨u0, u1, u2⟩
      have hmul_t := ht.1.2
      let a := match j with | 0 => u1 | 1 => u0 | 2 => u0
      let b := match j with | 0 => u2 | 1 => u2 | 2 => u1
      have hcomp_eq : tripleComp j (u0, u1, u2) = d := ht.2
      have hab : a * b = u' := by
        have h1 : d * (a * b) = d * u' := by
          rw [hmul]; fin_cases j <;> dsimp [a, b, tripleComp] at hcomp_eq ⊢ <;> nlinarith
        exact Nat.eq_of_mul_eq_mul_left hd_pos h1
      have hsf_a : Squarefree a := hu'_sf.squarefree_of_dvd (hab ▸ dvd_mul_right a b)
      have hsf_b : Squarefree b := hu'_sf.squarefree_of_dvd (hab ▸ dvd_mul_left b a)
      have hcop_ab : a.Coprime b := Nat.coprime_of_dvd fun p hp ha hb =>
        hp.not_isUnit (hu'_sf p (by obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb; exact ⟨x * y, by rw [← hab, hx, hy]; ring⟩))
      let f : u'.primeFactors → Fin 2 := fun p => if p.1 ∣ a then 0 else 1
      refine ⟨f, mem_univ f, ?_⟩
      have heq_a : ∏ p ∈ u'.primeFactors.attach.filter (fun p => f p = 0), p.1 = a := by
        rw [← Nat.prod_primeFactors_of_squarefree hsf_a]
        refine Finset.prod_bij (fun p _ => p.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
        · intro p hp
          have hpa : p.1 ∣ a := by dsimp [f] at hp; have := (mem_filter.mp hp).2; split_ifs at this with h <;> [exact h; exact absurd this (by decide)]
          exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors p.2, hpa, hsf_a.ne_zero⟩
        · intro q hq
          have hq_u' : q ∈ u'.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
            (Nat.dvd_of_mem_primeFactors hq).trans (hab ▸ dvd_mul_right a b), hu'_sf.ne_zero⟩
          refine ⟨⟨q, hq_u'⟩, mem_filter.mpr ⟨mem_attach _ _, by simp [f, Nat.dvd_of_mem_primeFactors hq]⟩, rfl⟩
      have heq_b : ∏ p ∈ u'.primeFactors.attach.filter (fun p => f p = 1), p.1 = b := by
        rw [← Nat.prod_primeFactors_of_squarefree hsf_b]
        refine Finset.prod_bij (fun p _ => p.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
        · intro p hp
          have hp_pr := Nat.prime_of_mem_primeFactors p.2
          have hna : ¬ p.1 ∣ a := by dsimp [f] at hp; have := (mem_filter.mp hp).2; split_ifs at this with h <;> [exact absurd this (by decide); exact h]
          have hp_u' : p.1 ∣ a * b := by rw [hab]; exact Nat.dvd_of_mem_primeFactors p.2
          have hpb : p.1 ∣ b := (hp_pr.dvd_mul.mp hp_u').resolve_left hna
          exact Nat.mem_primeFactors.mpr ⟨hp_pr, hpb, hsf_b.ne_zero⟩
        · intro q hq
          have hq_pr := Nat.prime_of_mem_primeFactors hq
          have hqb := Nat.dvd_of_mem_primeFactors hq
          have hna : ¬ q ∣ a := fun ha => coprime_not_dvd_both hcop_ab hq_pr ha hqb
          have hq_u' : q ∈ u'.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_pr, hqb.trans (hab ▸ dvd_mul_left b a), hu'_sf.ne_zero⟩
          refine ⟨⟨q, hq_u'⟩, mem_filter.mpr ⟨mem_attach _ _, by simp [f, hna]⟩, rfl⟩
      dsimp only [Φ]; rw [heq_a, heq_b]
      fin_cases j <;> dsimp [mkT, a, b, tripleComp] at hcomp_eq ⊢ <;> simp [hcomp_eq]
  rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

lemma exists_coprime_res_other_forms (j : Fin 3) {u : ℕ} (hu : Squarefree u) (huA : u.Coprime T.A0)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ tripleFacts u) :
    let u' := tripleRest j t
    ∃ m0 : ℕ, m0.Coprime (T.a j * u') ∧ m0 % T.a j = T.b j % T.a j ∧
      ∀ n : ℕ, (∀ i : Fin 3, i ≠ j → tripleComp i t ∣ T.Lform i n) ↔
        T.Lform j n % (T.a j * u') = m0 % (T.a j * u') := by
  intro u'
  have hcomp_mul := tripleComp_mul_rest j ht
  have hu0 : u ≠ 0 := hu.ne_zero
  have hu'_dvd : u' ∣ u := hcomp_mul ▸ dvd_mul_left u' _
  have hu'_pos : 1 ≤ u' := Nat.pos_of_dvd_of_pos hu'_dvd (Nat.pos_of_ne_zero hu0)
  have hu'_sf : Squarefree u' := hu.squarefree_of_dvd hu'_dvd
  have hu'A : u'.Coprime T.A0 := huA.coprime_dvd_left hu'_dvd
  have hu'_aj : (T.a j).Coprime u' := (T.coprime_a_of_coprime_A0 hu'A j).symm
  let i1 : Fin 3 := match j with | 0 => 1 | 1 => 0 | 2 => 0
  let i2 : Fin 3 := match j with | 0 => 2 | 1 => 2 | 2 => 1
  have hi1_ne : i1 ≠ j := by fin_cases j <;> simp [i1]
  have hi2_ne : i2 ≠ j := by fin_cases j <;> simp [i2]
  have hprod12 : tripleComp i1 t * tripleComp i2 t = u' := by fin_cases j <;> rfl
  have hd1 : tripleComp i1 t ∣ u' := hprod12 ▸ dvd_mul_right _ _
  have hd2 : tripleComp i2 t ∣ u' := hprod12 ▸ dvd_mul_left _ _
  have hpos1 : 1 ≤ tripleComp i1 t := Nat.pos_of_dvd_of_pos hd1 hu'_pos
  have hpos2 : 1 ≤ tripleComp i2 t := Nat.pos_of_dvd_of_pos hd2 hu'_pos
  have hcop12 : (tripleComp i1 t).Coprime (tripleComp i2 t) :=
    Nat.coprime_of_dvd fun p hp h1 h2 =>
      hp.not_isUnit (hu'_sf p (by obtain ⟨x, hx⟩ := h1; obtain ⟨y, hy⟩ := h2; exact ⟨x * y, by rw [← hprod12, hx, hy]; ring⟩))
  obtain ⟨r1, hr1⟩ := exists_unique_mod_affine hpos1 ((T.coprime_a_of_coprime_A0 (hu'A.coprime_dvd_left hd1) i1).symm)
  obtain ⟨r2, hr2⟩ := exists_unique_mod_affine hpos2 ((T.coprime_a_of_coprime_A0 (hu'A.coprime_dvd_left hd2) i2).symm)
  obtain ⟨r, hr⟩ := exists_unique_crt2 hpos1 hpos2 hcop12 (r1 := r1) (r2 := r2)
  rw [hprod12] at hr
  let m0 := T.Lform j r
  have hm0_cop_aj : m0.Coprime (T.a j) := by
    dsimp [m0, Lform]; rw [add_comm, Nat.coprime_add_mul_left_left]; exact (T.hcop j).symm
  have hm0_mod_aj : m0 % T.a j = T.b j % T.a j := by dsimp [m0, Lform]; rw [Nat.mul_add_mod]
  have hm0_cop_u' : m0.Coprime u' := by
    refine Nat.coprime_of_dvd fun p hp hpm hpu' => ?_
    have hr_both : tripleComp i1 t ∣ T.Lform i1 r ∧ tripleComp i2 t ∣ T.Lform i2 r := by
      have h12 := (hr r).mpr rfl
      exact ⟨(hr1 r).mpr h12.1, (hr2 r).mpr h12.2⟩
    rcases hp.dvd_mul.mp (hprod12.symm ▸ hpu') with hp1 | hp2
    · exact coprime_not_dvd_both (T.coprime_forms_at_u hu'A r hi1_ne) hp
        (Nat.dvd_gcd hpu' (hp1.trans hr_both.1)) (Nat.dvd_gcd hpu' hpm)
    · exact coprime_not_dvd_both (T.coprime_forms_at_u hu'A r hi2_ne) hp
        (Nat.dvd_gcd hpu' (hp2.trans hr_both.2)) (Nat.dvd_gcd hpu' hpm)
  refine ⟨m0, hm0_cop_aj.mul_right hm0_cop_u', hm0_mod_aj, fun n => ?_⟩
  have hiff_other : (∀ i : Fin 3, i ≠ j → tripleComp i t ∣ T.Lform i n) ↔ n % u' = r % u' := by
    rw [← hr n, ← hr1 n, ← hr2 n]
    constructor
    · intro h; exact ⟨h i1 hi1_ne, h i2 hi2_ne⟩
    · intro ⟨h1, h2⟩ i hij
      fin_cases j <;> fin_cases i <;> first | exact absurd rfl hij | exact h1 | exact h2
  rw [hiff_other]
  change n ≡ r [MOD u'] ↔ T.a j * n + T.b j ≡ T.a j * r + T.b j [MOD T.a j * u']
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hu'_aj]
  have hmod_aj : T.a j * n + T.b j ≡ T.a j * r + T.b j [MOD T.a j] := by
    change (T.a j * n + T.b j) % T.a j = (T.a j * r + T.b j) % T.a j
    rw [Nat.mul_add_mod, Nat.mul_add_mod]
  constructor
  · intro h; exact ⟨hmod_aj, (h.mul_left (T.a j)).add_right (T.b j)⟩
  · intro ⟨_, h2⟩
    exact Nat.ModEq.cancel_left_of_coprime hu'_aj.symm (Nat.ModEq.add_right_cancel' (T.b j) h2)

lemma bv_count_Ioc_gen_bound (A B A' B' : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (q a : ℕ) (main : ℕ → ℝ) (Mq Eshift : ℝ) (hAB : A ≤ B) (hAA' : A ≤ A') (hBB' : B ≤ B')
    (hdA : ((A' - A : ℕ) : ℝ) ≤ Eshift) (hdB : ((B' - B : ℕ) : ℝ) ≤ Eshift)
    (h1 : |(((Icc 1 A).filter (fun m => P m ∧ m % q = a % q)).card : ℝ) - main A| ≤ Mq)
    (h2 : |(((Icc 1 B).filter (fun m => P m ∧ m % q = a % q)).card : ℝ) - main B| ≤ Mq) :
    |(((Ioc A' B').filter (fun m => P m ∧ m % q = a % q)).card : ℝ) - (main B - main A)| ≤
      2 * Mq + 2 * Eshift := by
  have hsub1 : (Ioc A' B').filter (fun m => P m ∧ m % q = a % q) ⊆
      (Ioc A B).filter (fun m => P m ∧ m % q = a % q) ∪ Ioc B B' := by
    intro x hx; simp only [mem_filter, mem_Ioc, mem_union] at hx ⊢
    by_cases h : x ≤ B
    · left; exact ⟨⟨by omega, h⟩, hx.2⟩
    · right; exact ⟨by omega, hx.1.2⟩
  have hsub2 : (Ioc A B).filter (fun m => P m ∧ m % q = a % q) ⊆
      (Ioc A' B').filter (fun m => P m ∧ m % q = a % q) ∪ Ioc A A' := by
    intro x hx; simp only [mem_filter, mem_Ioc, mem_union] at hx ⊢
    by_cases h : A' < x
    · left; exact ⟨⟨h, by omega⟩, hx.2⟩
    · right; exact ⟨hx.1.1, by omega⟩
  have hc1 : (((Ioc A' B').filter (fun m => P m ∧ m % q = a % q)).card : ℝ) ≤
      (((Ioc A B).filter (fun m => P m ∧ m % q = a % q)).card : ℝ) + ((B' - B : ℕ) : ℝ) := by
    have := (card_le_card hsub1).trans (card_union_le _ _)
    rw [Nat.card_Ioc] at this; exact_mod_cast this
  have hc2 : (((Ioc A B).filter (fun m => P m ∧ m % q = a % q)).card : ℝ) ≤
      (((Ioc A' B').filter (fun m => P m ∧ m % q = a % q)).card : ℝ) + ((A' - A : ℕ) : ℝ) := by
    have := (card_le_card hsub2).trans (card_union_le _ _)
    rw [Nat.card_Ioc] at this; exact_mod_cast this
  have hsp : Icc 1 B = Icc 1 A ∪ Ioc A B := by ext x; simp only [mem_Icc, mem_Ioc, mem_union]; omega
  have hdj : Disjoint (Icc 1 A) (Ioc A B) := by
    rw [disjoint_left]; intro x h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
  have hcard : (((Ioc A B).filter (fun m => P m ∧ m % q = a % q)).card : ℝ) =
      (((Icc 1 B).filter (fun m => P m ∧ m % q = a % q)).card : ℝ) -
      (((Icc 1 A).filter (fun m => P m ∧ m % q = a % q)).card : ℝ) := by
    have hc := card_union_of_disjoint (hdj.mono (filter_subset (fun m => P m ∧ m % q = a % q) _) (filter_subset (fun m => P m ∧ m % q = a % q) _))
    rw [← filter_union, ← hsp] at hc
    have hcR : (((Icc 1 B).filter (fun m => P m ∧ m % q = a % q)).card : ℝ) =
        (((Icc 1 A).filter (fun m => P m ∧ m % q = a % q)).card : ℝ) +
        (((Ioc A B).filter (fun m => P m ∧ m % q = a % q)).card : ℝ) := by exact_mod_cast hc
    linarith
  have hE_nn : 0 ≤ Eshift := (Nat.cast_nonneg _).trans hdA
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

lemma card_Icc_filter_mod_le (t q a : ℕ) (P : ℕ → Prop) [DecidablePred P] (hq : 1 ≤ q) :
    (((Icc 1 t).filter (fun m => P m ∧ m % q = a % q)).card : ℝ) ≤ (t : ℝ) / (q : ℝ) + 1 := by
  have hsub : (Icc 1 t).filter (fun m => P m ∧ m % q = a % q) ⊆
      (Ioc 0 t).filter (fun m => m % q = a % q) := by
    intro m hm; simp only [mem_filter, mem_Icc, mem_Ioc] at hm ⊢; exact ⟨⟨by omega, hm.1.2⟩, hm.2.2⟩
  have hc1 := card_le_card hsub
  have hc2 : ((Ioc 0 t).filter (fun m => m % q = a % q)).card ≤ t / q + 1 := by
    have hinj : Set.InjOn (fun m => (m - 1) / q)
        ((Ioc 0 t).filter (fun m => m % q = a % q) : Set ℕ) := by
      intro m1 hm1 m2 hm2 heq
      dsimp only at heq
      simp only [mem_coe, mem_filter, mem_Ioc] at hm1 hm2
      have h1 : m1 % q = m2 % q := hm1.2.trans hm2.2.symm
      by_cases h0 : m1 % q = 0
      · have h0' : m2 % q = 0 := h1.symm.trans h0
        have hd1 := Nat.div_add_mod m1 q
        have hd2 := Nat.div_add_mod m2 q
        have hm1p : 1 ≤ m1 / q := Nat.div_pos (Nat.le_of_dvd hm1.1.1 (Nat.dvd_of_mod_eq_zero h0)) hq
        have hm2p : 1 ≤ m2 / q := Nat.div_pos (Nat.le_of_dvd hm2.1.1 (Nat.dvd_of_mod_eq_zero h0')) hq
        have hq1 : (m1 - 1) / q = m1 / q - 1 := by
          have hsub : q * (m1 / q - 1) + q = q * (m1 / q) := by
            rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right q hm1p)]
          have hrew : m1 - 1 = q * (m1 / q - 1) + (q - 1) := by omega
          conv_lhs => rw [hrew, Nat.mul_add_div hq]
          rw [Nat.div_eq_of_lt (by omega : q - 1 < q), add_zero]
        have hq2 : (m2 - 1) / q = m2 / q - 1 := by
          have hsub : q * (m2 / q - 1) + q = q * (m2 / q) := by
            rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right q hm2p)]
          have hrew : m2 - 1 = q * (m2 / q - 1) + (q - 1) := by omega
          conv_lhs => rw [hrew, Nat.mul_add_div hq]
          rw [Nat.div_eq_of_lt (by omega : q - 1 < q), add_zero]
        have hdiv_eq : m1 / q = m2 / q := by omega
        rw [← hd1, ← hd2, hdiv_eq, h1]
      · have hd1 := Nat.div_add_mod m1 q
        have hd2 := Nat.div_add_mod m2 q
        have hq1 : (m1 - 1) / q = m1 / q := by
          have hrew : m1 - 1 = q * (m1 / q) + (m1 % q - 1) := by omega
          conv_lhs => rw [hrew, Nat.mul_add_div hq]
          have hlt : m1 % q - 1 < q := by have := Nat.mod_lt m1 hq; omega
          rw [Nat.div_eq_of_lt hlt, add_zero]
        have hq2 : (m2 - 1) / q = m2 / q := by
          have hrew : m2 - 1 = q * (m2 / q) + (m2 % q - 1) := by omega
          conv_lhs => rw [hrew, Nat.mul_add_div hq]
          have hlt : m2 % q - 1 < q := by have := Nat.mod_lt m2 hq; omega
          rw [Nat.div_eq_of_lt hlt, add_zero]
        have hdiv_eq : m1 / q = m2 / q := by omega
        rw [← hd1, ← hd2, hdiv_eq, h1]
    have hmap : ((Ioc 0 t).filter (fun m => m % q = a % q)).image (fun m => (m - 1) / q) ⊆ range (t / q + 1) := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hx
      simp only [mem_filter, mem_Ioc] at hm
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    calc ((Ioc 0 t).filter (fun m => m % q = a % q)).card
        = (((Ioc 0 t).filter (fun m => m % q = a % q)).image (fun m => (m - 1) / q)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (range (t / q + 1)).card := card_le_card hmap
      _ = t / q + 1 := card_range _
  have h1R : (((Icc 1 t).filter (fun m => P m ∧ m % q = a % q)).card : ℝ) ≤ ((t / q : ℕ) : ℝ) + 1 := by
    exact_mod_cast hc1.trans hc2
  linarith [Nat.cast_div_le (α := ℝ) (m := t) (n := q)]

lemma card_lcm_pairs_le {u : ℕ} (hu : Squarefree u) (R : ℕ) :
    (((Ico 1 R ×ˢ Ico 1 R).filter (fun x => Nat.lcm x.1 x.2 = u)).card : ℝ) ≤
      (3 : ℝ) ^ u.primeFactors.card := by
  have hu0 : u ≠ 0 := hu.ne_zero
  have hinj : Set.InjOn (fun x : ℕ × ℕ => (x.1 / Nat.gcd x.1 x.2, x.2 / Nat.gcd x.1 x.2, Nat.gcd x.1 x.2))
      ((Ico 1 R ×ˢ Ico 1 R).filter (fun x => Nat.lcm x.1 x.2 = u) : Set (ℕ × ℕ)) := by
    intro ⟨d1, e1⟩ _ ⟨d2, e2⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨ha, hb, hg⟩
    have hd1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 e1)
    have he1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right d1 e1)
    have hd2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left d2 e2)
    have he2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right d2 e2)
    exact Prod.ext (by calc d1 = d1.gcd e1 * (d1 / d1.gcd e1) := hd1.symm
      _ = d2.gcd e2 * (d2 / d2.gcd e2) := by rw [ha, hg]
      _ = d2 := hd2) (by calc e1 = d1.gcd e1 * (e1 / d1.gcd e1) := he1.symm
      _ = d2.gcd e2 * (e2 / d2.gcd e2) := by rw [hb, hg]
      _ = e2 := he2)
  have hsub : ((Ico 1 R ×ˢ Ico 1 R).filter (fun x => Nat.lcm x.1 x.2 = u)).image
      (fun x => (x.1 / Nat.gcd x.1 x.2, x.2 / Nat.gcd x.1 x.2, Nat.gcd x.1 x.2)) ⊆ tripleFacts u := by
    intro t ht
    obtain ⟨⟨d, e⟩, hde, rfl⟩ := mem_image.mp ht
    simp only [mem_filter, mem_product, mem_Ico] at hde
    have hg_pos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e hde.1.1.1
    have hmul : (d / Nat.gcd d e) * (e / Nat.gcd d e) * Nat.gcd d e = u := by
      have h1 := Nat.gcd_mul_lcm d e
      rw [hde.2] at h1
      have hd := Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)
      have he := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
      have h2 : Nat.gcd d e * ((d / Nat.gcd d e) * (e / Nat.gcd d e) * Nat.gcd d e) = Nat.gcd d e * u := by
        calc _ = (Nat.gcd d e * (d / Nat.gcd d e)) * (Nat.gcd d e * (e / Nat.gcd d e)) := by ring
          _ = d * e := by rw [hd, he]
          _ = Nat.gcd d e * u := h1.symm
      exact Nat.eq_of_mul_eq_mul_left hg_pos h2
    simp only [tripleFacts, mem_filter, mem_product, Nat.mem_divisors]
    exact ⟨⟨⟨hmul ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _, hu0⟩,
      ⟨hmul ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _, hu0⟩,
      ⟨hmul ▸ dvd_mul_left _ _, hu0⟩⟩, hmul⟩
  have hcard : ((Ico 1 R ×ˢ Ico 1 R).filter (fun x => Nat.lcm x.1 x.2 = u)).card ≤ (tripleFacts u).card := by
    rw [← Finset.card_image_of_injOn hinj]; exact card_le_card hsub
  rw [card_tripleFacts hu] at hcard
  exact_mod_cast hcard

set_option maxHeartbeats 1200000 in
lemma L_lemma5_u (j : Fin 3) {N Y S u : ℕ}
    (hu : Squarefree u) (huA : u.Coprime T.A0)
    (hYS : Y ≤ S) (hS2 : S * S ≤ N) (hA0Y : T.A0 < Y) (huS : T.a j * u ≤ S)
    (M_E2 : ℕ → ℝ)
    (hM_E2 : ∀ a : ℕ, a.Coprime (T.a j * u) → ∀ t ∈ ({T.a j * N, 2 * T.a j * N} : Finset ℕ),
      |(((Icc 1 t).filter (fun m => e2Pred Y S m ∧ m % (T.a j * u) = a % (T.a j * u))).card : ℝ) -
        (((Icc 1 t).filter (fun m => e2Pred Y S m ∧ m.Coprime (T.a j * u))).card : ℝ) / ((T.a j * u).totient : ℝ)| ≤
        M_E2 (T.a j * u))
    (M_P_of : ℕ → ℕ → ℝ)
    (hM_P : ∀ p ∈ (Ioc Y S).filter Nat.Prime, p ∣ u → ∀ a : ℕ, a.Coprime (T.a j * (u / p)) →
      ∀ t ∈ ({T.a j * N / p, 2 * T.a j * N / p} : Finset ℕ),
      |(((Icc 1 t).filter (fun q => q.Prime ∧ q % (T.a j * (u / p)) = a % (T.a j * (u / p)))).card : ℝ) -
        (Nat.primeCounting t : ℝ) / ((T.a j * (u / p)).totient : ℝ)| ≤
        M_P_of p (T.a j * (u / p))) :
    |(((Ioc N (2 * N)).filter (fun n => e2Pred Y S (T.Lform j n) ∧ u ∣ T.Pform n)).card : ℝ) -
      (1 / ((T.a j).totient : ℝ)) *
        ∑ p ∈ (Ioc Y S).filter Nat.Prime, (piFlat (T.a j) N p : ℝ) /
          (if p ∣ u then fStarSieve (u / p) else fStarSieve u)| ≤
      (2 : ℝ) ^ u.primeFactors.card * (2 * M_E2 (T.a j * u) + 2 * (T.b j : ℝ)) +
      ∑ p ∈ ((Ioc Y S).filter Nat.Prime).filter (fun p => p ∣ u),
        (2 : ℝ) ^ (u / p).primeFactors.card * (2 * M_P_of p (T.a j * (u / p)) + 2 * ((T.b j : ℝ) + 1)) := by
  have hu0 : u ≠ 0 := hu.ne_zero
  have hu1 : 1 ≤ u := Nat.pos_of_ne_zero hu0
  have haj1 : 1 ≤ T.a j := (T.hpos j).1
  have hu_le_S : u ≤ S := (Nat.le_mul_of_pos_left u haj1).trans huS
  have hcop_aju : (T.a j).Coprime u := (T.coprime_a_of_coprime_A0 huA j).symm
  let F_t (t : ℕ × ℕ × ℕ) :=
    (Ioc N (2 * N)).filter (fun n => e2Pred Y S (T.Lform j n) ∧ t.1 ∣ T.Lform 0 n ∧ t.2.1 ∣ T.Lform 1 n ∧ t.2.2 ∣ T.Lform 2 n)
  have hdisj : Set.PairwiseDisjoint (tripleFacts u : Set (ℕ × ℕ × ℕ)) F_t := by
    intro t1 ht1 t2 ht2 hne
    rw [Function.onFun, Finset.disjoint_left]; intro n hn1 hn2
    exact hne (T.triple_unique_at_n hu huA n ht1 ht2 (mem_filter.mp hn1).2.2 (mem_filter.mp hn2).2.2)
  have hpart : (((Ioc N (2 * N)).filter (fun n => e2Pred Y S (T.Lform j n) ∧ u ∣ T.Pform n)).card : ℝ) =
      ∑ t ∈ tripleFacts u, ((F_t t).card : ℝ) := by
    rw [← Nat.cast_sum]; congr 1
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext n; simp only [mem_filter, mem_biUnion, F_t]
    rw [T.dvd_Pform_iff_unique_triple hu huA n]; tauto
  let T1 := (tripleFacts u).filter (fun t => tripleComp j t = 1)
  let Tp (p : ℕ) := (tripleFacts u).filter (fun t => tripleComp j t = p)
  let Pu := ((Ioc Y S).filter Nat.Prime).filter (fun p => p ∣ u)
  have hsplit_T : ∑ t ∈ tripleFacts u, ((F_t t).card : ℝ) =
      (∑ t ∈ T1, ((F_t t).card : ℝ)) + ∑ p ∈ Pu, ∑ t ∈ Tp p, ((F_t t).card : ℝ) := by
    have hdisj_p : Set.PairwiseDisjoint (Pu : Set ℕ) Tp := by
      intro p _ q _ hpq; rw [Function.onFun, Finset.disjoint_left]; intro t ht1 ht2
      exact hpq ((mem_filter.mp ht1).2.symm.trans (mem_filter.mp ht2).2)
    have hdisj_1p : Disjoint T1 (Pu.biUnion Tp) := by
      rw [Finset.disjoint_left]; intro t ht1 htp
      obtain ⟨p, hp, htp'⟩ := mem_biUnion.mp htp
      have h1 := (mem_filter.mp ht1).2
      have h2 := (mem_filter.mp htp').2
      have hp_pr := (mem_filter.mp (mem_filter.mp hp).1).2
      exact hp_pr.ne_one (h2.symm.trans h1)
    have hsub : T1 ∪ Pu.biUnion Tp ⊆ tripleFacts u := by
      refine union_subset (filter_subset _ _) ?_
      intro t ht; obtain ⟨p, _, htp⟩ := mem_biUnion.mp ht; exact filter_subset _ _ htp
    rw [← sum_biUnion hdisj_p, ← sum_union hdisj_1p]
    symm; refine sum_subset hsub fun t ht hnot => ?_
    have hempty : F_t t = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn
      simp only [F_t, mem_filter] at hn
      obtain ⟨p1, hp1, hp1p, hp1d, hp2p, hp2S⟩ := hn.2.1
      have huj_dvd_L : tripleComp j t ∣ T.Lform j n := by
        fin_cases j <;> dsimp [tripleComp]
        · exact hn.2.2.1
        · exact hn.2.2.2.1
        · exact hn.2.2.2.2
      have huj_dvd_u : tripleComp j t ∣ u := tripleComp_mul_rest j ht ▸ dvd_mul_right _ _
      have huj_le_S : tripleComp j t ≤ S := (Nat.le_of_dvd hu1 huj_dvd_u).trans hu_le_S
      have hmul_L : p1 * (T.Lform j n / p1) = T.Lform j n := Nat.mul_div_cancel' hp1d
      have hcop_p2 : (tripleComp j t).Coprime (T.Lform j n / p1) :=
        (hp2p.coprime_iff_not_dvd.mpr fun hd => by
          have hpos : 0 < tripleComp j t := Nat.pos_of_dvd_of_pos huj_dvd_u hu1
          have := Nat.le_of_dvd hpos hd; omega).symm
      have huj_dvd_p1 : tripleComp j t ∣ p1 := hcop_p2.dvd_of_dvd_mul_right (hmul_L.symm ▸ huj_dvd_L)
      rcases (Nat.dvd_prime hp1p).mp huj_dvd_p1 with h1 | hp1_eq
      · exact hnot (mem_union_left _ (mem_filter.mpr ⟨ht, h1⟩))
      · refine hnot (mem_union_right _ (mem_biUnion.mpr ⟨p1, ?_, mem_filter.mpr ⟨ht, hp1_eq⟩⟩))
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp1, hp1p⟩, hp1_eq ▸ huj_dvd_u⟩
    simp [hempty]
  let M1 : ℝ := (1 / ((T.a j).totient : ℝ)) *
      ∑ p ∈ ((Ioc Y S).filter Nat.Prime).filter (fun p => ¬ p ∣ u), (piFlat (T.a j) N p : ℝ) / fStarSieve u
  have hcase1 : |(∑ t ∈ T1, ((F_t t).card : ℝ)) - M1| ≤
      (2 : ℝ) ^ u.primeFactors.card * (2 * M_E2 (T.a j * u) + 2 * (T.b j : ℝ)) := by
    have hcard_T1 : T1.card = 2 ^ u.primeFactors.card := by
      have := card_tripleFacts_comp_eq j hu (one_dvd u); simpa [T1] using this
    have htot_eq : ((T.a j * u).totient : ℝ) = ((T.a j).totient : ℝ) * (u.totient : ℝ) := by
      rw [Nat.totient_mul hcop_aju, Nat.cast_mul]
    have hM1_eq : M1 = ∑ _t ∈ T1,
        (((Ioc (T.a j * N) (2 * T.a j * N)).filter (fun m => e2Pred Y S m ∧ m.Coprime (T.a j * u))).card : ℝ) /
          ((T.a j * u).totient : ℝ) := by
      rw [sum_const, nsmul_eq_mul, hcard_T1, T.card_e2_Ioc_coprime j hYS hS2 hA0Y huS hu1,
          Nat.cast_sum, htot_eq]
      dsimp [M1, fStarSieve]; rw [sum_div, mul_sum, mul_sum]
      apply sum_congr rfl; intro p _; push_cast; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
    rw [hM1_eq, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t ∈ T1, |((F_t t).card : ℝ) -
            (((Ioc (T.a j * N) (2 * T.a j * N)).filter (fun m => e2Pred Y S m ∧ m.Coprime (T.a j * u))).card : ℝ) /
              ((T.a j * u).totient : ℝ)|
        ≤ ∑ _t ∈ T1, (2 * M_E2 (T.a j * u) + 2 * (T.b j : ℝ)) := by
          apply sum_le_sum; intro t ht
          have ht_mem : t ∈ tripleFacts u := (mem_filter.mp ht).1
          have ht1 : tripleComp j t = 1 := (mem_filter.mp ht).2
          have hrest : tripleRest j t = u := by
            have := tripleComp_mul_rest j ht_mem; rw [ht1, one_mul] at this; exact this
          obtain ⟨m0, hm0_cop, hm0_bj, hm0_iff⟩ := T.exists_coprime_res_other_forms j hu huA ht_mem
          rw [hrest] at hm0_cop hm0_iff
          have hcard_eq : (F_t t).card =
              ((Ioc (T.a j * N + T.b j) (2 * T.a j * N + T.b j)).filter
                (fun m => e2Pred Y S m ∧ m % (T.a j * u) = m0 % (T.a j * u))).card := by
            refine Finset.card_bij (fun n _ => T.Lform j n) ?_ ?_ ?_
            · intro n hn
              simp only [F_t, mem_filter, mem_Ioc] at hn ⊢
              have hother : ∀ i : Fin 3, i ≠ j → tripleComp i t ∣ T.Lform i n := by
                intro i _; fin_cases i <;> dsimp [tripleComp]
                · exact hn.2.2.1
                · exact hn.2.2.2.1
                · exact hn.2.2.2.2
              exact ⟨⟨by dsimp [Lform]; nlinarith, by dsimp [Lform]; nlinarith⟩,
                hn.2.1, (hm0_iff n).mp hother⟩
            · intro n1 _ n2 _ heq; dsimp [Lform] at heq; exact Nat.eq_of_mul_eq_mul_left haj1 (by omega)
            · intro m hm
              simp only [mem_filter, mem_Ioc] at hm
              have hmod_aj : m ≡ m0 [MOD T.a j] := Nat.ModEq.of_dvd (dvd_mul_right (T.a j) u) hm.2.2
              have hmb : m ≡ T.b j [MOD T.a j] := hmod_aj.trans hm0_bj
              have hge : T.b j ≤ m := by omega
              have hdvd_aj : T.a j ∣ m - T.b j := (Nat.modEq_iff_dvd' hge).mp hmb.symm
              let n := (m - T.b j) / T.a j
              have hLn : T.Lform j n = m := by
                dsimp [Lform, n]; rw [Nat.mul_div_cancel' hdvd_aj, Nat.sub_add_cancel hge]
              refine ⟨n, ?_, hLn⟩
              simp only [F_t, mem_filter, mem_Ioc]
              have hother := (hm0_iff n).mpr (hLn.symm ▸ hm.2.2)
              have hd_all : t.1 ∣ T.Lform 0 n ∧ t.2.1 ∣ T.Lform 1 n ∧ t.2.2 ∣ T.Lform 2 n := by
                fin_cases j
                · exact ⟨by simp only [tripleComp] at ht1; rw [ht1]; exact one_dvd _, hother 1 (by decide), hother 2 (by decide)⟩
                · exact ⟨hother 0 (by decide), by simp only [tripleComp] at ht1; rw [ht1]; exact one_dvd _, hother 2 (by decide)⟩
                · exact ⟨hother 0 (by decide), hother 1 (by decide), by simp only [tripleComp] at ht1; rw [ht1]; exact one_dvd _⟩
              exact ⟨⟨by dsimp [Lform] at hLn; nlinarith, by dsimp [Lform] at hLn; nlinarith⟩, hLn.symm ▸ hm.2.1, hd_all⟩
          rw [hcard_eq]
          let mainF (t : ℕ) : ℝ :=
            (((Icc 1 t).filter (fun m => e2Pred Y S m ∧ m.Coprime (T.a j * u))).card : ℝ) / ((T.a j * u).totient : ℝ)
          have hmain_sub : mainF (2 * T.a j * N) - mainF (T.a j * N) =
              (((Ioc (T.a j * N) (2 * T.a j * N)).filter (fun m => e2Pred Y S m ∧ m.Coprime (T.a j * u))).card : ℝ) /
                ((T.a j * u).totient : ℝ) := by
            dsimp [mainF]; rw [← sub_div]; congr 1
            have hsp : Icc 1 (2 * T.a j * N) = Icc 1 (T.a j * N) ∪ Ioc (T.a j * N) (2 * T.a j * N) := by
              have hleN : T.a j * N ≤ 2 * T.a j * N := by nlinarith
              ext x; simp only [mem_Icc, mem_Ioc, mem_union]; omega
            have hdj : Disjoint (Icc 1 (T.a j * N)) (Ioc (T.a j * N) (2 * T.a j * N)) := by
              rw [disjoint_left]; intro x h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
            have hc := card_union_of_disjoint (hdj.mono (filter_subset (fun m => e2Pred Y S m ∧ m.Coprime (T.a j * u)) _) (filter_subset (fun m => e2Pred Y S m ∧ m.Coprime (T.a j * u)) _))
            rw [← filter_union, ← hsp] at hc
            have hcR : (((Icc 1 (2 * T.a j * N)).filter (fun m => e2Pred Y S m ∧ m.Coprime (T.a j * u))).card : ℝ) =
                (((Icc 1 (T.a j * N)).filter (fun m => e2Pred Y S m ∧ m.Coprime (T.a j * u))).card : ℝ) +
                (((Ioc (T.a j * N) (2 * T.a j * N)).filter (fun m => e2Pred Y S m ∧ m.Coprime (T.a j * u))).card : ℝ) := by
              exact_mod_cast hc
            rw [hcR, add_sub_cancel_left]
          rw [← hmain_sub]
          exact bv_count_Ioc_gen_bound (T.a j * N) (2 * T.a j * N) (T.a j * N + T.b j) (2 * T.a j * N + T.b j)
            (e2Pred Y S) (T.a j * u) m0 mainF (M_E2 (T.a j * u)) (T.b j : ℝ)
            (by nlinarith) (by nlinarith) (by nlinarith) (by simp) (by simp)
            (hM_E2 m0 hm0_cop (T.a j * N) (by simp))
            (hM_E2 m0 hm0_cop (2 * T.a j * N) (by simp))
      _ = (2 : ℝ) ^ u.primeFactors.card * (2 * M_E2 (T.a j * u) + 2 * (T.b j : ℝ)) := by
          rw [sum_const, nsmul_eq_mul, hcard_T1]; push_cast; rfl
  have hcase2 : ∀ p ∈ Pu,
      |(∑ t ∈ Tp p, ((F_t t).card : ℝ)) -
        (1 / ((T.a j).totient : ℝ)) * ((piFlat (T.a j) N p : ℝ) / fStarSieve (u / p))| ≤
      (2 : ℝ) ^ (u / p).primeFactors.card * (2 * M_P_of p (T.a j * (u / p)) + 2 * ((T.b j : ℝ) + 1)) := by
    intro p hp
    simp only [Pu, mem_filter, mem_Ioc] at hp
    have hpY : Y < p := hp.1.1.1
    have hpS : p ≤ S := hp.1.1.2
    have hpp : p.Prime := hp.1.2
    have hpu : p ∣ u := hp.2
    let u' := u / p
    have hcard_Tp : (Tp p).card = 2 ^ u'.primeFactors.card := card_tripleFacts_comp_eq j hu hpu
    have hcop_aju' : (T.a j).Coprime u' := hcop_aju.coprime_dvd_right (Nat.div_dvd_of_dvd hpu)
    have htot_eq : ((T.a j * u').totient : ℝ) = ((T.a j).totient : ℝ) * (u'.totient : ℝ) := by
      rw [Nat.totient_mul hcop_aju', Nat.cast_mul]
    have hM2_eq : (1 / ((T.a j).totient : ℝ)) * ((piFlat (T.a j) N p : ℝ) / fStarSieve u') =
        ∑ _t ∈ Tp p, (piFlat (T.a j) N p : ℝ) / ((T.a j * u').totient : ℝ) := by
      rw [sum_const, nsmul_eq_mul, hcard_Tp, htot_eq]
      dsimp [fStarSieve]; push_cast; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
    rw [hM2_eq, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t ∈ Tp p, |((F_t t).card : ℝ) - (piFlat (T.a j) N p : ℝ) / ((T.a j * u').totient : ℝ)|
        ≤ ∑ _t ∈ Tp p, (2 * M_P_of p (T.a j * u') + 2 * ((T.b j : ℝ) + 1)) := by
          apply sum_le_sum; intro t ht
          have ht_mem : t ∈ tripleFacts u := (mem_filter.mp ht).1
          have htp : tripleComp j t = p := (mem_filter.mp ht).2
          have hrest : tripleRest j t = u' := by
            have h1 := tripleComp_mul_rest j ht_mem
            rw [htp] at h1
            exact Nat.eq_of_mul_eq_mul_left hpp.pos (h1.trans (Nat.mul_div_cancel' hpu).symm)
          obtain ⟨m0, hm0_cop, hm0_bj, hm0_iff⟩ := T.exists_coprime_res_other_forms j hu huA ht_mem
          rw [hrest] at hm0_cop hm0_iff
          have hp_not_u' : ¬ p ∣ u' := fun hd => hpp.not_isUnit (hu p ⟨u' / p, by
            have h1 : p * u' = u := Nat.mul_div_cancel' hpu
            have h2 : p * (u' / p) = u' := Nat.mul_div_cancel' hd
            calc u = p * u' := h1.symm
              _ = p * (p * (u' / p)) := by rw [h2]
              _ = p * p * (u' / p) := by ring⟩)
          have hp_not_aj : ¬ p ∣ T.a j := fun hd => by
            have hmem : p ∈ (T.a j).primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hd, by omega⟩
            rw [T.hpf j 0] at hmem
            have hle := Nat.le_of_dvd T.A0_pos (Nat.dvd_of_mem_primeFactors hmem)
            omega
          have hcop_p_q : p.Coprime (T.a j * u') :=
            (hpp.coprime_iff_not_dvd.mpr hp_not_aj).mul_right (hpp.coprime_iff_not_dvd.mpr hp_not_u')
          have hq_pos : 0 < T.a j * u' := Nat.mul_pos haj1 (Nat.div_pos (Nat.le_of_dvd hu1 hpu) hpp.pos)
          have : NeZero (T.a j * u') := ⟨hq_pos.ne'⟩
          let up : (ZMod (T.a j * u'))ˣ := ZMod.unitOfCoprime p hcop_p_q
          let a2 : ℕ := (((up⁻¹ : (ZMod (T.a j * u'))ˣ) : ZMod (T.a j * u')) * (m0 : ZMod (T.a j * u'))).val
          have ha2_mul : p * a2 ≡ m0 [MOD T.a j * u'] := by
            rw [← ZMod.natCast_eq_natCast_iff]
            push_cast; dsimp [a2]; rw [ZMod.natCast_zmod_val]
            have hp_eq : (p : ZMod (T.a j * u')) = (up : ZMod (T.a j * u')) := (ZMod.coe_unitOfCoprime p hcop_p_q).symm
            rw [← mul_assoc, hp_eq, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
          have ha2_cop : a2.Coprime (T.a j * u') := by
            refine Nat.coprime_of_dvd fun r hr hra hrq => ?_
            have hrm0 : r ∣ m0 := (Nat.ModEq.dvd_iff (ha2_mul.of_dvd hrq) dvd_rfl).mp (hra.trans (dvd_mul_left a2 p))
            exact coprime_not_dvd_both hm0_cop hr hrm0 hrq
          have hcard_eq : (F_t t).card =
              ((Ioc ((T.a j * N + T.b j) / p) ((2 * T.a j * N + T.b j) / p)).filter
                (fun p2 => p2.Prime ∧ p2 % (T.a j * u') = a2 % (T.a j * u'))).card := by
            refine Finset.card_bij (fun n _ => T.Lform j n / p) ?_ ?_ ?_
            · intro n hn
              simp only [F_t, mem_filter, mem_Ioc] at hn ⊢
              obtain ⟨p1, hp1, hp1p, hp1d, hp2p, hp2S⟩ := hn.2.1
              have hp_dvd_L : p ∣ T.Lform j n := by
                fin_cases j <;> dsimp [tripleComp] at htp <;> rw [← htp]
                · exact hn.2.2.1
                · exact hn.2.2.2.1
                · exact hn.2.2.2.2
              have hpeq : p = p1 := e2Pred_unique_p1 hp1 hp1p hp1d hp2p hp2S (mem_Ioc.mpr hp.1.1) hpp hp_dvd_L
              subst hpeq
              have hmul_L : p * (T.Lform j n / p) = T.Lform j n := Nat.mul_div_cancel' hp1d
              have hlo : (T.a j * N + T.b j) / p < T.Lform j n / p := by
                have h1 := Nat.mul_div_le (T.a j * N + T.b j) p
                have hLgt : T.a j * N + T.b j < T.Lform j n := by dsimp [Lform]; nlinarith [hn.1.1]
                nlinarith
              have hhi : T.Lform j n / p ≤ (2 * T.a j * N + T.b j) / p :=
                Nat.div_le_div_right (by dsimp [Lform]; nlinarith [hn.1.2])
              have hother : ∀ i : Fin 3, i ≠ j → tripleComp i t ∣ T.Lform i n := by
                intro i _; fin_cases i <;> dsimp [tripleComp]
                · exact hn.2.2.1
                · exact hn.2.2.2.1
                · exact hn.2.2.2.2
              have hmod_L : T.Lform j n ≡ m0 [MOD T.a j * u'] := (hm0_iff n).mp hother
              have hmod_p2 : T.Lform j n / p ≡ a2 [MOD T.a j * u'] :=
                Nat.ModEq.cancel_left_of_coprime hcop_p_q.symm (by rw [hmul_L]; exact hmod_L.trans ha2_mul.symm)
              exact ⟨⟨hlo, hhi⟩, hp2p, hmod_p2⟩
            · intro n1 hn1 n2 hn2 heq
              have hp1 : p ∣ T.Lform j n1 := by
                have h := (mem_filter.mp hn1).2.2
                fin_cases j <;> dsimp [tripleComp] at htp <;> rw [← htp] <;> [exact h.1; exact h.2.1; exact h.2.2]
              have hp2 : p ∣ T.Lform j n2 := by
                have h := (mem_filter.mp hn2).2.2
                fin_cases j <;> dsimp [tripleComp] at htp <;> rw [← htp] <;> [exact h.1; exact h.2.1; exact h.2.2]
              have hL : T.Lform j n1 = T.Lform j n2 := by
                rw [← Nat.mul_div_cancel' hp1, ← Nat.mul_div_cancel' hp2, heq]
              dsimp [Lform] at hL; exact Nat.eq_of_mul_eq_mul_left haj1 (by omega)
            · intro p2 hp2
              simp only [mem_filter, mem_Ioc] at hp2
              have hlo_m : T.a j * N + T.b j < p * p2 := by
                have h1 := Nat.lt_div_mul_add (a := T.a j * N + T.b j) hpp.pos
                nlinarith [hp2.1.1]
              have hhi_m : p * p2 ≤ 2 * T.a j * N + T.b j := by
                have h1 := Nat.mul_div_le (2 * T.a j * N + T.b j) p
                nlinarith [hp2.1.2]
              have hmod_m : p * p2 ≡ m0 [MOD T.a j * u'] := (Nat.ModEq.mul_left p hp2.2.2).trans ha2_mul
              have hmb : p * p2 ≡ T.b j [MOD T.a j] :=
                (Nat.ModEq.of_dvd (dvd_mul_right (T.a j) u') hmod_m).trans hm0_bj
              have hge : T.b j ≤ p * p2 := by omega
              have hdvd_aj : T.a j ∣ p * p2 - T.b j := (Nat.modEq_iff_dvd' hge).mp hmb.symm
              let n := (p * p2 - T.b j) / T.a j
              have hLn : T.Lform j n = p * p2 := by
                dsimp [Lform, n]; rw [Nat.mul_div_cancel' hdvd_aj, Nat.sub_add_cancel hge]
              have hp2S : S < p2 := by
                have h1 : p * S ≤ T.a j * N := by
                  calc p * S ≤ S * S := Nat.mul_le_mul_right S hpS
                    _ ≤ N := hS2
                    _ ≤ T.a j * N := Nat.le_mul_of_pos_left N haj1
                nlinarith
              refine ⟨n, ?_, by rw [hLn, Nat.mul_div_cancel_left p2 hpp.pos]⟩
              simp only [F_t, mem_filter, mem_Ioc]
              have hother := (hm0_iff n).mpr (hLn.symm ▸ hmod_m)
              have hd_all : t.1 ∣ T.Lform 0 n ∧ t.2.1 ∣ T.Lform 1 n ∧ t.2.2 ∣ T.Lform 2 n := by
                fin_cases j
                · exact ⟨by simp only [tripleComp] at htp; change T.Lform 0 n = p * p2 at hLn; rw [htp, hLn]; exact dvd_mul_right p p2, hother 1 (by decide), hother 2 (by decide)⟩
                · exact ⟨hother 0 (by decide), by simp only [tripleComp] at htp; change T.Lform 1 n = p * p2 at hLn; rw [htp, hLn]; exact dvd_mul_right p p2, hother 2 (by decide)⟩
                · exact ⟨hother 0 (by decide), hother 1 (by decide), by simp only [tripleComp] at htp; change T.Lform 2 n = p * p2 at hLn; rw [htp, hLn]; exact dvd_mul_right p p2⟩
              refine ⟨⟨by dsimp [Lform] at hLn; nlinarith, by dsimp [Lform] at hLn; nlinarith⟩,
                ⟨p, mem_Ioc.mpr hp.1.1, hpp, hLn ▸ dvd_mul_right p p2,
                  by rw [hLn, Nat.mul_div_cancel_left p2 hpp.pos]; exact hp2.2.1,
                  by rw [hLn, Nat.mul_div_cancel_left p2 hpp.pos]; exact hp2S⟩, hd_all⟩
          rw [hcard_eq]
          let mainP (x : ℕ) : ℝ := (Nat.primeCounting x : ℝ) / ((T.a j * u').totient : ℝ)
          have hle_div : T.a j * N / p ≤ 2 * T.a j * N / p := Nat.div_le_div_right (by nlinarith)
          have hmain_sub : mainP (2 * T.a j * N / p) - mainP (T.a j * N / p) =
              (piFlat (T.a j) N p : ℝ) / ((T.a j * u').totient : ℝ) := by
            dsimp [mainP, piFlat]; rw [← sub_div, Nat.cast_sub (Nat.monotone_primeCounting hle_div)]
          have hshift_div : ∀ M : ℕ, (M + T.b j) / p - M / p ≤ T.b j + 1 := by
            intro M
            have h1 : (M + T.b j) / p ≤ M / p + T.b j / p + 1 := by
              have hlt1 := Nat.lt_div_mul_add (a := M) hpp.pos
              have hlt2 := Nat.lt_div_mul_add (a := T.b j) hpp.pos
              have hle3 := Nat.mul_div_le (M + T.b j) p
              nlinarith
            have h2 : T.b j / p ≤ T.b j := Nat.div_le_self _ _
            omega
          rw [← hmain_sub]
          exact bv_count_Ioc_gen_bound (T.a j * N / p) (2 * T.a j * N / p)
            ((T.a j * N + T.b j) / p) ((2 * T.a j * N + T.b j) / p)
            Nat.Prime (T.a j * u') a2 mainP (M_P_of p (T.a j * u')) ((T.b j : ℝ) + 1)
            hle_div (Nat.div_le_div_right (by omega)) (Nat.div_le_div_right (by omega))
            (by exact_mod_cast hshift_div (T.a j * N))
            (by exact_mod_cast hshift_div (2 * T.a j * N))
            (hM_P p (mem_filter.mpr ⟨mem_Ioc.mpr hp.1.1, hpp⟩) hpu a2 ha2_cop (T.a j * N / p) (by simp))
            (hM_P p (mem_filter.mpr ⟨mem_Ioc.mpr hp.1.1, hpp⟩) hpu a2 ha2_cop (2 * T.a j * N / p) (by simp))
      _ = (2 : ℝ) ^ u'.primeFactors.card * (2 * M_P_of p (T.a j * u') + 2 * ((T.b j : ℝ) + 1)) := by
          rw [sum_const, nsmul_eq_mul, hcard_Tp]; push_cast; rfl
  have hmain_split : (1 / ((T.a j).totient : ℝ)) *
        ∑ p ∈ (Ioc Y S).filter Nat.Prime, (piFlat (T.a j) N p : ℝ) /
          (if p ∣ u then fStarSieve (u / p) else fStarSieve u) =
      M1 + ∑ p ∈ Pu, (1 / ((T.a j).totient : ℝ)) * ((piFlat (T.a j) N p : ℝ) / fStarSieve (u / p)) := by
    have hsp := (Finset.sum_filter_add_sum_filter_not ((Ioc Y S).filter Nat.Prime) (fun p => p ∣ u)
      (fun p => (piFlat (T.a j) N p : ℝ) / (if p ∣ u then fStarSieve (u / p) else fStarSieve u))).symm
    rw [hsp, mul_add, add_comm]
    congr 1
    · dsimp [M1]; congr 1; apply sum_congr rfl; intro p hp; simp [(mem_filter.mp hp).2]
    · rw [mul_sum]; apply sum_congr rfl; intro p hp; simp [(mem_filter.mp hp).2]
  rw [hpart, hsplit_T, hmain_split]
  have hdiff : ((∑ t ∈ T1, ((F_t t).card : ℝ)) + ∑ p ∈ Pu, ∑ t ∈ Tp p, ((F_t t).card : ℝ)) -
      (M1 + ∑ p ∈ Pu, (1 / ((T.a j).totient : ℝ)) * ((piFlat (T.a j) N p : ℝ) / fStarSieve (u / p))) =
      ((∑ t ∈ T1, ((F_t t).card : ℝ)) - M1) +
      ∑ p ∈ Pu, ((∑ t ∈ Tp p, ((F_t t).card : ℝ)) -
        (1 / ((T.a j).totient : ℝ)) * ((piFlat (T.a j) N p : ℝ) / fStarSieve (u / p))) := by
    rw [sum_sub_distrib]; ring
  rw [hdiff]
  exact (abs_add_le _ _).trans (add_le_add hcase1 ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hcase2)))

lemma omega_bv_scaled (H aj U Q : ℕ) (haj : 1 ≤ aj) (hU : 1 ≤ U) (hUQ : aj * U ≤ Q)
    (X Btriv Esum : ℝ) (hX : 0 ≤ X) (hB : 0 ≤ Btriv) (hE : 0 ≤ Esum)
    (M : ℕ → ℝ) (hM_nn : ∀ q ∈ Icc 1 Q, 0 ≤ M q)
    (hM_triv : ∀ q ∈ Icc 1 Q, M q ≤ Btriv * X / (q.totient : ℝ))
    (hM_sum : ∑ q ∈ Icc 1 Q, M q ≤ Esum) :
    ∑ u ∈ Icc 1 U, (if Squarefree u ∧ u.Coprime aj then (H : ℝ) ^ u.primeFactors.card * M (aj * u) else 0) ≤
      Real.sqrt (Btriv * X * (1 + Real.log (U : ℝ)) ^ (2 * H * H)) * Real.sqrt Esum := by
  let Mu (u : ℕ) : ℝ := if u.Coprime aj ∧ u ∈ Icc 1 U then M (aj * u) else 0
  have hMu_nn : ∀ u ∈ Icc 1 U, 0 ≤ Mu u := fun u hu => by
    dsimp [Mu]; split_ifs with h
    · exact hM_nn (aj * u) (mem_Icc.mpr ⟨Nat.mul_pos haj (mem_Icc.mp hu).1, (Nat.mul_le_mul_left aj (mem_Icc.mp hu).2).trans hUQ⟩)
    · exact le_rfl
  have hMu_triv : ∀ u ∈ Icc 1 U, Mu u ≤ Btriv * X / (u.totient : ℝ) := fun u hu => by
    dsimp [Mu]; split_ifs with h
    · have hq_mem : aj * u ∈ Icc 1 Q := mem_Icc.mpr ⟨Nat.mul_pos haj (mem_Icc.mp hu).1, (Nat.mul_le_mul_left aj (mem_Icc.mp hu).2).trans hUQ⟩
      have htot_ge : (u.totient : ℝ) ≤ ((aj * u).totient : ℝ) := by
        rw [Nat.totient_mul h.1.symm, Nat.cast_mul]
        have h1 : (1 : ℝ) ≤ aj.totient := by exact_mod_cast Nat.totient_pos.mpr haj
        nlinarith [Nat.cast_nonneg (α := ℝ) u.totient]
      exact (hM_triv (aj * u) hq_mem).trans (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hu).1) htot_ge)
    · positivity
  have hMu_sum : ∑ u ∈ Icc 1 U, Mu u ≤ Esum := by
    have hle1 : ∑ u ∈ Icc 1 U, Mu u ≤ ∑ u ∈ Icc 1 U, M (aj * u) := by
      apply sum_le_sum; intro u hu; dsimp [Mu]; split_ifs
      · exact le_rfl
      · exact hM_nn (aj * u) (mem_Icc.mpr ⟨Nat.mul_pos haj (mem_Icc.mp hu).1, (Nat.mul_le_mul_left aj (mem_Icc.mp hu).2).trans hUQ⟩)
    have hinj : Set.InjOn (fun u => aj * u) (Icc 1 U : Set ℕ) := fun a _ b _ h => Nat.eq_of_mul_eq_mul_left haj h
    have hsub : (Icc 1 U).image (fun u => aj * u) ⊆ Icc 1 Q := by
      intro q hq; obtain ⟨u, hu, rfl⟩ := mem_image.mp hq; simp only [mem_Icc] at hu ⊢
      exact ⟨Nat.mul_pos haj hu.1, (Nat.mul_le_mul_left aj hu.2).trans hUQ⟩
    calc ∑ u ∈ Icc 1 U, Mu u ≤ ∑ u ∈ Icc 1 U, M (aj * u) := hle1
      _ = ∑ q ∈ (Icc 1 U).image (fun u => aj * u), M q := (Finset.sum_image hinj).symm
      _ ≤ ∑ q ∈ Icc 1 Q, M q := sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ => hM_nn q hq)
      _ ≤ Esum := hM_sum
  have heq : ∑ u ∈ Icc 1 U, (if Squarefree u ∧ u.Coprime aj then (H : ℝ) ^ u.primeFactors.card * M (aj * u) else 0) =
      ∑ u ∈ Icc 1 U, (if Squarefree u then (H : ℝ) ^ u.primeFactors.card * Mu u else 0) := by
    apply sum_congr rfl; intro u hu
    dsimp [Mu]; by_cases hsf : Squarefree u <;> by_cases hc : u.Coprime aj <;> simp [hsf, hc, hu]
  rw [heq]
  exact cauchy_schwarz_omega_bv H U hU X Btriv Esum hX hB hE Mu hMu_nn hMu_triv hMu_sum

set_option maxHeartbeats 1200000 in
theorem S1_reduction (hBV : H1_200) (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) (j : Fin 3) :
    ∃ C_R > (0 : ℝ), ∃ N0 : ℕ, ∃ K > (0 : ℝ), ∀ N R Y S : ℕ,
      N0 ≤ N → 2 ≤ R → T.A0 < Y → Y ≤ S → S * S ≤ N →
      ((2 * T.a j * N : ℕ) : ℝ) ^ ((1 : ℝ) / 1000) ≤ (Y : ℝ) →
      (R : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (N : ℝ)) ^ C_R →
      (T.a j * (R * R) : ℕ) ≤ S →
      |T.S1Sum j R N Y S -
        (1 / ((T.a j).totient : ℝ)) *
          ∑ p ∈ (Ioc Y S).filter Nat.Prime, (piFlat (T.a j) N p : ℝ) * TpWeight T.A0 R p| ≤
        K * (N : ℝ) := by
  obtain ⟨C_P, hCP, K_P, hKP, hPrimeBV_raw⟩ := hBV.1
  obtain ⟨C_E, hCE, K_E, hKE, hE2BV_raw⟩ := hBV.2
  have hPrimeBV : ∀ X : ℕ, 16 ≤ X →
      let Q := ⌊(X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log X) ^ C_P⌋₊
      ∃ M : ℕ → ℝ,
        (∀ q ∈ Finset.Icc 1 Q, ∀ a : ℕ, a.Coprime q → ∀ t ≤ X,
          |(((Finset.Icc 1 t).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ)
            - (Nat.primeCounting t : ℝ) / (q.totient : ℝ)| ≤ M q) ∧
        ∑ q ∈ Finset.Icc 1 Q, M q ≤ K_P * (X : ℝ) / (Real.log X) ^ (200 : ℝ) := fun X hX => by
    obtain ⟨M, hM1, hM2⟩ := hPrimeBV_raw X hX
    exact ⟨M, fun q hq a ha t ht => by convert hM1 q hq a ha t ht, hM2⟩
  have hE2BV : ∀ X Y S : ℕ, 16 ≤ X →
      (X : ℝ) ^ ((1 : ℝ) / 1000) ≤ (Y : ℝ) → Y ≤ S → S * S ≤ X →
      let e2 := fun n => ∃ p₁ ∈ Finset.Ioc Y S, p₁.Prime ∧ p₁ ∣ n ∧ (n / p₁).Prime ∧ S < n / p₁
      let Q := min S ⌊(X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log X) ^ C_E⌋₊
      ∃ M : ℕ → ℝ,
        (∀ q ∈ Finset.Icc 1 Q, ∀ a : ℕ, a.Coprime q → ∀ t ≤ X,
          |(((Finset.Icc 1 t).filter (fun n => e2 n ∧ n % q = a % q)).card : ℝ)
            - (((Finset.Icc 1 t).filter (fun n => e2 n ∧ n.Coprime q)).card : ℝ) / (q.totient : ℝ)| ≤ M q) ∧
        ∑ q ∈ Finset.Icc 1 Q, M q ≤ K_E * (X : ℝ) / (Real.log X) ^ (200 : ℝ) := fun X Y S hX hY hYS hS2 => by
    obtain ⟨M, hM1, hM2⟩ := hE2BV_raw X Y S hX hY hYS hS2
    exact ⟨M, fun q hq a ha t ht => by convert hM1 q hq a ha t ht, hM2⟩
  obtain ⟨C_lam, hC_lam, hlam_bd⟩ := lamWeight_bound hH2 T.A0_pos T.six_dvd_A0
  let C_R : ℝ := max C_P C_E + 40
  have hCR_pos : 0 < C_R := by positivity
  have haj1 : 1 ≤ T.a j := (T.hpos j).1
  have haj_pos : (0 : ℝ) < (T.a j : ℝ) := by exact_mod_cast haj1
  let L0 : ℝ := 2 * (T.a j : ℝ) * (2 : ℝ) ^ (max C_P C_E) + 16
  let N0 : ℕ := max (max 256 (4 * (T.a j) ^ 2)) (Nat.ceil (Real.exp L0) + 1)
  have hL0_pos : 0 < L0 := by positivity
  have hlog_dom : ∀ x : ℝ, 4 ≤ x → (1 + x) ^ 45 / x ^ 100 ≤ 1 := by
    intro x hx
    rw [div_le_one (pow_pos (by linarith) 100)]
    have h1 : 1 + x ≤ 2 * x := by linarith
    have h2 : (1 + x) ^ 45 ≤ (2 * x) ^ 45 := pow_le_pow_left₀ (by linarith) h1 45
    have h3 : (2 : ℝ) ^ 45 ≤ x ^ 55 := by
      have : (2 : ℝ) ^ 45 ≤ (4 : ℝ) ^ 55 := by norm_num
      exact this.trans (pow_le_pow_left₀ (by norm_num) hx 55)
    have h4 : (2 * x) ^ 45 = (2 : ℝ) ^ 45 * x ^ 45 := mul_pow 2 x 45
    have h5 : x ^ 100 = x ^ 55 * x ^ 45 := by ring
    nlinarith [pow_pos (by linarith : 0 < x) 45]
  have hsq_dom : ∀ x : ℝ, 16 ≤ x → (1 + Real.log x) ^ 20 ≤ (41 : ℝ) ^ 20 * x ^ ((1 : ℝ) / 2) := by
    intro x hx
    have hx_pos : 0 < x := by linarith
    have h1 : Real.log x ≤ 40 * x ^ ((1 : ℝ) / 40) := by
      have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 40))
      rw [Real.log_rpow hx_pos] at hle; linarith
    have h2 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 40) := Real.one_le_rpow (by linarith) (by norm_num)
    have h3 : (1 + Real.log x) ^ 20 ≤ (41 * x ^ ((1 : ℝ) / 40)) ^ 20 :=
      pow_le_pow_left₀ (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)]) (by linarith) 20
    have h4 : (41 * x ^ ((1 : ℝ) / 40)) ^ 20 = (41 : ℝ) ^ 20 * x ^ ((1 : ℝ) / 2) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 40)) 20, ← Real.rpow_mul hx_pos.le]; norm_num
    linarith
  let KE2_tot : ℝ := 4 * C_lam ^ 2 * Real.sqrt (4 * (T.a j : ℝ) * K_E * (2 * (T.a j : ℝ))) * (2 : ℝ) ^ 45
  let KP_tot : ℝ := 24 * C_lam ^ 2 * Real.sqrt (4 * (T.a j : ℝ) * K_P * (2 * (T.a j : ℝ))) * (4 : ℝ) ^ 100
  let Ksh_tot : ℝ := 16 * C_lam ^ 2 * ((T.b j : ℝ) + 1) * (41 : ℝ) ^ 20
  refine ⟨C_R, hCR_pos, N0, KE2_tot + KP_tot + Ksh_tot + 1, by positivity, fun N R Y S hN hR hA0Y hYS hS2 hY_lb hR_ub hRS => ?_⟩
  have hN256 : 256 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_aj : 4 * (T.a j) ^ 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_exp : Real.exp L0 ≤ (N : ℝ) := by
    have h1 : Nat.ceil (Real.exp L0) ≤ N := le_trans (le_trans (by omega) (le_max_right _ _)) hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hlogN_ge : L0 ≤ Real.log (N : ℝ) := by
    have := Real.log_le_log (Real.exp_pos L0) hN_exp
    rwa [Real.log_exp] at this
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogN_ge16 : 16 ≤ Real.log (N : ℝ) := by linarith [show (0 : ℝ) ≤ 2 * (T.a j : ℝ) * (2 : ℝ) ^ (max C_P C_E) by positivity]
  have hR_le_N : (R : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ C_R := Real.one_le_rpow (by linarith) hCR_pos.le
    exact hR_ub.trans (div_le_self (by positivity) h1)
  have hR2_le_sqrtN : (R : ℝ) ^ 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    calc (R : ℝ) ^ 2 ≤ ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le_N 2
      _ = (N : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
  have hR_le_N_nat : R ≤ N := by
    have h1 : (R : ℝ) ≤ (N : ℝ) := hR_le_N.trans (by
      calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _)
    exact_mod_cast h1
  let XE : ℕ := 2 * T.a j * N
  have hXE16 : 16 ≤ XE := by dsimp [XE]; nlinarith
  have hXE_pos : (0 : ℝ) < XE := by exact_mod_cast (by omega : 0 < XE)
  have hXE_le_N2 : (XE : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h2a : 2 * T.a j ≤ N := by nlinarith
    have : 2 * T.a j * N ≤ N * N := Nat.mul_le_mul_right N h2a
    exact_mod_cast (by simpa [XE, sq] using this)
  have hlogXE_le : Real.log (XE : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h1 := Real.log_le_log hXE_pos hXE_le_N2
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hlogXE_ge : Real.log (N : ℝ) ≤ Real.log (XE : ℝ) :=
    Real.log_le_log hN_pos (by exact_mod_cast (by dsimp [XE]; nlinarith : N ≤ XE))
  obtain ⟨M_E2_raw, hME2_bd, hME2_sum⟩ := hE2BV XE Y S hXE16 hY_lb hYS (hS2.trans (by dsimp [XE]; nlinarith))
  let QE : ℕ := min S ⌊(XE : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (XE : ℝ)) ^ C_E⌋₊
  let M_E2 (q : ℕ) : ℝ := min (M_E2_raw q) (2 * (XE : ℝ) / (q.totient : ℝ))
  have hQE_cov : T.a j * (R * R) ≤ QE := by
    refine le_min hRS ?_
    refine Nat.le_floor ?_
    have hlogXE_pos : 0 < Real.log (XE : ℝ) := by linarith
    have hpowE : (Real.log (XE : ℝ)) ^ C_E ≤ (2 : ℝ) ^ C_E * (Real.log (N : ℝ)) ^ C_E := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow hlogXE_pos.le hlogXE_le hCE.le
    have h2CE : (2 : ℝ) ^ C_E ≤ (2 : ℝ) ^ (max C_P C_E) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_right _ _)
    have hlogR_big : (T.a j : ℝ) * (2 : ℝ) ^ C_E ≤ (Real.log (N : ℝ)) ^ (2 * C_R - C_E) := by
      have h1 : (T.a j : ℝ) * (2 : ℝ) ^ C_E ≤ Real.log (N : ℝ) := by nlinarith [hlogN_ge, h2CE]
      have h2 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * C_R - C_E) := by
        calc Real.log (N : ℝ) = (Real.log (N : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (Real.log (N : ℝ)) ^ (2 * C_R - C_E) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [C_R]; linarith [le_max_right C_P C_E])
      exact h1.trans h2
    have hR2_bd : ((T.a j * (R * R) : ℕ) : ℝ) ≤ (T.a j : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (N : ℝ)) ^ (2 * C_R) := by
      push_cast
      have hsq : (R : ℝ) * (R : ℝ) ≤ ((N : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (N : ℝ)) ^ C_R) ^ 2 := by
        rw [← sq]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hR_ub 2
      have hrhs : ((N : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (N : ℝ)) ^ C_R) ^ 2 =
          (N : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (N : ℝ)) ^ (2 * C_R) := by
        rw [div_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hN_pos.le,
            ← Real.rpow_natCast ((Real.log (N : ℝ)) ^ C_R) 2, ← Real.rpow_mul (by linarith)]
        ring_nf
      rw [hrhs] at hsq
      calc (T.a j : ℝ) * ((R : ℝ) * (R : ℝ)) ≤ (T.a j : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (N : ℝ)) ^ (2 * C_R)) :=
            mul_le_mul_of_nonneg_left hsq haj_pos.le
        _ = _ := by ring
    have hXE_sq : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (XE : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow hN_pos.le (by exact_mod_cast (by dsimp [XE]; nlinarith : N ≤ XE)) (by norm_num)
    refine hR2_bd.trans ?_
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos hlogXE_pos _)]
    have hsplit_pow : (Real.log (N : ℝ)) ^ (2 * C_R) = (Real.log (N : ℝ)) ^ C_E * (Real.log (N : ℝ)) ^ (2 * C_R - C_E) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    calc (T.a j : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (XE : ℝ)) ^ C_E
        ≤ (T.a j : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) * ((2 : ℝ) ^ C_E * (Real.log (N : ℝ)) ^ C_E) :=
          mul_le_mul_of_nonneg_left hpowE (by positivity)
      _ = ((T.a j : ℝ) * (2 : ℝ) ^ C_E) * (Real.log (N : ℝ)) ^ C_E * (N : ℝ) ^ ((1 : ℝ) / 2) := by ring
      _ ≤ (Real.log (N : ℝ)) ^ (2 * C_R - C_E) * (Real.log (N : ℝ)) ^ C_E * (XE : ℝ) ^ ((1 : ℝ) / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hlogR_big (by positivity)) hXE_sq (by positivity) (by positivity)
      _ = (XE : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (N : ℝ)) ^ (2 * C_R) := by rw [hsplit_pow]; ring
  have hME2_nn : ∀ q ∈ Icc 1 QE, 0 ≤ M_E2 q := fun q hq => by
    have hraw_nn : 0 ≤ M_E2_raw q := by
      have := hME2_bd q hq 1 (Nat.coprime_one_left q) 0 (Nat.zero_le _)
      exact (abs_nonneg _).trans this
    exact le_min hraw_nn (by positivity)
  have hME2_triv : ∀ q ∈ Icc 1 QE, M_E2 q ≤ 2 * (XE : ℝ) / (q.totient : ℝ) := fun _ _ => min_le_right _ _
  have hME2_sum' : ∑ q ∈ Icc 1 QE, M_E2 q ≤ K_E * (XE : ℝ) / (Real.log (XE : ℝ)) ^ (200 : ℝ) :=
    (sum_le_sum fun q _ => min_le_left _ _).trans hME2_sum
  have hME2_ap : ∀ q ∈ Icc 1 QE, ∀ a : ℕ, a.Coprime q → ∀ t ≤ XE,
      |(((Icc 1 t).filter (fun m => e2Pred Y S m ∧ m % q = a % q)).card : ℝ) -
        (((Icc 1 t).filter (fun m => e2Pred Y S m ∧ m.Coprime q)).card : ℝ) / (q.totient : ℝ)| ≤ M_E2 q := by
    intro q hq a ha t ht
    refine le_min ?_ ?_
    · have hraw := hME2_bd q hq a ha t ht
      have heq1 : (Icc 1 t).filter (fun m => e2Pred Y S m ∧ m % q = a % q) =
          (Icc 1 t).filter (fun n => (fun n => ∃ p₁ ∈ Ioc Y S, Nat.Prime p₁ ∧ p₁ ∣ n ∧ Nat.Prime (n / p₁) ∧ S < n / p₁) n ∧ n % q = a % q) := by
        refine Finset.ext fun m => ?_; rw [Finset.mem_filter, Finset.mem_filter]; rfl
      have heq2 : (Icc 1 t).filter (fun m => e2Pred Y S m ∧ m.Coprime q) =
          (Icc 1 t).filter (fun n => (fun n => ∃ p₁ ∈ Ioc Y S, Nat.Prime p₁ ∧ p₁ ∣ n ∧ Nat.Prime (n / p₁) ∧ S < n / p₁) n ∧ n.Coprime q) := by
        refine Finset.ext fun m => ?_; rw [Finset.mem_filter, Finset.mem_filter]; rfl
      rw [heq1, heq2]; exact hraw
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hqXE : q ≤ XE := (mem_Icc.mp hq).2.trans (le_trans (min_le_left _ _)
      ((Nat.le_mul_self S).trans (hS2.trans (by dsimp [XE]; nlinarith only [haj1]))))
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq1
    have htot_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
    have htot_le : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
    have hc1 : (((Icc 1 t).filter (fun m => e2Pred Y S m ∧ m % q = a % q)).card : ℝ) ≤ 2 * (XE : ℝ) / (q.totient : ℝ) := by
      have h1 := card_Icc_filter_mod_le t q a (e2Pred Y S) hq1
      have h2 : (t : ℝ) / (q : ℝ) + 1 ≤ 2 * (XE : ℝ) / (q : ℝ) := by
        have htXE : (t : ℝ) ≤ (XE : ℝ) := by exact_mod_cast ht
        have h1le : (1 : ℝ) ≤ (XE : ℝ) / (q : ℝ) := (one_le_div hq_pos).mpr (by exact_mod_cast hqXE)
        have hdiv : (t : ℝ) / (q : ℝ) ≤ (XE : ℝ) / (q : ℝ) := div_le_div_of_nonneg_right htXE hq_pos.le
        rw [mul_div_assoc]; linarith only [h1le, hdiv]
      exact (h1.trans h2).trans (div_le_div_of_nonneg_left (by positivity) htot_pos htot_le)
    have hc2 : (((Icc 1 t).filter (fun m => e2Pred Y S m ∧ m.Coprime q)).card : ℝ) / (q.totient : ℝ) ≤
        2 * (XE : ℝ) / (q.totient : ℝ) := by
      have hsub : ((Icc 1 t).filter (fun m => e2Pred Y S m ∧ m.Coprime q)).card ≤ t := by
        calc _ ≤ (Icc 1 t).card := card_le_card (filter_subset _ _)
          _ = t := by simp
      have h1 : (((Icc 1 t).filter (fun m => e2Pred Y S m ∧ m.Coprime q)).card : ℝ) ≤ (XE : ℝ) := by
        exact_mod_cast hsub.trans ht
      exact div_le_div_of_nonneg_right (by linarith) htot_pos.le
    rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) ((Icc 1 t).filter (fun m => e2Pred Y S m ∧ m % q = a % q)).card,
      div_nonneg (Nat.cast_nonneg (α := ℝ) ((Icc 1 t).filter (fun m => e2Pred Y S m ∧ m.Coprime q)).card) htot_pos.le]
  let XP (k : ℕ) : ℕ := 2 * T.a j * N / 2 ^ k
  have hXP_ge16 : ∀ k ∈ range (Nat.log 2 R + 1), 16 ≤ XP k := by
    intro k hk
    have h2k_le : 2 ^ k ≤ R := Nat.pow_le_of_le_log (by omega) (Nat.lt_succ_iff.mp (mem_range.mp hk))
    have hR2_N : R * R ≤ N := by
      have h1 : ((R * R : ℕ) : ℝ) ≤ (N : ℝ) := by
        push_cast; rw [← sq]
        exact hR2_le_sqrtN.trans (by
          calc (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
            _ = (N : ℝ) := Real.rpow_one _)
      exact_mod_cast h1
    have h16R : 16 * R ≤ 2 * T.a j * N := by
      have h16_le : 16 * R ≤ N := by
        by_cases hR16 : R ≤ 16
        · omega
        · nlinarith only [hR2_N, hR16]
      have hN_le : N ≤ 2 * T.a j * N := by
        calc N = 1 * N := (one_mul N).symm
          _ ≤ (2 * T.a j) * N := Nat.mul_le_mul_right N (by omega)
      exact h16_le.trans hN_le
    have h16P : 16 * 2 ^ k ≤ 2 * T.a j * N := (Nat.mul_le_mul_left 16 h2k_le).trans h16R
    exact (Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < 2) k)).mpr h16P
  have hPrime_ex : ∀ k ∈ range (Nat.log 2 R + 1),
      let Xk := XP k
      let Qk := ⌊(Xk : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (Xk : ℝ)) ^ C_P⌋₊
      ∃ Mk : ℕ → ℝ,
        (∀ q ∈ Icc 1 Qk, 0 ≤ Mk q) ∧
        (∀ q ∈ Icc 1 Qk, Mk q ≤ 2 * (Xk : ℝ) / (q.totient : ℝ)) ∧
        (∀ q ∈ Icc 1 Qk, ∀ a : ℕ, a.Coprime q → ∀ t ≤ Xk,
          |(((Icc 1 t).filter (fun q' => q'.Prime ∧ q' % q = a % q)).card : ℝ) -
            (Nat.primeCounting t : ℝ) / (q.totient : ℝ)| ≤ Mk q) ∧
        ∑ q ∈ Icc 1 Qk, Mk q ≤ K_P * (Xk : ℝ) / (Real.log (Xk : ℝ)) ^ (200 : ℝ) := by
    intro k hk
    obtain ⟨Mraw, hbd, hsum⟩ := hPrimeBV (XP k) (hXP_ge16 k hk)
    let Qk := ⌊((XP k : ℕ) : ℝ) ^ ((1 : ℝ) / 2) / (Real.log ((XP k : ℕ) : ℝ)) ^ C_P⌋₊
    let Mk (q : ℕ) : ℝ := min (Mraw q) (2 * ((XP k : ℕ) : ℝ) / (q.totient : ℝ))
    have hXk16 := hXP_ge16 k hk
    refine ⟨Mk, fun q hq => le_min ((abs_nonneg _).trans (hbd q hq 1 (Nat.coprime_one_left q) 0 (Nat.zero_le _))) (by positivity),
      fun _ _ => min_le_right _ _, fun q hq a ha t ht => le_min (hbd q hq a ha t ht) ?_,
      (sum_le_sum fun q _ => min_le_left _ _).trans hsum⟩
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hqXk : q ≤ XP k := by
      have hlog1 : (1 : ℝ) ≤ Real.log ((XP k : ℕ) : ℝ) := by
        have h1 : Real.log (Real.exp 1) ≤ Real.log ((XP k : ℕ) : ℝ) :=
          Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, show (16 : ℝ) ≤ XP k by exact_mod_cast hXk16])
        rwa [Real.log_exp] at h1
      have hpow1 : (1 : ℝ) ≤ (Real.log ((XP k : ℕ) : ℝ)) ^ C_P := Real.one_le_rpow hlog1 hCP.le
      have hleR : ((XP k : ℕ) : ℝ) ^ ((1 : ℝ) / 2) / (Real.log ((XP k : ℕ) : ℝ)) ^ C_P ≤ (XP k : ℝ) := by
        calc _ ≤ ((XP k : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := div_le_self (by positivity) hpow1
          _ ≤ ((XP k : ℕ) : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ XP k)) (by norm_num)
          _ = (XP k : ℝ) := Real.rpow_one _
      exact (mem_Icc.mp hq).2.trans (Nat.floor_le_of_le hleR)
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq1
    have htot_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
    have htot_le : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
    have hc1 : (((Icc 1 t).filter (fun q' => q'.Prime ∧ q' % q = a % q)).card : ℝ) ≤ 2 * (XP k : ℝ) / (q.totient : ℝ) := by
      have h1 := card_Icc_filter_mod_le t q a Nat.Prime hq1
      have h2 : (t : ℝ) / (q : ℝ) + 1 ≤ 2 * (XP k : ℝ) / (q : ℝ) := by
        have htX : (t : ℝ) ≤ (XP k : ℝ) := by exact_mod_cast ht
        have h1le : (1 : ℝ) ≤ (XP k : ℝ) / (q : ℝ) := (one_le_div hq_pos).mpr (by exact_mod_cast hqXk)
        have hdiv : (t : ℝ) / (q : ℝ) ≤ (XP k : ℝ) / (q : ℝ) := div_le_div_of_nonneg_right htX hq_pos.le
        rw [mul_div_assoc]; linarith only [h1le, hdiv]
      exact (h1.trans h2).trans (div_le_div_of_nonneg_left (by positivity) htot_pos htot_le)
    have hc2 : (Nat.primeCounting t : ℝ) / (q.totient : ℝ) ≤ 2 * (XP k : ℝ) / (q.totient : ℝ) := by
      have hle_t : Nat.primeCounting t ≤ t := by
        rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
        calc ((range (t + 1)).filter Nat.Prime).card ≤ ((Icc 1 t).filter Nat.Prime).card := by
              refine card_le_card fun x hx => ?_
              simp only [mem_filter, mem_range, mem_Icc] at hx ⊢; exact ⟨⟨hx.2.pos, by omega⟩, hx.2⟩
          _ ≤ (Icc 1 t).card := card_le_card (filter_subset _ _)
          _ = t := by simp
      have h1 : (Nat.primeCounting t : ℝ) ≤ (XP k : ℝ) := by exact_mod_cast hle_t.trans ht
      exact div_le_div_of_nonneg_right (by linarith) htot_pos.le
    rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) ((Icc 1 t).filter (fun q' => q'.Prime ∧ q' % q = a % q)).card,
      div_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.primeCounting t)) htot_pos.le]
  let M_P_scale (k : ℕ) : ℕ → ℝ := if hk : k ∈ range (Nat.log 2 R + 1) then (hPrime_ex k hk).choose else fun _ => 0
  let M_P_of (p q : ℕ) : ℝ := M_P_scale (Nat.log 2 p) q
  have hQk_cov : ∀ k ∈ range (Nat.log 2 R + 1),
      T.a j * (R * R / 2 ^ k) ≤ ⌊((XP k : ℕ) : ℝ) ^ ((1 : ℝ) / 2) / (Real.log ((XP k : ℕ) : ℝ)) ^ C_P⌋₊ ∧
      Real.log (N : ℝ) / 2 ≤ Real.log ((XP k : ℕ) : ℝ) ∧
      Real.log ((XP k : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    intro k hk
    have h2k_pos : 0 < 2 ^ k := pow_pos (by decide) k
    have h2k_le_R : 2 ^ k ≤ R := Nat.pow_le_of_le_log (by omega) (Nat.lt_succ_iff.mp (mem_range.mp hk))
    have h2k_R : (2 ^ k : ℝ) ≤ (R : ℝ) := by exact_mod_cast h2k_le_R
    have h2k_posR : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
    have hXP_lb : (T.a j : ℝ) * (N : ℝ) / (2 ^ k : ℝ) ≤ (XP k : ℝ) := by
      have h1 : 2 * T.a j * N ≤ XP k * 2 ^ k + 2 ^ k := by
        dsimp only [XP]
        exact (Nat.lt_div_mul_add (a := 2 * T.a j * N) h2k_pos).le
      have h2 : 2 ^ k ≤ T.a j * N := h2k_le_R.trans (hR_le_N_nat.trans (Nat.le_mul_of_pos_left N haj1))
      have h2_eq : 2 * T.a j * N = T.a j * N + T.a j * N := by ring
      have h3 : T.a j * N ≤ XP k * 2 ^ k := by omega
      rw [div_le_iff₀ h2k_posR]; exact_mod_cast h3
    have hXP_le_XE : (XP k : ℝ) ≤ (XE : ℝ) := by exact_mod_cast Nat.div_le_self (2 * T.a j * N) (2 ^ k)
    have hlog_ub : Real.log ((XP k : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) :=
      (Real.log_le_log (by exact_mod_cast (by have := hXP_ge16 k hk; omega : 0 < XP k)) hXP_le_XE).trans hlogXE_le
    have hlog_lb : Real.log (N : ℝ) / 2 ≤ Real.log ((XP k : ℕ) : ℝ) := by
      have hsqrt_le : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (XP k : ℝ) := by
        have h1 : (N : ℝ) / (2 ^ k : ℝ) ≤ (XP k : ℝ) := by
          have hle : (N : ℝ) ≤ (T.a j : ℝ) * (N : ℝ) := le_mul_of_one_le_left hN_pos.le (by exact_mod_cast haj1)
          exact (div_le_div_of_nonneg_right hle h2k_posR.le).trans hXP_lb
        have h2 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) / (2 ^ k : ℝ) := by
          rw [le_div_iff₀ h2k_posR]
          calc (N : ℝ) ^ ((1 : ℝ) / 2) * (2 ^ k : ℝ)
              ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left (h2k_R.trans hR_le_N) (by positivity)
            _ = (N : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hN_pos]; norm_num
            _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
            _ = (N : ℝ) := Real.rpow_one _
        exact h2.trans h1
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) hsqrt_le
      rw [Real.log_rpow hN_pos] at hlog; linarith
    refine ⟨Nat.le_floor ?_, hlog_lb, hlog_ub⟩
    have hlogXk_pos : 0 < Real.log ((XP k : ℕ) : ℝ) := by linarith
    have hpowP : (Real.log ((XP k : ℕ) : ℝ)) ^ C_P ≤ (2 : ℝ) ^ C_P * (Real.log (N : ℝ)) ^ C_P := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow hlogXk_pos.le hlog_ub hCP.le
    have h2CP : (2 : ℝ) ^ C_P ≤ (2 : ℝ) ^ (max C_P C_E) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_left _ _)
    have hlogR_big : (T.a j : ℝ) * (2 : ℝ) ^ C_P ≤ (Real.log (N : ℝ)) ^ (2 * C_R - C_P) := by
      have h1 : (T.a j : ℝ) * (2 : ℝ) ^ C_P ≤ Real.log (N : ℝ) := by nlinarith [hlogN_ge, h2CP]
      have h2 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * C_R - C_P) := by
        calc Real.log (N : ℝ) = (Real.log (N : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (Real.log (N : ℝ)) ^ (2 * C_R - C_P) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [C_R]; linarith [le_max_left C_P C_E])
      exact h1.trans h2
    have hlhs : ((T.a j * (R * R / 2 ^ k) : ℕ) : ℝ) ≤
        (T.a j : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) / ((2 ^ k : ℝ) * (Real.log (N : ℝ)) ^ (2 * C_R)) := by
      have hdiv_le : ((R * R / 2 ^ k : ℕ) : ℝ) ≤ ((R : ℝ) * (R : ℝ)) / (2 ^ k : ℝ) := by
        have := Nat.cast_div_le (α := ℝ) (m := R * R) (n := 2 ^ k); simpa using this
      have hsq : (R : ℝ) * (R : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (N : ℝ)) ^ (2 * C_R) := by
        have h1 : (R : ℝ) * (R : ℝ) ≤ ((N : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (N : ℝ)) ^ C_R) ^ 2 := by
          rw [← sq]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hR_ub 2
        have hrhs : ((N : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (N : ℝ)) ^ C_R) ^ 2 =
            (N : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (N : ℝ)) ^ (2 * C_R) := by
          rw [div_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hN_pos.le,
              ← Real.rpow_natCast ((Real.log (N : ℝ)) ^ C_R) 2, ← Real.rpow_mul (by linarith)]
          ring_nf
        linarith
      rw [Nat.cast_mul]
      calc (T.a j : ℝ) * ((R * R / 2 ^ k : ℕ) : ℝ)
          ≤ (T.a j : ℝ) * (((R : ℝ) * (R : ℝ)) / (2 ^ k : ℝ)) := mul_le_mul_of_nonneg_left hdiv_le haj_pos.le
        _ ≤ (T.a j : ℝ) * (((N : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (N : ℝ)) ^ (2 * C_R)) / (2 ^ k : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq h2k_posR.le) haj_pos.le
        _ = (T.a j : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) / ((2 ^ k : ℝ) * (Real.log (N : ℝ)) ^ (2 * C_R)) := by ring
    have hXP_sq : (N : ℝ) ^ ((1 : ℝ) / 2) / (2 ^ k : ℝ) ≤ ((XP k : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : (N : ℝ) / (2 ^ k : ℝ) ≤ (XP k : ℝ) := by
        have hle : (N : ℝ) ≤ (T.a j : ℝ) * (N : ℝ) := le_mul_of_one_le_left hN_pos.le (by exact_mod_cast haj1)
        exact (div_le_div_of_nonneg_right hle h2k_posR.le).trans hXP_lb
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [Real.div_rpow hN_pos.le h2k_posR.le] at h2
      have h3 : (2 ^ k : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 ^ k : ℝ) := by
        calc (2 ^ k : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 ^ k : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 ^ k)) (by norm_num)
          _ = (2 ^ k : ℝ) := Real.rpow_one _
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) h3).trans h2
    refine hlhs.trans ?_
    rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hlogXk_pos _)]
    have hsplit_pow : (Real.log (N : ℝ)) ^ (2 * C_R) = (Real.log (N : ℝ)) ^ C_P * (Real.log (N : ℝ)) ^ (2 * C_R - C_P) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    have h4 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 ^ k : ℝ) * ((XP k : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
      rwa [div_le_iff₀' h2k_posR] at hXP_sq
    calc (T.a j : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) * (Real.log ((XP k : ℕ) : ℝ)) ^ C_P
        ≤ (T.a j : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) * ((2 : ℝ) ^ C_P * (Real.log (N : ℝ)) ^ C_P) :=
          mul_le_mul_of_nonneg_left hpowP (by positivity)
      _ = ((T.a j : ℝ) * (2 : ℝ) ^ C_P) * (Real.log (N : ℝ)) ^ C_P * (N : ℝ) ^ ((1 : ℝ) / 2) := by ring
      _ ≤ (Real.log (N : ℝ)) ^ (2 * C_R - C_P) * (Real.log (N : ℝ)) ^ C_P * ((2 ^ k : ℝ) * ((XP k : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hlogR_big (by positivity)) h4 (by positivity) (by positivity)
      _ = ((XP k : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * ((2 ^ k : ℝ) * (Real.log (N : ℝ)) ^ (2 * C_R)) := by rw [hsplit_pow]; ring
  have hexp : T.S1Sum j R N Y S = ∑ d ∈ Ico 1 R, ∑ e ∈ Ico 1 R,
      lamWeight T.A0 R d * lamWeight T.A0 R e *
        (((Ioc N (2 * N)).filter (fun n => e2Pred Y S (T.Lform j n) ∧ Nat.lcm d e ∣ T.Pform n)).card : ℝ) := by
    unfold S1Sum
    have hsq : ∀ n ∈ (Ioc N (2 * N)).filter (fun n => e2Pred Y S (T.Lform j n)),
        (∑ d ∈ (Ico 1 R).filter (fun d => d ∣ T.Pform n), lamWeight T.A0 R d) ^ 2 =
        ∑ d ∈ Ico 1 R, ∑ e ∈ Ico 1 R,
          if Nat.lcm d e ∣ T.Pform n then lamWeight T.A0 R d * lamWeight T.A0 R e else 0 := by
      intro n _
      rw [sq, sum_filter, sum_mul]
      apply sum_congr rfl; intro d _; rw [mul_sum]
      apply sum_congr rfl; intro e _
      by_cases hd : d ∣ T.Pform n
      · by_cases he : e ∣ T.Pform n
        · simp [hd, he, Nat.lcm_dvd hd he]
        · simp [hd, he, show ¬ Nat.lcm d e ∣ T.Pform n from fun h => he ((Nat.dvd_lcm_right d e).trans h)]
      · simp [hd, show ¬ Nat.lcm d e ∣ T.Pform n from fun h => hd ((Nat.dvd_lcm_left d e).trans h)]
    rw [sum_congr rfl hsq, sum_comm]
    apply sum_congr rfl; intro d _; rw [sum_comm]
    apply sum_congr rfl; intro e _
    rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hmain_swap : (1 / ((T.a j).totient : ℝ)) *
        ∑ p ∈ (Ioc Y S).filter Nat.Prime, (piFlat (T.a j) N p : ℝ) * TpWeight T.A0 R p =
      ∑ d ∈ Ico 1 R, ∑ e ∈ Ico 1 R,
        lamWeight T.A0 R d * lamWeight T.A0 R e *
          ((1 / ((T.a j).totient : ℝ)) *
            ∑ p ∈ (Ioc Y S).filter Nat.Prime, (piFlat (T.a j) N p : ℝ) /
              (if p ∣ Nat.lcm d e then fStarSieve (Nat.lcm d e / p) else fStarSieve (Nat.lcm d e))) := by
    unfold TpWeight
    rw [mul_sum]
    have h1 : ∀ p ∈ (Ioc Y S).filter Nat.Prime,
        (1 / ((T.a j).totient : ℝ)) * ((piFlat (T.a j) N p : ℝ) *
          ∑ d ∈ Ico 1 R, ∑ e ∈ Ico 1 R,
            lamWeight T.A0 R d * lamWeight T.A0 R e /
              fStarSieve (if p ∣ Nat.lcm d e then Nat.lcm d e / p else Nat.lcm d e)) =
        ∑ d ∈ Ico 1 R, ∑ e ∈ Ico 1 R,
          lamWeight T.A0 R d * lamWeight T.A0 R e *
            ((1 / ((T.a j).totient : ℝ)) * ((piFlat (T.a j) N p : ℝ) /
              (if p ∣ Nat.lcm d e then fStarSieve (Nat.lcm d e / p) else fStarSieve (Nat.lcm d e)))) := by
      intro p _; rw [mul_sum, mul_sum]
      apply sum_congr rfl; intro d _; rw [mul_sum, mul_sum]
      apply sum_congr rfl; intro e _; by_cases hpd : p ∣ Nat.lcm d e <;> simp only [hpd, ↓reduceIte] <;> ring
    rw [sum_congr rfl h1, sum_comm]
    apply sum_congr rfl; intro d _; rw [sum_comm]
    apply sum_congr rfl; intro e _; rw [← mul_sum, ← mul_sum]
  rw [hexp, hmain_swap, ← sum_sub_distrib]
  have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R))
  let Lbd : ℝ := (C_lam * (1 + Real.log (R : ℝ)) ^ 3) ^ 2
  have hLbd_nn : 0 ≤ Lbd := sq_nonneg _
  have hsum_err : |∑ d ∈ Ico 1 R,
      (∑ e ∈ Ico 1 R, lamWeight T.A0 R d * lamWeight T.A0 R e *
        (((Ioc N (2 * N)).filter (fun n => e2Pred Y S (T.Lform j n) ∧ Nat.lcm d e ∣ T.Pform n)).card : ℝ) -
       ∑ e ∈ Ico 1 R, lamWeight T.A0 R d * lamWeight T.A0 R e *
        ((1 / ((T.a j).totient : ℝ)) *
          ∑ p ∈ (Ioc Y S).filter Nat.Prime, (piFlat (T.a j) N p : ℝ) /
            (if p ∣ Nat.lcm d e then fStarSieve (Nat.lcm d e / p) else fStarSieve (Nat.lcm d e))))| ≤
      Lbd * (∑ x ∈ (Ico 1 R ×ˢ Ico 1 R).filter (fun x => Squarefree (Nat.lcm x.1 x.2) ∧ (Nat.lcm x.1 x.2).Coprime T.A0),
        ((2 : ℝ) ^ (Nat.lcm x.1 x.2).primeFactors.card * (2 * M_E2 (T.a j * Nat.lcm x.1 x.2) + 2 * (T.b j : ℝ)) +
         ∑ p ∈ ((Ioc Y S).filter Nat.Prime).filter (fun p => p ∣ Nat.lcm x.1 x.2),
           (2 : ℝ) ^ (Nat.lcm x.1 x.2 / p).primeFactors.card *
             (2 * M_P_of p (T.a j * (Nat.lcm x.1 x.2 / p)) + 2 * ((T.b j : ℝ) + 1)))) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum, sum_filter, sum_product]
    apply sum_le_sum; intro d hd
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum; intro e he
    rw [← mul_sub, abs_mul, abs_mul]
    by_cases hgd : Squarefree d ∧ d.Coprime T.A0
    · by_cases hge : Squarefree e ∧ e.Coprime T.A0
      · have hd0 := hgd.1.ne_zero
        have he0 := hge.1.ne_zero
        have hu_sf : Squarefree (Nat.lcm d e) := by
          intro k hk; by_contra hnu
          obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd (n := k) (fun h1 => hnu (by rw [h1]; exact isUnit_one))
          have hq2 : q ^ 2 ∣ Nat.lcm d e := by simpa [sq] using (mul_dvd_mul hqk hqk).trans hk
          have hge2 := (hq.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hd0 he0)).mp hq2
          rw [Nat.factorization_lcm hd0 he0, Finsupp.sup_apply] at hge2
          rcases le_max_iff.mp hge2 with h1 | h2
          · exact hq.not_isUnit (hgd.1 q (by simpa [sq] using (hq.pow_dvd_iff_le_factorization hd0).mpr h1))
          · exact hq.not_isUnit (hge.1 q (by simpa [sq] using (hq.pow_dvd_iff_le_factorization he0).mpr h2))
        have huA : (Nat.lcm d e).Coprime T.A0 := (hgd.2.mul_left hge.2).coprime_dvd_left (Nat.lcm_dvd_mul d e)
        have hu_le_R2 : Nat.lcm d e ≤ R * R :=
          (Nat.le_of_dvd (Nat.mul_pos (mem_Ico.mp hd).1 (mem_Ico.mp he).1) (Nat.lcm_dvd_mul d e)).trans
            (Nat.mul_le_mul (mem_Ico.mp hd).2.le (mem_Ico.mp he).2.le)
        have huS : T.a j * Nat.lcm d e ≤ S := (Nat.mul_le_mul_left (T.a j) hu_le_R2).trans hRS
        have huQE : T.a j * Nat.lcm d e ∈ Icc 1 QE :=
          mem_Icc.mpr ⟨Nat.mul_pos haj1 (Nat.pos_of_ne_zero hu_sf.ne_zero), (Nat.mul_le_mul_left (T.a j) hu_le_R2).trans hQE_cov⟩
        have hlem5 := T.L_lemma5_u j hu_sf huA hYS hS2 hA0Y huS M_E2
          (fun a ha t ht => hME2_ap _ huQE a ha t (by
            simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl
            · dsimp [XE]; rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
            · exact le_rfl))
          M_P_of
          (fun p hp hpu a ha t ht => by
            have hpp := (mem_filter.mp hp).2
            have hp_lt_R : p < R := by
              rcases hpp.dvd_mul.mp (hpu.trans (Nat.lcm_dvd_mul d e)) with h1 | h2
              · exact (Nat.le_of_dvd (mem_Ico.mp hd).1 h1).trans_lt (mem_Ico.mp hd).2
              · exact (Nat.le_of_dvd (mem_Ico.mp he).1 h2).trans_lt (mem_Ico.mp he).2
            have hk_mem : Nat.log 2 p ∈ range (Nat.log 2 R + 1) :=
              mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hp_lt_R.le))
            have h2k_le_p : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 hpp.ne_zero
            have hup_le : Nat.lcm d e / p ≤ R * R / 2 ^ Nat.log 2 p :=
              (Nat.div_le_div_right hu_le_R2).trans (Nat.div_le_div_left h2k_le_p (pow_pos (by decide) _))
            have hq_mem : T.a j * (Nat.lcm d e / p) ∈
                Icc 1 ⌊((XP (Nat.log 2 p) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) / (Real.log ((XP (Nat.log 2 p) : ℕ) : ℝ)) ^ C_P⌋₊ :=
              mem_Icc.mpr ⟨Nat.mul_pos haj1 (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hu_sf.ne_zero) hpu) hpp.pos),
                (Nat.mul_le_mul_left (T.a j) hup_le).trans (hQk_cov _ hk_mem).1⟩
            have ht_le : t ≤ XP (Nat.log 2 p) := by
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl
              · have hleN : T.a j * N ≤ 2 * T.a j * N := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
                exact (Nat.div_le_div_right hleN).trans
                  (Nat.div_le_div_left h2k_le_p (pow_pos (by decide) _))
              · exact Nat.div_le_div_left h2k_le_p (pow_pos (by decide) _)
            have hspec := (hPrime_ex (Nat.log 2 p) hk_mem).choose_spec
            simpa only [M_P_of, M_P_scale, dif_pos hk_mem] using hspec.2.2.1 _ hq_mem a ha t ht_le)
        rw [if_pos ⟨hu_sf, huA⟩]
        have hl1 := hlam_bd R hR d
        have hl2 := hlam_bd R hR e
        have hmul_l : |lamWeight T.A0 R d| * |lamWeight T.A0 R e| ≤ Lbd := by
          dsimp [Lbd]; rw [sq]; exact mul_le_mul hl1 hl2 (abs_nonneg _) (by positivity)
        exact mul_le_mul hmul_l hlem5 (abs_nonneg _) hLbd_nn
      · have h0 := lamWeight_eq_zero_of_not_good (A0 := T.A0) (R := R) (d := e) (fun h => hge ⟨h.2.1, h.2.2⟩)
        rw [h0, abs_zero, mul_zero, zero_mul]
        split_ifs with hgood
        · refine mul_nonneg hLbd_nn (add_nonneg (mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by norm_num) ?_) (by positivity)))
            (sum_nonneg fun p hp => mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by norm_num) ?_) (by positivity))))
          · have hu_le_R2 : Nat.lcm d e ≤ R * R :=
              (Nat.le_of_dvd (Nat.mul_pos (mem_Ico.mp hd).1 (mem_Ico.mp he).1) (Nat.lcm_dvd_mul d e)).trans
                (Nat.mul_le_mul (mem_Ico.mp hd).2.le (mem_Ico.mp he).2.le)
            exact hME2_nn _ (mem_Icc.mpr ⟨Nat.mul_pos haj1 (Nat.pos_of_ne_zero hgood.1.ne_zero), (Nat.mul_le_mul_left (T.a j) hu_le_R2).trans hQE_cov⟩)
          · have hpp := (mem_filter.mp (mem_filter.mp hp).1).2
            have hpu := (mem_filter.mp hp).2
            have hp_lt_R : p < R := by
              rcases hpp.dvd_mul.mp (hpu.trans (Nat.lcm_dvd_mul d e)) with h1 | h2
              · exact (Nat.le_of_dvd (mem_Ico.mp hd).1 h1).trans_lt (mem_Ico.mp hd).2
              · exact (Nat.le_of_dvd (mem_Ico.mp he).1 h2).trans_lt (mem_Ico.mp he).2
            have hk_mem : Nat.log 2 p ∈ range (Nat.log 2 R + 1) := mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hp_lt_R.le))
            have h2k_le_p : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 hpp.ne_zero
            have hu_le_R2 : Nat.lcm d e ≤ R * R :=
              (Nat.le_of_dvd (Nat.mul_pos (mem_Ico.mp hd).1 (mem_Ico.mp he).1) (Nat.lcm_dvd_mul d e)).trans
                (Nat.mul_le_mul (mem_Ico.mp hd).2.le (mem_Ico.mp he).2.le)
            have hq_mem := mem_Icc.mpr ⟨Nat.mul_pos haj1 (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hgood.1.ne_zero) hpu) hpp.pos),
              (Nat.mul_le_mul_left (T.a j) ((Nat.div_le_div_right hu_le_R2).trans (Nat.div_le_div_left h2k_le_p (pow_pos (by decide) _)))).trans (hQk_cov _ hk_mem).1⟩
            simpa only [M_P_of, M_P_scale, dif_pos hk_mem] using (hPrime_ex _ hk_mem).choose_spec.1 _ hq_mem
        · exact le_rfl
    · have h0 := lamWeight_eq_zero_of_not_good (A0 := T.A0) (R := R) (d := d) (fun h => hgd ⟨h.2.1, h.2.2⟩)
      rw [h0, abs_zero, zero_mul, zero_mul]
      split_ifs with hgood
      · refine mul_nonneg hLbd_nn (add_nonneg (mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by norm_num) ?_) (by positivity)))
          (sum_nonneg fun p hp => mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by norm_num) ?_) (by positivity))))
        · have hu_le_R2 : Nat.lcm d e ≤ R * R :=
            (Nat.le_of_dvd (Nat.mul_pos (mem_Ico.mp hd).1 (mem_Ico.mp he).1) (Nat.lcm_dvd_mul d e)).trans
              (Nat.mul_le_mul (mem_Ico.mp hd).2.le (mem_Ico.mp he).2.le)
          exact hME2_nn _ (mem_Icc.mpr ⟨Nat.mul_pos haj1 (Nat.pos_of_ne_zero hgood.1.ne_zero), (Nat.mul_le_mul_left (T.a j) hu_le_R2).trans hQE_cov⟩)
        · have hpp := (mem_filter.mp (mem_filter.mp hp).1).2
          have hpu := (mem_filter.mp hp).2
          have hp_lt_R : p < R := by
            rcases hpp.dvd_mul.mp (hpu.trans (Nat.lcm_dvd_mul d e)) with h1 | h2
            · exact (Nat.le_of_dvd (mem_Ico.mp hd).1 h1).trans_lt (mem_Ico.mp hd).2
            · exact (Nat.le_of_dvd (mem_Ico.mp he).1 h2).trans_lt (mem_Ico.mp he).2
          have hk_mem : Nat.log 2 p ∈ range (Nat.log 2 R + 1) := mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hp_lt_R.le))
          have h2k_le_p : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 hpp.ne_zero
          have hu_le_R2 : Nat.lcm d e ≤ R * R :=
            (Nat.le_of_dvd (Nat.mul_pos (mem_Ico.mp hd).1 (mem_Ico.mp he).1) (Nat.lcm_dvd_mul d e)).trans
              (Nat.mul_le_mul (mem_Ico.mp hd).2.le (mem_Ico.mp he).2.le)
          have hq_mem := mem_Icc.mpr ⟨Nat.mul_pos haj1 (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hgood.1.ne_zero) hpu) hpp.pos),
            (Nat.mul_le_mul_left (T.a j) ((Nat.div_le_div_right hu_le_R2).trans (Nat.div_le_div_left h2k_le_p (pow_pos (by decide) _)))).trans (hQk_cov _ hk_mem).1⟩
          simpa only [M_P_of, M_P_scale, dif_pos hk_mem] using (hPrime_ex _ hk_mem).choose_spec.1 _ hq_mem
      · exact le_rfl
  let GoodPairs := (Ico 1 R ×ˢ Ico 1 R).filter (fun x => Squarefree (Nat.lcm x.1 x.2) ∧ (Nat.lcm x.1 x.2).Coprime T.A0)
  let ErrE2 := Lbd * ∑ x ∈ GoodPairs, (2 : ℝ) ^ (Nat.lcm x.1 x.2).primeFactors.card * (2 * M_E2 (T.a j * Nat.lcm x.1 x.2))
  let ErrP := Lbd * ∑ x ∈ GoodPairs, ∑ p ∈ ((Ioc Y S).filter Nat.Prime).filter (fun p => p ∣ Nat.lcm x.1 x.2),
      (2 : ℝ) ^ (Nat.lcm x.1 x.2 / p).primeFactors.card * (2 * M_P_of p (T.a j * (Nat.lcm x.1 x.2 / p)))
  let ErrSh := Lbd * ∑ x ∈ GoodPairs,
      ((2 : ℝ) ^ (Nat.lcm x.1 x.2).primeFactors.card * (2 * (T.b j : ℝ)) +
       ∑ p ∈ ((Ioc Y S).filter Nat.Prime).filter (fun p => p ∣ Nat.lcm x.1 x.2),
         (2 : ℝ) ^ (Nat.lcm x.1 x.2 / p).primeFactors.card * (2 * ((T.b j : ℝ) + 1)))
  have hsplit3 : Lbd * ∑ x ∈ GoodPairs,
        ((2 : ℝ) ^ (Nat.lcm x.1 x.2).primeFactors.card * (2 * M_E2 (T.a j * Nat.lcm x.1 x.2) + 2 * (T.b j : ℝ)) +
         ∑ p ∈ ((Ioc Y S).filter Nat.Prime).filter (fun p => p ∣ Nat.lcm x.1 x.2),
           (2 : ℝ) ^ (Nat.lcm x.1 x.2 / p).primeFactors.card *
             (2 * M_P_of p (T.a j * (Nat.lcm x.1 x.2 / p)) + 2 * ((T.b j : ℝ) + 1))) =
      ErrE2 + ErrP + ErrSh := by
    dsimp [ErrE2, ErrP, ErrSh]
    rw [← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib]
    congr 1; apply sum_congr rfl; intro x _
    have hsum_sp : ∑ p ∈ ((Ioc Y S).filter Nat.Prime).filter (fun p => p ∣ Nat.lcm x.1 x.2),
        (2 : ℝ) ^ (Nat.lcm x.1 x.2 / p).primeFactors.card *
          (2 * M_P_of p (T.a j * (Nat.lcm x.1 x.2 / p)) + 2 * ((T.b j : ℝ) + 1)) =
        (∑ p ∈ ((Ioc Y S).filter Nat.Prime).filter (fun p => p ∣ Nat.lcm x.1 x.2),
          (2 : ℝ) ^ (Nat.lcm x.1 x.2 / p).primeFactors.card * (2 * M_P_of p (T.a j * (Nat.lcm x.1 x.2 / p)))) +
        (∑ p ∈ ((Ioc Y S).filter Nat.Prime).filter (fun p => p ∣ Nat.lcm x.1 x.2),
          (2 : ℝ) ^ (Nat.lcm x.1 x.2 / p).primeFactors.card * (2 * ((T.b j : ℝ) + 1))) := by
      rw [← sum_add_distrib]; apply sum_congr rfl; intro p _; ring
    rw [hsum_sp]; ring
  have hErrE2 : ErrE2 ≤ KE2_tot * (N : ℝ) := by
    have hgroup : ∑ x ∈ GoodPairs, (2 : ℝ) ^ (Nat.lcm x.1 x.2).primeFactors.card * (2 * M_E2 (T.a j * Nat.lcm x.1 x.2)) ≤
        2 * ∑ u ∈ Icc 1 (R * R), (if Squarefree u ∧ u.Coprime (T.a j) then (6 : ℝ) ^ u.primeFactors.card * M_E2 (T.a j * u) else 0) := by
      have hmaps : ∀ x ∈ GoodPairs, Nat.lcm x.1 x.2 ∈ Icc 1 (R * R) := fun x hx => by
        simp only [GoodPairs, mem_filter, mem_product, mem_Ico] at hx
        exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hx.2.1.ne_zero,
          (Nat.le_of_dvd (Nat.mul_pos hx.1.1.1 hx.1.2.1) (Nat.lcm_dvd_mul x.1 x.2)).trans (Nat.mul_le_mul hx.1.1.2.le hx.1.2.2.le)⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, mul_sum]
      apply sum_le_sum; intro u hu
      by_cases hgu : Squarefree u ∧ u.Coprime T.A0
      · have hu_aj : u.Coprime (T.a j) := T.coprime_a_of_coprime_A0 hgu.2 j
        rw [if_pos ⟨hgu.1, hu_aj⟩]
        have hconst : ∑ x ∈ GoodPairs.filter (fun x => Nat.lcm x.1 x.2 = u),
            (2 : ℝ) ^ (Nat.lcm x.1 x.2).primeFactors.card * (2 * M_E2 (T.a j * Nat.lcm x.1 x.2)) =
            ((GoodPairs.filter (fun x => Nat.lcm x.1 x.2 = u)).card : ℝ) *
              ((2 : ℝ) ^ u.primeFactors.card * (2 * M_E2 (T.a j * u))) := by
          rw [sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]), sum_const, nsmul_eq_mul]
        rw [hconst]
        have hsub : GoodPairs.filter (fun x => Nat.lcm x.1 x.2 = u) ⊆
            (Ico 1 R ×ˢ Ico 1 R).filter (fun x => Nat.lcm x.1 x.2 = u) :=
          filter_subset_filter _ (filter_subset _ _)
        have hcard : ((GoodPairs.filter (fun x => Nat.lcm x.1 x.2 = u)).card : ℝ) ≤ (3 : ℝ) ^ u.primeFactors.card :=
          (Nat.cast_le.mpr (card_le_card hsub)).trans (card_lcm_pairs_le hgu.1 R)
        have hMnn : 0 ≤ M_E2 (T.a j * u) := hME2_nn _ (mem_Icc.mpr ⟨Nat.mul_pos haj1 (mem_Icc.mp hu).1, (Nat.mul_le_mul_left (T.a j) (mem_Icc.mp hu).2).trans hQE_cov⟩)
        calc ((GoodPairs.filter (fun x => Nat.lcm x.1 x.2 = u)).card : ℝ) * ((2 : ℝ) ^ u.primeFactors.card * (2 * M_E2 (T.a j * u)))
            ≤ (3 : ℝ) ^ u.primeFactors.card * ((2 : ℝ) ^ u.primeFactors.card * (2 * M_E2 (T.a j * u))) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 2 * ((6 : ℝ) ^ u.primeFactors.card * M_E2 (T.a j * u)) := by
              rw [show (6 : ℝ) = 3 * 2 by norm_num, mul_pow]; ring
      · have hempty : GoodPairs.filter (fun x => Nat.lcm x.1 x.2 = u) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
          simp only [GoodPairs, mem_filter] at hx; rw [hx.2] at hx; exact hgu hx.1.2
        rw [hempty, sum_empty]
        split_ifs
        · have hMnn : 0 ≤ M_E2 (T.a j * u) := hME2_nn _ (mem_Icc.mpr ⟨Nat.mul_pos haj1 (mem_Icc.mp hu).1, (Nat.mul_le_mul_left (T.a j) (mem_Icc.mp hu).2).trans hQE_cov⟩)
          positivity
        · rw [mul_zero]
    have hcs := omega_bv_scaled 6 (T.a j) (R * R) QE haj1 (by nlinarith) hQE_cov (XE : ℝ) 2
      (K_E * (XE : ℝ) / (Real.log (XE : ℝ)) ^ (200 : ℝ)) (Nat.cast_nonneg _) (by norm_num) (by positivity)
      M_E2 hME2_nn hME2_triv hME2_sum'
    have hlogR2 : Real.log ((R * R : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by nlinarith : 0 < R * R)) (by
        have h1 : ((R * R : ℕ) : ℝ) = (R : ℝ) ^ 2 := by push_cast; ring
        rw [h1]; exact hR2_le_sqrtN.trans (by
          calc (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
            _ = (N : ℝ) := Real.rpow_one _))
    have hlogR_leN : Real.log (R : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < R)) (by exact_mod_cast hR_le_N_nat)
    have hsq_rhs : Real.sqrt (2 * (XE : ℝ) * (1 + Real.log ((R * R : ℕ) : ℝ)) ^ (2 * 6 * 6)) *
        Real.sqrt (K_E * (XE : ℝ) / (Real.log (XE : ℝ)) ^ (200 : ℝ)) ≤
        Real.sqrt (4 * (T.a j : ℝ) * K_E * (2 * (T.a j : ℝ))) * (N : ℝ) *
          (1 + Real.log (N : ℝ)) ^ 36 / (Real.log (N : ℝ)) ^ 100 := by
      have hXE_eq : (XE : ℝ) = 2 * (T.a j : ℝ) * (N : ℝ) := by dsimp [XE]; push_cast; ring
      have hlogE_pow : (Real.log (N : ℝ)) ^ (200 : ℝ) ≤ (Real.log (XE : ℝ)) ^ (200 : ℝ) :=
        Real.rpow_le_rpow (by linarith only [hlogN_ge16]) hlogXE_ge (by norm_num)
      have h1 : 2 * (XE : ℝ) * (1 + Real.log ((R * R : ℕ) : ℝ)) ^ (2 * 6 * 6) ≤
          (4 * (T.a j : ℝ) * (N : ℝ)) * ((1 + Real.log (N : ℝ)) ^ 36) ^ 2 := by
        rw [hXE_eq, ← pow_mul]
        have hpow_le : (1 + Real.log ((R * R : ℕ) : ℝ)) ^ 72 ≤ (1 + Real.log (N : ℝ)) ^ 72 :=
          pow_le_pow_left₀ (by linarith only [Real.log_nonneg (by exact_mod_cast (by nlinarith only [hR] : 1 ≤ R * R) : (1 : ℝ) ≤ (R * R : ℕ))]) (by linarith only [hlogR2]) 72
        rw [show 2 * (2 * (T.a j : ℝ) * (N : ℝ)) = 4 * (T.a j : ℝ) * (N : ℝ) by ring]
        exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
      have h2 : K_E * (XE : ℝ) / (Real.log (XE : ℝ)) ^ (200 : ℝ) ≤
          (K_E * (2 * (T.a j : ℝ)) * (N : ℝ)) / ((Real.log (N : ℝ)) ^ 100) ^ 2 := by
        rw [← pow_mul, show ((Real.log (N : ℝ)) ^ 200) = (Real.log (N : ℝ)) ^ (200 : ℝ) by exact_mod_cast (Real.rpow_natCast _ 200).symm]
        calc K_E * (XE : ℝ) / (Real.log (XE : ℝ)) ^ (200 : ℝ)
            = (K_E * (2 * (T.a j : ℝ)) * (N : ℝ)) / (Real.log (XE : ℝ)) ^ (200 : ℝ) := by rw [hXE_eq]; ring
          _ ≤ (K_E * (2 * (T.a j : ℝ)) * (N : ℝ)) / (Real.log (N : ℝ)) ^ (200 : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by linarith only [hlogN_ge16]) _) hlogE_pow
      calc _ ≤ Real.sqrt ((4 * (T.a j : ℝ) * (N : ℝ)) * ((1 + Real.log (N : ℝ)) ^ 36) ^ 2) *
              Real.sqrt ((K_E * (2 * (T.a j : ℝ)) * (N : ℝ)) / ((Real.log (N : ℝ)) ^ 100) ^ 2) :=
            mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = (Real.sqrt (4 * (T.a j : ℝ) * (N : ℝ)) * (1 + Real.log (N : ℝ)) ^ 36) *
            (Real.sqrt (K_E * (2 * (T.a j : ℝ)) * (N : ℝ)) / (Real.log (N : ℝ)) ^ 100) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
                Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
        _ = (Real.sqrt (4 * (T.a j : ℝ) * (N : ℝ)) * Real.sqrt (K_E * (2 * (T.a j : ℝ)) * (N : ℝ))) *
            (1 + Real.log (N : ℝ)) ^ 36 / (Real.log (N : ℝ)) ^ 100 := by ring
        _ = Real.sqrt (4 * (T.a j : ℝ) * K_E * (2 * (T.a j : ℝ))) * (N : ℝ) *
            (1 + Real.log (N : ℝ)) ^ 36 / (Real.log (N : ℝ)) ^ 100 := by
            rw [← Real.sqrt_mul (by positivity)]
            have hmul : 4 * (T.a j : ℝ) * (N : ℝ) * (K_E * (2 * (T.a j : ℝ)) * (N : ℝ)) =
                (4 * (T.a j : ℝ) * K_E * (2 * (T.a j : ℝ))) * (N : ℝ) ^ 2 := by ring
            rw [hmul, Real.sqrt_mul (by positivity), Real.sqrt_sq hN_pos.le]
    have hLbd_le : Lbd ≤ C_lam ^ 2 * (1 + Real.log (N : ℝ)) ^ 6 := by
      dsimp [Lbd]; rw [mul_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hlogR_nn]) (by linarith only [hlogR_leN]) 6) (sq_nonneg _)
    have hdom := hlog_dom (Real.log (N : ℝ)) (by linarith only [hlogN_ge16])
    have hpow42 : (1 + Real.log (N : ℝ)) ^ 42 ≤ (1 + Real.log (N : ℝ)) ^ 45 :=
      pow_le_pow_right₀ (by linarith only [hlogN_ge16]) (by decide)
    have h2_45 : (1 : ℝ) ≤ (2 : ℝ) ^ 45 := by norm_num
    calc ErrE2 ≤ Lbd * (2 * (Real.sqrt (4 * (T.a j : ℝ) * K_E * (2 * (T.a j : ℝ))) * (N : ℝ) *
            (1 + Real.log (N : ℝ)) ^ 36 / (Real.log (N : ℝ)) ^ 100)) :=
          mul_le_mul_of_nonneg_left (hgroup.trans (mul_le_mul_of_nonneg_left (hcs.trans hsq_rhs) (by norm_num))) hLbd_nn
      _ ≤ (C_lam ^ 2 * (1 + Real.log (N : ℝ)) ^ 6) *
          (2 * (Real.sqrt (4 * (T.a j : ℝ) * K_E * (2 * (T.a j : ℝ))) * (N : ℝ) *
            (1 + Real.log (N : ℝ)) ^ 36 / (Real.log (N : ℝ)) ^ 100)) :=
          mul_le_mul_of_nonneg_right hLbd_le (by positivity)
      _ = 2 * C_lam ^ 2 * Real.sqrt (4 * (T.a j : ℝ) * K_E * (2 * (T.a j : ℝ))) * (N : ℝ) *
          ((1 + Real.log (N : ℝ)) ^ 42 / (Real.log (N : ℝ)) ^ 100) := by ring
      _ ≤ 2 * C_lam ^ 2 * Real.sqrt (4 * (T.a j : ℝ) * K_E * (2 * (T.a j : ℝ))) * (N : ℝ) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (div_le_div_of_nonneg_right hpow42 (by positivity)).trans hdom
      _ ≤ KE2_tot * (N : ℝ) := by
          dsimp [KE2_tot]
          have hc_le : (2 : ℝ) ≤ 4 * (2 : ℝ) ^ 45 := by norm_num
          nlinarith only [hc_le, show (0 : ℝ) ≤ C_lam ^ 2 * Real.sqrt (4 * (T.a j : ℝ) * K_E * (2 * (T.a j : ℝ))) * (N : ℝ) by positivity]
  have hErrP : ErrP ≤ KP_tot * (N : ℝ) := by
    have hlogR_leN : Real.log (R : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < R)) (by exact_mod_cast hR_le_N_nat)
    have hgroup_P : ∑ x ∈ GoodPairs, ∑ p ∈ ((Ioc Y S).filter Nat.Prime).filter (fun p => p ∣ Nat.lcm x.1 x.2),
          (2 : ℝ) ^ (Nat.lcm x.1 x.2 / p).primeFactors.card * (2 * M_P_of p (T.a j * (Nat.lcm x.1 x.2 / p))) ≤
        ∑ k ∈ range (Nat.log 2 R + 1),
          6 * ((2 ^ k : ℕ) : ℝ) *
            ∑ u' ∈ Icc 1 (R * R / 2 ^ k),
              (if Squarefree u' ∧ u'.Coprime (T.a j) then (6 : ℝ) ^ u'.primeFactors.card * M_P_scale k (T.a j * u') else 0) := by
      let Pall := (Ioc Y S).filter (fun p => p.Prime ∧ p < R)
      have hswap_xp : ∑ x ∈ GoodPairs, ∑ p ∈ ((Ioc Y S).filter Nat.Prime).filter (fun p => p ∣ Nat.lcm x.1 x.2),
            (2 : ℝ) ^ (Nat.lcm x.1 x.2 / p).primeFactors.card * (2 * M_P_of p (T.a j * (Nat.lcm x.1 x.2 / p))) =
          ∑ p ∈ Pall, ∑ x ∈ GoodPairs.filter (fun x => p ∣ Nat.lcm x.1 x.2),
            (2 : ℝ) ^ (Nat.lcm x.1 x.2 / p).primeFactors.card * (2 * M_P_of p (T.a j * (Nat.lcm x.1 x.2 / p))) := by
        have h1 : ∀ x ∈ GoodPairs,
            ((Ioc Y S).filter Nat.Prime).filter (fun p => p ∣ Nat.lcm x.1 x.2) =
            Pall.filter (fun p => p ∣ Nat.lcm x.1 x.2) := by
          intro x hx; simp only [GoodPairs, mem_filter, mem_product, mem_Ico] at hx
          ext p; simp only [Pall, mem_filter]
          constructor
          · rintro ⟨⟨hpI, hpp⟩, hpd⟩
            have hpR : p < R := by
              rcases hpp.dvd_mul.mp (hpd.trans (Nat.lcm_dvd_mul x.1 x.2)) with h1 | h2
              · exact (Nat.le_of_dvd hx.1.1.1 h1).trans_lt hx.1.1.2
              · exact (Nat.le_of_dvd hx.1.2.1 h2).trans_lt hx.1.2.2
            exact ⟨⟨hpI, hpp, hpR⟩, hpd⟩
          · rintro ⟨⟨hpI, hpp, _⟩, hpd⟩; exact ⟨⟨hpI, hpp⟩, hpd⟩
        rw [sum_congr rfl fun x hx => by rw [h1 x hx, sum_filter]]
        rw [sum_comm]
        apply sum_congr rfl; intro p _; rw [← sum_filter]
      rw [hswap_xp]
      have hmaps_k : ∀ p ∈ Pall, Nat.log 2 p ∈ range (Nat.log 2 R + 1) := fun p hp =>
        mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_filter.mp hp).2.2.le))
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_k]
      apply sum_le_sum; intro k hk
      have h2k_pos : 0 < 2 ^ k := pow_pos (by decide) k
      have hcard_Pk : (Pall.filter (fun p => Nat.log 2 p = k)).card ≤ 2 ^ k := by
        have hsub : Pall.filter (fun p => Nat.log 2 p = k) ⊆ Ico (2 ^ k) (2 * 2 ^ k) := by
          intro p hp
          have hpp := (mem_filter.mp (mem_filter.mp hp).1).2.1
          have hlogk := (mem_filter.mp hp).2
          rw [mem_Ico]
          exact ⟨hlogk ▸ Nat.pow_log_le_self 2 hpp.ne_zero,
            by rw [mul_comm, ← pow_succ]; exact hlogk ▸ Nat.lt_pow_succ_log_self (by decide) p⟩
        calc (Pall.filter (fun p => Nat.log 2 p = k)).card ≤ (Ico (2 ^ k) (2 * 2 ^ k)).card := card_le_card hsub
          _ = 2 ^ k := by rw [Nat.card_Ico]; omega
      have hper_p : ∀ p ∈ Pall.filter (fun p => Nat.log 2 p = k),
          ∑ x ∈ GoodPairs.filter (fun x => p ∣ Nat.lcm x.1 x.2),
            (2 : ℝ) ^ (Nat.lcm x.1 x.2 / p).primeFactors.card * (2 * M_P_of p (T.a j * (Nat.lcm x.1 x.2 / p))) ≤
          6 * ∑ u' ∈ Icc 1 (R * R / 2 ^ k),
            (if Squarefree u' ∧ u'.Coprime (T.a j) then (6 : ℝ) ^ u'.primeFactors.card * M_P_scale k (T.a j * u') else 0) := by
        intro p hp
        have hpp := (mem_filter.mp (mem_filter.mp hp).1).2.1
        have hlogk : Nat.log 2 p = k := (mem_filter.mp hp).2
        have h2k_le_p : 2 ^ k ≤ p := hlogk ▸ Nat.pow_log_le_self 2 hpp.ne_zero
        have hmaps_u' : ∀ x ∈ GoodPairs.filter (fun x => p ∣ Nat.lcm x.1 x.2),
            Nat.lcm x.1 x.2 / p ∈ Icc 1 (R * R / 2 ^ k) := fun x hx => by
          simp only [GoodPairs, mem_filter, mem_product, mem_Ico] at hx
          have hu_le_R2 : Nat.lcm x.1 x.2 ≤ R * R :=
            (Nat.le_of_dvd (Nat.mul_pos hx.1.1.1.1 hx.1.1.2.1) (Nat.lcm_dvd_mul x.1 x.2)).trans
              (Nat.mul_le_mul hx.1.1.1.2.le hx.1.1.2.2.le)
          exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hx.1.2.1.ne_zero) hx.2) hpp.pos,
            (Nat.div_le_div_right hu_le_R2).trans (Nat.div_le_div_left h2k_le_p h2k_pos)⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps_u', mul_sum]
        apply sum_le_sum; intro u' hu'
        have hMk_nn : 0 ≤ M_P_scale k (T.a j * u') := by
          have hq_mem := mem_Icc.mpr ⟨Nat.mul_pos haj1 (mem_Icc.mp hu').1,
            (Nat.mul_le_mul_left (T.a j) (mem_Icc.mp hu').2).trans (hQk_cov k hk).1⟩
          simpa only [M_P_scale, dif_pos hk] using (hPrime_ex k hk).choose_spec.1 _ hq_mem
        by_cases hgu' : Squarefree u' ∧ u'.Coprime T.A0 ∧ ¬ p ∣ u'
        · have hu'_aj : u'.Coprime (T.a j) := T.coprime_a_of_coprime_A0 hgu'.2.1 j
          rw [if_pos ⟨hgu'.1, hu'_aj⟩]
          have hconst : ∑ x ∈ (GoodPairs.filter (fun x => p ∣ Nat.lcm x.1 x.2)).filter (fun x => Nat.lcm x.1 x.2 / p = u'),
              (2 : ℝ) ^ (Nat.lcm x.1 x.2 / p).primeFactors.card * (2 * M_P_of p (T.a j * (Nat.lcm x.1 x.2 / p))) =
              (((GoodPairs.filter (fun x => p ∣ Nat.lcm x.1 x.2)).filter (fun x => Nat.lcm x.1 x.2 / p = u')).card : ℝ) *
                ((2 : ℝ) ^ u'.primeFactors.card * (2 * M_P_scale k (T.a j * u'))) := by
            calc _ = ∑ _x ∈ (GoodPairs.filter (fun x => p ∣ Nat.lcm x.1 x.2)).filter (fun x => Nat.lcm x.1 x.2 / p = u'),
                  ((2 : ℝ) ^ u'.primeFactors.card * (2 * M_P_scale k (T.a j * u'))) :=
                sum_congr rfl fun x hx => by simp only [M_P_of, hlogk, (Finset.mem_filter.mp hx).2]
              _ = _ := by rw [sum_const, nsmul_eq_mul]
          rw [hconst]
          have hcop_pu' : p.Coprime u' := hpp.coprime_iff_not_dvd.mpr hgu'.2.2
          have hpu'_sf : Squarefree (p * u') := (Nat.squarefree_mul hcop_pu').mpr ⟨hpp.squarefree, hgu'.1⟩
          have hsub : (GoodPairs.filter (fun x => p ∣ Nat.lcm x.1 x.2)).filter (fun x => Nat.lcm x.1 x.2 / p = u') ⊆
              (Ico 1 R ×ˢ Ico 1 R).filter (fun x => Nat.lcm x.1 x.2 = p * u') := by
            intro x hx; simp only [GoodPairs, mem_filter] at hx ⊢
            exact ⟨hx.1.1.1, by rw [← hx.2, Nat.mul_div_cancel' hx.1.2]⟩
          have hcard : (((GoodPairs.filter (fun x => p ∣ Nat.lcm x.1 x.2)).filter (fun x => Nat.lcm x.1 x.2 / p = u')).card : ℝ) ≤
              3 * (3 : ℝ) ^ u'.primeFactors.card := by
            have h1 := (Nat.cast_le.mpr (card_le_card hsub)).trans (card_lcm_pairs_le hpu'_sf R)
            rw [Nat.primeFactors_mul hpp.ne_zero hgu'.1.ne_zero, card_union_of_disjoint hcop_pu'.disjoint_primeFactors,
                hpp.primeFactors, card_singleton, pow_add, pow_one] at h1
            exact h1
          calc _ ≤ (3 * (3 : ℝ) ^ u'.primeFactors.card) * ((2 : ℝ) ^ u'.primeFactors.card * (2 * M_P_scale k (T.a j * u'))) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = 6 * ((6 : ℝ) ^ u'.primeFactors.card * M_P_scale k (T.a j * u')) := by
                rw [show (6 : ℝ) = 3 * 2 by norm_num, mul_pow]; ring
        · have hempty : (GoodPairs.filter (fun x => p ∣ Nat.lcm x.1 x.2)).filter (fun x => Nat.lcm x.1 x.2 / p = u') = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
            simp only [GoodPairs, mem_filter] at hx
            have hsf_u' : Squarefree u' := hx.2 ▸ hx.1.1.2.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hx.1.2)
            have hu'A : u'.Coprime T.A0 := hx.2 ▸ hx.1.1.2.2.coprime_dvd_left (Nat.div_dvd_of_dvd hx.1.2)
            have hp_not_u' : ¬ p ∣ u' := fun hd => hpp.not_isUnit (hx.1.1.2.1 p ⟨u' / p, by
              have h1 : p * u' = Nat.lcm x.1 x.2 := by rw [← hx.2]; exact Nat.mul_div_cancel' hx.1.2
              have h2 : p * (u' / p) = u' := Nat.mul_div_cancel' hd
              calc Nat.lcm x.1 x.2 = p * u' := h1.symm
                _ = p * (p * (u' / p)) := by rw [h2]
                _ = p * p * (u' / p) := by ring⟩)
            exact hgu' ⟨hsf_u', hu'A, hp_not_u'⟩
          rw [hempty, sum_empty]
          split_ifs
          · positivity
          · rw [mul_zero]
      calc ∑ p ∈ Pall.filter (fun p => Nat.log 2 p = k),
              ∑ x ∈ GoodPairs.filter (fun x => p ∣ Nat.lcm x.1 x.2),
                (2 : ℝ) ^ (Nat.lcm x.1 x.2 / p).primeFactors.card * (2 * M_P_of p (T.a j * (Nat.lcm x.1 x.2 / p)))
          ≤ ∑ _p ∈ Pall.filter (fun p => Nat.log 2 p = k),
              (6 * ∑ u' ∈ Icc 1 (R * R / 2 ^ k),
                (if Squarefree u' ∧ u'.Coprime (T.a j) then (6 : ℝ) ^ u'.primeFactors.card * M_P_scale k (T.a j * u') else 0)) :=
            sum_le_sum hper_p
        _ = ((Pall.filter (fun p => Nat.log 2 p = k)).card : ℝ) *
            (6 * ∑ u' ∈ Icc 1 (R * R / 2 ^ k),
              (if Squarefree u' ∧ u'.Coprime (T.a j) then (6 : ℝ) ^ u'.primeFactors.card * M_P_scale k (T.a j * u') else 0)) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ((2 ^ k : ℕ) : ℝ) * (6 * ∑ u' ∈ Icc 1 (R * R / 2 ^ k),
              (if Squarefree u' ∧ u'.Coprime (T.a j) then (6 : ℝ) ^ u'.primeFactors.card * M_P_scale k (T.a j * u') else 0)) := by
            apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_Pk)
            refine mul_nonneg (by norm_num) (sum_nonneg fun u' hu' => ?_)
            split_ifs
            · have hq_mem := mem_Icc.mpr ⟨Nat.mul_pos haj1 (mem_Icc.mp hu').1,
                (Nat.mul_le_mul_left (T.a j) (mem_Icc.mp hu').2).trans (hQk_cov k hk).1⟩
              have hnn : 0 ≤ M_P_scale k (T.a j * u') := by
                simpa only [M_P_scale, dif_pos hk] using (hPrime_ex k hk).choose_spec.1 _ hq_mem
              positivity
            · exact le_rfl
        _ = 6 * ((2 ^ k : ℕ) : ℝ) * ∑ u' ∈ Icc 1 (R * R / 2 ^ k),
              (if Squarefree u' ∧ u'.Coprime (T.a j) then (6 : ℝ) ^ u'.primeFactors.card * M_P_scale k (T.a j * u') else 0) := by ring
    have hscale_bd : ∀ k ∈ range (Nat.log 2 R + 1),
        6 * ((2 ^ k : ℕ) : ℝ) *
          ∑ u' ∈ Icc 1 (R * R / 2 ^ k),
            (if Squarefree u' ∧ u'.Coprime (T.a j) then (6 : ℝ) ^ u'.primeFactors.card * M_P_scale k (T.a j * u') else 0) ≤
        6 * Real.sqrt (4 * (T.a j : ℝ) * K_P * (2 * (T.a j : ℝ))) * (N : ℝ) * (2 : ℝ) ^ 100 *
          (1 + Real.log (N : ℝ)) ^ 36 / (Real.log (N : ℝ)) ^ 100 := by
      intro k hk
      have h2k_pos : 0 < 2 ^ k := pow_pos (by decide) k
      have h2k_le_R : 2 ^ k ≤ R := Nat.pow_le_of_le_log (by omega) (Nat.lt_succ_iff.mp (mem_range.mp hk))
      have hU1 : 1 ≤ R * R / 2 ^ k := Nat.div_pos (h2k_le_R.trans (Nat.le_mul_self R)) h2k_pos
      have hspec := (hPrime_ex k hk).choose_spec
      have hcov := hQk_cov k hk
      have hcs := omega_bv_scaled 6 (T.a j) (R * R / 2 ^ k)
        ⌊((XP k : ℕ) : ℝ) ^ ((1 : ℝ) / 2) / (Real.log ((XP k : ℕ) : ℝ)) ^ C_P⌋₊
        haj1 hU1 hcov.1 (XP k : ℝ) 2 (K_P * (XP k : ℝ) / (Real.log ((XP k : ℕ) : ℝ)) ^ (200 : ℝ))
        (Nat.cast_nonneg _) (by norm_num) (by have := hcov.2.1; positivity)
        (M_P_scale k)
        (fun q hq => by simpa only [M_P_scale, dif_pos hk] using hspec.1 q hq)
        (fun q hq => by simpa only [M_P_scale, dif_pos hk] using hspec.2.1 q hq)
        (by simpa only [M_P_scale, dif_pos hk] using hspec.2.2.2)
      have hPX_le : ((2 ^ k : ℕ) : ℝ) * (XP k : ℝ) ≤ 2 * (T.a j : ℝ) * (N : ℝ) := by
        have h1 : 2 ^ k * XP k ≤ 2 * T.a j * N := Nat.mul_div_le (2 * T.a j * N) (2 ^ k)
        exact_mod_cast h1
      have hlogU : Real.log ((R * R / 2 ^ k : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast hU1) ((Nat.cast_le.mpr (Nat.div_le_self (R * R) (2 ^ k))).trans (by
          have h1 : ((R * R : ℕ) : ℝ) = (R : ℝ) ^ 2 := by push_cast; ring
          rw [h1]; exact hR2_le_sqrtN.trans (by
            calc (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
              _ = (N : ℝ) := Real.rpow_one _)))
      have hlogP_pow : (Real.log (N : ℝ) / 2) ^ (200 : ℝ) ≤ (Real.log ((XP k : ℕ) : ℝ)) ^ (200 : ℝ) :=
        Real.rpow_le_rpow (by linarith only [hlogN_ge16]) hcov.2.1 (by norm_num)
      have h1 : 2 * (XP k : ℝ) * (1 + Real.log ((R * R / 2 ^ k : ℕ) : ℝ)) ^ (2 * 6 * 6) ≤
          (2 * (XP k : ℝ)) * ((1 + Real.log (N : ℝ)) ^ 36) ^ 2 := by
        rw [← pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [Real.log_nonneg (by exact_mod_cast hU1 : (1 : ℝ) ≤ (R * R / 2 ^ k : ℕ))]) (by linarith only [hlogU]) 72) (by positivity)
      have h2 : K_P * (XP k : ℝ) / (Real.log ((XP k : ℕ) : ℝ)) ^ (200 : ℝ) ≤
          (K_P * (XP k : ℝ)) / ((Real.log (N : ℝ) / 2) ^ 100) ^ 2 := by
        rw [← pow_mul, show ((Real.log (N : ℝ) / 2) ^ 200) = (Real.log (N : ℝ) / 2) ^ (200 : ℝ) by exact_mod_cast (Real.rpow_natCast _ 200).symm]
        exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by linarith only [hlogN_ge16]) _) hlogP_pow
      have hsq_p : Real.sqrt (2 * (XP k : ℝ) * (1 + Real.log ((R * R / 2 ^ k : ℕ) : ℝ)) ^ (2 * 6 * 6)) *
          Real.sqrt (K_P * (XP k : ℝ) / (Real.log ((XP k : ℕ) : ℝ)) ^ (200 : ℝ)) ≤
          Real.sqrt (2 * K_P) * (XP k : ℝ) * (2 : ℝ) ^ 100 * (1 + Real.log (N : ℝ)) ^ 36 / (Real.log (N : ℝ)) ^ 100 := by
        calc _ ≤ Real.sqrt ((2 * (XP k : ℝ)) * ((1 + Real.log (N : ℝ)) ^ 36) ^ 2) *
                Real.sqrt ((K_P * (XP k : ℝ)) / ((Real.log (N : ℝ) / 2) ^ 100) ^ 2) :=
              mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = (Real.sqrt (2 * (XP k : ℝ)) * (1 + Real.log (N : ℝ)) ^ 36) *
              (Real.sqrt (K_P * (XP k : ℝ)) / (Real.log (N : ℝ) / 2) ^ 100) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
                  Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
          _ = (Real.sqrt (2 * (XP k : ℝ)) * Real.sqrt (K_P * (XP k : ℝ))) *
              (2 : ℝ) ^ 100 * (1 + Real.log (N : ℝ)) ^ 36 / (Real.log (N : ℝ)) ^ 100 := by
              rw [div_pow]; field_simp [show (Real.log (N : ℝ)) ^ 100 ≠ 0 by positivity]
          _ = Real.sqrt (2 * K_P) * (XP k : ℝ) * (2 : ℝ) ^ 100 * (1 + Real.log (N : ℝ)) ^ 36 / (Real.log (N : ℝ)) ^ 100 := by
              rw [← Real.sqrt_mul (by positivity)]
              have hm : 2 * (XP k : ℝ) * (K_P * (XP k : ℝ)) = (2 * K_P) * (XP k : ℝ) ^ 2 := by ring
              rw [hm, Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg _)]
      have hsqrt_aj : Real.sqrt (2 * K_P) * (2 * (T.a j : ℝ)) ≤ Real.sqrt (4 * (T.a j : ℝ) * K_P * (2 * (T.a j : ℝ))) := by
        have heq : Real.sqrt (4 * (T.a j : ℝ) * K_P * (2 * (T.a j : ℝ))) = Real.sqrt (2 * K_P) * (2 * (T.a j : ℝ)) := by
          have hm : 4 * (T.a j : ℝ) * K_P * (2 * (T.a j : ℝ)) = (2 * K_P) * (2 * (T.a j : ℝ)) ^ 2 := by ring
          rw [hm, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        exact heq.ge
      calc _ ≤ 6 * ((2 ^ k : ℕ) : ℝ) *
              (Real.sqrt (2 * K_P) * (XP k : ℝ) * (2 : ℝ) ^ 100 * (1 + Real.log (N : ℝ)) ^ 36 / (Real.log (N : ℝ)) ^ 100) :=
            mul_le_mul_of_nonneg_left (hcs.trans hsq_p) (by positivity)
        _ = 6 * Real.sqrt (2 * K_P) * (((2 ^ k : ℕ) : ℝ) * (XP k : ℝ)) * (2 : ℝ) ^ 100 *
            (1 + Real.log (N : ℝ)) ^ 36 / (Real.log (N : ℝ)) ^ 100 := by ring
        _ ≤ 6 * Real.sqrt (2 * K_P) * (2 * (T.a j : ℝ) * (N : ℝ)) * (2 : ℝ) ^ 100 *
            (1 + Real.log (N : ℝ)) ^ 36 / (Real.log (N : ℝ)) ^ 100 := by
            gcongr
        _ = 6 * (Real.sqrt (2 * K_P) * (2 * (T.a j : ℝ))) * (N : ℝ) * (2 : ℝ) ^ 100 *
            (1 + Real.log (N : ℝ)) ^ 36 / (Real.log (N : ℝ)) ^ 100 := by ring
        _ ≤ 6 * Real.sqrt (4 * (T.a j : ℝ) * K_P * (2 * (T.a j : ℝ))) * (N : ℝ) * (2 : ℝ) ^ 100 *
            (1 + Real.log (N : ℝ)) ^ 36 / (Real.log (N : ℝ)) ^ 100 := by
            gcongr
    have hcard_k : ((Nat.log 2 R + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.log (N : ℝ)) := by
      have hpow : (2 : ℝ) ^ Nat.log 2 R ≤ (R : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog2 : (Nat.log 2 R : ℝ) * Real.log 2 ≤ Real.log (R : ℝ) := by
        have := Real.log_le_log (by positivity) hpow
        rwa [Real.log_pow] at this
      have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have h1 := log_one_add_div_one_sub_bounds (t := 1 / 3) (by norm_num) (by norm_num)
        have h2 : (1 + (1 : ℝ) / 3) / (1 - 1 / 3) = 2 := by norm_num
        rw [h2] at h1; linarith only [h1]
      have hnat : (Nat.log 2 R : ℝ) ≤ 2 * Real.log (R : ℝ) := by nlinarith only [hlog2, hlog2_ge]
      push_cast; linarith only [hnat, hlogR_leN]
    have hLbd_le : Lbd ≤ C_lam ^ 2 * (1 + Real.log (N : ℝ)) ^ 6 := by
      dsimp [Lbd]; rw [mul_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hlogR_nn]) (by linarith only [hlogR_leN]) 6) (sq_nonneg _)
    have hdom := hlog_dom (Real.log (N : ℝ)) (by linarith only [hlogN_ge16])
    have hpow43 : (1 + Real.log (N : ℝ)) ^ 43 ≤ (1 + Real.log (N : ℝ)) ^ 45 :=
      pow_le_pow_right₀ (by linarith only [hlogN_ge16]) (by decide)
    have h2_4 : (2 : ℝ) ^ 100 ≤ (4 : ℝ) ^ 100 := pow_le_pow_left₀ (by norm_num) (by norm_num) 100
    calc ErrP ≤ Lbd * ∑ k ∈ range (Nat.log 2 R + 1),
            (6 * Real.sqrt (4 * (T.a j : ℝ) * K_P * (2 * (T.a j : ℝ))) * (N : ℝ) * (2 : ℝ) ^ 100 *
              (1 + Real.log (N : ℝ)) ^ 36 / (Real.log (N : ℝ)) ^ 100) :=
          mul_le_mul_of_nonneg_left (hgroup_P.trans (sum_le_sum hscale_bd)) hLbd_nn
      _ = Lbd * (((Nat.log 2 R + 1 : ℕ) : ℝ) *
          (6 * Real.sqrt (4 * (T.a j : ℝ) * K_P * (2 * (T.a j : ℝ))) * (N : ℝ) * (2 : ℝ) ^ 100 *
            (1 + Real.log (N : ℝ)) ^ 36 / (Real.log (N : ℝ)) ^ 100)) := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ (C_lam ^ 2 * (1 + Real.log (N : ℝ)) ^ 6) *
          ((2 * (1 + Real.log (N : ℝ))) *
            (6 * Real.sqrt (4 * (T.a j : ℝ) * K_P * (2 * (T.a j : ℝ))) * (N : ℝ) * (2 : ℝ) ^ 100 *
              (1 + Real.log (N : ℝ)) ^ 36 / (Real.log (N : ℝ)) ^ 100)) :=
          mul_le_mul hLbd_le (mul_le_mul_of_nonneg_right hcard_k (by positivity)) (by positivity) (by positivity)
      _ = 12 * C_lam ^ 2 * Real.sqrt (4 * (T.a j : ℝ) * K_P * (2 * (T.a j : ℝ))) * (N : ℝ) * (2 : ℝ) ^ 100 *
          ((1 + Real.log (N : ℝ)) ^ 43 / (Real.log (N : ℝ)) ^ 100) := by ring
      _ ≤ 12 * C_lam ^ 2 * Real.sqrt (4 * (T.a j : ℝ) * K_P * (2 * (T.a j : ℝ))) * (N : ℝ) * (4 : ℝ) ^ 100 * 1 := by
          apply mul_le_mul _ ((div_le_div_of_nonneg_right hpow43 (by positivity)).trans hdom) (by positivity) (by positivity)
          gcongr
      _ ≤ KP_tot * (N : ℝ) := by
          dsimp [KP_tot]
          nlinarith only [show (0 : ℝ) ≤ C_lam ^ 2 * Real.sqrt (4 * (T.a j : ℝ) * K_P * (2 * (T.a j : ℝ))) * (N : ℝ) * (4 : ℝ) ^ 100 by positivity]
  have hErrSh : ErrSh ≤ Ksh_tot * (N : ℝ) := by
    have hlogR_leN : Real.log (R : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < R)) (by exact_mod_cast hR_le_N_nat)
    have hpt : ∀ x ∈ GoodPairs,
        (2 : ℝ) ^ (Nat.lcm x.1 x.2).primeFactors.card * (2 * (T.b j : ℝ)) +
        ∑ p ∈ ((Ioc Y S).filter Nat.Prime).filter (fun p => p ∣ Nat.lcm x.1 x.2),
          (2 : ℝ) ^ (Nat.lcm x.1 x.2 / p).primeFactors.card * (2 * ((T.b j : ℝ) + 1)) ≤
        4 * ((T.b j : ℝ) + 1) * (tauPow 4 x.1 : ℝ) * (tauPow 4 x.2 : ℝ) := by
      intro ⟨d, e⟩ hde
      simp only [GoodPairs, mem_filter, mem_product, mem_Ico] at hde
      have hd_sf : Squarefree d := hde.2.1.squarefree_of_dvd (Nat.dvd_lcm_left d e)
      have he_sf : Squarefree e := hde.2.1.squarefree_of_dvd (Nat.dvd_lcm_right d e)
      have hcard_le : (Nat.lcm d e).primeFactors.card ≤ d.primeFactors.card + e.primeFactors.card := by
        have hsub : (Nat.lcm d e).primeFactors ⊆ d.primeFactors ∪ e.primeFactors := by
          intro p hp; simp only [Nat.mem_primeFactors, mem_union] at hp ⊢
          rcases hp.1.dvd_mul.mp (hp.2.1.trans (Nat.lcm_dvd_mul d e)) with h | h
          · left; exact ⟨hp.1, h, hd_sf.ne_zero⟩
          · right; exact ⟨hp.1, h, he_sf.ne_zero⟩
        exact (card_le_card hsub).trans (card_union_le _ _)
      have h4le : (4 : ℝ) ^ (Nat.lcm d e).primeFactors.card ≤ (tauPow 4 d : ℝ) * (tauPow 4 e : ℝ) := by
        rw [tauPow_eq_pow_omega_of_squarefree 4 hd_sf, tauPow_eq_pow_omega_of_squarefree 4 he_sf, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) hcard_le
      have hsub_p : ((Ioc Y S).filter Nat.Prime).filter (fun p => p ∣ Nat.lcm d e) ⊆ (Nat.lcm d e).primeFactors := by
        intro p hp; simp only [mem_filter] at hp
        exact Nat.mem_primeFactors.mpr ⟨hp.1.2, hp.2, hde.2.1.ne_zero⟩
      have hsum_p : ∑ p ∈ ((Ioc Y S).filter Nat.Prime).filter (fun p => p ∣ Nat.lcm d e),
            (2 : ℝ) ^ (Nat.lcm d e / p).primeFactors.card * (2 * ((T.b j : ℝ) + 1)) ≤
          ((Nat.lcm d e).primeFactors.card : ℝ) * ((2 : ℝ) ^ (Nat.lcm d e).primeFactors.card * (2 * ((T.b j : ℝ) + 1))) := by
        have h1 : ∀ p ∈ ((Ioc Y S).filter Nat.Prime).filter (fun p => p ∣ Nat.lcm d e),
            (2 : ℝ) ^ (Nat.lcm d e / p).primeFactors.card * (2 * ((T.b j : ℝ) + 1)) ≤
            (2 : ℝ) ^ (Nat.lcm d e).primeFactors.card * (2 * ((T.b j : ℝ) + 1)) := by
          intro p hp
          have hsub_f : (Nat.lcm d e / p).primeFactors ⊆ (Nat.lcm d e).primeFactors :=
            Nat.primeFactors_mono (Nat.div_dvd_of_dvd (mem_filter.mp hp).2) hde.2.1.ne_zero
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (card_le_card hsub_f)) (by positivity)
        calc _ ≤ ∑ _p ∈ ((Ioc Y S).filter Nat.Prime).filter (fun p => p ∣ Nat.lcm d e),
                ((2 : ℝ) ^ (Nat.lcm d e).primeFactors.card * (2 * ((T.b j : ℝ) + 1))) := sum_le_sum h1
          _ = ((((Ioc Y S).filter Nat.Prime).filter (fun p => p ∣ Nat.lcm d e)).card : ℝ) *
              ((2 : ℝ) ^ (Nat.lcm d e).primeFactors.card * (2 * ((T.b j : ℝ) + 1))) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ((Nat.lcm d e).primeFactors.card : ℝ) *
              ((2 : ℝ) ^ (Nat.lcm d e).primeFactors.card * (2 * ((T.b j : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub_p)) (by positivity)
      have hk_le_2k : ((Nat.lcm d e).primeFactors.card : ℝ) ≤ (2 : ℝ) ^ (Nat.lcm d e).primeFactors.card := by
        exact_mod_cast (Nat.lt_two_pow_self (n := (Nat.lcm d e).primeFactors.card)).le
      have h2_le_4 : (2 : ℝ) ^ (Nat.lcm d e).primeFactors.card ≤ (4 : ℝ) ^ (Nat.lcm d e).primeFactors.card :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have h22_eq : (2 : ℝ) ^ (Nat.lcm d e).primeFactors.card * (2 : ℝ) ^ (Nat.lcm d e).primeFactors.card =
          (4 : ℝ) ^ (Nat.lcm d e).primeFactors.card := by rw [← mul_pow]; norm_num
      calc _ ≤ (4 : ℝ) ^ (Nat.lcm d e).primeFactors.card * (2 * ((T.b j : ℝ) + 1)) +
              (2 : ℝ) ^ (Nat.lcm d e).primeFactors.card * ((2 : ℝ) ^ (Nat.lcm d e).primeFactors.card * (2 * ((T.b j : ℝ) + 1))) :=
            add_le_add (mul_le_mul h2_le_4 (by linarith only []) (by positivity) (by positivity))
              (hsum_p.trans (mul_le_mul_of_nonneg_right hk_le_2k (by positivity)))
        _ = 4 * ((T.b j : ℝ) + 1) * (4 : ℝ) ^ (Nat.lcm d e).primeFactors.card := by
            rw [show (2 : ℝ) ^ (Nat.lcm d e).primeFactors.card * ((2 : ℝ) ^ (Nat.lcm d e).primeFactors.card * (2 * ((T.b j : ℝ) + 1))) =
              (4 : ℝ) ^ (Nat.lcm d e).primeFactors.card * (2 * ((T.b j : ℝ) + 1)) by rw [← mul_assoc, h22_eq]]; ring
        _ ≤ 4 * ((T.b j : ℝ) + 1) * ((tauPow 4 d : ℝ) * (tauPow 4 e : ℝ)) :=
            mul_le_mul_of_nonneg_left h4le (by positivity)
        _ = 4 * ((T.b j : ℝ) + 1) * (tauPow 4 d : ℝ) * (tauPow 4 e : ℝ) := by ring
    have htau4_R : ∑ d ∈ Ico 1 R, (tauPow 4 d : ℝ) ≤ (R : ℝ) * (1 + Real.log (R : ℝ)) ^ 4 := by
      calc ∑ d ∈ Ico 1 R, (tauPow 4 d : ℝ)
          ≤ ∑ d ∈ Icc 1 R, (R : ℝ) * ((tauPow 4 d : ℝ) / (d : ℝ)) := by
            have hsub : Ico 1 R ⊆ Icc 1 R := fun d hd => by simp only [mem_Ico, mem_Icc] at hd ⊢; omega
            refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
            apply sum_le_sum; intro d hd
            have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
            have hdR : (d : ℝ) ≤ R := by exact_mod_cast (mem_Icc.mp hd).2
            rw [mul_div_assoc', le_div_iff₀ hd0, mul_comm (R : ℝ)]; exact mul_le_mul_of_nonneg_left hdR (Nat.cast_nonneg _)
        _ = (R : ℝ) * ∑ d ∈ Icc 1 R, (tauPow 4 d : ℝ) / (d : ℝ) := (mul_sum _ _ _).symm
        _ ≤ (R : ℝ) * (1 + Real.log (R : ℝ)) ^ 4 :=
            mul_le_mul_of_nonneg_left (sum_tauPow_div_le 4 R (by omega)) (Nat.cast_nonneg _)
    have hsum_all : ∑ x ∈ GoodPairs, 4 * ((T.b j : ℝ) + 1) * (tauPow 4 x.1 : ℝ) * (tauPow 4 x.2 : ℝ) ≤
        4 * ((T.b j : ℝ) + 1) * (R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ 8 := by
      have h1 : ∑ x ∈ GoodPairs, 4 * ((T.b j : ℝ) + 1) * (tauPow 4 x.1 : ℝ) * (tauPow 4 x.2 : ℝ) ≤
          ∑ x ∈ Ico 1 R ×ˢ Ico 1 R, 4 * ((T.b j : ℝ) + 1) * (tauPow 4 x.1 : ℝ) * (tauPow 4 x.2 : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      have h2 : ∑ x ∈ Ico 1 R ×ˢ Ico 1 R, 4 * ((T.b j : ℝ) + 1) * (tauPow 4 x.1 : ℝ) * (tauPow 4 x.2 : ℝ) =
          4 * ((T.b j : ℝ) + 1) * ((∑ d ∈ Ico 1 R, (tauPow 4 d : ℝ)) * (∑ e ∈ Ico 1 R, (tauPow 4 e : ℝ))) := by
        rw [sum_product, sum_mul_sum, mul_sum]
        apply sum_congr rfl; intro d _; rw [mul_sum]
        apply sum_congr rfl; intro e _; dsimp only; ring
      rw [h2] at h1
      have hprod : (∑ d ∈ Ico 1 R, (tauPow 4 d : ℝ)) * (∑ e ∈ Ico 1 R, (tauPow 4 e : ℝ)) ≤
          (R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ 8 := by
        calc _ ≤ ((R : ℝ) * (1 + Real.log (R : ℝ)) ^ 4) * ((R : ℝ) * (1 + Real.log (R : ℝ)) ^ 4) :=
              mul_le_mul htau4_R htau4_R (sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
          _ = (R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ 8 := by ring
      calc _ ≤ 4 * ((T.b j : ℝ) + 1) * ((R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ 8) :=
            h1.trans (mul_le_mul_of_nonneg_left hprod (by positivity))
        _ = 4 * ((T.b j : ℝ) + 1) * (R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ 8 := by ring
    have hpow14 : (1 + Real.log (R : ℝ)) ^ 14 ≤ (1 + Real.log (N : ℝ)) ^ 20 := by
      calc (1 + Real.log (R : ℝ)) ^ 14 ≤ (1 + Real.log (N : ℝ)) ^ 14 :=
            pow_le_pow_left₀ (by linarith only [hlogR_nn]) (by linarith only [hlogR_leN]) 14
        _ ≤ (1 + Real.log (N : ℝ)) ^ 20 := pow_le_pow_right₀ (by linarith only [hlogN_ge16]) (by decide)
    have hNsq : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    calc ErrSh ≤ Lbd * (4 * ((T.b j : ℝ) + 1) * (R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ 8) :=
          mul_le_mul_of_nonneg_left ((sum_le_sum hpt).trans hsum_all) hLbd_nn
      _ = 4 * C_lam ^ 2 * ((T.b j : ℝ) + 1) * (R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ 14 := by dsimp [Lbd]; ring
      _ ≤ 4 * C_lam ^ 2 * ((T.b j : ℝ) + 1) * (N : ℝ) ^ ((1 : ℝ) / 2) * ((41 : ℝ) ^ 20 * (N : ℝ) ^ ((1 : ℝ) / 2)) := by
          have h1 := hpow14.trans (hsq_dom (N : ℝ) (by exact_mod_cast (by omega : 16 ≤ N)))
          have h2 := mul_le_mul hR2_le_sqrtN h1 (by positivity) (by positivity)
          have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * C_lam ^ 2 * ((T.b j : ℝ) + 1) by positivity)
          simpa only [mul_assoc] using h3
      _ = 4 * C_lam ^ 2 * ((T.b j : ℝ) + 1) * (41 : ℝ) ^ 20 * (N : ℝ) := by
          have hmul : (N : ℝ) ^ ((1 : ℝ) / 2) * ((41 : ℝ) ^ 20 * (N : ℝ) ^ ((1 : ℝ) / 2)) = (41 : ℝ) ^ 20 * (N : ℝ) := by
            rw [mul_comm ((41 : ℝ) ^ 20), ← mul_assoc, hNsq, mul_comm]
          rw [mul_assoc (4 * C_lam ^ 2 * ((T.b j : ℝ) + 1)), hmul, ← mul_assoc]
      _ ≤ Ksh_tot * (N : ℝ) := by
          dsimp [Ksh_tot]; nlinarith only [show (0 : ℝ) ≤ C_lam ^ 2 * ((T.b j : ℝ) + 1) * (41 : ℝ) ^ 20 * (N : ℝ) by positivity]
  rw [hsplit3] at hsum_err
  have htot := hsum_err.trans (add_le_add (add_le_add hErrE2 hErrP) hErrSh)
  linarith only [htot, show (0 : ℝ) ≤ (N : ℝ) by positivity]

end HypATriple
end
end OMAA282175H2


namespace OMAA282175H2

open Finset BigOperators Filter Topology
open scoped Classical

noncomputable section

/-! ### 17a. Elementary helpers: `log 3 ≥ 1`, `sum_log_prime_div_le`, `sum_inv_sq_le` -/

lemma one_le_log_of_three_le {R : ℕ} (hR : 3 ≤ R) : (1 : ℝ) ≤ Real.log (R : ℝ) := by
  have he : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : Real.exp 1 ≤ (R : ℝ) := le_trans he.le (by exact_mod_cast hR)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (R : ℝ) := Real.log_le_log (Real.exp_pos 1) h1

lemma log_sub_log_pred_le {R : ℕ} (hR : 3 ≤ R) :
    Real.log (R : ℝ) - Real.log ((R - 1 : ℕ) : ℝ) ≤ 2 / (R : ℝ) := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hRm1 : (0 : ℝ) < ((R - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < R - 1)
  have hcast : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one]
  rw [← Real.log_div hRpos.ne' hRm1.ne']
  have h1 := Real.log_le_sub_one_of_pos (div_pos hRpos hRm1)
  have h2 : (R : ℝ) / ((R - 1 : ℕ) : ℝ) - 1 ≤ 2 / (R : ℝ) := by
    rw [hcast]
    have hR3 : (3 : ℝ) ≤ R := by exact_mod_cast hR
    rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) hRpos]
    nlinarith
  linarith

lemma log_succ_sub_log_le {R : ℕ} (hR : 1 ≤ R) :
    Real.log ((R + 1 : ℕ) : ℝ) - Real.log (R : ℝ) ≤ 1 / (R : ℝ) := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hR1pos : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) := by positivity
  rw [← Real.log_div hR1pos.ne' hRpos.ne']
  have h1 := Real.log_le_sub_one_of_pos (div_pos hR1pos hRpos)
  have h2 : ((R + 1 : ℕ) : ℝ) / (R : ℝ) - 1 = 1 / (R : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, add_div, div_self hRpos.ne']; ring
  linarith

lemma sum_log_prime_div_le (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) :
    ∃ C > (0 : ℝ), ∀ R r : ℕ, 3 ≤ R → 1 ≤ r → r < R →
      ∑ p ∈ r.primeFactors, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (Real.log (R : ℝ)) + C := by
  obtain ⟨C_M, hC_M, hM⟩ := mertens_of_H2 hH2
  refine ⟨C_M + 1, by linarith, fun R r hR hr1 hrR => ?_⟩
  have hL1 : (1 : ℝ) ≤ Real.log (R : ℝ) := one_le_log_of_three_le hR
  have hLpos : (0 : ℝ) < Real.log (R : ℝ) := by linarith
  let P0 : ℕ := ⌊Real.log (R : ℝ)⌋₊
  have hP0_ge : 1 ≤ P0 := Nat.le_floor (by simpa using hL1)
  have hP0_le : (P0 : ℝ) ≤ Real.log (R : ℝ) := Nat.floor_le hLpos.le
  let S1 := r.primeFactors.filter (fun p => p ≤ P0)
  let S2 := r.primeFactors.filter (fun p => ¬ p ≤ P0)
  have hsplit : ∑ p ∈ r.primeFactors, Real.log (p : ℝ) / (p : ℝ) =
      (∑ p ∈ S1, Real.log (p : ℝ) / (p : ℝ)) + ∑ p ∈ S2, Real.log (p : ℝ) / (p : ℝ) := by
    rw [← sum_filter_add_sum_filter_not r.primeFactors (fun p => p ≤ P0)]
  have hS1 : ∑ p ∈ S1, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (Real.log (R : ℝ)) + C_M := by
    have hsub : S1 ⊆ (Icc 1 P0).filter Nat.Prime := fun p hp => by
      simp only [S1, mem_filter, Nat.mem_primeFactors, mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1.one_le, hp.2⟩, hp.1.1⟩
    have h1 : ∑ p ∈ S1, Real.log (p : ℝ) / (p : ℝ) ≤
        ∑ p ∈ (Icc 1 P0).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
        div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)) (Nat.cast_nonneg _)
    have h2 := (abs_le.mp (hM P0 hP0_ge)).2
    have h3 : Real.log (P0 : ℝ) ≤ Real.log (Real.log (R : ℝ)) :=
      Real.log_le_log (by exact_mod_cast hP0_ge) hP0_le
    linarith
  have hS2 : ∑ p ∈ S2, Real.log (p : ℝ) / (p : ℝ) ≤ 1 := by
    have hpt : ∑ p ∈ S2, Real.log (p : ℝ) / (p : ℝ) ≤
        (∑ p ∈ S2, Real.log (p : ℝ)) / Real.log (R : ℝ) := by
      rw [sum_div]
      apply sum_le_sum; intro p hp
      simp only [S2, mem_filter, Nat.mem_primeFactors] at hp
      have hp_gt : Real.log (R : ℝ) < (p : ℝ) := by
        have hlt : P0 < p := by omega
        exact (Nat.lt_floor_add_one (Real.log (R : ℝ))).trans_le (by exact_mod_cast hlt)
      exact div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hp.1.1.one_le)) hLpos hp_gt.le
    have hprod_le : (∏ p ∈ S2, p) ≤ r := by
      have hdvd : (∏ p ∈ S2, p) ∣ r := by
        refine Finset.prod_primes_dvd r (fun p hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).prime)
          (fun p hp => Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1)
      exact Nat.le_of_dvd (by omega) hdvd
    have hsum_log : ∑ p ∈ S2, Real.log (p : ℝ) ≤ Real.log (R : ℝ) := by
      rw [← Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero)]
      have hpos : (0 : ℝ) < ∏ p ∈ S2, (p : ℝ) :=
        Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
      have hleR : (∏ p ∈ S2, (p : ℝ)) ≤ (R : ℝ) := by
        rw [← Nat.cast_prod]; exact_mod_cast (hprod_le.trans hrR.le)
      exact Real.log_le_log hpos hleR
    calc ∑ p ∈ S2, Real.log (p : ℝ) / (p : ℝ)
        ≤ (∑ p ∈ S2, Real.log (p : ℝ)) / Real.log (R : ℝ) := hpt
      _ ≤ Real.log (R : ℝ) / Real.log (R : ℝ) := div_le_div_of_nonneg_right hsum_log hLpos.le
      _ = 1 := div_self hLpos.ne'
  linarith

lemma sum_inv_sq_Icc_le (N : ℕ) : ∑ n ∈ Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 2 :=
  sum_inv_sq_le N

/-! ### 17b. `S0` main-term asymptotic -/

set_option maxHeartbeats 800000 in
lemma S0_main_asymp (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) {A0 : ℕ} (hA0 : 1 ≤ A0) (h6 : 6 ∣ A0) :
    ∃ C > (0 : ℝ), ∀ R : ℕ, 3 ≤ R →
      |∑ r ∈ Ico 1 R, g3 A0 r * (yWeight A0 R r) ^ 2 -
        c3OfH2 hH2 A0 * (Real.log (R : ℝ)) ^ 3 * ((19 : ℝ) / 15)| ≤
        C * (Real.log (R : ℝ)) ^ 2 := by
  obtain ⟨_, hc3_lb, C3, hC3, _, hG3, _⟩ := h2_pack_of_H2 hH2 hA0 h6
  let c3 : ℝ := c3OfH2 hH2 A0
  have hc3_nn : 0 ≤ c3 := le_trans (by positivity) hc3_lb
  refine ⟨1200 * C3 + 800 * c3 + 1, by positivity, fun R hR => ?_⟩
  let L : ℝ := Real.log (R : ℝ)
  have hL1 : 1 ≤ L := one_le_log_of_three_le hR
  have hLpos : 0 < L := by linarith
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hIco_eq : Ico 1 R = Ioc 0 (R - 1) := by ext x; simp only [mem_Ico, mem_Ioc]; omega
  let φ : ℝ → ℝ := fun x => (P_ggpy (1 - x)) ^ 2
  let φ' : ℝ → ℝ := fun x => -12 * P_ggpy (1 - x)
  have hsum_eq : ∑ r ∈ Ico 1 R, g3 A0 r * (yWeight A0 R r) ^ 2 =
      ∑ r ∈ Ioc 0 (R - 1), g3 A0 r * φ (Real.log (r : ℝ) / L) := by
    rw [hIco_eq]
    apply sum_congr rfl; intro r hr
    have hr_mem : r ∈ Ico 1 R := hIco_eq.symm ▸ hr
    by_cases hgood : Squarefree r ∧ r.Coprime A0
    · have hrpos : (0 : ℝ) < r := by exact_mod_cast (mem_Ico.mp hr_mem).1
      have hlog : Real.log ((R : ℝ) / (r : ℝ)) / L = 1 - Real.log (r : ℝ) / L := by
        rw [Real.log_div hRpos.ne' hrpos.ne', sub_div, div_self hLpos.ne']
      rw [yWeight, if_pos ⟨hr_mem, hgood.1, hgood.2⟩, hlog]
    · have hg0 : g3 A0 r = 0 := by simp [g3, hgood]
      simp [hg0]
  let xB : ℝ := Real.log ((R - 1 : ℕ) : ℝ) / L
  have hxB_nn : 0 ≤ xB := div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R - 1))) hLpos.le
  have hxB_le : xB ≤ 1 := (div_le_one hLpos).mpr (Real.log_le_log (by exact_mod_cast (by omega : 0 < R - 1)) (by exact_mod_cast (by omega : R - 1 ≤ R)))
  have hsbp := sum_by_parts_log_pow (g3 A0) 3 (by decide) c3 C3 hc3_nn hC3.le
    (fun n hn => by simpa [Nat.factorial] using hG3 n hn)
    0 (R - 1) (by omega) L hL1 φ φ' 49 84 (by norm_num) (by norm_num)
    (fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => P_ggpy (1 - t)) (-6) x := by
        have hd := ((hasDerivAt_id' x).const_sub (1 : ℝ)).const_mul (6 : ℝ)
        simpa [P_ggpy] using hd.const_add (1 : ℝ)
      have h2 := h1.pow 2
      refine h2.congr_deriv ?_; dsimp [φ']; ring)
    (by exact (by fun_prop : Continuous φ').continuousOn)
    (fun x hx => by
      simp only [Nat.cast_add, Nat.cast_zero, zero_add, Nat.cast_one, Real.log_one, zero_div] at hx
      have h0 : 0 ≤ x := hx.1
      have h1 : x ≤ 1 := hx.2.trans hxB_le
      dsimp [φ, P_ggpy]
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith only [h0, h1])
    (fun x hx => by
      simp only [Nat.cast_add, Nat.cast_zero, zero_add, Nat.cast_one, Real.log_one, zero_div] at hx
      have h0 : 0 ≤ x := hx.1
      have h1 : x ≤ 1 := hx.2.trans hxB_le
      dsimp [φ', P_ggpy]
      rw [abs_le]; constructor <;> nlinarith only [h0, h1])
  simp only [Nat.cast_add, Nat.cast_zero, zero_add, Nat.cast_one, Real.log_one, zero_div,
    sub_zero, ↓reduceIte, add_zero, Nat.reduceSub, Nat.factorial] at hsbp
  have hint_full : ∫ x in (0 : ℝ)..1, x ^ 2 * φ x = (38 : ℝ) / 15 := by
    have heq : (fun x : ℝ => x ^ 2 * φ x) = (fun x : ℝ => (P_ggpy (1 - x)) ^ 2 * x ^ 2) := by
      ext x; dsimp [φ]; ring
    rw [heq]; exact ggpy_J0_eq
  have hint_split : (∫ x in (0 : ℝ)..1, x ^ 2 * φ x) - (∫ x in (0 : ℝ)..xB, x ^ 2 * φ x) =
      ∫ x in xB..1, x ^ 2 * φ x := by
    have hcont : Continuous (fun x : ℝ => x ^ 2 * φ x) := by fun_prop
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 xB)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) xB 1)]
  have hint_tail : |∫ x in xB..1, x ^ 2 * φ x| ≤ 49 * (1 - xB) := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := xB) (b := 1)
      (f := fun x : ℝ => x ^ 2 * φ x) (C := 49) fun x hx => by
        rw [Set.uIoc_of_le hxB_le] at hx
        have h0 : 0 ≤ x := hxB_nn.trans hx.1.le
        have h1 : x ≤ 1 := hx.2
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have hx2 : x ^ 2 ≤ 1 := by nlinarith only [h0, h1]
        have hφ : φ x ≤ 49 := by dsimp [φ, P_ggpy]; nlinarith only [h0, h1]
        nlinarith only [hx2, hφ, sq_nonneg x]
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxB_le)] at hbd
    exact hbd
  have h1mxB : 1 - xB ≤ 2 / ((R : ℝ) * L) := by
    have heq : 1 - xB = (Real.log (R : ℝ) - Real.log ((R - 1 : ℕ) : ℝ)) / L := by
      dsimp [xB, L]; rw [sub_div, div_self hLpos.ne']
    rw [heq, div_le_iff₀ hLpos]
    calc Real.log (R : ℝ) - Real.log ((R - 1 : ℕ) : ℝ) ≤ 2 / (R : ℝ) := log_sub_log_pred_le hR
      _ = 2 / ((R : ℝ) * L) * L := by field_simp [hRpos.ne', hLpos.ne']
  have htail_bd : |c3 * L ^ 3 / 2 * (∫ x in (0 : ℝ)..xB, x ^ 2 * φ x) - c3 * L ^ 3 * ((19 : ℝ) / 15)| ≤
      49 * c3 * L ^ 2 := by
    have heq : c3 * L ^ 3 / 2 * (∫ x in (0 : ℝ)..xB, x ^ 2 * φ x) - c3 * L ^ 3 * ((19 : ℝ) / 15) =
        -(c3 * L ^ 3 / 2 * (∫ x in xB..1, x ^ 2 * φ x)) := by
      have hI : ∫ x in (0 : ℝ)..xB, x ^ 2 * φ x = (38 : ℝ) / 15 - ∫ x in xB..1, x ^ 2 * φ x := by
        linarith only [hint_full, hint_split]
      rw [hI]; ring
    rw [heq, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
    calc c3 * L ^ 3 / 2 * |∫ x in xB..1, x ^ 2 * φ x|
        ≤ c3 * L ^ 3 / 2 * (49 * (2 / ((R : ℝ) * L))) :=
          mul_le_mul_of_nonneg_left (hint_tail.trans (mul_le_mul_of_nonneg_left h1mxB (by norm_num))) (by positivity)
      _ = 49 * c3 * L ^ 2 / (R : ℝ) := by field_simp [hRpos.ne', hLpos.ne']
      _ ≤ 49 * c3 * L ^ 2 := div_le_self (by positivity) hR1
  have hlog_bd : 1 + Real.log ((R - 1 : ℕ) : ℝ) ≤ 2 * L := by
    have hle : Real.log ((R - 1 : ℕ) : ℝ) ≤ L :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < R - 1)) (by exact_mod_cast (by omega : R - 1 ≤ R))
    linarith only [hL1, hle]
  have herr_sbp : 2 * C3 * (1 + Real.log ((R - 1 : ℕ) : ℝ)) ^ 2 * (49 + 84 * xB) +
      c3 * L ^ 3 * (2 * 84 * (1 + xB) ^ 2 / L ^ 2) ≤ (1200 * C3 + 700 * c3) * L ^ 2 := by
    have hsq1 : (1 + Real.log ((R - 1 : ℕ) : ℝ)) ^ 2 ≤ 4 * L ^ 2 := by
      calc (1 + Real.log ((R - 1 : ℕ) : ℝ)) ^ 2 ≤ (2 * L) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R - 1) : (1 : ℝ) ≤ ((R - 1 : ℕ) : ℝ))]) hlog_bd 2
        _ = 4 * L ^ 2 := by ring
    have ht1 : 2 * C3 * (1 + Real.log ((R - 1 : ℕ) : ℝ)) ^ 2 * (49 + 84 * xB) ≤ 1200 * C3 * L ^ 2 := by
      have h1 : 49 + 84 * xB ≤ 133 := by linarith only [hxB_le]
      calc 2 * C3 * (1 + Real.log ((R - 1 : ℕ) : ℝ)) ^ 2 * (49 + 84 * xB)
          ≤ 2 * C3 * (4 * L ^ 2) * 133 := by gcongr
        _ ≤ 1200 * C3 * L ^ 2 := by nlinarith only [hC3, sq_nonneg L]
    have ht2 : c3 * L ^ 3 * (2 * 84 * (1 + xB) ^ 2 / L ^ 2) ≤ 700 * c3 * L ^ 2 := by
      have heq : c3 * L ^ 3 * (2 * 84 * (1 + xB) ^ 2 / L ^ 2) = 168 * c3 * (1 + xB) ^ 2 * L := by
        field_simp [hLpos.ne']; ring
      rw [heq]
      have h1x : (1 + xB) ^ 2 ≤ 4 := by nlinarith only [hxB_nn, hxB_le]
      have hLL : L ≤ L ^ 2 := by nlinarith only [hL1]
      calc 168 * c3 * (1 + xB) ^ 2 * L ≤ 168 * c3 * 4 * L ^ 2 := by gcongr
        _ ≤ 700 * c3 * L ^ 2 := by nlinarith only [hc3_nn, sq_nonneg L]
    linarith only [ht1, ht2]
  rw [hsum_eq]
  have htri := abs_sub_le (∑ r ∈ Ioc 0 (R - 1), g3 A0 r * φ (Real.log (r : ℝ) / L))
    (c3 * L ^ 3 / 2 * ∫ x in (0 : ℝ)..xB, x ^ 2 * φ x) (c3 * L ^ 3 * ((19 : ℝ) / 15))
  have hsbp' : |∑ r ∈ Ioc 0 (R - 1), g3 A0 r * φ (Real.log (r : ℝ) / L) -
      c3 * L ^ 3 / 2 * ∫ x in (0 : ℝ)..xB, x ^ 2 * φ x| ≤
      2 * C3 * (1 + Real.log ((R - 1 : ℕ) : ℝ)) ^ 2 * (49 + 84 * xB) +
      c3 * L ^ 3 * (2 * 84 * (1 + xB) ^ 2 / L ^ 2) := by
    simpa [Nat.cast_ofNat] using hsbp
  nlinarith only [htri, hsbp', herr_sbp, htail_bd, hc3_nn, sq_nonneg L]

/-! ### 17c. `yStarWeight` asymptotic and `sum g2(r) * (r / phi(r))` bound -/

set_option maxHeartbeats 800000 in
lemma yStar_asymp (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) {A0 : ℕ} (hA0 : 1 ≤ A0) (h6 : 6 ∣ A0) :
    ∃ C > (0 : ℝ), ∀ R r : ℕ, 3 ≤ R → r ∈ Ico 1 R → Squarefree r → r.Coprime A0 →
      |yStarWeight A0 R r -
        ((A0.totient : ℝ) / (A0 : ℝ)) * Real.log (R : ℝ) *
          Pt_ggpy (1 - Real.log (r : ℝ) / Real.log (R : ℝ))| ≤
        C * ((r : ℝ) / (r.totient : ℝ)) * (1 + Real.log (Real.log (R : ℝ))) := by
  obtain ⟨_, _, C_cop, hC_cop, _, _, hG1c⟩ := h2_pack_of_H2 hH2 hA0 h6
  obtain ⟨C_lp, hC_lp, hLP⟩ := sum_log_prime_div_le hH2
  let c1 : ℝ := (A0.totient : ℝ) / (A0 : ℝ)
  have hc1_nn : 0 ≤ c1 := by positivity
  have hc1_le : c1 ≤ 1 := (div_le_one (by exact_mod_cast hA0)).mpr (by exact_mod_cast Nat.totient_le A0)
  refine ⟨26 * (C_cop + C_lp + 1) + 20, by positivity, fun R r hR hr hr_sf hrA => ?_⟩
  have hr1 : 1 ≤ r := (mem_Ico.mp hr).1
  have hrR : r < R := (mem_Ico.mp hr).2
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hrtot_pos : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hrtot_ge1 : (1 : ℝ) ≤ (r : ℝ) / (r.totient : ℝ) :=
    (one_le_div hrtot_pos).mpr (by exact_mod_cast Nat.totient_le r)
  let L : ℝ := Real.log (R : ℝ)
  have hL1 : 1 ≤ L := one_le_log_of_three_le hR
  have hLpos : 0 < L := by linarith
  have hll_nn : 0 ≤ Real.log L := Real.log_nonneg hL1
  let M : ℕ := (R - 1) / r
  have hM1 : 1 ≤ M := Nat.div_pos (by omega) (by omega)
  have hMr_le : M * r ≤ R - 1 := Nat.div_mul_le_self (R - 1) r
  have hM1r_ge : R ≤ (M + 1) * r := by
    have hlt := Nat.lt_div_mul_add (a := R - 1) (by omega : 0 < r)
    dsimp only [M]
    rw [add_mul, one_mul]; omega
  let g : ℕ → ℝ := fun m => if m.Coprime r then ((r : ℝ) / (r.totient : ℝ)) * g1 A0 m else 0
  let u : ℝ := 1 - Real.log (r : ℝ) / L
  have hu_nn : 0 ≤ u := by
    have hle : Real.log (r : ℝ) / L ≤ 1 := (div_le_one hLpos).mpr (Real.log_le_log hrpos (by exact_mod_cast hrR.le))
    linarith
  have hu_le : u ≤ 1 := by
    have : 0 ≤ Real.log (r : ℝ) / L := div_nonneg (Real.log_nonneg (by exact_mod_cast hr1)) hLpos.le
    linarith
  let φ : ℝ → ℝ := fun x => P_ggpy (u - x)
  have hsum_eq : yStarWeight A0 R r = ∑ m ∈ Ioc 0 M, g m * φ (Real.log (m : ℝ) / L) := by
    rw [yStarWeight, if_pos ⟨hr, hr_sf, hrA⟩]
    have hfil : (Ico 1 R).filter (fun m => m * r < R ∧ m.Coprime r) = (Ioc 0 M).filter (fun m => m.Coprime r) := by
      ext m; simp only [mem_filter, mem_Ico, mem_Ioc]
      constructor
      · rintro ⟨⟨hm1, _⟩, hmr, hcop⟩
        exact ⟨⟨by omega, (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)⟩, hcop⟩
      · rintro ⟨⟨hm1, hmM⟩, hcop⟩
        have hmr : m * r ≤ R - 1 := (Nat.le_div_iff_mul_le (by omega)).mp hmM
        have hmR : m < R := lt_of_le_of_lt (Nat.le_mul_of_pos_right m (by omega : 0 < r)) (by omega)
        exact ⟨⟨by omega, hmR⟩, by omega, hcop⟩
    rw [hfil, mul_sum, sum_filter]
    apply sum_congr rfl; intro m hm
    by_cases hcop : m.Coprime r
    · dsimp only [g]; rw [if_pos hcop, if_pos hcop]
      by_cases hgm : Squarefree m ∧ m.Coprime A0
      · have hm1 : 1 ≤ m := (mem_Ioc.mp hm).1
        have hmM : m ≤ M := (mem_Ioc.mp hm).2
        have hmr_lt : m * r < R := by have := (Nat.le_div_iff_mul_le (by omega)).mp hmM; omega
        have hmr_mem : m * r ∈ Ico 1 R := mem_Ico.mpr ⟨by nlinarith only [hm1, hr1], hmr_lt⟩
        have hmr_sf : Squarefree (m * r) := (Nat.squarefree_mul hcop).mpr ⟨hgm.1, hr_sf⟩
        have hmr_A0 : (m * r).Coprime A0 := hgm.2.mul_left hrA
        have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
        have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
        have hlog : Real.log ((R : ℝ) / ((m * r : ℕ) : ℝ)) / Real.log (R : ℝ) = u - Real.log (m : ℝ) / L := by
          rw [Nat.cast_mul, Real.log_div hRpos.ne' (mul_pos hmpos hrpos).ne', Real.log_mul hmpos.ne' hrpos.ne']
          dsimp [u]; change (L - (Real.log (m : ℝ) + Real.log (r : ℝ))) / L = 1 - Real.log (r : ℝ) / L - Real.log (m : ℝ) / L
          field_simp [hLpos.ne']; ring
        have hyw : yWeight A0 R (m * r) = φ (Real.log (m : ℝ) / L) := by
          unfold yWeight; rw [if_pos ⟨hmr_mem, hmr_sf, hmr_A0⟩, hlog]
        rw [hyw]; ring
      · have hg0 : g1 A0 m = 0 := by simp [g1, hgm]
        simp [hg0]
    · dsimp only [g]; rw [if_neg hcop, if_neg hcop]; ring
  let E : ℝ := ((r : ℝ) / (r.totient : ℝ)) * (C_cop + C_lp + Real.log L)
  have hE_nn : 0 ≤ E := mul_nonneg (by positivity) (by linarith)
  have hG : ∀ n : ℕ, 1 ≤ n →
      |∑ k ∈ Icc 1 n, g k - c1 * (Real.log (n : ℝ)) ^ 1 / (Nat.factorial 1 : ℝ)| ≤
        E * (1 + Real.log (n : ℝ)) ^ (1 - 1) := by
    intro n hn
    simp only [pow_one, Nat.factorial, Nat.cast_one, div_one, Nat.sub_self, pow_zero, mul_one]
    have hsumg : ∑ k ∈ Icc 1 n, g k =
        ((r : ℝ) / (r.totient : ℝ)) * ∑ m ∈ (Icc 1 n).filter (fun m => m.Coprime r), g1 A0 m := by
      rw [mul_sum, sum_filter]
    rw [hsumg]
    have h1 := hG1c r hr_sf hrA n hn
    have h2 := hLP R r hR hr1 hrR
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  let xB : ℝ := Real.log (M : ℝ) / L
  have hxB_nn : 0 ≤ xB := div_nonneg (Real.log_nonneg (by exact_mod_cast hM1)) hLpos.le
  have hxB_le_u : xB ≤ u := by
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
    have h1 : Real.log (M : ℝ) + Real.log (r : ℝ) ≤ L := by
      rw [← Real.log_mul hMpos.ne' hrpos.ne']
      exact Real.log_le_log (mul_pos hMpos hrpos) (by exact_mod_cast (by omega : M * r ≤ R))
    dsimp [xB, u]; rw [le_sub_iff_add_le, ← add_div, div_le_one hLpos]; exact h1
  have hsbp := sum_by_parts_log_pow g 1 (by decide) c1 E hc1_nn hE_nn hG 0 M hM1 L hL1
    φ (fun _ => -6) 7 6 (by norm_num) (by norm_num)
    (fun x _ => by
      have hd := ((hasDerivAt_id' x).const_sub u).const_mul (6 : ℝ)
      simpa [φ, P_ggpy] using hd.const_add (1 : ℝ))
    continuousOn_const
    (fun x hx => by
      simp only [Nat.cast_add, Nat.cast_zero, zero_add, Nat.cast_one, Real.log_one, zero_div] at hx
      dsimp [φ, P_ggpy]; rw [abs_le]; constructor <;> linarith [hx.1, hx.2.trans hxB_le_u])
    (fun _ _ => by norm_num)
  simp only [Nat.cast_add, Nat.cast_zero, zero_add, Nat.cast_one, Real.log_one, zero_div,
    sub_zero, ↓reduceIte, add_zero, Nat.sub_self, Nat.factorial, pow_zero, one_mul, div_one, pow_one, mul_one] at hsbp
  have hint_full : ∫ x in (0 : ℝ)..u, φ x = Pt_ggpy u := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) u, HasDerivAt (fun t : ℝ => (1 + 6 * u) * t - 3 * t ^ 2) (φ x) x := by
      intro x _
      have hd := ((hasDerivAt_id' x).const_mul (1 + 6 * u)).sub ((hasDerivAt_pow 2 x).const_mul (3 : ℝ))
      refine hd.congr_deriv ?_; dsimp [φ, P_ggpy]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous φ).intervalIntegrable _ _)]
    dsimp [Pt_ggpy]; ring
  have hint_split : (∫ x in (0 : ℝ)..u, φ x) - (∫ x in (0 : ℝ)..xB, φ x) = ∫ x in xB..u, φ x := by
    have hcont : Continuous φ := by fun_prop
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 xB)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) xB u)]
  have hint_tail : |∫ x in xB..u, φ x| ≤ 7 * (u - xB) := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := xB) (b := u) (f := φ) (C := 7) fun x hx => by
      rw [Set.uIoc_of_le hxB_le_u] at hx
      rw [Real.norm_eq_abs]; dsimp [φ, P_ggpy]; rw [abs_le]; constructor <;> linarith [hxB_nn, hx.1, hx.2, hu_le]
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxB_le_u)] at hbd
    exact hbd
  have hLumxB : L * (u - xB) ≤ 1 := by
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
    have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    have heq : L * (u - xB) = Real.log ((R : ℝ) / ((M : ℝ) * (r : ℝ))) := by
      rw [Real.log_div hRpos.ne' (mul_pos hMpos hrpos).ne', Real.log_mul hMpos.ne' hrpos.ne']
      dsimp [u, xB]
      rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hLpos.ne', mul_div_cancel₀ _ hLpos.ne']
      dsimp [L]; ring
    rw [heq]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hRpos (mul_pos hMpos hrpos))
    have h2 : (R : ℝ) / ((M : ℝ) * (r : ℝ)) ≤ 2 := by
      rw [div_le_iff₀ (mul_pos hMpos hrpos)]
      have hMle : (M + 1 : ℕ) ≤ 2 * M := by omega
      have hRle : (R : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * (r : ℝ) := by exact_mod_cast hM1r_ge
      have hM2 : ((M + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hMle
      nlinarith only [hRle, hM2, hrpos]
    linarith only [h1, h2]
  have htail_bd : |c1 * L * (∫ x in (0 : ℝ)..xB, φ x) - c1 * L * Pt_ggpy u| ≤ 7 := by
    have heq : c1 * L * (∫ x in (0 : ℝ)..xB, φ x) - c1 * L * Pt_ggpy u = -(c1 * L * ∫ x in xB..u, φ x) := by
      have hI : ∫ x in (0 : ℝ)..xB, φ x = Pt_ggpy u - ∫ x in xB..u, φ x := by linarith only [hint_full, hint_split]
      rw [hI]; ring
    rw [heq, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    calc c1 * L * |∫ x in xB..u, φ x| ≤ c1 * L * (7 * (u - xB)) := mul_le_mul_of_nonneg_left hint_tail (by positivity)
      _ = 7 * c1 * (L * (u - xB)) := by ring
      _ ≤ 7 * 1 * 1 := by nlinarith only [hc1_nn, hc1_le, hLumxB, hLpos, hxB_le_u]
      _ = 7 := by ring
  have htri := abs_sub_le (∑ m ∈ Ioc 0 M, g m * φ (Real.log (m : ℝ) / L)) (c1 * L * ∫ x in (0 : ℝ)..xB, φ x) (c1 * L * Pt_ggpy u)
  rw [hsum_eq]
  have h12 : c1 * L * (2 * 6 / L ^ 2) ≤ 12 := by
    have heq : c1 * L * (2 * 6 / L ^ 2) = 12 * c1 / L := by
      field_simp [hLpos.ne']; ring
    rw [heq]; exact (div_le_iff₀ hLpos).mpr (by nlinarith only [hc1_le, hL1])
  have hxB1 : xB ≤ 1 := hxB_le_u.trans hu_le
  have hEbd : 2 * E * (7 + 6 * xB) ≤ 26 * (C_cop + C_lp + 1) * ((r : ℝ) / (r.totient : ℝ)) * (1 + Real.log L) := by
    have hE_le : E ≤ (C_cop + C_lp + 1) * ((r : ℝ) / (r.totient : ℝ)) * (1 + Real.log L) := by
      dsimp [E]
      have h1 : C_cop + C_lp + Real.log L ≤ (C_cop + C_lp + 1) * (1 + Real.log L) := by nlinarith only [hC_cop, hC_lp, hll_nn]
      calc ((r : ℝ) / (r.totient : ℝ)) * (C_cop + C_lp + Real.log L)
          ≤ ((r : ℝ) / (r.totient : ℝ)) * ((C_cop + C_lp + 1) * (1 + Real.log L)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    have h76 : 7 + 6 * xB ≤ 13 := by linarith only [hxB1]
    calc 2 * E * (7 + 6 * xB) ≤ 2 * ((C_cop + C_lp + 1) * ((r : ℝ) / (r.totient : ℝ)) * (1 + Real.log L)) * 13 := by gcongr
      _ = _ := by ring
  have h19 : (19 : ℝ) ≤ 20 * ((r : ℝ) / (r.totient : ℝ)) * (1 + Real.log L) := by nlinarith only [hrtot_ge1, hll_nn]
  linarith only [htri, hsbp, htail_bd, h12, hEbd, h19]

lemma sum_g2_mul_div_totient_le (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) {A0 : ℕ} (hA0 : 1 ≤ A0) (h6 : 6 ∣ A0) :
    ∃ C > (0 : ℝ), ∀ R : ℕ, 3 ≤ R →
      ∑ r ∈ Ico 1 R, g2 A0 r * ((r : ℝ) / (r.totient : ℝ)) ≤ C * (Real.log (R : ℝ)) ^ 2 := by
  obtain ⟨h3eq, hc3_lb, C2, hC2, hG2, _, _⟩ := h2_pack_of_H2 hH2 hA0 h6
  let c2 : ℝ := c2OfH2 hH2 A0
  have hc1_pos : (0 : ℝ) < (A0.totient : ℝ) / (A0 : ℝ) :=
    div_pos (by exact_mod_cast Nat.totient_pos.mpr hA0) (by exact_mod_cast hA0)
  have hc2_nn : 0 ≤ c2 := by
    have : 0 ≤ ((A0.totient : ℝ) / (A0 : ℝ)) * c2 := le_trans (by positivity) (h3eq ▸ hc3_lb)
    exact nonneg_of_mul_nonneg_right this hc1_pos
  let K2 : ℝ := c2 / 2 + 2 * C2
  refine ⟨Real.exp 20 * K2 + 1, by positivity, fun R hR => ?_⟩
  have hL1 : (1 : ℝ) ≤ Real.log (R : ℝ) := one_le_log_of_three_le hR
  have hG2_ub : ∑ m ∈ Ico 1 R, g2 A0 m ≤ K2 * (Real.log (R : ℝ)) ^ 2 := by
    have hsub : Ico 1 R ⊆ Icc 1 R := fun x hx => mem_Icc.mpr ⟨(mem_Ico.mp hx).1, (mem_Ico.mp hx).2.le⟩
    have h1 : ∑ m ∈ Ico 1 R, g2 A0 m ≤ ∑ m ∈ Icc 1 R, g2 A0 m :=
      sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => by
        dsimp [g2]; split_ifs with h
        · exact prod_nonneg fun p hp => by
            have hp_pr := Nat.prime_of_mem_primeFactors hp
            have hnd : ¬ p ∣ A0 := fun hd => hp_pr.not_dvd_one (h.2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hd)
            have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast prime_ge_five_of_not_dvd_six h6 hp_pr hnd
            exact div_nonneg (by norm_num) (by linarith)
        · exact le_rfl
    have h2 := (abs_le.mp (hG2 R (by omega))).2
    have hLL : 1 + Real.log (R : ℝ) ≤ 2 * (Real.log (R : ℝ)) ^ 2 := by nlinarith
    dsimp [K2]; nlinarith
  have hg2_nn : ∀ n : ℕ, 0 ≤ g2 A0 n := fun n => by
    dsimp [g2]; split_ifs with h
    · exact prod_nonneg fun p hp => by
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hnd : ¬ p ∣ A0 := fun hd => hp_pr.not_dvd_one (h.2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hd)
        have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast prime_ge_five_of_not_dvd_six h6 hp_pr hnd
        exact div_nonneg (by norm_num) (by linarith)
    · exact le_rfl
  let S := (Ico 1 R).filter (fun r => Squarefree r ∧ r.Coprime A0)
  have hfact : ∑ r ∈ Ico 1 R, g2 A0 r * ((r : ℝ) / (r.totient : ℝ)) ≤
      (∑ d ∈ Ico 1 R, g2 A0 d / (d.totient : ℝ)) * (∑ m ∈ Ico 1 R, g2 A0 m) := by
    have hS_eq : ∑ r ∈ Ico 1 R, g2 A0 r * ((r : ℝ) / (r.totient : ℝ)) =
        ∑ r ∈ S, g2 A0 r * ((r : ℝ) / (r.totient : ℝ)) := by
      symm; refine sum_subset (filter_subset _ _) fun r hr hnot => ?_
      have hbad : ¬ (Squarefree r ∧ r.Coprime A0) := fun h => hnot (mem_filter.mpr ⟨hr, h⟩)
      simp [g2, hbad]
    have hrew : ∑ r ∈ S, g2 A0 r * ((r : ℝ) / (r.totient : ℝ)) =
        ∑ r ∈ S, ∑ d ∈ r.divisors, (g2 A0 d / (d.totient : ℝ)) * g2 A0 (r / d) := by
      apply sum_congr rfl; intro r hr
      have hgood : Squarefree r ∧ r.Coprime A0 := (mem_filter.mp hr).2
      rw [← sum_inv_totient_divisors_eq hgood.1, mul_sum]
      apply sum_congr rfl; intro d hd
      have hdr : d ∣ r := (Nat.mem_divisors.mp hd).1
      have hcop : d.Coprime (r / d) := by
        refine Nat.coprime_of_dvd fun p hp hpd hpm => hp.not_isUnit (hgood.1 p ?_)
        obtain ⟨a, ha⟩ := hpd; obtain ⟨b, hb⟩ := hpm
        exact ⟨a * b, by
          calc r = d * (r / d) := (Nat.mul_div_cancel' hdr).symm
            _ = (p * a) * (p * b) := by rw [hb, ha]
            _ = p * p * (a * b) := by ring⟩
      have hmul := (g2_isMul A0).2.2 d (r / d) hcop
      rw [Nat.mul_div_cancel' hdr] at hmul
      rw [hmul]; ring
    have hsig : ∑ r ∈ S, ∑ d ∈ r.divisors, (g2 A0 d / (d.totient : ℝ)) * g2 A0 (r / d) =
        ∑ x ∈ S.sigma Nat.divisors, (g2 A0 x.2 / (x.2.totient : ℝ)) * g2 A0 (x.1 / x.2) :=
      (Finset.sum_sigma S Nat.divisors (fun x => (g2 A0 x.2 / (x.2.totient : ℝ)) * g2 A0 (x.1 / x.2))).symm
    rw [hS_eq, hrew, hsig, sum_mul_sum, ← Finset.sum_product']
    let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
    have hmaps : (S.sigma Nat.divisors).image f ⊆ Ico 1 R ×ˢ Ico 1 R := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      simp only [mem_sigma, S, mem_filter, mem_Ico, Nat.mem_divisors] at hx
      have hx1_lt : x.1 < R := hx.1.1.2
      have hd1 : 1 ≤ x.2 := Nat.pos_of_dvd_of_pos hx.2.1 (by omega)
      have hd_le : x.2 ≤ x.1 := Nat.le_of_dvd (by omega) hx.2.1
      have hq1 : 1 ≤ x.1 / x.2 := Nat.div_pos hd_le (by omega)
      have hq_le : x.1 / x.2 ≤ x.1 := Nat.div_le_self x.1 x.2
      exact mem_product.mpr ⟨mem_Ico.mpr ⟨hd1, lt_of_le_of_lt hd_le hx1_lt⟩,
        mem_Ico.mpr ⟨hq1, lt_of_le_of_lt hq_le hx1_lt⟩⟩
    have hinj_f : Set.InjOn f (S.sigma Nat.divisors : Set (Σ _ : ℕ, ℕ)) := by
      intro ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy hxy
      simp only [f, Prod.mk.injEq] at hxy
      simp only [mem_coe, mem_sigma, Nat.mem_divisors] at hx hy
      have h1 : x1 = y1 := by
        rw [← Nat.mul_div_cancel' hx.2.1, ← Nat.mul_div_cancel' hy.2.1, hxy.2, hxy.1]
      subst h1; exact Sigma.ext rfl (by simpa using hxy.1)
    calc ∑ x ∈ S.sigma Nat.divisors, (g2 A0 x.2 / (x.2.totient : ℝ)) * g2 A0 (x.1 / x.2)
        = ∑ y ∈ (S.sigma Nat.divisors).image f, (g2 A0 y.1 / (y.1.totient : ℝ)) * g2 A0 y.2 :=
          (Finset.sum_image (f := fun y : ℕ × ℕ => (g2 A0 y.1 / (y.1.totient : ℝ)) * g2 A0 y.2)
            (g := f) (fun x hx y hy h => hinj_f hx hy h)).symm
      _ ≤ ∑ y ∈ Ico 1 R ×ˢ Ico 1 R, (g2 A0 y.1 / (y.1.totient : ℝ)) * g2 A0 y.2 :=
          sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => mul_nonneg (div_nonneg (hg2_nn _) (Nat.cast_nonneg _)) (hg2_nn _))
  have hfirst : ∑ d ∈ Ico 1 R, g2 A0 d / (d.totient : ℝ) ≤ Real.exp 20 := by
    have hS_eq : ∑ d ∈ Ico 1 R, g2 A0 d / (d.totient : ℝ) = ∑ d ∈ S, g2 A0 d / (d.totient : ℝ) := by
      symm; refine sum_subset (filter_subset _ _) fun d hd hnot => ?_
      have hbad : ¬ (Squarefree d ∧ d.Coprime A0) := fun h => hnot (mem_filter.mpr ⟨hd, h⟩)
      simp [g2, hbad]
    rw [hS_eq]
    have hpt : ∑ d ∈ S, g2 A0 d / (d.totient : ℝ) ≤
        ∑ d ∈ S, ∏ p ∈ d.primeFactors, (10 : ℝ) / ((p : ℝ) ^ 2) := by
      apply sum_le_sum; intro d hd
      have hgood := (mem_filter.mp hd).2
      have htot_sf : (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
        have htot := Nat.totient_eq_mul_prod_factors d
        have hq := congrArg (fun x : ℚ => (x : ℝ)) htot
        simp only [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv, Rat.cast_natCast, one_div] at hq
        have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hgood.1]
        rw [hq, hd_prod, ← prod_mul_distrib]
        apply prod_congr rfl; intro p hp
        have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
        field_simp [hp0]
      rw [g2, if_pos hgood, htot_sf, ← prod_div_distrib]
      refine prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
      · have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hnd : ¬ p ∣ A0 := fun h => hp_pr.not_dvd_one (hgood.2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h)
        have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast prime_ge_five_of_not_dvd_six h6 hp_pr hnd
        exact div_nonneg (div_nonneg (by norm_num) (by linarith)) (by linarith)
      · have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hnd : ¬ p ∣ A0 := fun h => hp_pr.not_dvd_one (hgood.2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h)
        have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast prime_ge_five_of_not_dvd_six h6 hp_pr hnd
        rw [div_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
        nlinarith
    let Pset := (Icc 1 R).filter Nat.Prime
    have hinj : ∑ d ∈ S, ∏ p ∈ d.primeFactors, (10 : ℝ) / ((p : ℝ) ^ 2) ≤
        ∑ T ∈ Pset.powerset, ∏ p ∈ T, (10 : ℝ) / ((p : ℝ) ^ 2) := by
      have hmaps : S.image Nat.primeFactors ⊆ Pset.powerset := by
        intro T hT
        obtain ⟨d, hd, rfl⟩ := mem_image.mp hT
        rw [mem_powerset]; intro p hp
        have hd_mem := (mem_filter.mp hd).1
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hp_le : p ≤ R := (Nat.le_of_dvd (mem_Ico.mp hd_mem).1 (Nat.dvd_of_mem_primeFactors hp)).trans (mem_Ico.mp hd_mem).2.le
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp_pr.one_le, hp_le⟩, hp_pr⟩
      have hinj_pf : Set.InjOn Nat.primeFactors (S : Set ℕ) := fun a ha b hb hab => by
        rw [← Nat.prod_primeFactors_of_squarefree (mem_filter.mp ha).2.1,
            ← Nat.prod_primeFactors_of_squarefree (mem_filter.mp hb).2.1, hab]
      calc ∑ d ∈ S, ∏ p ∈ d.primeFactors, (10 : ℝ) / ((p : ℝ) ^ 2)
          = ∑ T ∈ S.image Nat.primeFactors, ∏ p ∈ T, (10 : ℝ) / ((p : ℝ) ^ 2) :=
            (Finset.sum_image (f := fun T : Finset ℕ => ∏ p ∈ T, (10 : ℝ) / ((p : ℝ) ^ 2))
              (g := Nat.primeFactors) (fun a ha b hb h => hinj_pf ha hb h)).symm
        _ ≤ ∑ T ∈ Pset.powerset, ∏ p ∈ T, (10 : ℝ) / ((p : ℝ) ^ 2) :=
            sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => prod_nonneg fun _ _ => by positivity)
    have hprod_eq : ∑ T ∈ Pset.powerset, ∏ p ∈ T, (10 : ℝ) / ((p : ℝ) ^ 2) =
        ∏ p ∈ Pset, (1 + (10 : ℝ) / ((p : ℝ) ^ 2)) := by
      rw [Finset.prod_one_add]
    have hexp_bd : ∏ p ∈ Pset, (1 + (10 : ℝ) / ((p : ℝ) ^ 2)) ≤ Real.exp 20 := by
      calc ∏ p ∈ Pset, (1 + (10 : ℝ) / ((p : ℝ) ^ 2))
          ≤ ∏ p ∈ Pset, Real.exp ((10 : ℝ) / ((p : ℝ) ^ 2)) :=
            prod_le_prod (fun _ _ => by positivity) (fun p _ => by linarith [Real.add_one_le_exp ((10 : ℝ) / ((p : ℝ) ^ 2))])
        _ = Real.exp (∑ p ∈ Pset, (10 : ℝ) / ((p : ℝ) ^ 2)) := (Real.exp_sum Pset _).symm
        _ ≤ Real.exp 20 := by
            apply Real.exp_le_exp.mpr
            have h1 : ∑ p ∈ Pset, (10 : ℝ) / ((p : ℝ) ^ 2) ≤ ∑ n ∈ Icc 1 R, (10 : ℝ) / ((n : ℝ) ^ 2) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
            have h2 : ∑ n ∈ Icc 1 R, (10 : ℝ) / ((n : ℝ) ^ 2) = 10 * ∑ n ∈ Icc 1 R, (1 : ℝ) / ((n : ℝ) ^ 2) := by
              rw [mul_sum]; apply sum_congr rfl; intro n _; ring
            linarith [sum_inv_sq_Icc_le R]
    exact hpt.trans (hinj.trans (hprod_eq ▸ hexp_bd))
  calc ∑ r ∈ Ico 1 R, g2 A0 r * ((r : ℝ) / (r.totient : ℝ))
      ≤ (∑ d ∈ Ico 1 R, g2 A0 d / (d.totient : ℝ)) * (∑ m ∈ Ico 1 R, g2 A0 m) := hfact
    _ ≤ Real.exp 20 * (K2 * (Real.log (R : ℝ)) ^ 2) :=
        mul_le_mul hfirst hG2_ub (sum_nonneg fun _ _ => hg2_nn _) (Real.exp_pos 20).le
    _ ≤ (Real.exp 20 * K2 + 1) * (Real.log (R : ℝ)) ^ 2 := by nlinarith [sq_nonneg (Real.log (R : ℝ))]

/-! ### 17d. Lower asymptotic for `TpWeight A0 R p` -/

def V12_ggpy (y : ℝ) : ℝ :=
  (11 / 2 : ℝ) * y ^ 2 - (29 / 3 : ℝ) * y ^ 3 + (25 / 4 : ℝ) * y ^ 4 - (7 / 5 : ℝ) * y ^ 5

set_option maxHeartbeats 1200000 in
lemma Tp_lower_asymp (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) {A0 : ℕ} (hA0 : 1 ≤ A0) (h6 : 6 ∣ A0) :
    ∃ C > (0 : ℝ), ∀ R p : ℕ, 3 ≤ R → p.Prime → ¬ p ∣ A0 →
      let c1 := (A0.totient : ℝ) / (A0 : ℝ)
      let c3 := c3OfH2 hH2 A0
      let L := Real.log (R : ℝ)
      let Vval := if p < R then V12_ggpy (Real.log (p : ℝ) / L) else (41 : ℝ) / 60
      c1 * c3 * L ^ 4 * Vval - C * (L ^ 3 * (1 + Real.log L) + L ^ 4 / (p : ℝ)) ≤ TpWeight A0 R p := by
  obtain ⟨C_y, hC_y, hyStar⟩ := yStar_asymp hH2 hA0 h6
  obtain ⟨C_gt, hC_gt, hG2tot⟩ := sum_g2_mul_div_totient_le hH2 hA0 h6
  obtain ⟨h3eq, hc3_lb, C2, hC2, hG2, _, _⟩ := h2_pack_of_H2 hH2 hA0 h6
  let c1 : ℝ := (A0.totient : ℝ) / (A0 : ℝ)
  let c2 : ℝ := c2OfH2 hH2 A0
  let c3 : ℝ := c3OfH2 hH2 A0
  have hc1_pos : 0 < c1 := div_pos (by exact_mod_cast Nat.totient_pos.mpr hA0) (by exact_mod_cast hA0)
  have hc1_le : c1 ≤ 1 := (div_le_one (by exact_mod_cast hA0)).mpr (by exact_mod_cast Nat.totient_le A0)
  have hc3_eq : c3 = c1 * c2 := h3eq
  have hc2_nn : 0 ≤ c2 := nonneg_of_mul_nonneg_right (le_trans (by positivity) (h3eq ▸ hc3_lb)) hc1_pos
  let K2 : ℝ := c2 / 2 + 2 * C2
  have hg2_nn : ∀ n : ℕ, 0 ≤ g2 A0 n := fun n => by
    dsimp [g2]; split_ifs with h
    · exact prod_nonneg fun q hq => by
        have hq_pr := Nat.prime_of_mem_primeFactors hq
        have hnd : ¬ q ∣ A0 := fun hd => hq_pr.not_dvd_one (h.2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) hd)
        have hq5 : (5 : ℝ) ≤ q := by exact_mod_cast prime_ge_five_of_not_dvd_six h6 hq_pr hnd
        exact div_nonneg (by norm_num) (by linarith)
    · exact le_rfl
  let Ctot : ℝ := 24 * C_y * C_gt + 80 * K2 + 1200 * C2 + 1000 * c2 + 10
  refine ⟨Ctot, by positivity, fun R p hR hp hpA => ?_⟩
  dsimp only
  let L : ℝ := Real.log (R : ℝ)
  have hL1 : 1 ≤ L := one_le_log_of_three_le hR
  have hLpos : 0 < L := by linarith
  have hll_nn : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hp5_nat : 5 ≤ p := prime_ge_five_of_not_dvd_six h6 hp hpA
  have hppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hG2_ub : ∑ m ∈ Ico 1 R, g2 A0 m ≤ K2 * L ^ 2 := by
    have hsub : Ico 1 R ⊆ Icc 1 R := fun x hx => mem_Icc.mpr ⟨(mem_Ico.mp hx).1, (mem_Ico.mp hx).2.le⟩
    have h1 := sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hg2_nn m
    have h2 := (abs_le.mp (hG2 R (by omega))).2
    have hLL : 1 + L ≤ 2 * L ^ 2 := by nlinarith only [hL1]
    dsimp [K2]; nlinarith only [h1, h2, hLL, hC2, hc2_nn, sq_nonneg L]
  let Afun : ℕ → ℝ := fun r =>
    c1 * L * Pt_ggpy (1 - Real.log (r : ℝ) / L) -
      if r * p < R then c1 * L * Pt_ggpy (1 - Real.log ((r * p : ℕ) : ℝ) / L) else 0
  have hA_bd : ∀ r ∈ Ico 1 R, |Afun r| ≤ 4 * L := by
    intro r hr
    have hr1 : 1 ≤ r := (mem_Ico.mp hr).1
    have hrR : r < R := (mem_Ico.mp hr).2
    have hu1_0 : 0 ≤ 1 - Real.log (r : ℝ) / L := by
      have : Real.log (r : ℝ) / L ≤ 1 := (div_le_one hLpos).mpr (Real.log_le_log (by exact_mod_cast hr1) (by exact_mod_cast hrR.le))
      linarith
    have hu1_1 : 1 - Real.log (r : ℝ) / L ≤ 1 := by
      have : 0 ≤ Real.log (r : ℝ) / L := div_nonneg (Real.log_nonneg (by exact_mod_cast hr1)) hLpos.le
      linarith
    have hPt1_0 : 0 ≤ Pt_ggpy (1 - Real.log (r : ℝ) / L) := by dsimp [Pt_ggpy]; nlinarith only [hu1_0, hu1_1]
    have hPt1_4 : Pt_ggpy (1 - Real.log (r : ℝ) / L) ≤ 4 := by dsimp [Pt_ggpy]; nlinarith only [hu1_0, hu1_1]
    dsimp [Afun]
    split_ifs with hrp
    · have hu2_0 : 0 ≤ 1 - Real.log ((r * p : ℕ) : ℝ) / L := by
        have : Real.log ((r * p : ℕ) : ℝ) / L ≤ 1 :=
          (div_le_one hLpos).mpr (Real.log_le_log (by exact_mod_cast (by nlinarith only [hr1, hp.pos] : 0 < r * p)) (by exact_mod_cast hrp.le))
        linarith
      have hu2_le : 1 - Real.log ((r * p : ℕ) : ℝ) / L ≤ 1 - Real.log (r : ℝ) / L := by
        have : Real.log (r : ℝ) ≤ Real.log ((r * p : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast hr1) (by exact_mod_cast (Nat.le_mul_of_pos_right r hp.pos))
        have := div_le_div_of_nonneg_right this hLpos.le
        linarith
      have hPt2_0 : 0 ≤ Pt_ggpy (1 - Real.log ((r * p : ℕ) : ℝ) / L) := by dsimp [Pt_ggpy]; nlinarith only [hu2_0, hu2_le, hu1_1]
      have hPt2_le : Pt_ggpy (1 - Real.log ((r * p : ℕ) : ℝ) / L) ≤ Pt_ggpy (1 - Real.log (r : ℝ) / L) := by
        dsimp [Pt_ggpy]; nlinarith only [hu2_0, hu2_le, hu1_0, hu1_1]
      have hc1L_pos : 0 < c1 * L := mul_pos hc1_pos hLpos
      have hc1L_le : c1 * L ≤ L := mul_le_of_le_one_left hLpos.le hc1_le
      rw [abs_of_nonneg (by nlinarith only [hc1L_pos, hPt2_le])]; nlinarith only [hc1L_pos, hc1L_le, hPt1_4, hPt2_0]
    · have hc1L_pos : 0 < c1 * L := mul_pos hc1_pos hLpos
      have hc1L_le : c1 * L ≤ L := mul_le_of_le_one_left hLpos.le hc1_le
      rw [sub_zero, abs_of_nonneg (by nlinarith only [hc1L_pos, hPt1_0])]; nlinarith only [hc1L_pos, hc1L_le, hPt1_4]
  -- Step 1: Replace yStarWeight difference with Afun via (A + E)^2 >= A^2 - 2|A||E|
  have hstep1 : (∑ r ∈ (Ico 1 R).filter (fun r => ¬ p ∣ r), g2 A0 r * (Afun r) ^ 2) -
      24 * C_y * C_gt * L ^ 3 * (1 + Real.log L) ≤ TpWeight A0 R p := by
    rw [Tp_diag h6 hp hpA]
    have hpt : ∀ r ∈ (Ico 1 R).filter (fun r => ¬ p ∣ r),
        g2 A0 r * (Afun r) ^ 2 - 24 * C_y * L * (1 + Real.log L) * (g2 A0 r * ((r : ℝ) / (r.totient : ℝ))) ≤
          g2 A0 r * (yStarWeight A0 R r - yStarWeight A0 R (r * p)) ^ 2 := by
      intro r hr
      have hr_mem : r ∈ Ico 1 R := (mem_filter.mp hr).1
      have hpr : ¬ p ∣ r := (mem_filter.mp hr).2
      by_cases hgood : Squarefree r ∧ r.Coprime A0
      · have herr1 := hyStar R r hR hr_mem hgood.1 hgood.2
        have herr2 : |yStarWeight A0 R (r * p) -
            (if r * p < R then c1 * L * Pt_ggpy (1 - Real.log ((r * p : ℕ) : ℝ) / L) else 0)| ≤
            2 * C_y * ((r : ℝ) / (r.totient : ℝ)) * (1 + Real.log L) := by
          split_ifs with hrp
          · have hrp_mem : r * p ∈ Ico 1 R := mem_Ico.mpr ⟨by nlinarith [(mem_Ico.mp hr_mem).1, hp.pos], hrp⟩
            have hcop_rp : r.Coprime p := (hp.coprime_iff_not_dvd.mpr hpr).symm
            have hrp_sf : Squarefree (r * p) := (Nat.squarefree_mul hcop_rp).mpr ⟨hgood.1, hp.squarefree⟩
            have hrp_A0 : (r * p).Coprime A0 := hgood.2.mul_left (hp.coprime_iff_not_dvd.mpr hpA)
            have h2 := hyStar R (r * p) hR hrp_mem hrp_sf hrp_A0
            have hrat : ((r * p : ℕ) : ℝ) / ((r * p).totient : ℝ) ≤ 2 * ((r : ℝ) / (r.totient : ℝ)) := by
              rw [Nat.totient_mul hcop_rp, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_mul,
                  Nat.cast_sub hp.one_le, Nat.cast_one]
              have hrt : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr (mem_Ico.mp hr_mem).1
              have hp2 : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
                have hp2R : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
                rw [div_le_iff₀ (by linarith only [hp2R])]
                linarith only [hp2R]
              have heq : (r : ℝ) * (p : ℝ) / ((r.totient : ℝ) * ((p : ℝ) - 1)) =
                  ((r : ℝ) / (r.totient : ℝ)) * ((p : ℝ) / ((p : ℝ) - 1)) :=
                (div_mul_div_comm (r : ℝ) (r.totient : ℝ) (p : ℝ) ((p : ℝ) - 1)).symm
              rw [heq]; nlinarith only [hp2, div_nonneg (Nat.cast_nonneg r) hrt.le]
            calc |yStarWeight A0 R (r * p) - c1 * L * Pt_ggpy (1 - Real.log ((r * p : ℕ) : ℝ) / L)|
                ≤ C_y * (((r * p : ℕ) : ℝ) / ((r * p).totient : ℝ)) * (1 + Real.log L) := h2
              _ ≤ C_y * (2 * ((r : ℝ) / (r.totient : ℝ))) * (1 + Real.log L) := by gcongr
              _ = 2 * C_y * ((r : ℝ) / (r.totient : ℝ)) * (1 + Real.log L) := by ring
          · have hzero : yStarWeight A0 R (r * p) = 0 := by
              simp [yStarWeight, mem_Ico, hrp]
            rw [hzero, sub_zero, abs_zero]
            positivity
        let E := (yStarWeight A0 R r - yStarWeight A0 R (r * p)) - Afun r
        have hE : |E| ≤ 3 * C_y * ((r : ℝ) / (r.totient : ℝ)) * (1 + Real.log L) := by
          have heq : E = (yStarWeight A0 R r - c1 * L * Pt_ggpy (1 - Real.log (r : ℝ) / L)) -
              (yStarWeight A0 R (r * p) - (if r * p < R then c1 * L * Pt_ggpy (1 - Real.log ((r * p : ℕ) : ℝ) / L) else 0)) := by
            dsimp [E, Afun]; ring
          rw [heq]
          exact (abs_sub _ _).trans (by linarith)
        have hsq : (Afun r) ^ 2 - 2 * |Afun r| * |E| ≤ (yStarWeight A0 R r - yStarWeight A0 R (r * p)) ^ 2 := by
          have hrew : yStarWeight A0 R r - yStarWeight A0 R (r * p) = Afun r + E := by dsimp [E]; ring
          rw [hrew]
          have hmul_ab : -(|Afun r| * |E|) ≤ Afun r * E := by
            have := neg_abs_le (Afun r * E); rwa [abs_mul] at this
          nlinarith only [hmul_ab, sq_nonneg E]
        have h2AE : 2 * |Afun r| * |E| ≤ 24 * C_y * L * (1 + Real.log L) * ((r : ℝ) / (r.totient : ℝ)) := by
          have hA := hA_bd r hr_mem
          have h1 : 2 * |Afun r| * |E| ≤ 2 * (4 * L) * (3 * C_y * ((r : ℝ) / (r.totient : ℝ)) * (1 + Real.log L)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hE (abs_nonneg _) (by positivity)
          linarith
        have hg := hg2_nn r
        calc g2 A0 r * (Afun r) ^ 2 - 24 * C_y * L * (1 + Real.log L) * (g2 A0 r * ((r : ℝ) / (r.totient : ℝ)))
            = g2 A0 r * ((Afun r) ^ 2 - 24 * C_y * L * (1 + Real.log L) * ((r : ℝ) / (r.totient : ℝ))) := by ring
          _ ≤ g2 A0 r * ((Afun r) ^ 2 - 2 * |Afun r| * |E|) := mul_le_mul_of_nonneg_left (by linarith only [h2AE]) hg
          _ ≤ g2 A0 r * (yStarWeight A0 R r - yStarWeight A0 R (r * p)) ^ 2 := mul_le_mul_of_nonneg_left hsq hg
      · have hg0 : g2 A0 r = 0 := by simp [g2, hgood]
        simp [hg0]
    have hsum_pt := sum_le_sum hpt
    rw [sum_sub_distrib, ← mul_sum] at hsum_pt
    have hsub_tot : ∑ r ∈ (Ico 1 R).filter (fun r => ¬ p ∣ r), g2 A0 r * ((r : ℝ) / (r.totient : ℝ)) ≤
        C_gt * L ^ 2 :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun r _ _ => mul_nonneg (hg2_nn r) (by positivity))).trans (hG2tot R hR)
    have herr_bd : 24 * C_y * L * (1 + Real.log L) *
        (∑ r ∈ (Ico 1 R).filter (fun r => ¬ p ∣ r), g2 A0 r * ((r : ℝ) / (r.totient : ℝ))) ≤
        24 * C_y * C_gt * L ^ 3 * (1 + Real.log L) := by
      have := mul_le_mul_of_nonneg_left hsub_tot (show 0 ≤ 24 * C_y * L * (1 + Real.log L) by positivity)
      linarith
    linarith
  -- Step 2: Restore the p | r terms at cost <= 80 * K2 * L^4 / p
  have hstep2 : (∑ r ∈ Ico 1 R, g2 A0 r * (Afun r) ^ 2) - 80 * K2 * (L ^ 4 / (p : ℝ)) ≤
      ∑ r ∈ (Ico 1 R).filter (fun r => ¬ p ∣ r), g2 A0 r * (Afun r) ^ 2 := by
    have hsplit : ∑ r ∈ Ico 1 R, g2 A0 r * (Afun r) ^ 2 =
        (∑ r ∈ (Ico 1 R).filter (fun r => ¬ p ∣ r), g2 A0 r * (Afun r) ^ 2) +
        (∑ r ∈ (Ico 1 R).filter (fun r => p ∣ r), g2 A0 r * (Afun r) ^ 2) := by
      rw [← sum_filter_add_sum_filter_not (Ico 1 R) (fun r => ¬ p ∣ r)]
      congr 1; apply sum_congr _ (fun _ _ => rfl); ext x; simp
    have hdiv_bd : ∑ r ∈ (Ico 1 R).filter (fun r => p ∣ r), g2 A0 r * (Afun r) ^ 2 ≤
        80 * K2 * (L ^ 4 / (p : ℝ)) := by
      have h1 : ∑ r ∈ (Ico 1 R).filter (fun r => p ∣ r), g2 A0 r * (Afun r) ^ 2 ≤
          16 * L ^ 2 * ∑ r ∈ (Ico 1 R).filter (fun r => p ∣ r), g2 A0 r := by
        rw [mul_sum]; apply sum_le_sum; intro r hr
        have hA := hA_bd r (mem_filter.mp hr).1
        have hAsq : (Afun r) ^ 2 ≤ 16 * L ^ 2 := by
          have habs : |Afun r| ≤ |4 * L| := by rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * L)]; exact hA
          have hsq := sq_le_sq.mpr habs
          have heq : (4 * L) ^ 2 = 16 * L ^ 2 := by ring
          linarith only [hsq, heq]
        nlinarith only [hg2_nn r, hAsq]
      have h2 : ∑ r ∈ (Ico 1 R).filter (fun r => p ∣ r), g2 A0 r ≤ (5 / (p : ℝ)) * ∑ m ∈ Ico 1 R, g2 A0 m := by
        have hpt : ∀ r ∈ (Ico 1 R).filter (fun r => p ∣ r), g2 A0 r ≤ (5 / (p : ℝ)) * g2 A0 (r / p) := by
          intro r hr
          have hpr : p ∣ r := (mem_filter.mp hr).2
          by_cases hgood : Squarefree r ∧ r.Coprime A0
          · have hcop : p.Coprime (r / p) := by
              refine hp.coprime_iff_not_dvd.mpr fun hdiv => hp.not_isUnit (hgood.1 p ?_)
              obtain ⟨k, hk⟩ := hdiv
              exact ⟨k, by rw [← Nat.mul_div_cancel' hpr, hk]; ring⟩
            have hmul := (g2_isMul A0).2.2 p (r / p) hcop
            rw [Nat.mul_div_cancel' hpr] at hmul
            have hgp : g2 A0 p = 2 / ((p : ℝ) - 3) := by
              have h := g2_prime_pow A0 hp 1
              simpa [pow_one, hpA] using h
            have h5p : 2 / ((p : ℝ) - 3) ≤ 5 / (p : ℝ) := by
              have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hp5_nat
              rw [div_le_div_iff₀ (by linarith only [hp5]) hppos]; nlinarith only [hp5]
            rw [hmul, hgp]
            exact mul_le_mul_of_nonneg_right h5p (hg2_nn _)
          · have hg0 : g2 A0 r = 0 := by simp [g2, hgood]
            rw [hg0]; exact mul_nonneg (by positivity) (hg2_nn _)
        calc ∑ r ∈ (Ico 1 R).filter (fun r => p ∣ r), g2 A0 r
            ≤ ∑ r ∈ (Ico 1 R).filter (fun r => p ∣ r), (5 / (p : ℝ)) * g2 A0 (r / p) := sum_le_sum hpt
          _ = (5 / (p : ℝ)) * ∑ r ∈ (Ico 1 R).filter (fun r => p ∣ r), g2 A0 (r / p) := (mul_sum ..).symm
          _ ≤ (5 / (p : ℝ)) * ∑ m ∈ Ico 1 R, g2 A0 m := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hmaps : ((Ico 1 R).filter (fun r => p ∣ r)).image (fun r => r / p) ⊆ Ico 1 R := by
                intro m hm
                obtain ⟨r, hr, rfl⟩ := mem_image.mp hm
                simp only [mem_filter, mem_Ico] at hr
                exact mem_Ico.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hr.2) hp.pos, (Nat.div_le_self r p).trans_lt hr.1.2⟩
              have hinj_div : Set.InjOn (fun r => r / p) (((Ico 1 R).filter (fun r => p ∣ r)) : Set ℕ) := fun a ha b hb hab => by
                dsimp only at hab
                rw [← Nat.mul_div_cancel' (mem_filter.mp ha).2, ← Nat.mul_div_cancel' (mem_filter.mp hb).2, hab]
              calc ∑ r ∈ (Ico 1 R).filter (fun r => p ∣ r), g2 A0 (r / p)
                  = ∑ m ∈ ((Ico 1 R).filter (fun r => p ∣ r)).image (fun r => r / p), g2 A0 m :=
                    (Finset.sum_image (fun a ha b hb h => hinj_div ha hb h)).symm
                _ ≤ ∑ m ∈ Ico 1 R, g2 A0 m := sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => hg2_nn _)
      have h3 : 16 * L ^ 2 * ((5 / (p : ℝ)) * (K2 * L ^ 2)) = 80 * K2 * (L ^ 4 / (p : ℝ)) := by ring
      have h2' := h2.trans (mul_le_mul_of_nonneg_left hG2_ub (show 0 ≤ 5 / (p : ℝ) by positivity))
      exact h1.trans ((mul_le_mul_of_nonneg_left h2' (by positivity)).trans_eq h3)
    linarith
  -- Step 3: Evaluate sum_{r in Ico 1 R} g2 A0 r * (Afun r)^2 via sum_by_parts_log_pow (kappa = 2)
  have hIco_eq : Ico 1 R = Ioc 0 (R - 1) := by ext x; simp only [mem_Ico, mem_Ioc]; omega
  have hG2_sbp : ∀ n : ℕ, 1 ≤ n →
      |∑ k ∈ Icc 1 n, g2 A0 k - c2 * (Real.log (n : ℝ)) ^ 2 / (Nat.factorial 2 : ℝ)| ≤
        C2 * (1 + Real.log (n : ℝ)) ^ (2 - 1) := fun n hn => by
    simpa [Nat.factorial] using hG2 n hn
  have hstep3 : c1 * c3 * L ^ 4 * (if p < R then V12_ggpy (Real.log (p : ℝ) / L) else (41 : ℝ) / 60) -
      (1200 * C2 + 1000 * c2) * L ^ 3 ≤ ∑ r ∈ Ico 1 R, g2 A0 r * (Afun r) ^ 2 := by
    split_ifs with hpR
    · -- Case p < R: split at M = (R - 1) / p
      let y : ℝ := Real.log (p : ℝ) / L
      have hy_pos : 0 < y := div_pos (Real.log_pos (by exact_mod_cast hp.one_lt)) hLpos
      have hy_lt : y < 1 := (div_lt_one hLpos).mpr (Real.log_lt_log hppos (by exact_mod_cast hpR))
      let M : ℕ := (R - 1) / p
      have hM1 : 1 ≤ M := Nat.div_pos (by omega) hp.pos
      have hM_lt : M < R - 1 := Nat.div_lt_self (by omega) hp.one_lt
      have hMp_le : M * p ≤ R - 1 := Nat.div_mul_le_self (R - 1) p
      have hM1p_ge : R ≤ (M + 1) * p := by
        have hlt : R - 1 < M * p + p := Nat.lt_div_mul_add (a := R - 1) hp.pos
        rw [add_mul, one_mul]; omega
      let φ1 : ℝ → ℝ := fun x => (Pt_ggpy (1 - x) - Pt_ggpy (1 - x - y)) ^ 2
      let φ1' : ℝ → ℝ := fun x => -12 * y * (Pt_ggpy (1 - x) - Pt_ggpy (1 - x - y))
      let φ2 : ℝ → ℝ := fun x => (Pt_ggpy (1 - x)) ^ 2
      let φ2' : ℝ → ℝ := fun x => -2 * Pt_ggpy (1 - x) * (1 + 6 * (1 - x))
      have hIoc_split : Ioc 0 (R - 1) = Ioc 0 M ∪ Ioc M (R - 1) := by
        ext x; simp only [mem_Ioc, mem_union]; omega
      have hdisj : Disjoint (Ioc 0 M) (Ioc M (R - 1)) := by
        rw [disjoint_left]; intro x h1 h2; simp only [mem_Ioc] at h1 h2; omega
      have hsum_split : ∑ r ∈ Ico 1 R, g2 A0 r * (Afun r) ^ 2 =
          (c1 * L) ^ 2 * ((∑ r ∈ Ioc 0 M, g2 A0 r * φ1 (Real.log (r : ℝ) / L)) +
            (∑ r ∈ Ioc M (R - 1), g2 A0 r * φ2 (Real.log (r : ℝ) / L))) := by
        rw [hIco_eq, hIoc_split, sum_union hdisj, mul_add, mul_sum, mul_sum]
        congr 1
        · apply sum_congr rfl; intro r hr
          have hr1 : 1 ≤ r := (mem_Ioc.mp hr).1
          have hrM : r ≤ M := (mem_Ioc.mp hr).2
          have hrp : r * p < R := by have : r * p ≤ M * p := Nat.mul_le_mul_right p hrM; omega
          have hlog : Real.log ((r * p : ℕ) : ℝ) / L = Real.log (r : ℝ) / L + y := by
            rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (by omega : r ≠ 0)) hppos.ne', add_div]
          have hAeq : Afun r = c1 * L * (Pt_ggpy (1 - Real.log (r : ℝ) / L) - Pt_ggpy (1 - Real.log (r : ℝ) / L - y)) := by
            dsimp [Afun]; rw [if_pos hrp, hlog, sub_add_eq_sub_sub]; ring
          rw [hAeq]; dsimp [φ1]; ring
        · apply sum_congr rfl; intro r hr
          have hrM : M < r := (mem_Ioc.mp hr).1
          have hrp : ¬ r * p < R := by
            have : (M + 1) * p ≤ r * p := Nat.mul_le_mul_right p hrM
            omega
          have hAeq : Afun r = c1 * L * Pt_ggpy (1 - Real.log (r : ℝ) / L) := by
            dsimp [Afun]; rw [if_neg hrp, sub_zero]
          rw [hAeq]; dsimp [φ2]; ring
      let xM : ℝ := Real.log (M : ℝ) / L
      let xM1 : ℝ := Real.log ((M + 1 : ℕ) : ℝ) / L
      let xB : ℝ := Real.log ((R - 1 : ℕ) : ℝ) / L
      have hxM_nn : 0 ≤ xM := div_nonneg (Real.log_nonneg (by exact_mod_cast hM1)) hLpos.le
      have hxM_le : xM ≤ 1 - y := by
        have h1 : Real.log (M : ℝ) + Real.log (p : ℝ) ≤ L := by
          rw [← Real.log_mul (by exact_mod_cast (by omega : M ≠ 0)) hppos.ne']
          exact Real.log_le_log (by positivity) (by exact_mod_cast (by omega : M * p ≤ R))
        dsimp [xM, y]; rw [le_sub_iff_add_le, ← add_div, div_le_one hLpos]; exact h1
      have h1my_le_xM1 : 1 - y ≤ xM1 := by
        have h1 : L ≤ Real.log ((M + 1 : ℕ) : ℝ) + Real.log (p : ℝ) := by
          rw [← Real.log_mul (by positivity) hppos.ne']
          exact Real.log_le_log (by exact_mod_cast (by omega : 0 < R)) (by exact_mod_cast hM1p_ge)
        dsimp [xM1, y]; rw [sub_le_iff_le_add, ← add_div, one_le_div hLpos]; exact h1
      have hxM1_le_xB : xM1 ≤ xB :=
        div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast hM_lt)) hLpos.le
      have hxB_le1 : xB ≤ 1 :=
        (div_le_one hLpos).mpr (Real.log_le_log (by exact_mod_cast (by omega : 0 < R - 1)) (by exact_mod_cast (by omega : R - 1 ≤ R)))
      have h1my_gap : (1 - y) - xM ≤ 1 / L := by
        have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
        have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
        have heq : L * ((1 - y) - xM) = Real.log ((R : ℝ) / ((M : ℝ) * (p : ℝ))) := by
          rw [Real.log_div hRpos.ne' (mul_pos hMpos hppos).ne', Real.log_mul hMpos.ne' hppos.ne']
          dsimp [xM, y]; change L * (1 - Real.log (p : ℝ) / L - Real.log (M : ℝ) / L) = L - (Real.log (M : ℝ) + Real.log (p : ℝ))
          field_simp [hLpos.ne']; ring
        rw [le_div_iff₀ hLpos, mul_comm, heq]
        have h1 := Real.log_le_sub_one_of_pos (div_pos hRpos (mul_pos hMpos hppos))
        have h2 : (R : ℝ) / ((M : ℝ) * (p : ℝ)) ≤ 2 := by
          rw [div_le_iff₀ (mul_pos hMpos hppos)]
          have hle1 : (R : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * (p : ℝ) := by exact_mod_cast hM1p_ge
          have hle2 : ((M + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ 2 * M)
          nlinarith only [hle1, hle2, hppos]
        linarith
      have hxM1_gap : xM1 - (1 - y) ≤ 1 / L := by
        have hM1pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
        have heq : L * (xM1 - (1 - y)) = Real.log ((((M + 1 : ℕ) : ℝ) * (p : ℝ)) / (R : ℝ)) := by
          rw [Real.log_div (mul_pos hM1pos hppos).ne' hRpos.ne', Real.log_mul hM1pos.ne' hppos.ne']
          dsimp [xM1, y]; change L * (Real.log ((M + 1 : ℕ) : ℝ) / L - (1 - Real.log (p : ℝ) / L)) = Real.log ((M + 1 : ℕ) : ℝ) + Real.log (p : ℝ) - L
          field_simp [hLpos.ne']; ring
        rw [le_div_iff₀ hLpos, mul_comm, heq]
        have h1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hM1pos hppos) hRpos)
        have h2 : (((M + 1 : ℕ) : ℝ) * (p : ℝ)) / (R : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hRpos]
          have hle1 : (M : ℝ) * (p : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : M * p ≤ R)
          have hle2 : ((M + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ 2 * M)
          nlinarith only [hle1, hle2, hppos]
        linarith
      have h1mxB : 1 - xB ≤ 1 / L := by
        have h1 : Real.log (R : ℝ) - Real.log ((R - 1 : ℕ) : ℝ) ≤ 1 :=
          (log_sub_log_pred_le hR).trans ((div_le_one (by exact_mod_cast (by omega : 0 < R))).mpr (by exact_mod_cast (by omega : 2 ≤ R)))
        have heq : 1 - xB = (Real.log (R : ℝ) - Real.log ((R - 1 : ℕ) : ℝ)) / L := by
          dsimp [xB, L]; rw [sub_div, div_self hLpos.ne']
        rw [heq]; exact div_le_div_of_nonneg_right h1 hLpos.le
      -- SBP on Ioc 0 M
      have hsbp1 := sum_by_parts_log_pow (g2 A0) 2 (by decide) c2 C2 hc2_nn hC2.le hG2_sbp 0 M hM1 L hL1
        φ1 φ1' 16 48 (by norm_num) (by norm_num)
        (fun x _ => by
          have hlin : (fun t : ℝ => Pt_ggpy (1 - t) - Pt_ggpy (1 - t - y)) =
              (fun t : ℝ => (7 * y - 3 * y ^ 2) - 6 * y * t) := by ext t; dsimp [Pt_ggpy]; ring
          have hd : HasDerivAt (fun t : ℝ => Pt_ggpy (1 - t) - Pt_ggpy (1 - t - y)) (-6 * y) x := by
            rw [hlin]
            have h1 := ((hasDerivAt_id' x).const_mul (6 * y)).const_sub (7 * y - 3 * y ^ 2)
            refine h1.congr_deriv ?_; ring
          have hd2 := hd.pow 2
          refine hd2.congr_deriv ?_; dsimp [φ1']; ring)
        (by exact (by fun_prop : Continuous φ1').continuousOn)
        (fun x hx => by
          simp only [Nat.cast_add, Nat.cast_zero, zero_add, Nat.cast_one, Real.log_one, zero_div] at hx
          have h0 : 0 ≤ x := hx.1
          have h1 : x ≤ 1 - y := hx.2.trans hxM_le
          dsimp [φ1, Pt_ggpy]; rw [abs_of_nonneg (sq_nonneg _)]
          have hdiff : 0 ≤ (1 - x) + 3 * (1 - x) ^ 2 - ((1 - x - y) + 3 * (1 - x - y) ^ 2) ∧
              (1 - x) + 3 * (1 - x) ^ 2 - ((1 - x - y) + 3 * (1 - x - y) ^ 2) ≤ 4 := by
            constructor <;> nlinarith only [h0, h1, hy_pos, hy_lt]
          nlinarith only [hdiff])
        (fun x hx => by
          simp only [Nat.cast_add, Nat.cast_zero, zero_add, Nat.cast_one, Real.log_one, zero_div] at hx
          have h0 : 0 ≤ x := hx.1
          have h1 : x ≤ 1 - y := hx.2.trans hxM_le
          dsimp [φ1', Pt_ggpy]; rw [abs_le]
          have hdiff : 0 ≤ (1 - x) + 3 * (1 - x) ^ 2 - ((1 - x - y) + 3 * (1 - x - y) ^ 2) ∧
              (1 - x) + 3 * (1 - x) ^ 2 - ((1 - x - y) + 3 * (1 - x - y) ^ 2) ≤ 4 := by
            constructor <;> nlinarith only [h0, h1, hy_pos, hy_lt]
          constructor <;> nlinarith only [hdiff, hy_pos, hy_lt])
      simp only [Nat.cast_add, Nat.cast_zero, zero_add, Nat.cast_one, Real.log_one, zero_div,
        sub_zero, ↓reduceIte, add_zero, Nat.reduceSub, Nat.factorial, Nat.cast_one, div_one, pow_one] at hsbp1
      -- SBP on Ioc M (R - 1)
      have hsbp2 := sum_by_parts_log_pow (g2 A0) 2 (by decide) c2 C2 hc2_nn hC2.le hG2_sbp M (R - 1) hM_lt L hL1
        φ2 φ2' 16 56 (by norm_num) (by norm_num)
        (fun x _ => by
          have hd : HasDerivAt (fun t : ℝ => Pt_ggpy (1 - t)) (-(1 + 6 * (1 - x))) x := by
            have h1 := ((hasDerivAt_id' x).const_sub (1 : ℝ)).add ((((hasDerivAt_id' x).const_sub (1 : ℝ)).pow 2).const_mul (3 : ℝ))
            refine h1.congr_deriv ?_; ring
          have hd2 := hd.pow 2
          refine hd2.congr_deriv ?_; dsimp [φ2']; ring)
        (by exact (by fun_prop : Continuous φ2').continuousOn)
        (fun x hx => by
          have h0 : 0 ≤ x := (le_trans (by linarith only [hy_lt]) h1my_le_xM1).trans hx.1
          have h1 : x ≤ 1 := hx.2.trans hxB_le1
          dsimp [φ2, Pt_ggpy]; rw [abs_of_nonneg (sq_nonneg _)]
          have hpt0 : 0 ≤ (1 - x) + 3 * (1 - x) ^ 2 ∧ (1 - x) + 3 * (1 - x) ^ 2 ≤ 4 := by constructor <;> nlinarith only [h0, h1]
          nlinarith only [hpt0])
        (fun x hx => by
          have h0 : 0 ≤ x := (le_trans (by linarith only [hy_lt]) h1my_le_xM1).trans hx.1
          have h1 : x ≤ 1 := hx.2.trans hxB_le1
          dsimp [φ2', Pt_ggpy]; rw [abs_le]
          have hpt0 : 0 ≤ (1 - x) + 3 * (1 - x) ^ 2 ∧ (1 - x) + 3 * (1 - x) ^ 2 ≤ 4 := by constructor <;> nlinarith only [h0, h1]
          constructor <;> nlinarith only [hpt0, h0, h1])
      simp only [Nat.reduceSub, Nat.factorial, Nat.cast_one, div_one, pow_one, show M ≠ 0 by omega, ↓reduceIte] at hsbp2
      -- Compare integrals with ggpy_V12_eq y
      have hI1_gap : |(∫ x in (0 : ℝ)..xM, x * φ1 x) - (∫ x in (0 : ℝ)..(1 - y), x * φ1 x)| ≤ 16 / L := by
        have hcont : Continuous (fun x : ℝ => x * φ1 x) := by fun_prop
        have heq : (∫ x in (0 : ℝ)..xM, x * φ1 x) - (∫ x in (0 : ℝ)..(1 - y), x * φ1 x) =
            -(∫ x in xM..(1 - y), x * φ1 x) := by
          linarith [intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 xM)
            (hcont.intervalIntegrable (μ := MeasureTheory.volume) xM (1 - y))]
        rw [heq, abs_neg]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := xM) (b := 1 - y)
          (f := fun x : ℝ => x * φ1 x) (C := 16) fun x hx => by
            rw [Set.uIoc_of_le hxM_le] at hx
            have h0 : 0 ≤ x := hxM_nn.trans hx.1.le
            have h1 : x ≤ 1 - y := hx.2
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (sq_nonneg _))]
            have hφ : φ1 x ≤ 16 := by
              dsimp [φ1, Pt_ggpy]
              have hd : 0 ≤ (1 - x) + 3 * (1 - x) ^ 2 - ((1 - x - y) + 3 * (1 - x - y) ^ 2) ∧
                  (1 - x) + 3 * (1 - x) ^ 2 - ((1 - x - y) + 3 * (1 - x - y) ^ 2) ≤ 4 := by
                constructor <;> nlinarith only [h0, h1, hy_pos, hy_lt]
              nlinarith only [hd]
            nlinarith only [h0, h1, hy_pos, hφ]
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxM_le)] at hbd
        exact hbd.trans ((mul_le_mul_of_nonneg_left h1my_gap (by norm_num : (0 : ℝ) ≤ 16)).trans_eq (by ring))
      have hI2_gap : |(∫ x in xM1..xB, x * φ2 x) - (∫ x in (1 - y)..1, x * φ2 x)| ≤ 32 / L := by
        have hcont : Continuous (fun x : ℝ => x * φ2 x) := by fun_prop
        have heq : (∫ x in (1 - y)..1, x * φ2 x) - (∫ x in xM1..xB, x * φ2 x) =
            (∫ x in (1 - y)..xM1, x * φ2 x) + (∫ x in xB..1, x * φ2 x) := by
          have h1 := intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable (μ := MeasureTheory.volume) (1 - y) xM1)
            (hcont.intervalIntegrable (μ := MeasureTheory.volume) xM1 xB)
          have h2 := intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable (μ := MeasureTheory.volume) (1 - y) xB)
            (hcont.intervalIntegrable (μ := MeasureTheory.volume) xB 1)
          linarith
        rw [abs_sub_comm, heq]
        have hbda := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - y) (b := xM1)
          (f := fun x : ℝ => x * φ2 x) (C := 16) fun x hx => by
            rw [Set.uIoc_of_le h1my_le_xM1] at hx
            have h0 : 0 ≤ x := by linarith [hx.1]
            have h1 : x ≤ 1 := hx.2.trans (hxM1_le_xB.trans hxB_le1)
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (sq_nonneg _))]
            have hφ : φ2 x ≤ 16 := by
              dsimp [φ2, Pt_ggpy]
              have hpt0 : 0 ≤ (1 - x) + 3 * (1 - x) ^ 2 ∧ (1 - x) + 3 * (1 - x) ^ 2 ≤ 4 := by constructor <;> nlinarith only [h0, h1]
              nlinarith only [hpt0]
            nlinarith only [h0, h1, hφ]
        have hbdb := intervalIntegral.norm_integral_le_of_norm_le_const (a := xB) (b := 1)
          (f := fun x : ℝ => x * φ2 x) (C := 16) fun x hx => by
            rw [Set.uIoc_of_le hxB_le1] at hx
            have h0 : 0 ≤ x := by linarith [hx.1, h1my_le_xM1, hxM1_le_xB]
            have h1 : x ≤ 1 := hx.2
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (sq_nonneg _))]
            have hφ : φ2 x ≤ 16 := by
              dsimp [φ2, Pt_ggpy]
              have hpt0 : 0 ≤ (1 - x) + 3 * (1 - x) ^ 2 ∧ (1 - x) + 3 * (1 - x) ^ 2 ≤ 4 := by constructor <;> nlinarith only [h0, h1]
              nlinarith only [hpt0]
            nlinarith only [h0, h1, hφ]
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1my_le_xM1)] at hbda
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxB_le1)] at hbdb
        have h16a : 16 * (xM1 - (1 - y)) ≤ 16 / L :=
          (mul_le_mul_of_nonneg_left hxM1_gap (by norm_num : (0 : ℝ) ≤ 16)).trans_eq (by ring)
        have h16b : 16 * (1 - xB) ≤ 16 / L :=
          (mul_le_mul_of_nonneg_left h1mxB (by norm_num : (0 : ℝ) ≤ 16)).trans_eq (by ring)
        have h32 : 16 / L + 16 / L = 32 / L := by ring
        exact (abs_add_le _ _).trans (by linarith only [hbda, hbdb, h16a, h16b, h32])
      have hV12_eq : (∫ x in (0 : ℝ)..(1 - y), x * φ1 x) + (∫ x in (1 - y)..1, x * φ2 x) = V12_ggpy y := by
        have h1 : (fun x : ℝ => x * φ1 x) = (fun x : ℝ => (Pt_ggpy (1 - x) - Pt_ggpy (1 - x - y)) ^ 2 * x) := by
          ext x; dsimp [φ1]; ring
        have h2 : (fun x : ℝ => x * φ2 x) = (fun x : ℝ => (Pt_ggpy (1 - x)) ^ 2 * x) := by
          ext x; dsimp [φ2]; ring
        rw [h1, h2]; exact ggpy_V12_eq y
      have hlogM_le : 1 + Real.log (M : ℝ) ≤ 2 * L := by
        have : Real.log (M : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast hM1) (by exact_mod_cast (by omega : M ≤ R))
        linarith
      have hlogR1_le : 1 + Real.log ((R - 1 : ℕ) : ℝ) ≤ 2 * L := by
        have : Real.log ((R - 1 : ℕ) : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast (by omega : 0 < R - 1)) (by exact_mod_cast (by omega : R - 1 ≤ R))
        linarith
      have h1_lb := (abs_le.mp hsbp1).1
      have h2_lb := (abs_le.mp hsbp2).1
      have h1_err : 2 * C2 * (1 + Real.log (M : ℝ)) * (16 + 48 * xM) + c2 * L ^ 2 * (2 * 48 * (1 + xM) / L ^ 2) ≤
          (300 * C2 + 200 * c2) * L := by
        have heq : c2 * L ^ 2 * (2 * 48 * (1 + xM) / L ^ 2) = 96 * c2 * (1 + xM) := by field_simp [hLpos.ne']; ring
        have ha : 2 * C2 * (1 + Real.log (M : ℝ)) ≤ 4 * C2 * L := by nlinarith only [hlogM_le, hC2]
        have hb : 16 + 48 * xM ≤ 64 := by linarith only [hxM_le, hy_pos]
        have hc : 2 * C2 * (1 + Real.log (M : ℝ)) * (16 + 48 * xM) ≤ 256 * C2 * L :=
          (mul_le_mul ha hb (by linarith only [hxM_nn]) (by positivity)).trans_eq (by ring)
        have hd1 : 96 * c2 * (1 + xM) ≤ 192 * c2 := by nlinarith only [hc2_nn, hxM_le, hy_pos]
        have hd2 : 192 * c2 ≤ 200 * c2 * L := by nlinarith only [hc2_nn, hL1]
        have hC2L : 0 ≤ C2 * L := by positivity
        rw [heq]; linarith only [hc, hd1, hd2, hC2L]
      have h2_err : 2 * C2 * (1 + Real.log ((R - 1 : ℕ) : ℝ)) * (16 + 56 * (xB - xM1)) +
          c2 * L ^ 2 * (2 * 56 * (1 + xB) / L ^ 2 + 16 * (1 + xB) / ((M : ℝ) * L)) ≤
          (300 * C2 + 300 * c2) * L := by
        have hM1r : (1 : ℝ) ≤ M := by exact_mod_cast hM1
        have hterm1 : c2 * L ^ 2 * (2 * 56 * (1 + xB) / L ^ 2) = 112 * c2 * (1 + xB) := by field_simp [hLpos.ne']; ring
        have hterm2 : c2 * L ^ 2 * (16 * (1 + xB) / ((M : ℝ) * L)) ≤ 32 * c2 * L := by
          have heq : c2 * L ^ 2 * (16 * (1 + xB) / ((M : ℝ) * L)) = 16 * c2 * (1 + xB) * L / (M : ℝ) := by
            field_simp [hLpos.ne', (show (M : ℝ) ≠ 0 by linarith)]
          rw [heq]
          have h16 : 16 * c2 * (1 + xB) ≤ 32 * c2 := by nlinarith only [hc2_nn, hxB_le1]
          exact (div_le_self (by positivity) hM1r).trans (mul_le_mul_of_nonneg_right h16 hLpos.le)
        have hsplit : c2 * L ^ 2 * (2 * 56 * (1 + xB) / L ^ 2 + 16 * (1 + xB) / ((M : ℝ) * L)) =
            c2 * L ^ 2 * (2 * 56 * (1 + xB) / L ^ 2) + c2 * L ^ 2 * (16 * (1 + xB) / ((M : ℝ) * L)) := by ring
        have ha : 2 * C2 * (1 + Real.log ((R - 1 : ℕ) : ℝ)) ≤ 4 * C2 * L := by nlinarith only [hlogR1_le, hC2]
        have hxb_m : xB - xM1 ≤ 1 := by linarith only [hxB_le1, h1my_le_xM1, hy_lt]
        have hxb_nn : 0 ≤ xB - xM1 := sub_nonneg.mpr hxM1_le_xB
        have hb : 16 + 56 * (xB - xM1) ≤ 72 := by linarith only [hxb_m]
        have hc : 2 * C2 * (1 + Real.log ((R - 1 : ℕ) : ℝ)) * (16 + 56 * (xB - xM1)) ≤ 288 * C2 * L :=
          (mul_le_mul ha hb (by linarith only [hxb_nn]) (by positivity)).trans_eq (by ring)
        have hd1 : 112 * c2 * (1 + xB) ≤ 224 * c2 := by nlinarith only [hc2_nn, hxB_le1]
        have hd2 : 224 * c2 ≤ 224 * c2 * L := by nlinarith only [hc2_nn, hL1]
        have hC2L : 0 ≤ C2 * L := by positivity
        have hc2L : 0 ≤ c2 * L := by positivity
        linarith only [hc, hterm1, hterm2, hsplit, hd1, hd2, hC2L, hc2L]
      have hsum_lb : c2 * L ^ 2 * V12_ggpy y - (600 * C2 + 600 * c2) * L ≤
          (∑ r ∈ Ioc 0 M, g2 A0 r * φ1 (Real.log (r : ℝ) / L)) +
          (∑ r ∈ Ioc M (R - 1), g2 A0 r * φ2 (Real.log (r : ℝ) / L)) := by
        have hI1_l := (abs_le.mp hI1_gap).1
        have hI2_l := (abs_le.mp hI2_gap).1
        have hI_comb : -(48 / L) ≤ ((∫ x in (0 : ℝ)..xM, x * φ1 x) + (∫ x in xM1..xB, x * φ2 x)) - V12_ggpy y := by
          have h48L : -(16 / L) + -(32 / L) = -(48 / L) := by ring
          linarith only [hV12_eq, hI1_l, hI2_l, h48L]
        have hI_mul := mul_le_mul_of_nonneg_left hI_comb (show 0 ≤ c2 * L ^ 2 by positivity)
        have h48 : c2 * L ^ 2 * (48 / L) = 48 * c2 * L := by field_simp [hLpos.ne']
        have hc2L : 0 ≤ c2 * L := by positivity
        linarith only [h1_lb, h2_lb, h1_err, h2_err, hI_mul, h48, hc2L]
      rw [hsum_split]
      have hmul := mul_le_mul_of_nonneg_left hsum_lb (sq_nonneg (c1 * L))
      have hmain_eq : (c1 * L) ^ 2 * (c2 * L ^ 2 * V12_ggpy y) = c1 * c3 * L ^ 4 * V12_ggpy y := by
        rw [hc3_eq]; ring
      have herr_c1 : (c1 * L) ^ 2 * ((600 * C2 + 600 * c2) * L) ≤ (1200 * C2 + 1000 * c2) * L ^ 3 := by
        have hc1_sq : c1 ^ 2 ≤ 1 := by nlinarith only [hc1_pos, hc1_le]
        have heq : (c1 * L) ^ 2 * ((600 * C2 + 600 * c2) * L) = c1 ^ 2 * ((600 * C2 + 600 * c2) * L ^ 3) := by ring
        have h1 : c1 ^ 2 * ((600 * C2 + 600 * c2) * L ^ 3) ≤ 1 * ((600 * C2 + 600 * c2) * L ^ 3) :=
          mul_le_mul_of_nonneg_right hc1_sq (by positivity)
        have hC2L3 : 0 ≤ C2 * L ^ 3 := by positivity
        have hc2L3 : 0 ≤ c2 * L ^ 3 := by positivity
        rw [heq]; linarith only [h1, hC2L3, hc2L3]
      linarith
    · -- Case R <= p: r * p >= R for all r >= 1
      let φ2 : ℝ → ℝ := fun x => (Pt_ggpy (1 - x)) ^ 2
      let φ2' : ℝ → ℝ := fun x => -2 * Pt_ggpy (1 - x) * (1 + 6 * (1 - x))
      have hsum_eq : ∑ r ∈ Ico 1 R, g2 A0 r * (Afun r) ^ 2 =
          (c1 * L) ^ 2 * ∑ r ∈ Ioc 0 (R - 1), g2 A0 r * φ2 (Real.log (r : ℝ) / L) := by
        rw [hIco_eq, mul_sum]; apply sum_congr rfl; intro r hr
        have hr1 : 1 ≤ r := (mem_Ioc.mp hr).1
        have hrp : ¬ r * p < R := by nlinarith only [hr1, hpR]
        have hAeq : Afun r = c1 * L * Pt_ggpy (1 - Real.log (r : ℝ) / L) := by
          dsimp [Afun]; rw [if_neg hrp, sub_zero]
        rw [hAeq]; dsimp [φ2]; ring
      let xB : ℝ := Real.log ((R - 1 : ℕ) : ℝ) / L
      have hxB_nn : 0 ≤ xB := div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R - 1))) hLpos.le
      have hxB_le1 : xB ≤ 1 :=
        (div_le_one hLpos).mpr (Real.log_le_log (by exact_mod_cast (by omega : 0 < R - 1)) (by exact_mod_cast (by omega : R - 1 ≤ R)))
      have h1mxB : 1 - xB ≤ 1 / L := by
        have h1 : Real.log (R : ℝ) - Real.log ((R - 1 : ℕ) : ℝ) ≤ 1 :=
          (log_sub_log_pred_le hR).trans ((div_le_one (by exact_mod_cast (by omega : 0 < R))).mpr (by exact_mod_cast (by omega : 2 ≤ R)))
        have heq : 1 - xB = (Real.log (R : ℝ) - Real.log ((R - 1 : ℕ) : ℝ)) / L := by
          dsimp [xB, L]; rw [sub_div, div_self hLpos.ne']
        rw [heq]; exact div_le_div_of_nonneg_right h1 hLpos.le
      have hsbp := sum_by_parts_log_pow (g2 A0) 2 (by decide) c2 C2 hc2_nn hC2.le hG2_sbp 0 (R - 1) (by omega) L hL1
        φ2 φ2' 16 56 (by norm_num) (by norm_num)
        (fun x _ => by
          have hd : HasDerivAt (fun t : ℝ => Pt_ggpy (1 - t)) (-(1 + 6 * (1 - x))) x := by
            have h1 := ((hasDerivAt_id' x).const_sub (1 : ℝ)).add ((((hasDerivAt_id' x).const_sub (1 : ℝ)).pow 2).const_mul (3 : ℝ))
            refine h1.congr_deriv ?_; ring
          have hd2 := hd.pow 2
          refine hd2.congr_deriv ?_; dsimp [φ2']; ring)
        (by exact (by fun_prop : Continuous φ2').continuousOn)
        (fun x hx => by
          simp only [Nat.cast_add, Nat.cast_zero, zero_add, Nat.cast_one, Real.log_one, zero_div] at hx
          have h0 : 0 ≤ x := hx.1; have h1 : x ≤ 1 := hx.2.trans hxB_le1
          dsimp [φ2, Pt_ggpy]; rw [abs_of_nonneg (sq_nonneg _)]
          have hpt0 : 0 ≤ (1 - x) + 3 * (1 - x) ^ 2 ∧ (1 - x) + 3 * (1 - x) ^ 2 ≤ 4 := by constructor <;> nlinarith only [h0, h1]
          nlinarith only [hpt0])
        (fun x hx => by
          simp only [Nat.cast_add, Nat.cast_zero, zero_add, Nat.cast_one, Real.log_one, zero_div] at hx
          have h0 : 0 ≤ x := hx.1; have h1 : x ≤ 1 := hx.2.trans hxB_le1
          dsimp [φ2', Pt_ggpy]; rw [abs_le]
          have hpt0 : 0 ≤ (1 - x) + 3 * (1 - x) ^ 2 ∧ (1 - x) + 3 * (1 - x) ^ 2 ≤ 4 := by constructor <;> nlinarith only [h0, h1]
          constructor <;> nlinarith only [hpt0, h0, h1])
      simp only [Nat.cast_add, Nat.cast_zero, zero_add, Nat.cast_one, Real.log_one, zero_div,
        sub_zero, ↓reduceIte, add_zero, Nat.reduceSub, Nat.factorial, Nat.cast_one, div_one, pow_one] at hsbp
      have hint_eq : ∫ x in (0 : ℝ)..1, x * φ2 x = (41 : ℝ) / 60 := by
        have h1 : (fun x : ℝ => x * φ2 x) = (fun x : ℝ => (Pt_ggpy (1 - x)) ^ 2 * x) := by ext x; dsimp [φ2]; ring
        rw [h1]; exact ggpy_V3_eq
      have hgap : |(∫ x in (0 : ℝ)..xB, x * φ2 x) - (41 : ℝ) / 60| ≤ 16 / L := by
        rw [← hint_eq]
        have hcont : Continuous (fun x : ℝ => x * φ2 x) := by fun_prop
        have heq : (∫ x in (0 : ℝ)..xB, x * φ2 x) - (∫ x in (0 : ℝ)..1, x * φ2 x) =
            -(∫ x in xB..1, x * φ2 x) := by
          linarith [intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 xB)
            (hcont.intervalIntegrable (μ := MeasureTheory.volume) xB 1)]
        rw [heq, abs_neg]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := xB) (b := 1)
          (f := fun x : ℝ => x * φ2 x) (C := 16) fun x hx => by
            rw [Set.uIoc_of_le hxB_le1] at hx
            have h0 : 0 ≤ x := hxB_nn.trans hx.1.le
            have h1 : x ≤ 1 := hx.2
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (sq_nonneg _))]
            have hφ : φ2 x ≤ 16 := by
              dsimp [φ2, Pt_ggpy]
              have hpt0 : 0 ≤ (1 - x) + 3 * (1 - x) ^ 2 ∧ (1 - x) + 3 * (1 - x) ^ 2 ≤ 4 := by constructor <;> nlinarith only [h0, h1]
              nlinarith only [hpt0]
            nlinarith only [h0, h1, hφ]
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxB_le1)] at hbd
        exact hbd.trans ((mul_le_mul_of_nonneg_left h1mxB (by norm_num : (0 : ℝ) ≤ 16)).trans_eq (by ring))
      have hlogR1_le : 1 + Real.log ((R - 1 : ℕ) : ℝ) ≤ 2 * L := by
        have : Real.log ((R - 1 : ℕ) : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast (by omega : 0 < R - 1)) (by exact_mod_cast (by omega : R - 1 ≤ R))
        linarith
      have hlb := (abs_le.mp hsbp).1
      have hgl := (abs_le.mp hgap).1
      have heq_t : c2 * L ^ 2 * (2 * 56 * (1 + xB) / L ^ 2) = 112 * c2 * (1 + xB) := by field_simp [hLpos.ne']; ring
      have h16L : c2 * L ^ 2 * (16 / L) = 16 * c2 * L := by field_simp [hLpos.ne']
      have hsum_lb : c2 * L ^ 2 * ((41 : ℝ) / 60) - (600 * C2 + 300 * c2) * L ≤
          ∑ r ∈ Ioc 0 (R - 1), g2 A0 r * φ2 (Real.log (r : ℝ) / L) := by
        have hgl_mul := mul_le_mul_of_nonneg_left hgl (show 0 ≤ c2 * L ^ 2 by positivity)
        have ha : 2 * C2 * (1 + Real.log ((R - 1 : ℕ) : ℝ)) ≤ 4 * C2 * L := by nlinarith only [hlogR1_le, hC2]
        have hb : 16 + 56 * xB ≤ 72 := by linarith only [hxB_le1]
        have hc : 2 * C2 * (1 + Real.log ((R - 1 : ℕ) : ℝ)) * (16 + 56 * xB) ≤ 288 * C2 * L :=
          (mul_le_mul ha hb (by linarith only [hxB_nn]) (by positivity)).trans_eq (by ring)
        have hd1 : 112 * c2 * (1 + xB) ≤ 224 * c2 := by nlinarith only [hc2_nn, hxB_le1]
        have hd2 : 224 * c2 ≤ 224 * c2 * L := by nlinarith only [hc2_nn, hL1]
        have hC2L : 0 ≤ C2 * L := by positivity
        have hc2L : 0 ≤ c2 * L := by positivity
        linarith only [hlb, hgl_mul, heq_t, h16L, hc, hd1, hd2, hC2L, hc2L]
      rw [hsum_eq]
      have hmul := mul_le_mul_of_nonneg_left hsum_lb (sq_nonneg (c1 * L))
      have hmain_eq : (c1 * L) ^ 2 * (c2 * L ^ 2 * ((41 : ℝ) / 60)) = c1 * c3 * L ^ 4 * ((41 : ℝ) / 60) := by
        rw [hc3_eq]; ring
      have herr_c1 : (c1 * L) ^ 2 * ((600 * C2 + 300 * c2) * L) ≤ (1200 * C2 + 1000 * c2) * L ^ 3 := by
        have hc1_sq : c1 ^ 2 ≤ 1 := by nlinarith only [hc1_pos, hc1_le]
        have heq : (c1 * L) ^ 2 * ((600 * C2 + 300 * c2) * L) = c1 ^ 2 * ((600 * C2 + 300 * c2) * L ^ 3) := by ring
        have h1 : c1 ^ 2 * ((600 * C2 + 300 * c2) * L ^ 3) ≤ 1 * ((600 * C2 + 300 * c2) * L ^ 3) :=
          mul_le_mul_of_nonneg_right hc1_sq (by positivity)
        have hC2L3 : 0 ≤ C2 * L ^ 3 := by positivity
        have hc2L3 : 0 ≤ c2 * L ^ 3 := by positivity
        rw [heq]; linarith only [h1, hC2L3, hc2L3]
      linarith
  have herr_all : 24 * C_y * C_gt * L ^ 3 * (1 + Real.log L) + 80 * K2 * (L ^ 4 / (p : ℝ)) +
      (1200 * C2 + 1000 * c2) * L ^ 3 ≤ Ctot * (L ^ 3 * (1 + Real.log L) + L ^ 4 / (p : ℝ)) := by
    have hK2_nn : 0 ≤ K2 := by positivity
    have h1 : 0 ≤ (1200 * C2 + 1000 * c2) * L ^ 3 * Real.log L := by positivity
    have h2 : 0 ≤ (80 * K2 + 10) * (L ^ 3 * (1 + Real.log L)) := by positivity
    have h3 : 0 ≤ (24 * C_y * C_gt + 1200 * C2 + 1000 * c2 + 10) * (L ^ 4 / (p : ℝ)) := by positivity
    dsimp [Ctot]; linarith only [h1, h2, h3]
  linarith

/-! ### 17e. Weak PNT lower bound for `piFlat` -/

lemma piFlat_lower_pnt (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) (aj : ℕ) (haj : 1 ≤ aj) :
    ∃ N0 : ℕ, ∀ N p : ℕ, N0 ≤ N → 1 ≤ p → p ≤ Nat.sqrt N →
      (99999 : ℝ) / 100000 * ((aj : ℝ) * (N : ℝ)) / ((p : ℝ) * Real.log ((N : ℝ) / (p : ℝ))) ≤
        (HypATriple.piFlat aj N p : ℝ) := by
  have hpnt := Metric.tendsto_atTop.mp (pnt_of_H2 hH2) ((1 : ℝ) / 1000000) (by norm_num)
  obtain ⟨X0, hX0⟩ := hpnt
  let M_req : ℕ := max (max X0 100000000) (Nat.ceil (Real.exp ((10000000 : ℝ) * (Real.log (2 * (aj : ℝ)) + 2))) + 1)
  refine ⟨M_req * M_req + 1, fun N p hN hp1 hpS => ?_⟩
  have hsq_ge : M_req ≤ Nat.sqrt N := (Nat.le_sqrt).mpr (by omega)
  have hV_ge_sq : Nat.sqrt N ≤ aj * N / p := by
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    calc Nat.sqrt N * p ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul_left _ hpS
      _ ≤ N := Nat.sqrt_le N
      _ = 1 * N := (one_mul N).symm
      _ ≤ aj * N := Nat.mul_le_mul_right N haj
  let U : ℕ := 2 * aj * N / p
  let V : ℕ := aj * N / p
  have hVU : V ≤ U := Nat.div_le_div_right (by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide))
  have hV_ge_M : M_req ≤ V := hsq_ge.trans hV_ge_sq
  have hV_ge_X0 : X0 ≤ V := (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hV_ge_M)
  have hU_ge_X0 : X0 ≤ U := hV_ge_X0.trans hVU
  have hV_big : 100000000 ≤ V := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hV_ge_M
  have hU_big : 100000000 ≤ U := hV_big.trans hVU
  have hppos : (0 : ℝ) < p := by exact_mod_cast hp1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have haj_pos : (0 : ℝ) < aj := by exact_mod_cast haj
  have hNp_ge : (M_req : ℝ) ≤ (N : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ hppos]
    have h1 : M_req * p ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul hsq_ge hpS
    have h2 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    exact_mod_cast h1.trans h2
  let D : ℝ := Real.log ((N : ℝ) / (p : ℝ))
  have hD_ge : (10000000 : ℝ) * (Real.log (2 * (aj : ℝ)) + 2) ≤ D := by
    have hM_gt : Real.exp ((10000000 : ℝ) * (Real.log (2 * (aj : ℝ)) + 2)) ≤ (M_req : ℝ) := by
      have hceil : Real.exp ((10000000 : ℝ) * (Real.log (2 * (aj : ℝ)) + 2)) ≤
          (Nat.ceil (Real.exp ((10000000 : ℝ) * (Real.log (2 * (aj : ℝ)) + 2))) : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil (Real.exp ((10000000 : ℝ) * (Real.log (2 * (aj : ℝ)) + 2))) ≤ M_req :=
        (Nat.le_succ _).trans (le_max_right _ _)
      exact hceil.trans (by exact_mod_cast hle)
    calc (10000000 : ℝ) * (Real.log (2 * (aj : ℝ)) + 2)
        = Real.log (Real.exp ((10000000 : ℝ) * (Real.log (2 * (aj : ℝ)) + 2))) := (Real.log_exp _).symm
      _ ≤ Real.log ((N : ℝ) / (p : ℝ)) := Real.log_le_log (Real.exp_pos _) (hM_gt.trans hNp_ge)
  have haj1R : (1 : ℝ) ≤ aj := by exact_mod_cast haj
  have hlog2a_nn : 0 ≤ Real.log (2 * (aj : ℝ)) := Real.log_nonneg (by linarith only [haj1R])
  have hD_pos : 0 < D := by linarith only [hD_ge, hlog2a_nn]
  have hU_pnt := hX0 U hU_ge_X0
  have hV_pnt := hX0 V hV_ge_X0
  rw [Real.dist_eq, abs_lt] at hU_pnt hV_pnt
  have hUpos : (0 : ℝ) < U := by exact_mod_cast (by omega : 0 < U)
  have hVpos : (0 : ℝ) < V := by exact_mod_cast (by omega : 0 < V)
  have hlogU_pos : 0 < Real.log (U : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < U))
  have hlogV_pos : 0 < Real.log (V : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < V))
  have hpiU_lb : (1 - (1 : ℝ) / 1000000) * ((U : ℝ) / Real.log (U : ℝ)) ≤ (Nat.primeCounting U : ℝ) := by
    have h2 : (1 - (1 : ℝ) / 1000000) * (U : ℝ) ≤ (Nat.primeCounting U : ℝ) * Real.log (U : ℝ) := by
      have hmul := (lt_div_iff₀ hUpos).mp (by linarith only [hU_pnt.1] : 1 - (1 : ℝ) / 1000000 < (Nat.primeCounting U : ℝ) * Real.log (U : ℝ) / (U : ℝ))
      linarith only [hmul]
    rw [mul_div_assoc', div_le_iff₀ hlogU_pos]; linarith only [h2]
  have hpiV_ub : (Nat.primeCounting V : ℝ) ≤ (1 + (1 : ℝ) / 1000000) * ((V : ℝ) / Real.log (V : ℝ)) := by
    have h2 : (Nat.primeCounting V : ℝ) * Real.log (V : ℝ) ≤ (1 + (1 : ℝ) / 1000000) * (V : ℝ) := by
      have hmul := (div_lt_iff₀ hVpos).mp (by linarith : (Nat.primeCounting V : ℝ) * Real.log (V : ℝ) / (V : ℝ) < 1 + (1 : ℝ) / 1000000)
      linarith
    rw [mul_div_assoc', le_div_iff₀ hlogV_pos]; linarith
  have hU_lb : (1 - (1 : ℝ) / 10000000) * (2 * (aj : ℝ) * (N : ℝ) / (p : ℝ)) ≤ (U : ℝ) := by
    have hdiv : 2 * (aj : ℝ) * (N : ℝ) / (p : ℝ) - 1 < (U : ℝ) := by
      have hlt := Nat.lt_div_mul_add (a := 2 * aj * N) (by omega : 0 < p)
      have hR : ((2 * aj * N : ℕ) : ℝ) < (((U : ℕ) : ℝ) + 1) * (p : ℝ) := by
        have : 2 * aj * N < (U + 1) * p := by rw [add_mul, one_mul]; exact hlt
        exact_mod_cast this
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hR
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hppos]; linarith
    have hbig : (100000000 : ℝ) ≤ 2 * (aj : ℝ) * (N : ℝ) / (p : ℝ) := by
      have hUle : (U : ℝ) ≤ 2 * (aj : ℝ) * (N : ℝ) / (p : ℝ) := by
        have := Nat.cast_div_le (m := 2 * aj * N) (n := p) (α := ℝ)
        simpa [U, Nat.cast_mul, Nat.cast_ofNat] using this
      linarith [show (100000000 : ℝ) ≤ U by exact_mod_cast hU_big]
    linarith
  have hlogU_ub : Real.log (U : ℝ) ≤ (1 + (1 : ℝ) / 10000000) * D := by
    have hUle : (U : ℝ) ≤ 2 * (aj : ℝ) * ((N : ℝ) / (p : ℝ)) := by
      have := Nat.cast_div_le (m := 2 * aj * N) (n := p) (α := ℝ)
      have heq : ((2 * aj * N : ℕ) : ℝ) / (p : ℝ) = 2 * (aj : ℝ) * ((N : ℝ) / (p : ℝ)) := by push_cast; ring
      linarith
    have h1 : Real.log (U : ℝ) ≤ Real.log (2 * (aj : ℝ)) + D := by
      rw [← Real.log_mul (by positivity) (div_pos hNpos hppos).ne']
      exact Real.log_le_log hUpos hUle
    linarith
  have hV_ub : (V : ℝ) ≤ (aj : ℝ) * (N : ℝ) / (p : ℝ) := by
    have := Nat.cast_div_le (m := aj * N) (n := p) (α := ℝ)
    simpa [V, Nat.cast_mul] using this
  have hlogV_lb : (1 - (1 : ℝ) / 10000000) * D ≤ Real.log (V : ℝ) := by
    have hV_ge_half : (1 / 2 : ℝ) * ((N : ℝ) / (p : ℝ)) ≤ (V : ℝ) := by
      have hdiv : (aj : ℝ) * (N : ℝ) / (p : ℝ) - 1 < (V : ℝ) := by
        have hlt := Nat.lt_div_mul_add (a := aj * N) (by omega : 0 < p)
        have hR : ((aj * N : ℕ) : ℝ) < (((V : ℕ) : ℝ) + 1) * (p : ℝ) := by
          have : aj * N < (V + 1) * p := by rw [add_mul, one_mul]; exact hlt
          exact_mod_cast this
        rw [Nat.cast_mul] at hR
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hppos]; linarith
      have h1 : (N : ℝ) / (p : ℝ) ≤ (aj : ℝ) * (N : ℝ) / (p : ℝ) := by
        rw [mul_div_assoc]; exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast haj)
      have hbig : (2 : ℝ) ≤ (N : ℝ) / (p : ℝ) :=
        le_trans (by norm_num : (2 : ℝ) ≤ 100000000) (le_trans (by exact_mod_cast (le_trans (le_max_right _ _) (le_max_left _ _) : 100000000 ≤ M_req)) hNp_ge)
      linarith
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : D - 1 ≤ Real.log (V : ℝ) := by
      have h2 := Real.log_le_log (by positivity : (0 : ℝ) < (1 / 2) * ((N : ℝ) / (p : ℝ))) hV_ge_half
      rw [Real.log_mul (by norm_num) (div_pos hNpos hppos).ne', one_div, Real.log_inv] at h2
      linarith
    linarith
  let Q0 : ℝ := ((aj : ℝ) * (N : ℝ)) / ((p : ℝ) * D)
  have hQ0_pos : 0 < Q0 := by positivity
  have hpiU_final : (2 - (4 : ℝ) / 1000000) * Q0 ≤ (Nat.primeCounting U : ℝ) := by
    have h1 : (U : ℝ) / Real.log (U : ℝ) ≥ ((1 - (1 : ℝ) / 10000000) / (1 + (1 : ℝ) / 10000000)) * (2 * Q0) := by
      have heq : 2 * Q0 = (2 * (aj : ℝ) * (N : ℝ) / (p : ℝ)) / D := by dsimp [Q0]; ring
      rw [ge_iff_le, heq, div_mul_div_comm]
      exact div_le_div₀ (by positivity) hU_lb hlogU_pos hlogU_ub
    have hnum : (2 - (4 : ℝ) / 1000000) ≤ (1 - (1 : ℝ) / 1000000) * ((1 - (1 : ℝ) / 10000000) / (1 + (1 : ℝ) / 10000000)) * 2 := by
      norm_num
    nlinarith only [hpiU_lb, h1, hnum, hQ0_pos]
  have hpiV_final : (Nat.primeCounting V : ℝ) ≤ (1 + (2 : ℝ) / 1000000) * Q0 := by
    have h1 : (V : ℝ) / Real.log (V : ℝ) ≤ (1 / (1 - (1 : ℝ) / 10000000)) * Q0 := by
      have heq : (1 / (1 - (1 : ℝ) / 10000000)) * Q0 = ((aj : ℝ) * (N : ℝ) / (p : ℝ)) / ((1 - (1 : ℝ) / 10000000) * D) := by
        dsimp [Q0]; ring
      rw [heq]
      exact div_le_div₀ (by positivity) hV_ub (by positivity) hlogV_lb
    have hnum : (1 + (1 : ℝ) / 1000000) * (1 / (1 - (1 : ℝ) / 10000000)) ≤ 1 + (2 : ℝ) / 1000000 := by norm_num
    nlinarith only [hpiV_ub, h1, hnum, hQ0_pos]
  have hcast : (HypATriple.piFlat aj N p : ℝ) = (Nat.primeCounting U : ℝ) - (Nat.primeCounting V : ℝ) := by
    unfold HypATriple.piFlat
    rw [Nat.cast_sub (Nat.monotone_primeCounting hVU)]
  rw [hcast]
  have heq_goal : (99999 : ℝ) / 100000 * ((aj : ℝ) * (N : ℝ)) / ((p : ℝ) * D) = (99999 : ℝ) / 100000 * Q0 := by
    dsimp [Q0]; ring
  rw [heq_goal]
  linarith

/-! ### 17f. Lower asymptotic for `S1Sum` and final proof of `H2` -/

namespace HypATriple

variable (T : HypATriple)

set_option maxHeartbeats 4000000 in
lemma S1_main_lower_asymp (hH2 : OMA.R_oeis_a282175_R1_H3_R1.H2) (j : Fin 3) (C_R : ℝ) (hCR : 0 < C_R) :
    ∃ N1 : ℕ, ∃ K > (0 : ℝ), ∀ N : ℕ, N1 ≤ N →
      let R := ⌊(N : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (N : ℝ)) ^ C_R⌋₊
      let Y := ⌊(N : ℝ) ^ ((1 : ℝ) / 600)⌋₊
      let S := Nat.sqrt N
      let c3 := c3OfH2 hH2 T.A0
      let J12 := (128178583868 : ℝ) / 1220703125 - (5464 : ℝ) / 15 * Real.log (499 / 375)
      let J3 := (41 : ℝ) / 60 * Real.log 3
      (9999 : ℝ) / 10000 * c3 * (N : ℝ) * (Real.log (R : ℝ)) ^ 3 * ((1 : ℝ) / 4) * (J12 + J3) -
          K * (N : ℝ) * (Real.log (R : ℝ)) ^ 2 * (1 + Real.log (Real.log (R : ℝ))) ≤
        (1 / ((T.a j).totient : ℝ)) *
          ∑ p ∈ (Ioc Y S).filter Nat.Prime, (piFlat (T.a j) N p : ℝ) * TpWeight T.A0 R p := by
  obtain ⟨C_Tp, hC_Tp, hTp⟩ := Tp_lower_asymp hH2 T.A0_pos T.six_dvd_A0
  obtain ⟨C_M, hC_M, hM⟩ := mertens_of_H2 hH2
  obtain ⟨N_pnt, hPNT⟩ := piFlat_lower_pnt hH2 (T.a j) (T.hpos j).1
  obtain ⟨_, hc3_lb, _⟩ := h2_pack_of_H2 hH2 T.A0_pos T.six_dvd_A0
  let c1 : ℝ := (T.A0.totient : ℝ) / (T.A0 : ℝ)
  let c3 : ℝ := c3OfH2 hH2 T.A0
  have hc1_pos : 0 < c1 := div_pos (by exact_mod_cast Nat.totient_pos.mpr T.A0_pos) (by exact_mod_cast T.A0_pos)
  have hc3_nn : 0 ≤ c3 := le_trans (by positivity) hc3_lb
  -- Helper: (log x)^a / x^b -> 0 as x -> atTop for b > 0
  have hlog_pow_tendsto : ∀ (a b : ℝ), 0 < b →
      Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ a / (N : ℝ) ^ b) atTop (𝓝 0) := fun a b hb => by
    have h1 := isLittleO_log_rpow_rpow_atTop a hb
    exact (h1.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have hN_log_small : ∀ᶠ N : ℕ in atTop,
      let R := ⌊(N : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (N : ℝ)) ^ C_R⌋₊
      let Y := ⌊(N : ℝ) ^ ((1 : ℝ) / 600)⌋₊
      let S := Nat.sqrt N
      N_pnt ≤ N ∧ 100 ≤ N ∧ T.A0 < Y ∧ 100 ≤ R ∧
      (1 / 2 : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (N : ℝ)) ^ C_R) ≤ (R : ℝ) ∧
      (R : ℝ) * (R : ℝ) ≤ (S : ℝ) ∧
      Y + 2 < ⌊(R : ℝ) ^ ((1 : ℝ) / 125)⌋₊ ∧
      (R : ℝ) ^ ((1 : ℝ) / 200) ≤ ((⌊(R : ℝ) ^ ((1 : ℝ) / 125)⌋₊ : ℕ) : ℝ) ∧
      Real.log (R : ℝ) ≤ ((⌊(R : ℝ) ^ ((1 : ℝ) / 125)⌋₊ : ℕ) : ℝ) ∧
      Real.log (N : ℝ) ≤ (4 + (1 : ℝ) / 100000) * Real.log (R : ℝ) := by
    have h1 : ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ C_R / (N : ℝ) ^ ((1 : ℝ) / 20) < 1 / 400 :=
      (hlog_pow_tendsto C_R (1 / 20) (by norm_num)).eventually (gt_mem_nhds (by norm_num))
    have h2 : ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ (1 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 1000) < 1 / 1000 :=
      (hlog_pow_tendsto 1 (1 / 1000) (by norm_num)).eventually (gt_mem_nhds (by norm_num))
    have h3 : ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ (C_R + 1) / (N : ℝ) ^ ((1 : ℝ) / 100) < 1 / 1000 :=
      (hlog_pow_tendsto (C_R + 1) (1 / 100) (by norm_num)).eventually (gt_mem_nhds (by norm_num))
    have h4 : ∀ᶠ N : ℕ in atTop, (10 : ℝ) ^ 10 * ((T.A0 : ℝ) + 1000) < (N : ℝ) ^ ((1 : ℝ) / 6000) := by
      have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 6000)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
      exact ht.eventually (eventually_gt_atTop _)
    have h5 : ∀ᶠ N : ℕ in atTop, Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) < (1 : ℝ) / (10000000 * (C_R + 1)) := by
      have ht1 := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
      have ht2 : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have ht3 : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) atTop (𝓝 0) :=
        (ht1.comp ht2).congr' (by
          filter_upwards [eventually_gt_atTop 3] with N hN
          simp only [Function.comp_apply, Real.rpow_one])
      exact ht3.eventually (gt_mem_nhds (by positivity))
    filter_upwards [eventually_ge_atTop (max (max N_pnt 100000) (Nat.ceil (Real.exp 100000000) + 1)), h1, h2, h3, h4, h5] with N hN0 h1 h2 h3 h4 h5
    have hN_pnt : N_pnt ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN0
    have hN100 : 100 ≤ N := le_trans (by omega) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN0)
    have hNexp : Real.exp 100000000 ≤ (N : ℝ) := by
      have hc : Real.exp 100000000 ≤ (Nat.ceil (Real.exp 100000000) : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil (Real.exp 100000000) ≤ N :=
        (Nat.le_succ _).trans (le_trans (le_max_right _ _) hN0)
      exact hc.trans (by exact_mod_cast hle)
    have hlogN_big : (100000000 : ℝ) ≤ Real.log (N : ℝ) := by
      calc (100000000 : ℝ) = Real.log (Real.exp 100000000) := (Real.log_exp _).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) hNexp
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) := one_le_log_of_three_le (by omega)
    have hN6000 : (10 : ℝ) ^ 10 * ((T.A0 : ℝ) + 1000) < (N : ℝ) ^ ((1 : ℝ) / 6000) := h4
    have hpow_ge : ∀ a b : ℝ, 0 < a → a ≤ b → (N : ℝ) ^ a ≤ (N : ℝ) ^ b := fun a b _ hab =>
      Real.rpow_le_rpow_of_exponent_le hN1 hab
    let R0 : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (N : ℝ)) ^ C_R
    have hR0_lb : 400 * (N : ℝ) ^ ((1 : ℝ) / 5) ≤ R0 := by
      have h1' : (Real.log (N : ℝ)) ^ C_R < (1 / 400 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 20) :=
        (div_lt_iff₀ (Real.rpow_pos_of_pos hNpos _)).mp h1
      dsimp [R0]; rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
      have hmul : (N : ℝ) ^ ((1 : ℝ) / 5) * (N : ℝ) ^ ((1 : ℝ) / 20) = (N : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add hNpos]; norm_num
      nlinarith only [h1', hmul, Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 5)]
    have hN5_big : (10 : ℝ) ^ 10 ≤ (N : ℝ) ^ ((1 : ℝ) / 5) := by
      have := hpow_ge (1 / 6000) (1 / 5) (by norm_num) (by norm_num)
      nlinarith only [this, hN6000, show (0 : ℝ) ≤ T.A0 by positivity]
    have hR0_ge200 : 200 ≤ R0 := by linarith
    let R : ℕ := ⌊R0⌋₊
    have hR_lb : (1 / 2 : ℝ) * R0 ≤ (R : ℝ) := by
      have := Nat.lt_floor_add_one R0; linarith
    have hR_le : (R : ℝ) ≤ R0 := Nat.floor_le (by linarith)
    have hR100 : 100 ≤ R := by
      have : (100 : ℝ) ≤ R := by linarith
      exact_mod_cast this
    have hR_lb2 : (N : ℝ) ^ ((1 : ℝ) / 5) ≤ (R : ℝ) := by linarith
    have hR_sq : (R : ℝ) * (R : ℝ) ≤ (Nat.sqrt N : ℝ) := by
      have hR_le_N4 : (R : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
        have h1le : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ C_R := Real.one_le_rpow hlogN1 hCR.le
        exact hR_le.trans (div_le_self (Real.rpow_nonneg hNpos.le _) h1le)
      have hR4_le : ((R * R : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) := by
        have heq : ((R * R : ℕ) : ℝ) ^ 2 = (R : ℝ) ^ (4 : ℝ) := by
          rw [Nat.cast_mul, ← sq, ← pow_mul, ← Real.rpow_natCast]; norm_num
        rw [heq]
        calc (R : ℝ) ^ (4 : ℝ) ≤ ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg R) hR_le_N4 (by norm_num)
          _ = (N : ℝ) := by rw [← Real.rpow_mul hNpos.le]; norm_num
      have hRR_le_N : (R * R) * (R * R) ≤ N := by
        have : ((R * R * (R * R) : ℕ) : ℝ) ≤ (N : ℝ) := by
          simpa [sq, Nat.cast_mul] using hR4_le
        exact_mod_cast this
      have hnat : R * R ≤ Nat.sqrt N := (Nat.le_sqrt).mpr hRR_le_N
      exact_mod_cast hnat
    have hY_gt : T.A0 < ⌊(N : ℝ) ^ ((1 : ℝ) / 600)⌋₊ := by
      have h1 : (T.A0 : ℝ) + 1 < (N : ℝ) ^ ((1 : ℝ) / 600) := by
        have := hpow_ge (1 / 6000) (1 / 600) (by norm_num) (by norm_num)
        linarith
      have h2 := Nat.lt_floor_add_one ((N : ℝ) ^ ((1 : ℝ) / 600))
      have h3 : (T.A0 : ℝ) < (⌊(N : ℝ) ^ ((1 : ℝ) / 600)⌋₊ : ℝ) := by linarith
      exact_mod_cast h3
    have hR_lb24 : (N : ℝ) ^ ((6 : ℝ) / 25) ≤ (R : ℝ) := by
      have h3' : (Real.log (N : ℝ)) ^ (C_R + 1) < (1 / 1000 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 100) :=
        (div_lt_iff₀ (Real.rpow_pos_of_pos hNpos _)).mp h3
      have hCR_le : (Real.log (N : ℝ)) ^ C_R ≤ (Real.log (N : ℝ)) ^ (C_R + 1) :=
        Real.rpow_le_rpow_of_exponent_le hlogN1 (by linarith)
      have hR0_24 : 1000 * (N : ℝ) ^ ((6 : ℝ) / 25) ≤ R0 := by
        dsimp [R0]; rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
        have hmul : (N : ℝ) ^ ((6 : ℝ) / 25) * (N : ℝ) ^ ((1 : ℝ) / 100) = (N : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_add hNpos]; norm_num
        nlinarith only [h3', hCR_le, hmul, Real.rpow_pos_of_pos hNpos ((6 : ℝ) / 25)]
      linarith
    have hR125_big : 10 * (N : ℝ) ^ ((1 : ℝ) / 600) + 10 ≤ (R : ℝ) ^ ((1 : ℝ) / 125) := by
      have h1 : (N : ℝ) ^ ((6 : ℝ) / 3125) ≤ (R : ℝ) ^ ((1 : ℝ) / 125) := by
        calc (N : ℝ) ^ ((6 : ℝ) / 3125) = ((N : ℝ) ^ ((6 : ℝ) / 25)) ^ ((1 : ℝ) / 125) := by
              rw [← Real.rpow_mul hNpos.le]; norm_num
          _ ≤ (R : ℝ) ^ ((1 : ℝ) / 125) := Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _) hR_lb24 (by norm_num)
      have h2 : (N : ℝ) ^ ((1 : ℝ) / 600) * (N : ℝ) ^ ((1 : ℝ) / 6000) ≤ (N : ℝ) ^ ((6 : ℝ) / 3125) := by
        rw [← Real.rpow_add hNpos]
        exact hpow_ge (1 / 600 + 1 / 6000) (6 / 3125) (by norm_num) (by norm_num)
      have hN600_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 600) := Real.one_le_rpow hN1 (by norm_num)
      nlinarith only [h1, h2, hN6000, hN600_ge1, show (0 : ℝ) ≤ T.A0 by positivity]
    have hY_lt : ⌊(N : ℝ) ^ ((1 : ℝ) / 600)⌋₊ + 2 < ⌊(R : ℝ) ^ ((1 : ℝ) / 125)⌋₊ := by
      have h1 := Nat.floor_le (Real.rpow_nonneg hNpos.le ((1 : ℝ) / 600))
      have h2 := Nat.lt_floor_add_one ((R : ℝ) ^ ((1 : ℝ) / 125))
      have h3 : ((⌊(N : ℝ) ^ ((1 : ℝ) / 600)⌋₊ + 2 : ℕ) : ℝ) < (⌊(R : ℝ) ^ ((1 : ℝ) / 125)⌋₊ : ℝ) := by
        push_cast; linarith
      exact_mod_cast h3
    have hR200_le : (R : ℝ) ^ ((1 : ℝ) / 200) ≤ ((⌊(R : ℝ) ^ ((1 : ℝ) / 125)⌋₊ : ℕ) : ℝ) := by
      have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
      have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
      have hgap : 2 * (R : ℝ) ^ ((1 : ℝ) / 200) ≤ (R : ℝ) ^ ((1 : ℝ) / 125) := by
        have h1 : (2 : ℝ) ≤ (R : ℝ) ^ ((3 : ℝ) / 1000) := by
          have hR_ge_N6000 : (N : ℝ) ^ ((1 : ℝ) / 6000) ≤ (R : ℝ) ^ ((3 : ℝ) / 1000) := by
            calc (N : ℝ) ^ ((1 : ℝ) / 6000) = ((N : ℝ) ^ ((1 : ℝ) / 18)) ^ ((3 : ℝ) / 1000) := by
                  rw [← Real.rpow_mul hNpos.le]; norm_num
              _ ≤ (R : ℝ) ^ ((3 : ℝ) / 1000) := Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _)
                  ((hpow_ge (1 / 18) (1 / 5) (by norm_num) (by norm_num)).trans hR_lb2) (by norm_num)
          linarith [show (0 : ℝ) ≤ T.A0 by positivity]
        have hmul : (R : ℝ) ^ ((3 : ℝ) / 1000) * (R : ℝ) ^ ((1 : ℝ) / 200) = (R : ℝ) ^ ((1 : ℝ) / 125) := by
          rw [← Real.rpow_add hRpos]; norm_num
        nlinarith only [h1, hmul, Real.rpow_pos_of_pos hRpos ((1 : ℝ) / 200)]
      have h1 := Nat.lt_floor_add_one ((R : ℝ) ^ ((1 : ℝ) / 125))
      have hge1 : (1 : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 200) := Real.one_le_rpow hR1 (by norm_num)
      linarith
    have hlogR_le_Y1 : Real.log (R : ℝ) ≤ ((⌊(R : ℝ) ^ ((1 : ℝ) / 125)⌋₊ : ℕ) : ℝ) := by
      have h2' : Real.log (N : ℝ) < (1 / 1000 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 1000) := by
        simpa [Real.rpow_one] using (div_lt_iff₀ (Real.rpow_pos_of_pos hNpos _)).mp h2
      have hlogR_le_logN : Real.log (R : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < R))
          (hR_le.trans (div_le_self (Real.rpow_nonneg hNpos.le _) (Real.one_le_rpow hlogN1 hCR.le)) |>.trans (Real.rpow_le_self_of_one_le hN1 (by norm_num)))
      have hN1000_le : (N : ℝ) ^ ((1 : ℝ) / 1000) ≤ (R : ℝ) ^ ((1 : ℝ) / 200) := by
        calc (N : ℝ) ^ ((1 : ℝ) / 1000) = ((N : ℝ) ^ ((1 : ℝ) / 5)) ^ ((1 : ℝ) / 200) := by
              rw [← Real.rpow_mul hNpos.le]; norm_num
          _ ≤ (R : ℝ) ^ ((1 : ℝ) / 200) := Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _) hR_lb2 (by norm_num)
      linarith
    have hlogN_le_4logR : Real.log (N : ℝ) ≤ (4 + (1 : ℝ) / 100000) * Real.log (R : ℝ) := by
      have hlogR_lb : (1 / 4 : ℝ) * Real.log (N : ℝ) - C_R * Real.log (Real.log (N : ℝ)) - Real.log 2 ≤ Real.log (R : ℝ) := by
        have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (1 / 2) * R0) hR_lb
        rw [Real.log_mul (by norm_num) (by positivity : R0 ≠ 0), one_div, Real.log_inv] at h1
        have hR0_log : Real.log R0 = (1 / 4 : ℝ) * Real.log (N : ℝ) - C_R * Real.log (Real.log (N : ℝ)) := by
          dsimp [R0]
          rw [Real.log_div (Real.rpow_pos_of_pos hNpos _).ne' (Real.rpow_pos_of_pos (by linarith) _).ne',
              Real.log_rpow hNpos, Real.log_rpow (by linarith)]
        linarith
      have hll : Real.log (Real.log (N : ℝ)) < (1 : ℝ) / (10000000 * (C_R + 1)) * Real.log (N : ℝ) :=
        (div_lt_iff₀ (by linarith : (0 : ℝ) < Real.log (N : ℝ))).mp h5
      have hCR_ll : C_R * Real.log (Real.log (N : ℝ)) ≤ (1 : ℝ) / 10000000 * Real.log (N : ℝ) := by
        have hdiv : C_R / (10000000 * (C_R + 1)) ≤ 1 / 10000000 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hCR]
        have hmul := mul_le_mul_of_nonneg_left hll.le hCR.le
        have heq : C_R * ((1 : ℝ) / (10000000 * (C_R + 1)) * Real.log (N : ℝ)) =
            (C_R / (10000000 * (C_R + 1))) * Real.log (N : ℝ) := by ring
        rw [heq] at hmul
        exact hmul.trans (mul_le_mul_of_nonneg_right hdiv (by linarith only [hlogN1]))
      have hlog2_le : Real.log 2 ≤ (1 : ℝ) / 10000000 * Real.log (N : ℝ) := by
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [hlog2, hlogN_big]
      linarith only [hlogR_lb, hCR_ll, hlog2_le, hlogN1]
    exact ⟨hN_pnt, hN100, hY_gt, hR100, hR_lb, hR_sq, hY_lt, hR200_le, hlogR_le_Y1, hlogN_le_4logR⟩
  rw [Filter.eventually_atTop] at hN_log_small
  obtain ⟨N1, hN1⟩ := hN_log_small
  let gp : ℕ → ℝ := fun n => if n.Prime then Real.log (n : ℝ) / (n : ℝ) else 0
  have hgp_sbp : ∀ n : ℕ, 1 ≤ n →
      |∑ k ∈ Icc 1 n, gp k - (1 : ℝ) * (Real.log (n : ℝ)) ^ 1 / (Nat.factorial 1 : ℝ)| ≤
        C_M * (1 + Real.log (n : ℝ)) ^ (1 - 1) := by
    intro n hn
    simp only [one_mul, pow_one, Nat.factorial, Nat.cast_one, div_one, Nat.sub_self, pow_zero, mul_one]
    have heq : ∑ k ∈ Icc 1 n, gp k = ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
      rw [sum_filter]
    rw [heq]; exact hM n hn
  let K_tot : ℝ := (2000 * C_Tp * (2 + C_M)) / c1 + c3 * (20000 * C_M + 20000) + 10
  refine ⟨N1, K_tot, by positivity, fun N hN => ?_⟩
  dsimp only
  obtain ⟨hNpnt, hN100, hY_gt, hR100, hR_lb, hR_sq, hY_lt, hR200_le, hlogR_le_Y1, hlogN_le_4logR⟩ := hN1 N hN
  let R : ℕ := ⌊(N : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (N : ℝ)) ^ C_R⌋₊
  let Y : ℕ := ⌊(N : ℝ) ^ ((1 : ℝ) / 600)⌋₊
  let S : ℕ := Nat.sqrt N
  let L : ℝ := Real.log (R : ℝ)
  have hR3 : 3 ≤ R := by omega
  have hL1 : 1 ≤ L := one_le_log_of_three_le hR3
  have hLpos : 0 < L := by linarith
  have hll_nn : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hRR_le_S : R * R ≤ S := by exact_mod_cast hR_sq
  let Y1 : ℕ := ⌊(R : ℝ) ^ ((1 : ℝ) / 125)⌋₊ - 1
  have hfl_ge3 : 3 ≤ ⌊(R : ℝ) ^ ((1 : ℝ) / 125)⌋₊ := by
    have : Y + 2 < ⌊(R : ℝ) ^ ((1 : ℝ) / 125)⌋₊ := hY_lt
    omega
  have hY1_ge : Y + 1 < Y1 + 1 := by
    have : Y + 2 < ⌊(R : ℝ) ^ ((1 : ℝ) / 125)⌋₊ := hY_lt
    dsimp only [Y1]; omega
  have hY_le_Y1 : Y ≤ Y1 := by omega
  have hR_le_RR : R ≤ R * R := Nat.le_mul_self R
  have hY1_lt_R1 : Y1 < R - 1 := by
    have hfl : (⌊(R : ℝ) ^ ((1 : ℝ) / 125)⌋₊ : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 125) := Nat.floor_le (by positivity)
    have hlt : (R : ℝ) ^ ((1 : ℝ) / 125) ≤ (R : ℝ) / 2 := by
      have hR100r : (100 : ℝ) ≤ R := by exact_mod_cast hR100
      have h1 : (R : ℝ) ^ ((1 : ℝ) / 125) ≤ (R : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h2 : (R : ℝ) ^ ((1 : ℝ) / 2) ≤ (R : ℝ) / 2 := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by linarith only [hR100r])]; nlinarith only [hR100r]
      linarith
    have hnat : ⌊(R : ℝ) ^ ((1 : ℝ) / 125)⌋₊ ≤ R / 2 := by
      have : (⌊(R : ℝ) ^ ((1 : ℝ) / 125)⌋₊ : ℝ) ≤ (R : ℝ) / 2 := hfl.trans hlt
      exact Nat.le_div_iff_mul_le (by decide) |>.mpr (by exact_mod_cast (by push_cast; linarith : ((⌊(R : ℝ) ^ ((1 : ℝ) / 125)⌋₊ * 2 : ℕ) : ℝ) ≤ (R : ℝ)))
    omega
  -- Nonnegativity of TpWeight for all primes > T.A0
  have hTp_nn : ∀ p ∈ (Ioc Y S).filter Nat.Prime, 0 ≤ (piFlat (T.a j) N p : ℝ) * TpWeight T.A0 R p := by
    intro p hp
    have hp_pr := (mem_filter.mp hp).2
    have hp_gt : T.A0 < p := hY_gt.trans (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hp_nd : ¬ p ∣ T.A0 := fun hd => absurd (Nat.le_of_dvd T.A0_pos hd) (by omega)
    rw [Tp_diag T.six_dvd_A0 hp_pr hp_nd]
    refine mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun r _ => mul_nonneg ?_ (sq_nonneg _))
    dsimp [g2]; split_ifs with h
    · exact prod_nonneg fun q hq => by
        have hq_pr := Nat.prime_of_mem_primeFactors hq
        have hnd : ¬ q ∣ T.A0 := fun hd => hq_pr.not_dvd_one (h.2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) hd)
        have hq5 : (5 : ℝ) ≤ q := by exact_mod_cast prime_ge_five_of_not_dvd_six T.six_dvd_A0 hq_pr hnd
        exact div_nonneg (by norm_num) (by linarith)
    · exact le_rfl
  let P1 := (Ioc Y1 (R - 1)).filter Nat.Prime
  let P2 := (Ioc R (R * R)).filter Nat.Prime
  have hP12_disj : Disjoint P1 P2 := by
    rw [disjoint_left]; intro p h1 h2
    simp only [P1, P2, mem_filter, mem_Ioc] at h1 h2; omega
  have hP12_sub : P1 ∪ P2 ⊆ (Ioc Y S).filter Nat.Prime := by
    intro p hp
    simp only [P1, P2, mem_union, mem_filter, mem_Ioc] at hp ⊢
    rcases hp with ⟨⟨h1, h2⟩, hpr⟩ | ⟨⟨h1, h2⟩, hpr⟩
    · exact ⟨⟨by omega, by omega⟩, hpr⟩
    · exact ⟨⟨by omega, by omega⟩, hpr⟩
  have hdrop : (1 / ((T.a j).totient : ℝ)) *
      ((∑ p ∈ P1, (piFlat (T.a j) N p : ℝ) * TpWeight T.A0 R p) +
       (∑ p ∈ P2, (piFlat (T.a j) N p : ℝ) * TpWeight T.A0 R p)) ≤
      (1 / ((T.a j).totient : ℝ)) *
        ∑ p ∈ (Ioc Y S).filter Nat.Prime, (piFlat (T.a j) N p : ℝ) * TpWeight T.A0 R p := by
    rw [← sum_union hP12_disj]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hP12_sub fun p hp _ => hTp_nn p hp) (by positivity)
  -- Pointwise lower bound on (1 / phi(a j)) * piFlat * TpWeight for p in P1 or P2
  have htot_cancel : (1 / ((T.a j).totient : ℝ)) * (T.a j : ℝ) * c1 = 1 := by
    have h1 := T.totient_div_eq_A0 j
    have h2 : (1 / ((T.a j).totient : ℝ)) * (T.a j : ℝ) = (T.a j : ℝ) / ((T.a j).totient : ℝ) := by ring
    rw [h2, h1]; dsimp [c1]
    have hA0ne : (T.A0 : ℝ) ≠ 0 := by exact_mod_cast (by have := T.A0_pos; omega : T.A0 ≠ 0)
    have htotne : (T.A0.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr T.A0_pos).ne'
    field_simp [hA0ne, htotne]
  have htot_c1 : (1 / ((T.a j).totient : ℝ)) * (T.a j : ℝ) = 1 / c1 := by
    have h1 := T.totient_div_eq_A0 j
    have h2 : (1 / ((T.a j).totient : ℝ)) * (T.a j : ℝ) = (T.a j : ℝ) / ((T.a j).totient : ℝ) := by ring
    rw [h2, h1]; dsimp [c1]; rw [one_div_div]
  have hpi_point : ∀ p : ℕ, Y1 < p → p ≤ R * R →
      let y := Real.log (p : ℝ) / L
      (9999 : ℝ) / 10000 * ((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * (4 - y) * L) ≤ (piFlat (T.a j) N p : ℝ) ∧
      Real.log (p : ℝ) / L ≤ 2 ∧ (1 : ℝ) / 200 ≤ Real.log (p : ℝ) / L ∧ L ≤ (p : ℝ) := by
    intro p hp1 hp2
    have hp_ge1 : 1 ≤ p := by omega
    have hp_leS : p ≤ S := hp2.trans hRR_le_S
    have hppos : (0 : ℝ) < p := by exact_mod_cast hp_ge1
    have hY11_eq : Y1 + 1 = ⌊(R : ℝ) ^ ((1 : ℝ) / 125)⌋₊ := by dsimp [Y1]; omega
    have hp_ge_fl : (⌊(R : ℝ) ^ ((1 : ℝ) / 125)⌋₊ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : ⌊(R : ℝ) ^ ((1 : ℝ) / 125)⌋₊ ≤ p)
    have hL_le_p : L ≤ (p : ℝ) := hlogR_le_Y1.trans hp_ge_fl
    have hy_ub : Real.log (p : ℝ) / L ≤ 2 := by
      rw [div_le_iff₀ hLpos]
      have h1 : Real.log (p : ℝ) ≤ Real.log ((R * R : ℕ) : ℝ) := Real.log_le_log hppos (by exact_mod_cast hp2)
      rw [Nat.cast_mul, Real.log_mul hRpos.ne' hRpos.ne'] at h1
      linarith
    have hy_lb : (1 : ℝ) / 200 ≤ Real.log (p : ℝ) / L := by
      rw [div_le_div_iff₀ (by norm_num) hLpos]
      have h1 : (1 / 200 : ℝ) * L = Real.log ((R : ℝ) ^ ((1 : ℝ) / 200)) := (Real.log_rpow hRpos _).symm
      have h2 := Real.log_le_log (Real.rpow_pos_of_pos hRpos _) (hR200_le.trans hp_ge_fl)
      linarith
    have h4my : (2 : ℝ) ≤ 4 - Real.log (p : ℝ) / L := by linarith
    have hD_le : Real.log ((N : ℝ) / (p : ℝ)) ≤ (1 + (1 : ℝ) / 100000) * ((4 - Real.log (p : ℝ) / L) * L) := by
      rw [Real.log_div hNpos.ne' hppos.ne']
      have hyL : (Real.log (p : ℝ) / L) * L = Real.log (p : ℝ) := div_mul_cancel₀ _ hLpos.ne'
      have heq : (4 - Real.log (p : ℝ) / L) * L = 4 * L - Real.log (p : ℝ) := by linarith only [hyL]
      have hlogp_le : Real.log (p : ℝ) ≤ 2 * L := (div_le_iff₀ hLpos).mp hy_ub
      linarith only [hlogN_le_4logR, hyL, heq, hlogp_le, hLpos]
    have hD_pos : 0 < Real.log ((N : ℝ) / (p : ℝ)) := by
      have h1 : (2 : ℝ) ≤ (N : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ hppos]
        have hS2 : S * S ≤ N := Nat.sqrt_le N
        have hpS : p ≤ S := hp_leS
        have hS10 : 10 ≤ S := (Nat.le_sqrt).mpr (by omega)
        have hnat : 2 * p ≤ N := by nlinarith only [hS2, hpS, hS10]
        exact_mod_cast hnat
      exact Real.log_pos (by linarith)
    have hpnt_p := hPNT N p hNpnt hp_ge1 hp_leS
    have hcomb : (9999 : ℝ) / 10000 * ((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * (4 - Real.log (p : ℝ) / L) * L) ≤
        (99999 : ℝ) / 100000 * ((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * Real.log ((N : ℝ) / (p : ℝ))) := by
      have hdiv : ((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * ((1 + (1 : ℝ) / 100000) * ((4 - Real.log (p : ℝ) / L) * L))) ≤
          ((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * Real.log ((N : ℝ) / (p : ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hppos hD_pos) (mul_le_mul_of_nonneg_left hD_le hppos.le)
      have hnum : (9999 : ℝ) / 10000 ≤ (99999 : ℝ) / 100000 / (1 + (1 : ℝ) / 100000) := by norm_num
      have h1 : (9999 : ℝ) / 10000 * (((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * (4 - Real.log (p : ℝ) / L) * L)) ≤
          (99999 : ℝ) / 100000 * (((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * ((1 + (1 : ℝ) / 100000) * ((4 - Real.log (p : ℝ) / L) * L)))) := by
        have heq1 : ((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * ((1 + (1 : ℝ) / 100000) * ((4 - Real.log (p : ℝ) / L) * L))) =
            (1 / (1 + (1 : ℝ) / 100000)) * (((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * (4 - Real.log (p : ℝ) / L) * L)) := by
          field_simp [hLpos.ne', hppos.ne', (show 4 - Real.log (p : ℝ) / L ≠ 0 by linarith)]
        rw [heq1]
        have hposQ : 0 ≤ ((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * (4 - Real.log (p : ℝ) / L) * L) := by positivity
        nlinarith only [hnum, hposQ]
      have h2 : (99999 : ℝ) / 100000 * (((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * ((1 + (1 : ℝ) / 100000) * ((4 - Real.log (p : ℝ) / L) * L)))) ≤
          (99999 : ℝ) / 100000 * (((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * Real.log ((N : ℝ) / (p : ℝ)))) :=
        mul_le_mul_of_nonneg_left hdiv (by norm_num)
      have heqL : (9999 : ℝ) / 10000 * ((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * (4 - Real.log (p : ℝ) / L) * L) =
          (9999 : ℝ) / 10000 * (((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * (4 - Real.log (p : ℝ) / L) * L)) := by ring
      have heqR : (99999 : ℝ) / 100000 * ((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * Real.log ((N : ℝ) / (p : ℝ))) =
          (99999 : ℝ) / 100000 * (((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * Real.log ((N : ℝ) / (p : ℝ)))) := by ring
      linarith
    exact ⟨hcomb.trans hpnt_p, hy_ub, hy_lb, hL_le_p⟩
  -- Bound sum_{p in P1 union P2} 1 / p <= 400 * (2 + C_M)
  have hsum_inv_p : ∑ p ∈ P1 ∪ P2, (1 : ℝ) / (p : ℝ) ≤ 400 * (2 + C_M) := by
    have hpt : ∀ p ∈ P1 ∪ P2, (1 : ℝ) / (p : ℝ) ≤ (200 / L) * (Real.log (p : ℝ) / (p : ℝ)) := by
      intro p hp
      have hp12 : Y1 < p ∧ p ≤ R * R := by
        simp only [P1, P2, mem_union, mem_filter, mem_Ioc] at hp
        rcases hp with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩ <;> exact ⟨by omega, by omega⟩
      have hy_lb := (hpi_point p hp12.1 hp12.2).2.2.1
      have hppos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      have h1 : L / 200 ≤ Real.log (p : ℝ) := by
        have := (div_le_div_iff₀ (by norm_num) hLpos).mp hy_lb; linarith
      have heq : (200 / L) * (Real.log (p : ℝ) / (p : ℝ)) = (Real.log (p : ℝ) / (L / 200)) / (p : ℝ) := by
        field_simp [hLpos.ne', hppos.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right ((one_le_div (by positivity)).mpr h1) hppos.le
    have hsub : P1 ∪ P2 ⊆ (Icc 1 (R * R)).filter Nat.Prime := by
      intro p hp
      simp only [P1, P2, mem_union, mem_filter, mem_Ioc, mem_Icc] at hp ⊢
      rcases hp with ⟨⟨h1, h2⟩, hpr⟩ | ⟨⟨h1, h2⟩, hpr⟩ <;> exact ⟨⟨hpr.one_le, by omega⟩, hpr⟩
    have hM_RR := (abs_le.mp (hM (R * R) (by omega))).2
    have hlogRR : Real.log ((R * R : ℕ) : ℝ) = 2 * L := by
      rw [Nat.cast_mul, Real.log_mul hRpos.ne' hRpos.ne']; ring
    calc ∑ p ∈ P1 ∪ P2, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ P1 ∪ P2, (200 / L) * (Real.log (p : ℝ) / (p : ℝ)) := sum_le_sum hpt
      _ = (200 / L) * ∑ p ∈ P1 ∪ P2, Real.log (p : ℝ) / (p : ℝ) := (mul_sum ..).symm
      _ ≤ (200 / L) * ∑ p ∈ (Icc 1 (R * R)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
            div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)) (Nat.cast_nonneg _)) (by positivity)
      _ ≤ (200 / L) * (2 * L + C_M) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 400 + 200 * C_M / L := by field_simp [hLpos.ne']; ring
      _ ≤ 400 * (2 + C_M) := by
          have : 200 * C_M / L ≤ 200 * C_M := div_le_self (by positivity) hL1
          linarith
  -- Helper: V12_ggpy y >= 0 on [0, 1]
  have hV12_nn : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ V12_ggpy y := by
    intro y hy0 hy1
    dsimp [V12_ggpy]; rw [← ggpy_V12_eq y]
    refine add_nonneg ?_ ?_
    · exact intervalIntegral.integral_nonneg (by linarith) fun x hx => mul_nonneg (sq_nonneg _) hx.1
    · exact intervalIntegral.integral_nonneg (by linarith) fun x hx => mul_nonneg (sq_nonneg _) (by linarith [hx.1])
  -- Main lower bound on P1 and P2 separately
  let φ1 : ℝ → ℝ := fun y => (1 / (y * (4 - y))) * V12_ggpy y
  let φ2 : ℝ → ℝ := fun y => (1 / (y * (4 - y))) * ((41 : ℝ) / 60)
  have hP1_pt : ∀ p ∈ P1,
      (9999 : ℝ) / 10000 * c3 * (N : ℝ) * L ^ 2 * (gp p * φ1 (Real.log (p : ℝ) / L)) -
        ((2 * C_Tp) / c1) * (N : ℝ) * L ^ 2 * (1 + Real.log L) * (1 / (p : ℝ)) ≤
      (1 / ((T.a j).totient : ℝ)) * ((piFlat (T.a j) N p : ℝ) * TpWeight T.A0 R p) := by
    intro p hp
    have hp_pr := (mem_filter.mp hp).2
    have hp_Ioc := mem_Ioc.mp (mem_filter.mp hp).1
    have hp_gt : T.A0 < p := by omega
    have hp_nd : ¬ p ∣ T.A0 := fun hd => absurd (Nat.le_of_dvd T.A0_pos hd) (by omega)
    have hp_ltR : p < R := by omega
    have hppos : (0 : ℝ) < p := by exact_mod_cast hp_pr.pos
    have hpi := hpi_point p hp_Ioc.1 (by omega)
    have hy := Real.log (p : ℝ) / L
    have hy0 : 0 < Real.log (p : ℝ) / L := by linarith [hpi.2.2.1]
    have hy1 : Real.log (p : ℝ) / L ≤ 1 := (div_le_one hLpos).mpr (Real.log_le_log hppos (by exact_mod_cast hp_ltR.le))
    have h4my : (2 : ℝ) ≤ 4 - Real.log (p : ℝ) / L := by linarith
    have hTp_p := hTp R p hR3 hp_pr hp_nd
    dsimp only at hTp_p; rw [if_pos hp_ltR] at hTp_p
    have hL4p : L ^ 4 / (p : ℝ) ≤ L ^ 3 := by
      rw [div_le_iff₀ hppos]
      have h1 := mul_le_mul_of_nonneg_left hpi.2.2.2 (pow_nonneg hLpos.le 3)
      linarith
    have hTp_lb : c1 * c3 * L ^ 4 * V12_ggpy (Real.log (p : ℝ) / L) - 2 * C_Tp * L ^ 3 * (1 + Real.log L) ≤ TpWeight T.A0 R p := by
      have hL3 : 0 ≤ L ^ 3 := pow_nonneg hLpos.le 3
      have h1 : L ^ 3 * (1 + Real.log L) + L ^ 4 / (p : ℝ) ≤ 2 * L ^ 3 * (1 + Real.log L) := by
        nlinarith only [hL4p, hL3, hll_nn]
      have h2 := mul_le_mul_of_nonneg_left h1 hC_Tp.le
      linarith only [hTp_p, h2]
    have hmul_both : ((9999 : ℝ) / 10000 * ((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * (4 - Real.log (p : ℝ) / L) * L)) *
        (c1 * c3 * L ^ 4 * V12_ggpy (Real.log (p : ℝ) / L) - 2 * C_Tp * L ^ 3 * (1 + Real.log L)) ≤
        (piFlat (T.a j) N p : ℝ) * TpWeight T.A0 R p := by
      by_cases hsign : 0 ≤ c1 * c3 * L ^ 4 * V12_ggpy (Real.log (p : ℝ) / L) - 2 * C_Tp * L ^ 3 * (1 + Real.log L)
      · exact mul_le_mul hpi.1 hTp_lb hsign (Nat.cast_nonneg _)
      · have hneg : c1 * c3 * L ^ 4 * V12_ggpy (Real.log (p : ℝ) / L) - 2 * C_Tp * L ^ 3 * (1 + Real.log L) ≤ 0 := le_of_not_ge hsign
        have hLHS_le0 : ((9999 : ℝ) / 10000 * ((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * (4 - Real.log (p : ℝ) / L) * L)) *
            (c1 * c3 * L ^ 4 * V12_ggpy (Real.log (p : ℝ) / L) - 2 * C_Tp * L ^ 3 * (1 + Real.log L)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
        have hRHS_ge0 : 0 ≤ (piFlat (T.a j) N p : ℝ) * TpWeight T.A0 R p :=
          hTp_nn p (hP12_sub (mem_union_left P2 hp))
        exact hLHS_le0.trans hRHS_ge0
    have hmul_tot := mul_le_mul_of_nonneg_left hmul_both (show 0 ≤ 1 / ((T.a j).totient : ℝ) by positivity)
    have hrew_main : (1 / ((T.a j).totient : ℝ)) *
        (((9999 : ℝ) / 10000 * ((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * (4 - Real.log (p : ℝ) / L) * L)) *
         (c1 * c3 * L ^ 4 * V12_ggpy (Real.log (p : ℝ) / L))) =
        (9999 : ℝ) / 10000 * c3 * (N : ℝ) * L ^ 2 * (gp p * φ1 (Real.log (p : ℝ) / L)) := by
      simp only [gp, hp_pr, ↓reduceIte, φ1]
      have hlogp_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp_pr.one_lt)).ne'
      have h4my_ne : 4 - Real.log (p : ℝ) / L ≠ 0 := by linarith
      calc (1 / ((T.a j).totient : ℝ)) *
            (((9999 : ℝ) / 10000 * ((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * (4 - Real.log (p : ℝ) / L) * L)) *
             (c1 * c3 * L ^ 4 * V12_ggpy (Real.log (p : ℝ) / L)))
          = ((1 / ((T.a j).totient : ℝ)) * (T.a j : ℝ) * c1) *
            ((9999 : ℝ) / 10000 * c3 * (N : ℝ) * L ^ 2 *
             ((Real.log (p : ℝ) / (p : ℝ)) * (1 / (Real.log (p : ℝ) / L * (4 - Real.log (p : ℝ) / L)) * V12_ggpy (Real.log (p : ℝ) / L)))) := by
            field_simp [hppos.ne', hLpos.ne', hlogp_ne, h4my_ne]
        _ = (9999 : ℝ) / 10000 * c3 * (N : ℝ) * L ^ 2 *
            ((Real.log (p : ℝ) / (p : ℝ)) * (1 / (Real.log (p : ℝ) / L * (4 - Real.log (p : ℝ) / L)) * V12_ggpy (Real.log (p : ℝ) / L))) := by
            rw [htot_cancel, one_mul]
    have hrew_err : (1 / ((T.a j).totient : ℝ)) *
        (((9999 : ℝ) / 10000 * ((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * (4 - Real.log (p : ℝ) / L) * L)) *
         (2 * C_Tp * L ^ 3 * (1 + Real.log L))) ≤
        ((2 * C_Tp) / c1) * (N : ℝ) * L ^ 2 * (1 + Real.log L) * (1 / (p : ℝ)) := by
      have heq : (1 / ((T.a j).totient : ℝ)) *
          (((9999 : ℝ) / 10000 * ((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * (4 - Real.log (p : ℝ) / L) * L)) *
           (2 * C_Tp * L ^ 3 * (1 + Real.log L))) =
          ((9999 : ℝ) / 10000 / (4 - Real.log (p : ℝ) / L)) *
            (((1 / ((T.a j).totient : ℝ)) * (T.a j : ℝ)) * (2 * C_Tp * (N : ℝ) * L ^ 2 * (1 + Real.log L) * (1 / (p : ℝ)))) := by
        field_simp [hppos.ne', hLpos.ne', (show 4 - Real.log (p : ℝ) / L ≠ 0 by linarith)]
      rw [heq, htot_c1]
      have hfac : (9999 : ℝ) / 10000 / (4 - Real.log (p : ℝ) / L) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hpos_r : 0 ≤ (1 / c1) * (2 * C_Tp * (N : ℝ) * L ^ 2 * (1 + Real.log L) * (1 / (p : ℝ))) := by positivity
      have hle := mul_le_mul_of_nonneg_right hfac hpos_r
      exact hle.trans_eq (by ring)
    rw [mul_sub, mul_sub] at hmul_tot
    linarith
  have hP2_pt : ∀ p ∈ P2,
      (9999 : ℝ) / 10000 * c3 * (N : ℝ) * L ^ 2 * (gp p * φ2 (Real.log (p : ℝ) / L)) -
        ((2 * C_Tp) / c1) * (N : ℝ) * L ^ 2 * (1 + Real.log L) * (1 / (p : ℝ)) ≤
      (1 / ((T.a j).totient : ℝ)) * ((piFlat (T.a j) N p : ℝ) * TpWeight T.A0 R p) := by
    intro p hp
    have hp_pr := (mem_filter.mp hp).2
    have hp_Ioc := mem_Ioc.mp (mem_filter.mp hp).1
    have hp_gt : T.A0 < p := by omega
    have hp_nd : ¬ p ∣ T.A0 := fun hd => absurd (Nat.le_of_dvd T.A0_pos hd) (by omega)
    have hp_geR : ¬ p < R := by omega
    have hppos : (0 : ℝ) < p := by exact_mod_cast hp_pr.pos
    have hpi := hpi_point p (by omega) hp_Ioc.2
    have h4my : (2 : ℝ) ≤ 4 - Real.log (p : ℝ) / L := by linarith [hpi.2.1]
    have hTp_p := hTp R p hR3 hp_pr hp_nd
    dsimp only at hTp_p; rw [if_neg hp_geR] at hTp_p
    have hL4p : L ^ 4 / (p : ℝ) ≤ L ^ 3 := by
      rw [div_le_iff₀ hppos]
      have h1 := mul_le_mul_of_nonneg_left hpi.2.2.2 (pow_nonneg hLpos.le 3)
      linarith
    have hTp_lb : c1 * c3 * L ^ 4 * ((41 : ℝ) / 60) - 2 * C_Tp * L ^ 3 * (1 + Real.log L) ≤ TpWeight T.A0 R p := by
      have hL3 : 0 ≤ L ^ 3 := pow_nonneg hLpos.le 3
      have h1 : L ^ 3 * (1 + Real.log L) + L ^ 4 / (p : ℝ) ≤ 2 * L ^ 3 * (1 + Real.log L) := by
        nlinarith only [hL4p, hL3, hll_nn]
      have h2 := mul_le_mul_of_nonneg_left h1 hC_Tp.le
      linarith only [hTp_p, h2]
    have hmul_both : ((9999 : ℝ) / 10000 * ((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * (4 - Real.log (p : ℝ) / L) * L)) *
        (c1 * c3 * L ^ 4 * ((41 : ℝ) / 60) - 2 * C_Tp * L ^ 3 * (1 + Real.log L)) ≤
        (piFlat (T.a j) N p : ℝ) * TpWeight T.A0 R p := by
      by_cases hsign : 0 ≤ c1 * c3 * L ^ 4 * ((41 : ℝ) / 60) - 2 * C_Tp * L ^ 3 * (1 + Real.log L)
      · exact mul_le_mul hpi.1 hTp_lb hsign (Nat.cast_nonneg _)
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hsign)).trans (hTp_nn p (hP12_sub (mem_union_right P1 hp)))
    have hmul_tot := mul_le_mul_of_nonneg_left hmul_both (show 0 ≤ 1 / ((T.a j).totient : ℝ) by positivity)
    have hrew_main : (1 / ((T.a j).totient : ℝ)) *
        (((9999 : ℝ) / 10000 * ((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * (4 - Real.log (p : ℝ) / L) * L)) *
         (c1 * c3 * L ^ 4 * ((41 : ℝ) / 60))) =
        (9999 : ℝ) / 10000 * c3 * (N : ℝ) * L ^ 2 * (gp p * φ2 (Real.log (p : ℝ) / L)) := by
      simp only [gp, hp_pr, ↓reduceIte, φ2]
      have hlogp_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp_pr.one_lt)).ne'
      have h4my_ne : 4 - Real.log (p : ℝ) / L ≠ 0 := by linarith
      calc (1 / ((T.a j).totient : ℝ)) *
            (((9999 : ℝ) / 10000 * ((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * (4 - Real.log (p : ℝ) / L) * L)) *
             (c1 * c3 * L ^ 4 * ((41 : ℝ) / 60)))
          = ((1 / ((T.a j).totient : ℝ)) * (T.a j : ℝ) * c1) *
            ((9999 : ℝ) / 10000 * c3 * (N : ℝ) * L ^ 2 *
             ((Real.log (p : ℝ) / (p : ℝ)) * (1 / (Real.log (p : ℝ) / L * (4 - Real.log (p : ℝ) / L)) * ((41 : ℝ) / 60)))) := by
            field_simp [hppos.ne', hLpos.ne', hlogp_ne, h4my_ne]
        _ = (9999 : ℝ) / 10000 * c3 * (N : ℝ) * L ^ 2 *
            ((Real.log (p : ℝ) / (p : ℝ)) * (1 / (Real.log (p : ℝ) / L * (4 - Real.log (p : ℝ) / L)) * ((41 : ℝ) / 60))) := by
            rw [htot_cancel, one_mul]
    have hrew_err : (1 / ((T.a j).totient : ℝ)) *
        (((9999 : ℝ) / 10000 * ((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * (4 - Real.log (p : ℝ) / L) * L)) *
         (2 * C_Tp * L ^ 3 * (1 + Real.log L))) ≤
        ((2 * C_Tp) / c1) * (N : ℝ) * L ^ 2 * (1 + Real.log L) * (1 / (p : ℝ)) := by
      have heq : (1 / ((T.a j).totient : ℝ)) *
          (((9999 : ℝ) / 10000 * ((T.a j : ℝ) * (N : ℝ)) / ((p : ℝ) * (4 - Real.log (p : ℝ) / L) * L)) *
           (2 * C_Tp * L ^ 3 * (1 + Real.log L))) =
          ((9999 : ℝ) / 10000 / (4 - Real.log (p : ℝ) / L)) *
            (((1 / ((T.a j).totient : ℝ)) * (T.a j : ℝ)) * (2 * C_Tp * (N : ℝ) * L ^ 2 * (1 + Real.log L) * (1 / (p : ℝ)))) := by
        field_simp [hppos.ne', hLpos.ne', (show 4 - Real.log (p : ℝ) / L ≠ 0 by linarith)]
      rw [heq, htot_c1]
      have hfac : (9999 : ℝ) / 10000 / (4 - Real.log (p : ℝ) / L) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hpos_r : 0 ≤ (1 / c1) * (2 * C_Tp * (N : ℝ) * L ^ 2 * (1 + Real.log L) * (1 / (p : ℝ))) := by positivity
      have hle := mul_le_mul_of_nonneg_right hfac hpos_r
      exact hle.trans_eq (by ring)
    rw [mul_sub, mul_sub] at hmul_tot
    linarith
  -- Now evaluate sum_{n in Ioc Y1 (R-1)} gp n * φ1(log n / L) and sum_{n in Ioc R (R*R)} gp n * φ2(log n / L)
  have hsum1_eq : ∑ p ∈ P1, gp p * φ1 (Real.log (p : ℝ) / L) =
      ∑ n ∈ Ioc Y1 (R - 1), gp n * φ1 (Real.log (n : ℝ) / L) := by
    dsimp [P1]; rw [sum_filter]; apply sum_congr rfl; intro n _; dsimp [gp]; split_ifs <;> simp
  have hsum2_eq : ∑ p ∈ P2, gp p * φ2 (Real.log (p : ℝ) / L) =
      ∑ n ∈ Ioc R (R * R), gp n * φ2 (Real.log (n : ℝ) / L) := by
    dsimp [P2]; rw [sum_filter]; apply sum_congr rfl; intro n _; dsimp [gp]; split_ifs <;> simp
  -- SBP for Ioc Y1 (R - 1) with φ1
  let xA1 : ℝ := Real.log ((Y1 + 1 : ℕ) : ℝ) / L
  let xB1 : ℝ := Real.log ((R - 1 : ℕ) : ℝ) / L
  have hxA1_le : xA1 ≤ (1 : ℝ) / 125 := by
    have hY11 : Y1 + 1 = ⌊(R : ℝ) ^ ((1 : ℝ) / 125)⌋₊ := by dsimp [Y1]; omega
    have h1 : ((Y1 + 1 : ℕ) : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 125) := hY11 ▸ Nat.floor_le (by positivity)
    have h2 : Real.log ((Y1 + 1 : ℕ) : ℝ) ≤ (1 / 125 : ℝ) * L := by
      rw [← Real.log_rpow hRpos]; exact Real.log_le_log (by positivity) h1
    dsimp [xA1]; rw [div_le_iff₀ hLpos]; linarith
  have hxA1_ge : (1 : ℝ) / 200 ≤ xA1 := by
    have hY11 : Y1 + 1 = ⌊(R : ℝ) ^ ((1 : ℝ) / 125)⌋₊ := by dsimp [Y1]; omega
    have h1 : (R : ℝ) ^ ((1 : ℝ) / 200) ≤ ((Y1 + 1 : ℕ) : ℝ) := hY11 ▸ hR200_le
    have h2 : (1 / 200 : ℝ) * L ≤ Real.log ((Y1 + 1 : ℕ) : ℝ) := by
      rw [← Real.log_rpow hRpos]; exact Real.log_le_log (Real.rpow_pos_of_pos hRpos _) h1
    dsimp [xA1]; rw [le_div_iff₀ hLpos]; linarith
  have hxB1_le : xB1 ≤ 1 := (div_le_one hLpos).mpr (Real.log_le_log (by exact_mod_cast (by omega : 0 < R - 1)) (by exact_mod_cast (by omega : R - 1 ≤ R)))
  have h1mxB1 : 1 - xB1 ≤ 1 / L := by
    have h1 : Real.log (R : ℝ) - Real.log ((R - 1 : ℕ) : ℝ) ≤ 1 :=
      (log_sub_log_pred_le hR3).trans ((div_le_one hRpos).mpr (by exact_mod_cast (by omega : 2 ≤ R)))
    have heq : 1 - xB1 = (Real.log (R : ℝ) - Real.log ((R - 1 : ℕ) : ℝ)) / L := by
      dsimp [xB1, L]; rw [sub_div, div_self hLpos.ne']
    rw [heq]; exact div_le_div_of_nonneg_right h1 hLpos.le
  -- Notice φ1(y) = (1 / (4 - y)) * (11/2 * y - 29/3 * y^2 + 25/4 * y^3 - 7/5 * y^4) is smooth on [0, 1]!
  let Q1 : ℝ → ℝ := fun y => (11 / 2 : ℝ) * y - (29 / 3 : ℝ) * y ^ 2 + (25 / 4 : ℝ) * y ^ 3 - (7 / 5 : ℝ) * y ^ 4
  let Q1' : ℝ → ℝ := fun y => (11 / 2 : ℝ) - (58 / 3 : ℝ) * y + (75 / 4 : ℝ) * y ^ 2 - (28 / 5 : ℝ) * y ^ 3
  let φ1_alt : ℝ → ℝ := fun y => Q1 y / (4 - y)
  let φ1'_alt : ℝ → ℝ := fun y => (Q1' y * (4 - y) + Q1 y) / (4 - y) ^ 2
  have hφ1_eq : ∀ y : ℝ, y ≠ 0 → φ1 y = φ1_alt y := by
    intro y hy; dsimp [φ1, φ1_alt, Q1, V12_ggpy]; field_simp [hy]
  have hI1_lb : L * ((1 : ℝ) / 4 * ((128178583868 : ℝ) / 1220703125 - (5464 : ℝ) / 15 * Real.log (499 / 375))) -
      (1000 * C_M + 1000) ≤ ∑ n ∈ Ioc Y1 (R - 1), gp n * φ1 (Real.log (n : ℝ) / L) := by
    have hcongr : ∑ n ∈ Ioc Y1 (R - 1), gp n * φ1 (Real.log (n : ℝ) / L) =
        ∑ n ∈ Ioc Y1 (R - 1), gp n * φ1_alt (Real.log (n : ℝ) / L) := by
      apply sum_congr rfl; intro n hn
      have hn2 : 2 ≤ n := by have := (mem_Ioc.mp hn).1; omega
      have hyn : Real.log (n : ℝ) / L ≠ 0 := (div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) hLpos).ne'
      rw [hφ1_eq _ hyn]
    rw [hcongr]
    have hsbp := sum_by_parts_log_pow gp 1 (by decide) 1 C_M (by norm_num) hC_M.le hgp_sbp Y1 (R - 1) hY1_lt_R1 L hL1
      φ1_alt φ1'_alt 10 30 (by norm_num) (by norm_num)
      (fun x hx => by
        have h0 : 0 ≤ x := (le_trans (by norm_num) hxA1_ge).trans hx.1
        have h1 : x ≤ 1 := hx.2.trans hxB1_le
        have h4x : 4 - x ≠ 0 := by linarith
        have hQ : HasDerivAt Q1 (Q1' x) x := by
          have hd := ((((hasDerivAt_id' x).const_mul (11 / 2 : ℝ)).sub
            ((hasDerivAt_pow 2 x).const_mul (29 / 3 : ℝ))).add
            ((hasDerivAt_pow 3 x).const_mul (25 / 4 : ℝ))).sub
            ((hasDerivAt_pow 4 x).const_mul (7 / 5 : ℝ))
          refine hd.congr_deriv ?_; dsimp [Q1']; ring
        have hd := hQ.div ((hasDerivAt_id' x).const_sub (4 : ℝ)) h4x
        refine hd.congr_deriv ?_; dsimp [φ1'_alt]; ring)
      (by
        intro x hx
        have h1 : x ≤ 1 := hx.2.trans hxB1_le
        have hne : (4 - x) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
        have hnum : ContinuousAt (fun t : ℝ => Q1' t * (4 - t) + Q1 t) x :=
          (by fun_prop : Continuous fun t : ℝ => Q1' t * (4 - t) + Q1 t).continuousAt
        have hden : ContinuousAt (fun t : ℝ => (4 - t) ^ 2) x :=
          (by fun_prop : Continuous fun t : ℝ => (4 - t) ^ 2).continuousAt
        exact (hnum.div hden hne).continuousWithinAt)
      (fun x hx => by
        have h0 : 0 ≤ x := (le_trans (by norm_num) hxA1_ge).trans hx.1
        have h1 : x ≤ 1 := hx.2.trans hxB1_le
        have h4x : (3 : ℝ) ≤ 4 - x := by linarith
        dsimp [φ1_alt, Q1]
        have hx2 : x ^ 2 ≤ 1 := by nlinarith only [h0, h1]
        have hx3 : x ^ 3 ≤ 1 := by nlinarith only [h0, h1, hx2]
        have hx4 : x ^ 4 ≤ 1 := by nlinarith only [h0, h1, hx3]
        have hx2_nn : 0 ≤ x ^ 2 := sq_nonneg x
        have hx3_nn : 0 ≤ x ^ 3 := pow_nonneg h0 3
        have hx4_nn : 0 ≤ x ^ 4 := pow_nonneg h0 4
        rw [abs_div, abs_of_pos (by linarith only [h4x] : 0 < 4 - x), div_le_iff₀ (by linarith only [h4x])]
        rw [abs_le]; constructor <;> linarith only [h0, h1, hx2, hx3, hx4, hx2_nn, hx3_nn, hx4_nn, h4x])
      (fun x hx => by
        have h0 : 0 ≤ x := (le_trans (by norm_num) hxA1_ge).trans hx.1
        have h1 : x ≤ 1 := hx.2.trans hxB1_le
        have hx2 : x ^ 2 ≤ 1 := by nlinarith only [h0, h1]
        have hx3 : x ^ 3 ≤ 1 := by nlinarith only [h0, h1, hx2]
        have hx4 : x ^ 4 ≤ 1 := by nlinarith only [h0, h1, hx3]
        have hx2_nn : 0 ≤ x ^ 2 := sq_nonneg x
        have hx3_nn : 0 ≤ x ^ 3 := pow_nonneg h0 3
        have hx4_nn : 0 ≤ x ^ 4 := pow_nonneg h0 4
        dsimp [φ1'_alt]
        rw [abs_div, abs_of_pos (pow_pos (by linarith only [h1] : 0 < 4 - x) 2), div_le_iff₀ (pow_pos (by linarith only [h1]) 2)]
        have hQ1 : |Q1 x| ≤ 30 := by
          dsimp [Q1]; rw [abs_le]; constructor <;> linarith only [h0, h1, hx2, hx3, hx4, hx2_nn, hx3_nn, hx4_nn]
        have hQ1' : |Q1' x| ≤ 45 := by
          dsimp [Q1']; rw [abs_le]; constructor <;> linarith only [h0, h1, hx2, hx3, hx2_nn, hx3_nn]
        have h4x_le : 4 - x ≤ 4 := by linarith only [h0]
        have h4x_ge : 9 ≤ (4 - x) ^ 2 := by nlinarith only [h1]
        have hterm : |Q1' x * (4 - x)| ≤ 45 * 4 := by
          rw [abs_mul, abs_of_pos (by linarith only [h1] : 0 < 4 - x)]
          exact mul_le_mul hQ1' h4x_le (by linarith only [h1]) (by norm_num)
        have hnum : |Q1' x * (4 - x) + Q1 x| ≤ 45 * 4 + 30 :=
          (abs_add_le _ _).trans (add_le_add hterm hQ1)
        linarith only [hnum, h4x_ge])
    simp only [Nat.sub_self, pow_zero, mul_one, one_mul, Nat.factorial, Nat.cast_one, div_one, pow_one,
      show Y1 ≠ 0 by omega, ↓reduceIte] at hsbp
    have hcont : ContinuousOn φ1_alt (Set.Icc (0 : ℝ) 1) := by
      intro x hx
      exact ((Continuous.continuousAt (by fun_prop : Continuous Q1)).div
        (Continuous.continuousAt (by fun_prop : Continuous fun t : ℝ => 4 - t)) (by linarith [hx.2])).continuousWithinAt
    have hnn_alt : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ1_alt x := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; dsimp [φ1_alt, Q1]; norm_num
      · rw [← hφ1_eq x hx0]
        exact mul_nonneg (div_nonneg (by norm_num) (mul_nonneg hx.1 (by linarith [hx.2]))) (hV12_nn x hx.1 hx.2)
    have hint_ge : (∫ x in ((1 : ℝ) / 125)..1, φ1_alt x) - 10 / L ≤ ∫ x in xA1..xB1, φ1_alt x := by
      have h125_le_xB1 : (1 : ℝ) / 125 ≤ xB1 := by
        have h1 : (1 : ℝ) / 125 ≤ 1 - 1 / L := by
          have hL4 : (4 : ℝ) ≤ L := by
            have he4 : Real.exp 4 < (100 : ℝ) := by
              have h1 := lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)
              have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
              have h2 : (Real.exp 1) ^ 2 < 9 := by nlinarith only [h1, Real.exp_pos 1]
              have h4' : (Real.exp 1) ^ 4 = ((Real.exp 1) ^ 2) ^ 2 := by ring
              rw [h4, h4']; nlinarith only [h2, sq_nonneg (Real.exp 1)]
            have : Real.exp 4 ≤ (R : ℝ) := le_trans he4.le (by exact_mod_cast hR100)
            calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
              _ ≤ Real.log (R : ℝ) := Real.log_le_log (Real.exp_pos 4) this
          rw [le_sub_iff_add_le]; have : 1 / L ≤ 1 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL4; linarith
        linarith
      have hI_a := intervalIntegral.integral_add_adjacent_intervals
        ((hcont.mono (Set.Icc_subset_Icc (by linarith only [hxA1_ge]) (by norm_num))).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hxA1_le)
        ((hcont.mono (Set.Icc_subset_Icc (by norm_num) hxB1_le)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) h125_le_xB1)
      have hI_b := intervalIntegral.integral_add_adjacent_intervals
        ((hcont.mono (Set.Icc_subset_Icc (by norm_num) hxB1_le)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) h125_le_xB1)
        ((hcont.mono (Set.Icc_subset_Icc (by linarith only [h125_le_xB1]) le_rfl)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hxB1_le)
      have hnonneg_left : 0 ≤ ∫ x in xA1..((1 : ℝ) / 125), φ1_alt x :=
        intervalIntegral.integral_nonneg hxA1_le fun x hx => hnn_alt x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have htail_right : |∫ x in xB1..1, φ1_alt x| ≤ 10 / L := by
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := xB1) (b := 1) (f := φ1_alt) (C := 10) fun x hx => by
          rw [Set.uIoc_of_le hxB1_le] at hx
          have h0 : 0 ≤ x := by linarith [hx.1]
          have h1 : x ≤ 1 := hx.2
          have hx2 : x ^ 2 ≤ 1 := by nlinarith only [h0, h1]
          have hx3 : x ^ 3 ≤ 1 := by nlinarith only [h0, h1, hx2]
          have hx4 : x ^ 4 ≤ 1 := by nlinarith only [h0, h1, hx3]
          have hx2_nn : 0 ≤ x ^ 2 := sq_nonneg x
          have hx3_nn : 0 ≤ x ^ 3 := pow_nonneg h0 3
          have hx4_nn : 0 ≤ x ^ 4 := pow_nonneg h0 4
          rw [Real.norm_eq_abs]; dsimp [φ1_alt, Q1]
          rw [abs_div, abs_of_pos (by linarith only [h1] : 0 < 4 - x), div_le_iff₀ (by linarith only [h1]), abs_le]
          constructor <;> linarith only [h0, h1, hx2, hx3, hx4, hx2_nn, hx3_nn, hx4_nn]
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxB1_le)] at hbd
        exact hbd.trans ((mul_le_mul_of_nonneg_left h1mxB1 (by norm_num : (0 : ℝ) ≤ 10)).trans_eq (by ring))
      have htail_ub := (abs_le.mp htail_right).2
      linarith
    have hint_J12 : ∫ x in ((1 : ℝ) / 125)..1, φ1_alt x =
        (1 : ℝ) / 4 * ((128178583868 : ℝ) / 1220703125 - (5464 : ℝ) / 15 * Real.log (499 / 375)) := by
      rw [← ggpy_J12_eq, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      have h4x : 4 - x ≠ 0 := by linarith [hx.2]
      dsimp [φ1_alt, Q1]; field_simp [hx0, h4x]
    have hlb : L * (∫ x in xA1..xB1, φ1_alt x) -
        (2 * C_M * (10 + 30 * (xB1 - xA1)) + L * (2 * 30 / L ^ 2 + 10 / ((Y1 : ℝ) * L))) ≤
        ∑ n ∈ Ioc Y1 (R - 1), gp n * φ1_alt (Real.log (n : ℝ) / L) := by
      have h0 := (abs_le.mp hsbp).1
      change -(2 * C_M * (10 + 30 * (xB1 - xA1)) + L * (2 * 30 / L ^ 2 + 10 / ((Y1 : ℝ) * L))) ≤
        (∑ n ∈ Ioc Y1 (R - 1), gp n * φ1_alt (Real.log (n : ℝ) / L)) - L * (∫ x in xA1..xB1, φ1_alt x) at h0
      linarith only [h0]
    have hY1r : (1 : ℝ) ≤ Y1 := by exact_mod_cast (by omega : 1 ≤ Y1)
    have h1_err : 2 * C_M * (10 + 30 * (xB1 - xA1)) + L * (2 * 30 / L ^ 2 + 10 / ((Y1 : ℝ) * L)) ≤ 1000 * C_M + 100 := by
      have ht1 : L * (2 * 30 / L ^ 2) ≤ 60 := by
        have heq : L * (2 * 30 / L ^ 2) = 60 / L := by field_simp [hLpos.ne']; ring
        rw [heq]; exact div_le_self (by norm_num) hL1
      have ht2 : L * (10 / ((Y1 : ℝ) * L)) ≤ 10 := by
        have heq : L * (10 / ((Y1 : ℝ) * L)) = 10 / (Y1 : ℝ) := by field_simp [hLpos.ne', (show (Y1 : ℝ) ≠ 0 by linarith)]
        rw [heq]; exact div_le_self (by norm_num) hY1r
      have hsp : L * (2 * 30 / L ^ 2 + 10 / ((Y1 : ℝ) * L)) = L * (2 * 30 / L ^ 2) + L * (10 / ((Y1 : ℝ) * L)) := by ring
      have hxb_a : xB1 - xA1 ≤ 1 := by linarith
      nlinarith only [ht1, ht2, hsp, hxb_a, hC_M]
    have hL10 : L * (10 / L) = 10 := by field_simp [hLpos.ne']
    have hmul_int := mul_le_mul_of_nonneg_left hint_ge hLpos.le
    rw [mul_sub, hint_J12, hL10] at hmul_int
    linarith only [hmul_int, hlb, h1_err, hC_M]
  -- SBP for Ioc R (R * R) with φ2
  let xA2 : ℝ := Real.log ((R + 1 : ℕ) : ℝ) / L
  let xB2 : ℝ := Real.log ((R * R : ℕ) : ℝ) / L
  have hxB2_eq : xB2 = 2 := by
    dsimp [xB2]; rw [Nat.cast_mul, Real.log_mul hRpos.ne' hRpos.ne']
    change (L + L) / L = 2; field_simp [hLpos.ne']; ring
  have hxA2_ge : 1 ≤ xA2 := (one_le_div hLpos).mpr (Real.log_le_log hRpos (by exact_mod_cast (by omega : R ≤ R + 1)))
  have hxA2_gap : xA2 - 1 ≤ 1 / L := by
    have h1 : Real.log ((R + 1 : ℕ) : ℝ) - L ≤ 1 :=
      (log_succ_sub_log_le (by omega)).trans ((div_le_one hRpos).mpr (by exact_mod_cast (by omega : 1 ≤ R)))
    have heq : xA2 - 1 = (Real.log ((R + 1 : ℕ) : ℝ) - L) / L := by dsimp [xA2, L]; rw [sub_div, div_self hLpos.ne']
    rw [heq]; exact div_le_div_of_nonneg_right h1 hLpos.le
  have hI2_lb : L * ((1 : ℝ) / 4 * ((41 : ℝ) / 60 * Real.log 3)) - (1000 * C_M + 1000) ≤
      ∑ n ∈ Ioc R (R * R), gp n * φ2 (Real.log (n : ℝ) / L) := by
    let φ2' : ℝ → ℝ := fun y => ((41 : ℝ) / 60) * ((2 * y - 4) / (y * (4 - y)) ^ 2)
    have hsbp := sum_by_parts_log_pow gp 1 (by decide) 1 C_M (by norm_num) hC_M.le hgp_sbp R (R * R) (by nlinarith only [hR100]) L hL1
      φ2 φ2' 1 2 (by norm_num) (by norm_num)
      (fun x hx => by
        have h1 : 1 ≤ x := hxA2_ge.trans hx.1
        have h2 : x ≤ 2 := hxB2_eq ▸ hx.2
        have hne : x * (4 - x) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
        have hden : HasDerivAt (fun t : ℝ => t * (4 - t)) (4 - 2 * x) x := by
          have hd := (hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub (4 : ℝ))
          refine hd.congr_deriv ?_; ring
        have hinv := (hasDerivAt_const x (1 : ℝ)).div hden hne
        have hd := hinv.mul_const ((41 : ℝ) / 60)
        refine hd.congr_deriv ?_; dsimp [φ2']; field_simp [hne]; ring)
      (by
        intro x hx
        have h1 : 1 ≤ x := hxA2_ge.trans hx.1
        have h2 : x ≤ 2 := hxB2_eq ▸ hx.2
        have hne : (x * (4 - x)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (by linarith) (by linarith))
        exact (continuousAt_const.mul ((Continuous.continuousAt (by fun_prop : Continuous fun t : ℝ => 2 * t - 4)).div
          (Continuous.continuousAt (by fun_prop : Continuous fun t : ℝ => (t * (4 - t)) ^ 2)) hne)).continuousWithinAt)
      (fun x hx => by
        have h1 : 1 ≤ x := hxA2_ge.trans hx.1
        have h2 : x ≤ 2 := hxB2_eq ▸ hx.2
        dsimp [φ2]
        have hden : (3 : ℝ) ≤ x * (4 - x) := by nlinarith only [h1, h2]
        rw [abs_of_nonneg (by positivity), one_div_mul_eq_div, div_le_one (by linarith only [hden])]; linarith only [hden])
      (fun x hx => by
        have h1 : 1 ≤ x := hxA2_ge.trans hx.1
        have h2 : x ≤ 2 := hxB2_eq ▸ hx.2
        dsimp [φ2']
        have hden : (3 : ℝ) ≤ x * (4 - x) := by nlinarith only [h1, h2]
        have hden2 : (9 : ℝ) ≤ (x * (4 - x)) ^ 2 := by nlinarith only [hden]
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 41 / 60), abs_div, abs_of_pos (by linarith only [hden2] : 0 < (x * (4 - x)) ^ 2)]
        have hnum : |2 * x - 4| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [h1, h2]
        have hdiv : |2 * x - 4| / (x * (4 - x)) ^ 2 ≤ 2 / 9 := div_le_div₀ (by norm_num) hnum (by norm_num) hden2
        have hmul := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 41 / 60)
        linarith only [hmul])
    simp only [Nat.sub_self, pow_zero, mul_one, one_mul, Nat.factorial, Nat.cast_one, div_one, pow_one,
      show R ≠ 0 by omega, ↓reduceIte] at hsbp
    have hcont : ContinuousOn φ2 (Set.Icc (1 : ℝ) 2) := by
      intro x hx
      have hne : x * (4 - x) ≠ 0 := mul_ne_zero (by linarith [hx.1]) (by linarith [hx.2])
      exact ((continuousAt_const.div (continuousAt_id.mul (continuousAt_const.sub continuousAt_id)) hne).mul continuousAt_const).continuousWithinAt
    have hxA2_le2 : xA2 ≤ 2 := by
      have : Real.log ((R + 1 : ℕ) : ℝ) ≤ Real.log ((R * R : ℕ) : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast (by nlinarith only [hR100] : R + 1 ≤ R * R))
      have : xA2 ≤ xB2 := div_le_div_of_nonneg_right this hLpos.le
      linarith
    have hint_gap : |(∫ x in xA2..2, φ2 x) - (∫ x in (1 : ℝ)..2, φ2 x)| ≤ 1 / L := by
      have hI := intervalIntegral.integral_add_adjacent_intervals
        ((hcont.mono (Set.Icc_subset_Icc le_rfl hxA2_le2)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hxA2_ge)
        ((hcont.mono (Set.Icc_subset_Icc hxA2_ge le_rfl)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hxA2_le2)
      have heq : (∫ x in xA2..2, φ2 x) - (∫ x in (1 : ℝ)..2, φ2 x) = -(∫ x in (1 : ℝ)..xA2, φ2 x) := by linarith
      rw [heq, abs_neg]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := xA2) (f := φ2) (C := 1) fun x hx => by
        rw [Set.uIoc_of_le hxA2_ge] at hx
        have h1 : 1 ≤ x := hx.1.le
        have h2 : x ≤ 2 := hx.2.trans hxA2_le2
        rw [Real.norm_eq_abs]; dsimp [φ2]
        have hden : (3 : ℝ) ≤ x * (4 - x) := by nlinarith only [h1, h2]
        rw [abs_of_nonneg (by positivity), one_div_mul_eq_div, div_le_one (by linarith only [hden])]; linarith only [hden]
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxA2_ge)] at hbd
      exact hbd.trans (by linarith only [hxA2_gap])
    have hint_J3 : ∫ x in (1 : ℝ)..2, φ2 x = (1 : ℝ) / 4 * ((41 : ℝ) / 60 * Real.log 3) := by
      rw [← ggpy_J3_eq, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have hne : x * (4 - x) ≠ 0 := mul_ne_zero (by linarith [hx.1]) (by linarith [hx.2])
      dsimp [φ2]; field_simp [hne]
    have hlb : L * (∫ x in xA2..2, φ2 x) -
        (2 * C_M * (1 + 2 * (xB2 - xA2)) + L * (2 * 2 / L ^ 2 + 1 / ((R : ℝ) * L))) ≤
        ∑ n ∈ Ioc R (R * R), gp n * φ2 (Real.log (n : ℝ) / L) := by
      have h0 := (abs_le.mp hsbp).1
      have hxB2_eq' : Real.log ((R * R : ℕ) : ℝ) / L = 2 := hxB2_eq
      change -(2 * C_M * (1 + 2 * (xB2 - xA2)) + L * (2 * 2 / L ^ 2 + 1 / ((R : ℝ) * L))) ≤
        (∑ n ∈ Ioc R (R * R), gp n * φ2 (Real.log (n : ℝ) / L)) -
          L * (∫ x in xA2..(Real.log ((R * R : ℕ) : ℝ) / L), φ2 x) at h0
      rw [hxB2_eq'] at h0
      linarith only [h0]
    have hgl := (abs_le.mp hint_gap).1
    have hR1r : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
    have h2_err : 2 * C_M * (1 + 2 * (xB2 - xA2)) + L * (2 * 2 / L ^ 2 + 1 / ((R : ℝ) * L)) ≤ 1000 * C_M + 100 := by
      have ht1 : L * (2 * 2 / L ^ 2) ≤ 4 := by
        have heq : L * (2 * 2 / L ^ 2) = 4 / L := by field_simp [hLpos.ne']; ring
        rw [heq]; exact div_le_self (by norm_num) hL1
      have ht2 : L * (1 / ((R : ℝ) * L)) ≤ 1 := by
        have heq : L * (1 / ((R : ℝ) * L)) = 1 / (R : ℝ) := by field_simp [hLpos.ne', hRpos.ne']
        rw [heq]; exact div_le_self (by norm_num) hR1r
      have hsp : L * (2 * 2 / L ^ 2 + 1 / ((R : ℝ) * L)) = L * (2 * 2 / L ^ 2) + L * (1 / ((R : ℝ) * L)) := by ring
      have hxb_a : xB2 - xA2 ≤ 1 := by linarith
      nlinarith only [ht1, ht2, hsp, hxb_a, hC_M]
    have hL1d : L * (1 / L) = 1 := by field_simp [hLpos.ne']
    have hgl_mul := mul_le_mul_of_nonneg_left hgl hLpos.le
    rw [mul_neg, hL1d, mul_sub, hint_J3] at hgl_mul
    linarith only [hlb, hgl_mul, h2_err, hC_M]
  -- Combine P1 + P2 sums and drop
  have hsum_P1 := sum_le_sum hP1_pt
  have hsum_P2 := sum_le_sum hP2_pt
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsum_P1 hsum_P2
  rw [hsum1_eq] at hsum_P1
  rw [hsum2_eq] at hsum_P2
  have hcomb_sum : (9999 : ℝ) / 10000 * c3 * (N : ℝ) * L ^ 2 *
      ((∑ n ∈ Ioc Y1 (R - 1), gp n * φ1 (Real.log (n : ℝ) / L)) +
       (∑ n ∈ Ioc R (R * R), gp n * φ2 (Real.log (n : ℝ) / L))) -
      ((2 * C_Tp) / c1) * (N : ℝ) * L ^ 2 * (1 + Real.log L) * (∑ p ∈ P1 ∪ P2, (1 : ℝ) / (p : ℝ)) ≤
      (1 / ((T.a j).totient : ℝ)) *
        ((∑ p ∈ P1, (piFlat (T.a j) N p : ℝ) * TpWeight T.A0 R p) +
         (∑ p ∈ P2, (piFlat (T.a j) N p : ℝ) * TpWeight T.A0 R p)) := by
    rw [sum_union hP12_disj, mul_add]
    linarith only [hsum_P1, hsum_P2]
  have hmain_add : L * ((1 : ℝ) / 4 * (((128178583868 : ℝ) / 1220703125 - (5464 : ℝ) / 15 * Real.log (499 / 375)) +
      (41 : ℝ) / 60 * Real.log 3)) - (2000 * C_M + 2000) ≤
      (∑ n ∈ Ioc Y1 (R - 1), gp n * φ1 (Real.log (n : ℝ) / L)) +
      (∑ n ∈ Ioc R (R * R), gp n * φ2 (Real.log (n : ℝ) / L)) := by linarith only [hI1_lb, hI2_lb]
  have hmul_main := mul_le_mul_of_nonneg_left hmain_add (show 0 ≤ (9999 : ℝ) / 10000 * c3 * (N : ℝ) * L ^ 2 by positivity)
  have herr_inv : ((2 * C_Tp) / c1) * (N : ℝ) * L ^ 2 * (1 + Real.log L) * (∑ p ∈ P1 ∪ P2, (1 : ℝ) / (p : ℝ)) ≤
      ((800 * C_Tp * (2 + C_M)) / c1) * (N : ℝ) * L ^ 2 * (1 + Real.log L) := by
    have := mul_le_mul_of_nonneg_left hsum_inv_p (show 0 ≤ ((2 * C_Tp) / c1) * (N : ℝ) * L ^ 2 * (1 + Real.log L) by positivity)
    exact this.trans_eq (by ring)
  have herr_sbp : (9999 : ℝ) / 10000 * c3 * (N : ℝ) * L ^ 2 * (2000 * C_M + 2000) ≤
      (c3 * (20000 * C_M + 20000)) * (N : ℝ) * L ^ 2 * (1 + Real.log L) := by
    have h1ll : 1 ≤ 1 + Real.log L := by linarith only [hll_nn]
    have h1 : (9999 : ℝ) / 10000 * c3 * (N : ℝ) * L ^ 2 * (2000 * C_M + 2000) ≤
        (c3 * (20000 * C_M + 20000)) * (N : ℝ) * L ^ 2 := by
      have hNL2 : 0 ≤ c3 * (N : ℝ) * L ^ 2 := by positivity
      nlinarith only [hNL2, hC_M]
    have h2 : (c3 * (20000 * C_M + 20000)) * (N : ℝ) * L ^ 2 ≤
        (c3 * (20000 * C_M + 20000)) * (N : ℝ) * L ^ 2 * (1 + Real.log L) :=
      le_mul_of_one_le_right (by positivity) h1ll
    linarith only [h1, h2]
  have hK_ineq : (((800 * C_Tp * (2 + C_M)) / c1) + c3 * (20000 * C_M + 20000)) * (N : ℝ) * L ^ 2 * (1 + Real.log L) ≤
      K_tot * (N : ℝ) * L ^ 2 * (1 + Real.log L) := by
    have hcoef : ((800 * C_Tp * (2 + C_M)) / c1) + c3 * (20000 * C_M + 20000) ≤ K_tot := by
      have h1 : (800 * C_Tp * (2 + C_M)) / c1 ≤ (2000 * C_Tp * (2 + C_M)) / c1 :=
        div_le_div_of_nonneg_right (by nlinarith only [hC_Tp, hC_M]) hc1_pos.le
      dsimp [K_tot]; linarith only [h1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hNpos.le) (sq_nonneg L)) (by linarith only [hll_nn])
  have heq_main : (9999 : ℝ) / 10000 * c3 * (N : ℝ) * L ^ 2 *
      (L * ((1 : ℝ) / 4 * (((128178583868 : ℝ) / 1220703125 - (5464 : ℝ) / 15 * Real.log (499 / 375)) +
        (41 : ℝ) / 60 * Real.log 3))) =
      (9999 : ℝ) / 10000 * c3 * (N : ℝ) * L ^ 3 * ((1 : ℝ) / 4) *
        (((128178583868 : ℝ) / 1220703125 - (5464 : ℝ) / 15 * Real.log (499 / 375)) + (41 : ℝ) / 60 * Real.log 3) := by ring
  linarith only [hdrop, hcomb_sum, hmul_main, herr_inv, herr_sbp, hK_ineq, heq_main]

end HypATriple

/-! ### 17g. Final theorem `ggpy_H2 : OMA.R_oeis_a282175_R1_H3_R1.H2` -/

set_option maxHeartbeats 2400000 in
theorem ggpy_H3 : OMA.R_oeis_a282175_R1_H3_R1.H3 := by
  intro hBV hH2 a b hpos hpf hcop h23 hdet C
  let T : HypATriple := ⟨a, b, hpos, hpf, hcop, h23, hdet⟩
  obtain ⟨C0_red, hC0_red, hS0_red⟩ := T.S0_reduction hH2
  obtain ⟨C0_main, hC0_main, hS0_main⟩ := S0_main_asymp hH2 T.A0_pos T.six_dvd_A0
  obtain ⟨CR0, hCR0, N00, K0_red, hK0_red, hS1_red0⟩ := T.S1_reduction hBV hH2 0
  obtain ⟨CR1, hCR1, N01, K1_red, hK1_red, hS1_red1⟩ := T.S1_reduction hBV hH2 1
  obtain ⟨CR2, hCR2, N02, K2_red, hK2_red, hS1_red2⟩ := T.S1_reduction hBV hH2 2
  let C_R : ℝ := max (max CR0 (max CR1 CR2)) 1
  have hCR_pos : 0 < C_R := by positivity
  obtain ⟨N10, K0_main, hK0_main, hS1_main0⟩ := T.S1_main_lower_asymp hH2 0 C_R hCR_pos
  obtain ⟨N11, K1_main, hK1_main, hS1_main1⟩ := T.S1_main_lower_asymp hH2 1 C_R hCR_pos
  obtain ⟨N12, K2_main, hK2_main, hS1_main2⟩ := T.S1_main_lower_asymp hH2 2 C_R hCR_pos
  obtain ⟨_, hc3_lb, _⟩ := h2_pack_of_H2 hH2 T.A0_pos T.six_dvd_A0
  let c3 : ℝ := c3OfH2 hH2 T.A0
  have hc3_pos : 0 < c3 := lt_of_lt_of_le (pow_pos (div_pos (by exact_mod_cast Nat.totient_pos.mpr T.A0_pos) (by exact_mod_cast T.A0_pos)) 3) hc3_lb
  let Amax : ℕ := max (T.a 0) (max (T.a 1) (T.a 2))
  have hAmax_pos : 1 ≤ Amax := le_trans (T.hpos 0).1 (le_max_left _ _)
  let K_all : ℝ := C0_main + K0_main + K1_main + K2_main + K0_red + K1_red + K2_red + C0_red + 10
  have hK_all_pos : 0 < K_all := by positivity
  -- Choose N sufficiently large that all hypotheses and main > error hold simultaneously
  have hev : ∀ᶠ N : ℕ in atTop,
      let R := ⌊(N : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (N : ℝ)) ^ C_R⌋₊
      let Y := ⌊(N : ℝ) ^ ((1 : ℝ) / 600)⌋₊
      let S := Nat.sqrt N
      max (max (max N00 N01) (max N02 N10)) (max N11 N12) ≤ N ∧
      100 ≤ N ∧ max C T.A0 < Y ∧ 3 ≤ R ∧ Y ≤ S ∧ S * S ≤ N ∧
      (∀ j : Fin 3, ((2 * T.a j * N : ℕ) : ℝ) ^ ((1 : ℝ) / 1000) ≤ (Y : ℝ)) ∧
      (∀ j : Fin 3, (T.a j * (R * R) : ℕ) ≤ S) ∧
      (R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ 15 ≤ (N : ℝ) ∧
      K_all * (1 + Real.log (Real.log (R : ℝ))) < (c3 / 2000) * Real.log (R : ℝ) := by
    have hlog_pow : ∀ (a b : ℝ), 0 < b →
        Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ a / (N : ℝ) ^ b) atTop (𝓝 0) := fun a b hb =>
      ((isLittleO_log_rpow_rpow_atTop a hb).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    have h1 : ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ (15 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 2) < 1 / 2 ^ 15 :=
      (hlog_pow 15 (1 / 2) (by norm_num)).eventually (gt_mem_nhds (by norm_num))
    have h2 : ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ (2 * C_R) > (Amax : ℝ) + 2 := by
      have ht : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (2 * C_R)) atTop atTop :=
        (tendsto_rpow_atTop (by positivity)).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      exact ht.eventually (eventually_gt_atTop _)
    have h3 : ∀ᶠ N : ℕ in atTop, (10 : ℝ) * ((max C T.A0 : ℕ) : ℝ) + (2 * (Amax : ℝ)) ^ ((1 : ℝ) / 1000) + 100 < (N : ℝ) ^ ((1 : ℝ) / 1500) := by
      have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 1500)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
      exact ht.eventually (eventually_gt_atTop _)
    have h4 : ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ C_R / (N : ℝ) ^ ((1 : ℝ) / 20) < 1 / 100 :=
      (hlog_pow C_R (1 / 20) (by norm_num)).eventually (gt_mem_nhds (by norm_num))
    have h5 : ∀ᶠ N : ℕ in atTop, (1 + Real.log (Real.log (N : ℝ))) / Real.log (N : ℝ) < c3 / (10000 * K_all) := by
      have ht1 : Tendsto (fun x : ℝ => (1 + Real.log x) / x) atTop (𝓝 0) := by
        have ha : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
        have hb : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
          simpa [Real.rpow_one] using (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
        simpa [add_div] using ha.add hb
      exact (ht1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually (gt_mem_nhds (by positivity))
    filter_upwards [eventually_ge_atTop (max (max (max (max N00 N01) (max N02 N10)) (max N11 N12)) 1000), h1, h2, h3, h4, h5] with N hN0 h1 h2 h3 h4 h5
    have hN100 : 100 ≤ N := le_trans (by omega) (le_trans (le_max_right _ _) hN0)
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) := one_le_log_of_three_le (by omega)
    let R := ⌊(N : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (N : ℝ)) ^ C_R⌋₊
    let Y := ⌊(N : ℝ) ^ ((1 : ℝ) / 600)⌋₊
    let S := Nat.sqrt N
    have hR0_lb : 100 * (N : ℝ) ^ ((1 : ℝ) / 5) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (N : ℝ)) ^ C_R := by
      have h4' : (Real.log (N : ℝ)) ^ C_R < (1 / 100 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 20) :=
        (div_lt_iff₀ (Real.rpow_pos_of_pos hNpos _)).mp h4
      rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
      have hmul : (N : ℝ) ^ ((1 : ℝ) / 5) * (N : ℝ) ^ ((1 : ℝ) / 20) = (N : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add hNpos]; norm_num
      nlinarith only [h4', hmul, Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 5)]
    have hR_le : (R : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (N : ℝ)) ^ C_R := Nat.floor_le (by positivity)
    have hR_le_N4 : (R : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) :=
      hR_le.trans (div_le_self (by positivity) (Real.one_le_rpow hlogN1 hCR_pos.le))
    have hR3 : 3 ≤ R := by
      have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 5) := Real.one_le_rpow hN1 (by norm_num)
      have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (N : ℝ)) ^ C_R)
      have : (3 : ℝ) ≤ (R : ℝ) := by linarith
      exact_mod_cast this
    have hR_ge_N5 : (N : ℝ) ^ ((1 : ℝ) / 5) ≤ (R : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (N : ℝ)) ^ C_R)
      have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 5) := Real.one_le_rpow hN1 (by norm_num)
      linarith
    have hY_gt : max C T.A0 < Y := by
      have hpow : (N : ℝ) ^ ((1 : ℝ) / 1500) ≤ (N : ℝ) ^ ((1 : ℝ) / 600) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ ((1 : ℝ) / 600))
      have h1 : ((max C T.A0 : ℕ) : ℝ) < (Y : ℝ) := by linarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 2 * (Amax : ℝ) by positivity) ((1 : ℝ) / 1000)]
      exact_mod_cast h1
    have hYS : Y ≤ S := by
      have h1 : (Y : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 600) := Nat.floor_le (by positivity)
      have h2 : (Y : ℝ) ^ 2 ≤ (N : ℝ) := by
        have h12 : (N : ℝ) ^ ((1 : ℝ) / 600) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        calc (Y : ℝ) ^ 2 ≤ ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (h1.trans h12) 2
          _ = (N : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
      have hnat : Y * Y ≤ N := by exact_mod_cast (by simpa [sq] using h2 : ((Y * Y : ℕ) : ℝ) ≤ (N : ℝ))
      exact (Nat.le_sqrt).mpr hnat
    have hY_bv : ∀ j : Fin 3, ((2 * T.a j * N : ℕ) : ℝ) ^ ((1 : ℝ) / 1000) ≤ (Y : ℝ) := by
      intro j
      have haj_le : T.a j ≤ Amax := by
        fin_cases j
        · exact le_max_left _ _
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
      have h1 : ((2 * T.a j * N : ℕ) : ℝ) ^ ((1 : ℝ) / 1000) ≤ (2 * (Amax : ℝ)) ^ ((1 : ℝ) / 1000) * (N : ℝ) ^ ((1 : ℝ) / 1000) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) hNpos.le]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (Nat.mul_le_mul_left 2 haj_le)) (by norm_num)) (by positivity)
      have h2 : (2 * (Amax : ℝ)) ^ ((1 : ℝ) / 1000) * (N : ℝ) ^ ((1 : ℝ) / 1000) + 1 ≤ (N : ℝ) ^ ((1 : ℝ) / 600) := by
        have hmul : (N : ℝ) ^ ((1 : ℝ) / 1500) * (N : ℝ) ^ ((1 : ℝ) / 1000) = (N : ℝ) ^ ((1 : ℝ) / 600) := by
          rw [← Real.rpow_add hNpos]; norm_num
        have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 1000) := Real.one_le_rpow hN1 (by norm_num)
        nlinarith only [h3, hmul, hge1, show (0 : ℝ) ≤ ((max C T.A0 : ℕ) : ℝ) by positivity]
      have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ ((1 : ℝ) / 600))
      linarith
    have hRS : ∀ j : Fin 3, (T.a j * (R * R) : ℕ) ≤ S := by
      intro j
      have haj_le : T.a j ≤ Amax := by
        fin_cases j
        · exact le_max_left _ _
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
      have hsq : ((T.a j * (R * R) : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) := by
        have hR2 : (R : ℝ) ^ 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (N : ℝ)) ^ (2 * C_R) := by
          have h1 := pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le 2
          rw [div_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hNpos.le,
              ← Real.rpow_natCast ((Real.log (N : ℝ)) ^ C_R) 2, ← Real.rpow_mul (by linarith only [hlogN1])] at h1
          rw [show (1 : ℝ) / 4 * ((2 : ℕ) : ℝ) = (1 : ℝ) / 2 by norm_num,
              show C_R * ((2 : ℕ) : ℝ) = 2 * C_R by push_cast; ring] at h1
          exact h1
        have hA2 : ((T.a j : ℝ) / (Real.log (N : ℝ)) ^ (2 * C_R)) ≤ 1 := by
          rw [div_le_one (Real.rpow_pos_of_pos (by linarith) _)]
          have : (T.a j : ℝ) ≤ (Amax : ℝ) := by exact_mod_cast haj_le
          linarith
        have hAJR2 : ((T.a j * (R * R) : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
          have heq : ((T.a j * (R * R) : ℕ) : ℝ) = (T.a j : ℝ) * (R : ℝ) ^ 2 := by push_cast; ring
          rw [heq]
          calc (T.a j : ℝ) * (R : ℝ) ^ 2 ≤ (T.a j : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (N : ℝ)) ^ (2 * C_R)) :=
                mul_le_mul_of_nonneg_left hR2 (Nat.cast_nonneg _)
            _ = ((T.a j : ℝ) / (Real.log (N : ℝ)) ^ (2 * C_R)) * (N : ℝ) ^ ((1 : ℝ) / 2) := by ring
            _ ≤ 1 * (N : ℝ) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right hA2 (by positivity)
            _ = (N : ℝ) ^ ((1 : ℝ) / 2) := one_mul _
        calc ((T.a j * (R * R) : ℕ) : ℝ) ^ 2 ≤ ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hAJR2 2
          _ = (N : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
      have hnat : (T.a j * (R * R)) * (T.a j * (R * R)) ≤ N := by
        exact_mod_cast (by simpa [sq] using hsq : (((T.a j * (R * R)) * (T.a j * (R * R)) : ℕ) : ℝ) ≤ (N : ℝ))
      exact (Nat.le_sqrt).mpr hnat
    have hR2log : (R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ 15 ≤ (N : ℝ) := by
      have hR2 : (R : ℝ) ^ 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
        calc (R : ℝ) ^ 2 ≤ ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le_N4 2
          _ = (N : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
      have hlogR_le : Real.log (R : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < R)) (hR_le_N4.trans (Real.rpow_le_self_of_one_le hN1 (by norm_num)))
      have h1log : (1 + Real.log (R : ℝ)) ^ 15 ≤ (2 : ℝ) ^ 15 * (Real.log (N : ℝ)) ^ (15 : ℝ) := by
        have h1 : 1 + Real.log (R : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith
        have h2 := pow_le_pow_left₀ (by linarith [one_le_log_of_three_le hR3]) h1 15
        rw [mul_pow, ← Real.rpow_natCast (Real.log (N : ℝ)) 15] at h2; simpa using h2
      have h1' : (Real.log (N : ℝ)) ^ (15 : ℝ) < (1 / (2 : ℝ) ^ 15) * (N : ℝ) ^ ((1 : ℝ) / 2) :=
        (div_lt_iff₀ (Real.rpow_pos_of_pos hNpos _)).mp h1
      have hmul : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      calc (R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ 15
          ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * ((2 : ℝ) ^ 15 * (Real.log (N : ℝ)) ^ (15 : ℝ)) :=
            mul_le_mul hR2 h1log (by positivity) (by positivity)
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h215 : (2 : ℝ) ^ 15 * ((1 / (2 : ℝ) ^ 15) * (N : ℝ) ^ ((1 : ℝ) / 2)) = (N : ℝ) ^ ((1 : ℝ) / 2) := by ring
            nlinarith only [h1', h215]
        _ = (N : ℝ) := hmul
    have hK_lt : K_all * (1 + Real.log (Real.log (R : ℝ))) < (c3 / 2000) * Real.log (R : ℝ) := by
      have hlogR_ge : (1 / 5 : ℝ) * Real.log (N : ℝ) ≤ Real.log (R : ℝ) := by
        rw [← Real.log_rpow hNpos]; exact Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hR_ge_N5
      have hlogR_le : Real.log (R : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < R)) (hR_le_N4.trans (Real.rpow_le_self_of_one_le hN1 (by norm_num)))
      have hll_le : Real.log (Real.log (R : ℝ)) ≤ Real.log (Real.log (N : ℝ)) :=
        Real.log_le_log (by linarith [one_le_log_of_three_le hR3]) hlogR_le
      have h5' : 1 + Real.log (Real.log (N : ℝ)) < c3 / (10000 * K_all) * Real.log (N : ℝ) :=
        (div_lt_iff₀ (by linarith)).mp h5
      have h1 : K_all * (1 + Real.log (Real.log (R : ℝ))) < (c3 / 10000) * Real.log (N : ℝ) := by
        have hm := mul_lt_mul_of_pos_left (lt_of_le_of_lt (by linarith : 1 + Real.log (Real.log (R : ℝ)) ≤ 1 + Real.log (Real.log (N : ℝ))) h5') hK_all_pos
        have heq : K_all * (c3 / (10000 * K_all) * Real.log (N : ℝ)) = (c3 / 10000) * Real.log (N : ℝ) := by
          field_simp [hK_all_pos.ne']
        linarith
      nlinarith only [h1, hlogR_ge, hc3_pos]
    exact ⟨le_trans (le_max_left _ _) hN0, hN100, hY_gt, hR3, hYS, Nat.sqrt_le N, hY_bv, hRS, hR2log, hK_lt⟩
  obtain ⟨N, hN_ge, hN100, hY_gt, hR3, hYS, hS2, hY_bv, hRS, hR2log, hK_lt⟩ := hev.exists
  let R := ⌊(N : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (N : ℝ)) ^ C_R⌋₊
  let Y := ⌊(N : ℝ) ^ ((1 : ℝ) / 600)⌋₊
  let S := Nat.sqrt N
  let L := Real.log (R : ℝ)
  have hL1 : 1 ≤ L := one_le_log_of_three_le hR3
  have hLpos : 0 < L := by linarith
  have hll_nn : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) := one_le_log_of_three_le (by omega)
  have hR_ub_gen : ∀ CR' : ℝ, CR' ≤ C_R → (R : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (N : ℝ)) ^ CR' := fun CR' hle =>
    (Nat.floor_le (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_le_rpow_of_exponent_le hlogN1 hle))
  -- S0 upper bound
  have hS0_r := (abs_le.mp (hS0_red R N (by omega))).2
  have hS0_m : ∑ r ∈ Ico 1 R, g3 T.A0 r * (yWeight T.A0 R r) ^ 2 - c3 * L ^ 3 * ((19 : ℝ) / 15) ≤ C0_main * L ^ 2 :=
    (abs_le.mp (hS0_main R hR3)).2
  have hS0_ub : T.S0Sum R N ≤ c3 * (N : ℝ) * L ^ 3 * ((19 : ℝ) / 15) + (C0_main + C0_red) * (N : ℝ) * L ^ 2 * (1 + Real.log L) := by
    have hm : (N : ℝ) * ∑ r ∈ Ico 1 R, g3 T.A0 r * (yWeight T.A0 R r) ^ 2 - c3 * (N : ℝ) * L ^ 3 * ((19 : ℝ) / 15) ≤
        C0_main * (N : ℝ) * L ^ 2 := by
      have h0 := mul_le_mul_of_nonneg_left hS0_m hNpos.le
      rw [mul_sub] at h0
      have h1 : (N : ℝ) * (c3 * L ^ 3 * ((19 : ℝ) / 15)) = c3 * (N : ℝ) * L ^ 3 * ((19 : ℝ) / 15) := by ring
      have h2 : (N : ℝ) * (C0_main * L ^ 2) = C0_main * (N : ℝ) * L ^ 2 := by ring
      linarith only [h0, h1, h2]
    have hL2_ge1 : (1 : ℝ) ≤ L ^ 2 * (1 + Real.log L) := by nlinarith only [hL1, hll_nn]
    have h1ll : 1 ≤ 1 + Real.log L := by linarith only [hll_nn]
    have hC0m_bd : C0_main * (N : ℝ) * L ^ 2 ≤ C0_main * (N : ℝ) * L ^ 2 * (1 + Real.log L) :=
      le_mul_of_one_le_right (by positivity) h1ll
    have hC0r_bd : C0_red * (R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ 15 ≤ C0_red * (N : ℝ) * L ^ 2 * (1 + Real.log L) := by
      have h1 : C0_red * ((R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ 15) ≤ C0_red * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hR2log hC0_red.le
      have h2 : C0_red * (N : ℝ) ≤ C0_red * (N : ℝ) * (L ^ 2 * (1 + Real.log L)) :=
        le_mul_of_one_le_right (by positivity) hL2_ge1
      calc C0_red * (R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ 15
          = C0_red * ((R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ 15) := by ring
        _ ≤ C0_red * (N : ℝ) := h1
        _ ≤ C0_red * (N : ℝ) * (L ^ 2 * (1 + Real.log L)) := h2
        _ = C0_red * (N : ℝ) * L ^ 2 * (1 + Real.log L) := by ring
    have hsum_eq : (C0_main + C0_red) * (N : ℝ) * L ^ 2 * (1 + Real.log L) =
        C0_main * (N : ℝ) * L ^ 2 * (1 + Real.log L) + C0_red * (N : ℝ) * L ^ 2 * (1 + Real.log L) := by ring
    linarith only [hS0_r, hm, hC0m_bd, hC0r_bd, hsum_eq]
  -- S1 lower bounds for j = 0, 1, 2
  let J12 := (128178583868 : ℝ) / 1220703125 - (5464 : ℝ) / 15 * Real.log (499 / 375)
  let J3 := (41 : ℝ) / 60 * Real.log 3
  have hS1_0 : (9999 : ℝ) / 10000 * c3 * (N : ℝ) * L ^ 3 * ((1 : ℝ) / 4) * (J12 + J3) -
      (K0_main + K0_red) * (N : ℝ) * L ^ 2 * (1 + Real.log L) ≤ T.S1Sum 0 R N Y S := by
    have hred := (abs_le.mp (hS1_red0 N R Y S (by omega) (by omega) (lt_of_le_of_lt (le_max_right _ _) hY_gt) hYS hS2
      (hY_bv 0) (hR_ub_gen CR0 (le_trans (le_max_left _ _) (le_max_left _ _))) (hRS 0))).1
    have hmain : (9999 : ℝ) / 10000 * c3 * (N : ℝ) * L ^ 3 * ((1 : ℝ) / 4) * (J12 + J3) -
        K0_main * (N : ℝ) * L ^ 2 * (1 + Real.log L) ≤
        (1 / ((T.a 0).totient : ℝ)) *
          ∑ p ∈ (Ioc Y S).filter Nat.Prime, (HypATriple.piFlat (T.a 0) N p : ℝ) * TpWeight T.A0 R p :=
      hS1_main0 N (by omega)
    have hL2_ge1 : (1 : ℝ) ≤ L ^ 2 * (1 + Real.log L) := by nlinarith only [hL1, hll_nn]
    have hKr_bd : K0_red * (N : ℝ) ≤ K0_red * (N : ℝ) * L ^ 2 * (1 + Real.log L) :=
      (le_mul_of_one_le_right (mul_nonneg hK0_red.le hNpos.le) hL2_ge1).trans_eq (by ring)
    have hK_eq : (K0_main + K0_red) * (N : ℝ) * L ^ 2 * (1 + Real.log L) =
        K0_main * (N : ℝ) * L ^ 2 * (1 + Real.log L) + K0_red * (N : ℝ) * L ^ 2 * (1 + Real.log L) := by ring
    linarith only [hred, hmain, hKr_bd, hK_eq]
  have hS1_1 : (9999 : ℝ) / 10000 * c3 * (N : ℝ) * L ^ 3 * ((1 : ℝ) / 4) * (J12 + J3) -
      (K1_main + K1_red) * (N : ℝ) * L ^ 2 * (1 + Real.log L) ≤ T.S1Sum 1 R N Y S := by
    have hred := (abs_le.mp (hS1_red1 N R Y S (by omega) (by omega) (lt_of_le_of_lt (le_max_right _ _) hY_gt) hYS hS2
      (hY_bv 1) (hR_ub_gen CR1 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))) (hRS 1))).1
    have hmain : (9999 : ℝ) / 10000 * c3 * (N : ℝ) * L ^ 3 * ((1 : ℝ) / 4) * (J12 + J3) -
        K1_main * (N : ℝ) * L ^ 2 * (1 + Real.log L) ≤
        (1 / ((T.a 1).totient : ℝ)) *
          ∑ p ∈ (Ioc Y S).filter Nat.Prime, (HypATriple.piFlat (T.a 1) N p : ℝ) * TpWeight T.A0 R p :=
      hS1_main1 N (by omega)
    have hL2_ge1 : (1 : ℝ) ≤ L ^ 2 * (1 + Real.log L) := by nlinarith only [hL1, hll_nn]
    have hKr_bd : K1_red * (N : ℝ) ≤ K1_red * (N : ℝ) * L ^ 2 * (1 + Real.log L) :=
      (le_mul_of_one_le_right (mul_nonneg hK1_red.le hNpos.le) hL2_ge1).trans_eq (by ring)
    have hK_eq : (K1_main + K1_red) * (N : ℝ) * L ^ 2 * (1 + Real.log L) =
        K1_main * (N : ℝ) * L ^ 2 * (1 + Real.log L) + K1_red * (N : ℝ) * L ^ 2 * (1 + Real.log L) := by ring
    linarith only [hred, hmain, hKr_bd, hK_eq]
  have hS1_2 : (9999 : ℝ) / 10000 * c3 * (N : ℝ) * L ^ 3 * ((1 : ℝ) / 4) * (J12 + J3) -
      (K2_main + K2_red) * (N : ℝ) * L ^ 2 * (1 + Real.log L) ≤ T.S1Sum 2 R N Y S := by
    have hred := (abs_le.mp (hS1_red2 N R Y S (by omega) (by omega) (lt_of_le_of_lt (le_max_right _ _) hY_gt) hYS hS2
      (hY_bv 2) (hR_ub_gen CR2 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))) (hRS 2))).1
    have hmain : (9999 : ℝ) / 10000 * c3 * (N : ℝ) * L ^ 3 * ((1 : ℝ) / 4) * (J12 + J3) -
        K2_main * (N : ℝ) * L ^ 2 * (1 + Real.log L) ≤
        (1 / ((T.a 2).totient : ℝ)) *
          ∑ p ∈ (Ioc Y S).filter Nat.Prime, (HypATriple.piFlat (T.a 2) N p : ℝ) * TpWeight T.A0 R p :=
      hS1_main2 N (by omega)
    have hL2_ge1 : (1 : ℝ) ≤ L ^ 2 * (1 + Real.log L) := by nlinarith only [hL1, hll_nn]
    have hKr_bd : K2_red * (N : ℝ) ≤ K2_red * (N : ℝ) * L ^ 2 * (1 + Real.log L) :=
      (le_mul_of_one_le_right (mul_nonneg hK2_red.le hNpos.le) hL2_ge1).trans_eq (by ring)
    have hK_eq : (K2_main + K2_red) * (N : ℝ) * L ^ 2 * (1 + Real.log L) =
        K2_main * (N : ℝ) * L ^ 2 * (1 + Real.log L) + K2_red * (N : ℝ) * L ^ 2 * (1 + Real.log L) := by ring
    linarith only [hred, hmain, hKr_bd, hK_eq]
  -- GGPY main-term positivity: 3 * (9999/10000) * (1/4) * (J12 + J3) - 19/15 > 1/2000
  have hGGPY_gap : (1 : ℝ) / 2000 < (9999 : ℝ) / 10000 * ((3 : ℝ) / 4 * (J12 + J3)) - (19 : ℝ) / 15 := by
    have hpos_J := ggpy_J_pos
    have hJ_eq : (3 : ℝ) / 4 * (J12 + J3) - (19 : ℝ) / 15 =
        (1 / 2 : ℝ) * ((567526283656 : ℝ) / 3662109375 - (2732 : ℝ) / 5 * Real.log (499 / 375) + (41 : ℝ) / 40 * Real.log 3) := by
      dsimp [J12, J3]; ring
    have h1 : (1 : ℝ) / 1000 < (3 : ℝ) / 4 * (J12 + J3) - (19 : ℝ) / 15 := by linarith only [hpos_J, hJ_eq]
    have hrew : (9999 : ℝ) / 10000 * ((3 : ℝ) / 4 * (J12 + J3)) - (19 : ℝ) / 15 =
        (9999 : ℝ) / 10000 * ((3 : ℝ) / 4 * (J12 + J3) - (19 : ℝ) / 15) - (1 : ℝ) / 10000 * ((19 : ℝ) / 15) := by ring
    linarith only [h1, hrew]
  have hdiff_pos : 0 < T.S1Sum 0 R N Y S + T.S1Sum 1 R N Y S + T.S1Sum 2 R N Y S - T.S0Sum R N := by
    have hNL3 : 0 < c3 * (N : ℝ) * L ^ 3 := by positivity
    have hmain_gt : (c3 / 2000) * (N : ℝ) * L ^ 3 <
        ((9999 : ℝ) / 10000 * ((3 : ℝ) / 4 * (J12 + J3)) - (19 : ℝ) / 15) * (c3 * (N : ℝ) * L ^ 3) := by
      have hm := mul_lt_mul_of_pos_right hGGPY_gap hNL3
      calc (c3 / 2000) * (N : ℝ) * L ^ 3 = (1 : ℝ) / 2000 * (c3 * (N : ℝ) * L ^ 3) := by ring
        _ < _ := hm
    have herr_lt : K_all * (N : ℝ) * L ^ 2 * (1 + Real.log L) < (c3 / 2000) * (N : ℝ) * L ^ 3 := by
      have hK_lt' : K_all * (1 + Real.log L) < (c3 / 2000) * L := hK_lt
      have hm := mul_lt_mul_of_pos_right hK_lt' (show 0 < (N : ℝ) * L ^ 2 by positivity)
      calc K_all * (N : ℝ) * L ^ 2 * (1 + Real.log L) = K_all * (1 + Real.log L) * ((N : ℝ) * L ^ 2) := by ring
        _ < (c3 / 2000) * L * ((N : ℝ) * L ^ 2) := hm
        _ = (c3 / 2000) * (N : ℝ) * L ^ 3 := by ring
    have hK_sum : C0_main + C0_red + (K0_main + K0_red) + (K1_main + K1_red) + (K2_main + K2_red) ≤ K_all := by
      dsimp [K_all]; linarith
    have hNL2ll : 0 ≤ (N : ℝ) * L ^ 2 * (1 + Real.log L) := by positivity
    have hmain_eq :
        ((9999 : ℝ) / 10000 * ((3 : ℝ) / 4 * (J12 + J3)) - (19 : ℝ) / 15) * (c3 * (N : ℝ) * L ^ 3) =
        3 * ((9999 : ℝ) / 10000 * c3 * (N : ℝ) * L ^ 3 * ((1 : ℝ) / 4) * (J12 + J3)) -
          c3 * (N : ℝ) * L ^ 3 * ((19 : ℝ) / 15) := by ring
    have hK_mul := mul_le_mul_of_nonneg_right hK_sum hNL2ll
    have hK_eq : (C0_main + C0_red + (K0_main + K0_red) + (K1_main + K1_red) + (K2_main + K2_red)) *
        ((N : ℝ) * L ^ 2 * (1 + Real.log L)) =
        (C0_main + C0_red) * (N : ℝ) * L ^ 2 * (1 + Real.log L) +
        (K0_main + K0_red) * (N : ℝ) * L ^ 2 * (1 + Real.log L) +
        (K1_main + K1_red) * (N : ℝ) * L ^ 2 * (1 + Real.log L) +
        (K2_main + K2_red) * (N : ℝ) * L ^ 2 * (1 + Real.log L) := by ring
    have hK_all_eq : K_all * ((N : ℝ) * L ^ 2 * (1 + Real.log L)) = K_all * (N : ℝ) * L ^ 2 * (1 + Real.log L) := by ring
    linarith only [hS0_ub, hS1_0, hS1_1, hS1_2, hmain_gt, hmain_eq, herr_lt, hK_mul, hK_eq, hK_all_eq]
  -- Pigeonhole: extract n in Ioc N (2 * N) with >= 2 forms hitting HypATriple.e2Pred Y S
  let W (n : ℕ) : ℝ := (∑ d ∈ (Ico 1 R).filter (fun d => d ∣ T.Pform n), lamWeight T.A0 R d) ^ 2
  have hsum_rew : T.S1Sum 0 R N Y S + T.S1Sum 1 R N Y S + T.S1Sum 2 R N Y S - T.S0Sum R N =
      ∑ n ∈ Ioc N (2 * N),
        (((if HypATriple.e2Pred Y S (T.Lform 0 n) then (1 : ℝ) else 0) +
          (if HypATriple.e2Pred Y S (T.Lform 1 n) then (1 : ℝ) else 0) +
          (if HypATriple.e2Pred Y S (T.Lform 2 n) then (1 : ℝ) else 0) - 1) * W n) := by
    unfold HypATriple.S1Sum HypATriple.S0Sum
    simp only [sum_filter, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl; intro n _
    dsimp [W]; simp only [sum_filter]
    by_cases h0 : HypATriple.e2Pred Y S (T.Lform 0 n) <;>
    by_cases h1 : HypATriple.e2Pred Y S (T.Lform 1 n) <;>
    by_cases h2 : HypATriple.e2Pred Y S (T.Lform 2 n) <;>
    simp [h0, h1, h2] <;> ring
  rw [hsum_rew] at hdiff_pos
  have hex : ∃ n ∈ Ioc N (2 * N),
      0 < (((if HypATriple.e2Pred Y S (T.Lform 0 n) then (1 : ℝ) else 0) +
            (if HypATriple.e2Pred Y S (T.Lform 1 n) then (1 : ℝ) else 0) +
            (if HypATriple.e2Pred Y S (T.Lform 2 n) then (1 : ℝ) else 0) - 1) * W n) := by
    by_contra hnone
    push_neg at hnone
    exact absurd (sum_nonpos hnone) (not_le_of_gt hdiff_pos)
  obtain ⟨n, _, hn_pos⟩ := hex
  have hW_nn : 0 ≤ W n := sq_nonneg _
  have hcnt_gt1 : 1 < (if HypATriple.e2Pred Y S (T.Lform 0 n) then (1 : ℝ) else 0) +
      (if HypATriple.e2Pred Y S (T.Lform 1 n) then (1 : ℝ) else 0) +
      (if HypATriple.e2Pred Y S (T.Lform 2 n) then (1 : ℝ) else 0) := by
    by_contra hle
    push_neg at hle
    exact absurd (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hle]) hW_nn) (not_le_of_gt hn_pos)
  have he2_hit : ∀ x : ℕ, HypATriple.e2Pred Y S x →
      ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ C < p₁ ∧ p₁ < p₂ ∧ x = p₁ * p₂ := by
    rintro x ⟨p1, hp1_Ioc, hp1_pr, hp1_dvd, hp2_pr, hp2_gt⟩
    have hC_lt_Y : C < Y := lt_of_le_of_lt (le_max_left _ _) hY_gt
    exact ⟨p1, x / p1, hp1_pr, hp2_pr, hC_lt_Y.trans (mem_Ioc.mp hp1_Ioc).1,
      (mem_Ioc.mp hp1_Ioc).2.trans_lt hp2_gt, (Nat.mul_div_cancel' hp1_dvd).symm⟩
  refine ⟨n, ?_⟩
  by_cases h0 : HypATriple.e2Pred Y S (T.Lform 0 n) <;>
  by_cases h1 : HypATriple.e2Pred Y S (T.Lform 1 n) <;>
  by_cases h2 : HypATriple.e2Pred Y S (T.Lform 2 n)
  · exact ⟨0, 1, by decide, he2_hit _ h0, he2_hit _ h1⟩
  · exact ⟨0, 1, by decide, he2_hit _ h0, he2_hit _ h1⟩
  · exact ⟨0, 2, by decide, he2_hit _ h0, he2_hit _ h2⟩
  · simp [h0, h1, h2] at hcnt_gt1 <;> norm_num at hcnt_gt1
  · exact ⟨1, 2, by decide, he2_hit _ h1, he2_hit _ h2⟩
  · simp [h0, h1, h2] at hcnt_gt1 <;> norm_num at hcnt_gt1
  · simp [h0, h1, h2] at hcnt_gt1 <;> norm_num at hcnt_gt1
  · simp [h0, h1, h2] at hcnt_gt1 <;> norm_num at hcnt_gt1

end
end OMAA282175H2



theorem OMA.solution : OMA.R_oeis_a282175_R1_H3_R1.H3 := OMAA282175H2.ggpy_H3

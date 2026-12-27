import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Sum against integral for `n ^ (i δ)`: a mean value bound on each unit interval,
with the antiderivative `y ^ (1 + i δ) / (1 + i δ)`, and a harmonic sum bound. -/

open Finset

namespace OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2

noncomputable section

private theorem exp_diff (a b : ℝ) :
    ‖Complex.exp ((b : ℂ) * Complex.I) - Complex.exp ((a : ℂ) * Complex.I)‖ ≤ |b - a| := by
  have hsplit : Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((a : ℂ) * Complex.I) * Complex.exp (Complex.I * ((b - a : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hsplit, show Complex.exp ((a : ℂ) * Complex.I) * Complex.exp (Complex.I * ((b - a : ℝ) : ℂ)) -
      Complex.exp ((a : ℂ) * Complex.I) =
      Complex.exp ((a : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((b - a : ℝ) : ℂ)) - 1) by ring,
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem cpow_eq_exp (δ y : ℝ) (hy : 0 < y) :
    (y : ℂ) ^ ((δ : ℂ) * Complex.I) = Complex.exp ((δ * Real.log y : ℝ) * Complex.I) := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [Complex.cpow_def_of_ne_zero hy0, ← Complex.ofReal_log hy.le]
  congr 1
  push_cast
  ring

private theorem harm_le (M : ℕ) (hM : 1 ≤ M) :
    (∑ k ∈ range M, (1 : ℝ) / ((k : ℝ) + 1)) ≤ 1 + Real.log M := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [Finset.sum_range_succ]
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hkey : (1 : ℝ) / ((M : ℝ) + 1) ≤ Real.log ((M + 1 : ℕ) : ℝ) - Real.log M := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < M / ((M : ℝ) + 1) by positivity)
      rw [Real.log_div hMr.ne' (by positivity)] at h1
      push_cast
      have : (M : ℝ) / ((M : ℝ) + 1) - 1 = -(1 / ((M : ℝ) + 1)) := by
        field_simp
        ring
      linarith
    linarith

/-- One step of the comparison between the sum and the integral. -/
private theorem one_step (δ : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    ‖((n : ℝ) : ℂ) ^ ((δ : ℂ) * Complex.I) -
      ((((n : ℝ) : ℂ) ^ ((δ : ℂ) * Complex.I + 1) / ((δ : ℂ) * Complex.I + 1)) -
        ((((n : ℝ) - 1 : ℝ) : ℂ) ^ ((δ : ℂ) * Complex.I + 1) / ((δ : ℂ) * Complex.I + 1)))‖ ≤
      |δ| / ((n : ℝ) - 1) := by
  set s : ℂ := (δ : ℂ) * Complex.I with hs
  have hs1 : s ≠ -1 := by
    intro h
    have := congrArg Complex.re h
    simp [hs] at this
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let G : ℝ → ℂ := fun y => (y : ℂ) ^ (s + 1) / (s + 1) - (y : ℂ) * ((n : ℝ) : ℂ) ^ s
  have hderiv : ∀ y ∈ Set.Icc ((n : ℝ) - 1) n,
      HasDerivWithinAt G ((y : ℂ) ^ s - ((n : ℝ) : ℂ) ^ s) (Set.Icc ((n : ℝ) - 1) n) y := by
    intro y hy
    have hy0 : y ≠ 0 := by linarith [hy.1]
    have h1 := hasDerivAt_ofReal_cpow_const' hy0 hs1
    have h2 : HasDerivAt (fun y : ℝ => (y : ℂ) * ((n : ℝ) : ℂ) ^ s) (((n : ℝ) : ℂ) ^ s) y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const (((n : ℝ) : ℂ) ^ s)
    exact (h1.sub h2).hasDerivWithinAt
  have hbound : ∀ y ∈ Set.Ico ((n : ℝ) - 1) n,
      ‖(y : ℂ) ^ s - ((n : ℝ) : ℂ) ^ s‖ ≤ |δ| / ((n : ℝ) - 1) := by
    intro y hy
    have hypos : 0 < y := by linarith [hy.1]
    rw [hs, cpow_eq_exp δ y hypos, cpow_eq_exp δ n (by linarith)]
    rw [norm_sub_rev]
    refine (exp_diff _ _).trans ?_
    have hlog : Real.log y ≤ Real.log n := Real.log_le_log hypos hy.2.le
    have hlog2 : Real.log n - Real.log y ≤ 1 / ((n : ℝ) - 1) := by
      rw [← Real.log_div (by linarith) hypos.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [div_sub_one hypos.ne', div_le_div_iff₀ hypos (by linarith)]
      nlinarith [hy.1, hy.2]
    rw [show δ * Real.log n - δ * Real.log y = δ * (Real.log n - Real.log y) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ Real.log n - Real.log y)]
    calc
      _ ≤ |δ| * (1 / ((n : ℝ) - 1)) := mul_le_mul_of_nonneg_left hlog2 (abs_nonneg _)
      _ = _ := by ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound n
    (Set.right_mem_Icc.mpr (by linarith))
  have hG : G n - G ((n : ℝ) - 1) = -(((n : ℝ) : ℂ) ^ s -
      ((((n : ℝ) : ℂ) ^ (s + 1) / (s + 1)) -
        ((((n : ℝ) - 1 : ℝ) : ℂ) ^ (s + 1) / (s + 1)))) := by
    simp only [G]
    push_cast
    ring
  rw [hG, norm_neg] at hmvt
  calc
    _ ≤ |δ| / ((n : ℝ) - 1) * ((n : ℝ) - ((n : ℝ) - 1)) := hmvt
    _ = _ := by ring

private theorem sum_compare (δ : ℝ) (M : ℕ) :
    ‖(∑ n ∈ Icc 1 (M + 1), ((n : ℝ) : ℂ) ^ ((δ : ℂ) * Complex.I)) -
      (((M + 1 : ℕ) : ℝ) : ℂ) ^ ((δ : ℂ) * Complex.I + 1) / ((δ : ℂ) * Complex.I + 1)‖ ≤
      2 + |δ| * ∑ k ∈ range M, (1 : ℝ) / ((k : ℝ) + 1) := by
  set s : ℂ := (δ : ℂ) * Complex.I with hs
  induction M with
  | zero =>
    simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Complex.ofReal_one,
      Complex.one_cpow, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    have hre : (s + 1).re = 1 := by simp [hs]
    have hnorm : 1 ≤ ‖s + 1‖ := by
      have := Complex.abs_re_le_norm (s + 1)
      rw [hre, abs_one] at this
      exact this
    have hinv : ‖(1 : ℂ) / (s + 1)‖ ≤ 1 := by
      rw [norm_div, norm_one]
      exact (div_le_one (by linarith)).mpr hnorm
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖(1 : ℂ) / (s + 1)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ]
    have hstep := one_step δ (M + 2) (by omega)
    have hcast : ((M + 2 : ℕ) : ℝ) - 1 = ((M + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast] at hstep
    have hstep' : ‖(((M + 2 : ℕ) : ℝ) : ℂ) ^ s - ((((M + 2 : ℕ) : ℝ) : ℂ) ^ (s + 1) / (s + 1) -
        (((M + 1 : ℕ) : ℝ) : ℂ) ^ (s + 1) / (s + 1))‖ ≤ |δ| / ((M + 1 : ℕ) : ℝ) := hstep
    have hdecomp : (∑ n ∈ Icc 1 (M + 1), ((n : ℝ) : ℂ) ^ s) + (((M + 1 + 1 : ℕ) : ℝ) : ℂ) ^ s -
        (((M + 1 + 1 : ℕ) : ℝ) : ℂ) ^ (s + 1) / (s + 1) =
        ((∑ n ∈ Icc 1 (M + 1), ((n : ℝ) : ℂ) ^ s) -
          (((M + 1 : ℕ) : ℝ) : ℂ) ^ (s + 1) / (s + 1)) +
        ((((M + 2 : ℕ) : ℝ) : ℂ) ^ s - ((((M + 2 : ℕ) : ℝ) : ℂ) ^ (s + 1) / (s + 1) -
          (((M + 1 : ℕ) : ℝ) : ℂ) ^ (s + 1) / (s + 1))) := by
      ring
    rw [hdecomp]
    refine (norm_add_le _ _).trans ?_
    calc
      _ ≤ (2 + |δ| * ∑ k ∈ range M, (1 : ℝ) / ((k : ℝ) + 1)) + |δ| / ((M + 1 : ℕ) : ℝ) :=
        add_le_add ih hstep'
      _ = _ := by push_cast; ring

end

end OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2

open OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  refine ⟨1, one_pos, 10 ^ 7, ?_⟩
  intro X hX δ hδ m hm1 hm2
  have hX1 : (1 : ℝ) < X := by linarith
  have hL : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  set L := Real.log X with hLdef
  set r := L ^ (1 / 16 : ℝ) with hr
  have hrpos : 0 < r := Real.rpow_pos_of_pos (by linarith) _
  have hrL : r ≤ L := by
    have := Real.rpow_le_rpow_of_exponent_le hL (show (1 / 16 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at this
    rw [hr]
    exact this
  have hm : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  have hc := sum_compare δ M
  have hmr : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hrew1 : (∑ n ∈ Icc 1 (M + 1), Complex.exp ((δ * Real.log (n : ℝ) : ℝ) * Complex.I)) =
      ∑ n ∈ Icc 1 (M + 1), ((n : ℝ) : ℂ) ^ ((δ : ℂ) * Complex.I) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have : (0 : ℝ) < n := by
      have := (Finset.mem_Icc.mp hn).1
      exact_mod_cast (show 0 < n by omega)
    rw [cpow_eq_exp δ n this]
  have hrew2 : ((M + 1 : ℕ) : ℂ) * (Complex.exp ((δ * Real.log ((M + 1 : ℕ) : ℝ) : ℝ) * Complex.I) /
      (1 + (δ : ℂ) * Complex.I)) =
      (((M + 1 : ℕ) : ℝ) : ℂ) ^ ((δ : ℂ) * Complex.I + 1) / ((δ : ℂ) * Complex.I + 1) := by
    have h0 : (((M + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hmr.ne'
    rw [Complex.cpow_add _ _ h0, Complex.cpow_one, cpow_eq_exp δ _ hmr]
    push_cast
    ring
  rw [hrew1, hrew2]
  refine hc.trans ?_
  have hharm : (∑ k ∈ range M, (1 : ℝ) / ((k : ℝ) + 1)) ≤ 2 + L := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp only [Finset.range_zero, Finset.sum_empty]
      linarith
    · refine (harm_le M hM).trans ?_
      have hMX : (M : ℝ) ≤ 2 * X := by
        have : (M : ℝ) + 1 ≤ 2 * X := by exact_mod_cast hm2
        linarith
      have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
      have h1 := Real.log_le_log hMpos hMX
      rw [Real.log_mul (by norm_num) (by linarith)] at h1
      have h2 := Real.log_two_lt_d9
      linarith
  have hδL : |δ| ≤ L := hδ.trans hrL
  have hmain : 2 + |δ| * ∑ k ∈ range M, (1 : ℝ) / ((k : ℝ) + 1) ≤ 2 + L * (2 + L) := by
    have := mul_le_mul hδL hharm (by positivity) (by linarith)
    linarith
  -- L ^ 3 ≤ 216 * sqrt X
  have hLsqrt : L ≤ 6 * X ^ (1 / 6 : ℝ) := by
    have := Real.log_le_rpow_div (show (0 : ℝ) ≤ X by linarith) (show (0 : ℝ) < 1 / 6 by norm_num)
    rw [hLdef]
    linarith [show X ^ (1 / 6 : ℝ) / (1 / 6) = 6 * X ^ (1 / 6 : ℝ) by ring]
  have hY : (X ^ (1 / 6 : ℝ)) ^ 3 = Real.sqrt X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), Real.sqrt_eq_rpow]
    norm_num
  have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt (by linarith)
  have hsqbig : (3000 : ℝ) ≤ Real.sqrt X := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hL3 : L ^ 3 ≤ 216 * Real.sqrt X := by
    have h0 : 0 ≤ L := by linarith
    calc
      L ^ 3 ≤ (6 * X ^ (1 / 6 : ℝ)) ^ 3 := pow_le_pow_left₀ h0 hLsqrt 3
      _ = 216 * (X ^ (1 / 6 : ℝ)) ^ 3 := by ring
      _ = _ := by rw [hY]
  have hmX : X / 2 ≤ ((M + 1 : ℕ) : ℝ) := hm1
  -- goal: 2 + L*(1+L) ≤ 1 * m * r⁻¹
  have hgoal : (2 + L * (2 + L)) * r ≤ ((M + 1 : ℕ) : ℝ) := by
    have h1 : (2 + L * (2 + L)) * r ≤ (2 + L * (2 + L)) * L :=
      mul_le_mul_of_nonneg_left hrL (by positivity)
    have hq : 1 ≤ L ^ 2 := one_le_pow₀ hL
    have hA : L ≤ L ^ 3 := by
      calc
        L = L * 1 := by ring
        _ ≤ L * L ^ 2 := mul_le_mul_of_nonneg_left hq (by linarith)
        _ = L ^ 3 := by ring
    have hB : L ^ 2 ≤ L ^ 3 := by
      calc
        L ^ 2 = L ^ 2 * 1 := by ring
        _ ≤ L ^ 2 * L := mul_le_mul_of_nonneg_left hL (by positivity)
        _ = L ^ 3 := by ring
    have h2 : (2 + L * (2 + L)) * L ≤ 5 * L ^ 3 := by
      have : (2 + L * (2 + L)) * L = 2 * L + 2 * L ^ 2 + L ^ 3 := by ring
      linarith
    have h3 : (3000 : ℝ) * Real.sqrt X ≤ Real.sqrt X * Real.sqrt X :=
      mul_le_mul_of_nonneg_right hsqbig (Real.sqrt_nonneg X)
    linarith
  refine hmain.trans ?_
  rw [one_mul, ← div_eq_mul_inv, le_div_iff₀ hrpos]
  exact hgoal

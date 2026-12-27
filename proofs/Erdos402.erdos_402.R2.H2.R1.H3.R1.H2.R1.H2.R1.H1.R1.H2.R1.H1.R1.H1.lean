import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @chrisneeley

namespace OMA.P_Erdos402_H1

open Real Finset

private def Q : ℕ := 18446744073709551616

private def stepFn (q : ℕ × ℕ) : ℕ × ℕ :=
  let b := if 2 * Q ^ 2 ≤ q.1 ^ 2 then 1 else 0
  (q.1 ^ 2 / (Q * 2 ^ b), 2 * q.2 + b)

private noncomputable def phi (j : ℕ) (q : ℕ × ℕ) : ℝ :=
  (Real.log ((q.1 : ℝ) / (Q : ℝ)) + (q.2 : ℝ) * Real.log 2) / (2 : ℝ) ^ j

private lemma log_two_approx :
    |Real.log 2 - (693147180559945309 : ℝ) / 1000000000000000000| ≤ (1 : ℝ) / 10 ^ 17 := by
  let N : ℕ := 18
  let F : ℝ → ℝ := fun t =>
    Real.log (1 + t) - Real.log (1 - t) -
      2 * ∑ k ∈ Finset.range N, t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)
  let f : ℝ → ℝ := fun t => 2 * t ^ (2 * N) / (1 - t ^ 2)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 3), HasDerivAt F (f t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] at ht
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2 : 1 - t ≠ 0 := by linarith [ht.2]
    have h12 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1
    have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - t)) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h2
    have hd3 : HasDerivAt (fun x : ℝ => ∑ k ∈ Finset.range N, x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
        (∑ k ∈ Finset.range N, t ^ (2 * k)) t := by
      have hterm : ∀ k ∈ Finset.range N,
          HasDerivAt (fun x : ℝ => x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) (t ^ (2 * k)) t := by
        intro k _
        have hpow := (hasDerivAt_pow (2 * k + 1) t).div_const ((2 * k + 1 : ℕ) : ℝ)
        refine hpow.congr_deriv ?_
        have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [Nat.add_sub_cancel]
        field_simp
      exact HasDerivAt.sum hterm
    have hdF := (hd1.sub hd2).sub (hd3.const_mul 2)
    refine hdF.congr_deriv ?_
    have hgeom : (∑ k ∈ Finset.range N, (t ^ 2) ^ k) * (1 - t ^ 2) = 1 - (t ^ 2) ^ N := by
      have := geom_sum_mul_neg (t ^ 2) N
      linarith
    have hsum_eq : ∑ k ∈ Finset.range N, t ^ (2 * k) = (1 - t ^ (2 * N)) / (1 - t ^ 2) := by
      have hpow : ∀ k : ℕ, t ^ (2 * k) = (t ^ 2) ^ k := fun k => by rw [pow_mul]
      simp_rw [hpow]
      exact eq_div_of_mul_eq h12 hgeom
    rw [hsum_eq]
    dsimp only [f]
    field_simp
    ring
  have hcont : ContinuousOn f (Set.uIcc (0 : ℝ) (1 / 3)) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro t ht; nlinarith [ht.1, ht.2]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable)
  have hF0 : F 0 = 0 := by
    simp [F, zero_pow (Nat.succ_ne_zero _)]
  have hF13 : F (1 / 3) = Real.log 2 -
      2 * ∑ k ∈ Finset.range N, (1 / 3 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
    dsimp only [F]
    have hlog : Real.log (1 + 1 / 3 : ℝ) - Real.log (1 - 1 / 3 : ℝ) = Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hlo : 0 ≤ ∫ t in (0 : ℝ)..(1 / 3), f t := by
    refine intervalIntegral.integral_nonneg (by norm_num) ?_
    intro t ht
    dsimp only [f]
    have ht0 : 0 ≤ t := ht.1
    have : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    positivity
  have hhi : ∫ t in (0 : ℝ)..(1 / 3), f t ≤ ∫ t in (0 : ℝ)..(1 / 3), (9 / 4 : ℝ) * t ^ (2 * N) := by
    refine intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro t ht
    dsimp only [f]
    have h1t : (8 / 9 : ℝ) ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h1t_pos : 0 < 1 - t ^ 2 := by linarith
    rw [div_le_iff₀ h1t_pos]
    have ht_nn : 0 ≤ t ^ (2 * N) := pow_nonneg ht.1 _
    have hmul : (9 / 4 : ℝ) * t ^ (2 * N) * (8 / 9) ≤ (9 / 4 : ℝ) * t ^ (2 * N) * (1 - t ^ 2) :=
      mul_le_mul_of_nonneg_left h1t (by positivity)
    linarith
  have hhi_eval : ∫ t in (0 : ℝ)..(1 / 3), (9 / 4 : ℝ) * t ^ (2 * N) =
      (9 / 4 : ℝ) * ((1 / 3 : ℝ) ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ)) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp [zero_pow (Nat.succ_ne_zero _)]
  have hdiff_lo : 0 ≤ Real.log 2 -
      2 * ∑ k ∈ Finset.range N, (1 / 3 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
    linarith
  have hdiff_hi : Real.log 2 -
      2 * ∑ k ∈ Finset.range N, (1 / 3 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ≤
      (9 / 4 : ℝ) * ((1 / 3 : ℝ) ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ)) := by
    linarith
  have hnum_lo : (693147180559945309 : ℝ) / 1000000000000000000 - (1 : ℝ) / 10 ^ 17 ≤
      2 * ∑ k ∈ Finset.range N, (1 / 3 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
    norm_num [N, Finset.sum_range_succ]
  have hnum_hi : 2 * ∑ k ∈ Finset.range N, (1 / 3 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) +
      (9 / 4 : ℝ) * ((1 / 3 : ℝ) ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ)) ≤
      (693147180559945309 : ℝ) / 1000000000000000000 + (1 : ℝ) / 10 ^ 17 := by
    norm_num [N, Finset.sum_range_succ]
  rw [abs_le]
  constructor <;> linarith

private lemma log_one_sub_inv_Q : -(2 / (Q : ℝ)) ≤ Real.log (1 - 1 / (Q : ℝ)) := by
  have hQ : (2 : ℝ) ≤ (Q : ℝ) := by norm_num [Q]
  have hpos : 0 < 1 - 1 / (Q : ℝ) := by
    have : 1 / (Q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hQ
    linarith
  have h1 := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : -(2 / (Q : ℝ)) ≤ 1 - (1 - 1 / (Q : ℝ))⁻¹ := by
    rw [← neg_div]
    have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
    have hQm1 : (0 : ℝ) < (Q : ℝ) - 1 := by linarith
    have heq : 1 - (1 - 1 / (Q : ℝ))⁻¹ = -1 / ((Q : ℝ) - 1) := by
      field_simp
      ring
    rw [heq]
    rw [div_le_div_iff₀ hQpos hQm1]
    linarith
  linarith

private lemma step_inv (q : ℕ × ℕ) (hlo : Q ≤ q.1) (hhi : q.1 < 2 * Q) :
    Q ≤ (stepFn q).1 ∧ (stepFn q).1 < 2 * Q ∧
      ∀ j : ℕ, phi j q - 1 / ((Q : ℝ) * (2 : ℝ) ^ j) ≤ phi (j + 1) (stepFn q) ∧
        phi (j + 1) (stepFn q) ≤ phi j q := by
  have hQ_pos : 0 < Q := by decide
  have hQ_rpos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hq1_rpos : (0 : ℝ) < (q.1 : ℝ) := by
    have : 0 < q.1 := lt_of_lt_of_le hQ_pos hlo
    positivity
  by_cases hcmp : 2 * Q ^ 2 ≤ q.1 ^ 2
  · have hb : (stepFn q).1 = q.1 ^ 2 / (2 * Q) ∧ (stepFn q).2 = 2 * q.2 + 1 := by
      exact ⟨by simp only [stepFn, if_pos hcmp, pow_one]; rw [Nat.mul_comm Q 2], by simp only [stepFn, if_pos hcmp]⟩
    have hq2_lt : q.1 ^ 2 < 4 * Q ^ 2 := by nlinarith
    have hlo' : Q ≤ (stepFn q).1 := by
      rw [hb.1, Nat.le_div_iff_mul_le (by omega)]
      nlinarith
    have hhi' : (stepFn q).1 < 2 * Q := by
      rw [hb.1, Nat.div_lt_iff_lt_mul (by omega)]
      nlinarith
    refine ⟨hlo', hhi', fun j => ?_⟩
    have hdiv_le : (2 * Q : ℕ) * (stepFn q).1 ≤ q.1 ^ 2 := by
      rw [hb.1]; exact Nat.mul_div_le _ _
    have hdiv_gt : q.1 ^ 2 < (2 * Q : ℕ) * ((stepFn q).1 + 1) := by
      rw [hb.1, mul_add, mul_one]
      have := Nat.div_add_mod (q.1 ^ 2) (2 * Q)
      have := Nat.mod_lt (q.1 ^ 2) (show 0 < 2 * Q by omega)
      omega
    have hr_le : 2 * ((stepFn q).1 : ℝ) / (Q : ℝ) ≤ ((q.1 : ℝ) / (Q : ℝ)) ^ 2 := by
      have h1 : (2 : ℝ) * (Q : ℝ) * ((stepFn q).1 : ℝ) ≤ (q.1 : ℝ) ^ 2 := by exact_mod_cast hdiv_le
      rw [div_pow, div_le_div_iff₀ hQ_rpos (by positivity)]
      nlinarith
    have hr_ge : (1 - 1 / (Q : ℝ)) * ((q.1 : ℝ) / (Q : ℝ)) ^ 2 ≤ 2 * ((stepFn q).1 : ℝ) / (Q : ℝ) := by
      have h1 : (q.1 : ℝ) ^ 2 ≤ 2 * (Q : ℝ) * ((stepFn q).1 : ℝ) + 2 * (Q : ℝ) := by
        have : q.1 ^ 2 ≤ (2 * Q) * (stepFn q).1 + 2 * Q := by rw [mul_add, mul_one] at hdiv_gt; omega
        exact_mod_cast this
      have h2 : (2 : ℝ) ≤ ((q.1 : ℝ) / (Q : ℝ)) ^ 2 := by
        have : (2 : ℝ) * (Q : ℝ) ^ 2 ≤ (q.1 : ℝ) ^ 2 := by exact_mod_cast hcmp
        rw [div_pow, le_div_iff₀ (by positivity)]
        linarith
      have h3 : ((q.1 : ℝ) / (Q : ℝ)) ^ 2 - 2 / (Q : ℝ) ≤ 2 * ((stepFn q).1 : ℝ) / (Q : ℝ) := by
        rw [div_pow]
        have : ((q.1 : ℝ) ^ 2 - 2 * (Q : ℝ)) / (Q : ℝ) ^ 2 ≤ 2 * ((stepFn q).1 : ℝ) / (Q : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hQ_rpos]
          nlinarith
        have heq : (q.1 : ℝ) ^ 2 / (Q : ℝ) ^ 2 - 2 / (Q : ℝ) = ((q.1 : ℝ) ^ 2 - 2 * (Q : ℝ)) / (Q : ℝ) ^ 2 := by
          field_simp
        linarith
      have hinv : 0 < 1 / (Q : ℝ) := by positivity
      have h2eq : (2 : ℝ) / (Q : ℝ) = (1 / (Q : ℝ)) * 2 := by ring
      nlinarith
    have hstep1_pos : (0 : ℝ) < ((stepFn q).1 : ℝ) := by
      have : 0 < (stepFn q).1 := lt_of_lt_of_le hQ_pos hlo'
      positivity
    have hx'_pos : 0 < ((stepFn q).1 : ℝ) / (Q : ℝ) := by positivity
    have hlog_le : Real.log ((stepFn q).1 / (Q : ℝ)) + Real.log 2 ≤ 2 * Real.log ((q.1 : ℝ) / (Q : ℝ)) := by
      have h1 := Real.log_le_log (by positivity : 0 < 2 * ((stepFn q).1 : ℝ) / (Q : ℝ)) hr_le
      rw [mul_div_assoc, Real.log_mul (by norm_num) (ne_of_gt hx'_pos), Real.log_pow] at h1
      linarith
    have hlog_ge : 2 * Real.log ((q.1 : ℝ) / (Q : ℝ)) - 2 / (Q : ℝ) ≤
        Real.log ((stepFn q).1 / (Q : ℝ)) + Real.log 2 := by
      have h1m : 0 < 1 - 1 / (Q : ℝ) := by
        have : (2 : ℝ) ≤ (Q : ℝ) := by norm_num [Q]
        have : 1 / (Q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
        linarith
      have h1 := Real.log_le_log (by positivity) hr_ge
      rw [Real.log_mul (ne_of_gt h1m) (by positivity), Real.log_pow,
        mul_div_assoc, Real.log_mul (by norm_num) (ne_of_gt hx'_pos)] at h1
      push_cast at h1
      linarith [log_one_sub_inv_Q]
    simp only [phi, hb.2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, pow_succ]
    have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    constructor
    · rw [le_div_iff₀ (by positivity)]
      have heq : (phi j q - 1 / ((Q : ℝ) * (2 : ℝ) ^ j)) * ((2 : ℝ) ^ j * 2) =
          2 * (Real.log ((q.1 : ℝ) / (Q : ℝ)) + (q.2 : ℝ) * Real.log 2) - 2 / (Q : ℝ) := by
        dsimp only [phi]
        field_simp
      dsimp only [phi] at heq
      linarith
    · rw [div_le_div_iff₀ (by positivity) h2j]
      nlinarith
  · push Not at hcmp
    have hb : (stepFn q).1 = q.1 ^ 2 / Q ∧ (stepFn q).2 = 2 * q.2 := by
      simp [stepFn, not_le.mpr hcmp]
    have hlo' : Q ≤ (stepFn q).1 := by
      rw [hb.1, Nat.le_div_iff_mul_le hQ_pos]
      nlinarith
    have hhi' : (stepFn q).1 < 2 * Q := by
      rw [hb.1, Nat.div_lt_iff_lt_mul hQ_pos]
      nlinarith
    refine ⟨hlo', hhi', fun j => ?_⟩
    have hdiv_le : Q * (stepFn q).1 ≤ q.1 ^ 2 := by
      rw [hb.1]; exact Nat.mul_div_le _ _
    have hdiv_gt : q.1 ^ 2 < Q * ((stepFn q).1 + 1) := by
      rw [hb.1, mul_add, mul_one]
      have := Nat.div_add_mod (q.1 ^ 2) Q
      have := Nat.mod_lt (q.1 ^ 2) hQ_pos
      omega
    have hr_le : ((stepFn q).1 : ℝ) / (Q : ℝ) ≤ ((q.1 : ℝ) / (Q : ℝ)) ^ 2 := by
      have h1 : (Q : ℝ) * ((stepFn q).1 : ℝ) ≤ (q.1 : ℝ) ^ 2 := by exact_mod_cast hdiv_le
      rw [div_pow, div_le_div_iff₀ hQ_rpos (by positivity)]
      nlinarith
    have hr_ge : (1 - 1 / (Q : ℝ)) * ((q.1 : ℝ) / (Q : ℝ)) ^ 2 ≤ ((stepFn q).1 : ℝ) / (Q : ℝ) := by
      have h1 : (q.1 : ℝ) ^ 2 ≤ (Q : ℝ) * ((stepFn q).1 : ℝ) + (Q : ℝ) := by
        have : q.1 ^ 2 ≤ Q * (stepFn q).1 + Q := by rw [mul_add, mul_one] at hdiv_gt; omega
        exact_mod_cast this
      have h2 : (1 : ℝ) ≤ ((q.1 : ℝ) / (Q : ℝ)) ^ 2 := by
        have : (Q : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hlo
        have : 1 ≤ (q.1 : ℝ) / (Q : ℝ) := (one_le_div hQ_rpos).mpr this
        nlinarith
      have h3 : ((q.1 : ℝ) / (Q : ℝ)) ^ 2 - 1 / (Q : ℝ) ≤ ((stepFn q).1 : ℝ) / (Q : ℝ) := by
        rw [div_pow]
        have : ((q.1 : ℝ) ^ 2 - (Q : ℝ)) / (Q : ℝ) ^ 2 ≤ ((stepFn q).1 : ℝ) / (Q : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hQ_rpos]
          nlinarith
        have heq : (q.1 : ℝ) ^ 2 / (Q : ℝ) ^ 2 - 1 / (Q : ℝ) = ((q.1 : ℝ) ^ 2 - (Q : ℝ)) / (Q : ℝ) ^ 2 := by
          field_simp
        linarith
      nlinarith
    have hx'_pos : 0 < ((stepFn q).1 : ℝ) / (Q : ℝ) := by
      have : 0 < (stepFn q).1 := lt_of_lt_of_le hQ_pos hlo'
      positivity
    have hlog_le : Real.log ((stepFn q).1 / (Q : ℝ)) ≤ 2 * Real.log ((q.1 : ℝ) / (Q : ℝ)) := by
      have h1 := Real.log_le_log hx'_pos hr_le
      rw [Real.log_pow] at h1
      linarith
    have hlog_ge : 2 * Real.log ((q.1 : ℝ) / (Q : ℝ)) - 2 / (Q : ℝ) ≤
        Real.log ((stepFn q).1 / (Q : ℝ)) := by
      have h1m : 0 < 1 - 1 / (Q : ℝ) := by
        have : (2 : ℝ) ≤ (Q : ℝ) := by norm_num [Q]
        have : 1 / (Q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
        linarith
      have h1 := Real.log_le_log (by positivity) hr_ge
      rw [Real.log_mul (ne_of_gt h1m) (by positivity), Real.log_pow] at h1
      push_cast at h1
      linarith [log_one_sub_inv_Q]
    simp only [phi, hb.2, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    constructor
    · rw [le_div_iff₀ (by positivity)]
      have heq : (phi j q - 1 / ((Q : ℝ) * (2 : ℝ) ^ j)) * ((2 : ℝ) ^ j * 2) =
          2 * (Real.log ((q.1 : ℝ) / (Q : ℝ)) + (q.2 : ℝ) * Real.log 2) - 2 / (Q : ℝ) := by
        dsimp only [phi]
        field_simp
      dsimp only [phi] at heq
      linarith
    · rw [div_le_div_iff₀ (by positivity) h2j]
      nlinarith

private lemma iter_inv (s : ℕ × ℕ) (hlo : Q ≤ s.1) (hhi : s.1 < 2 * Q) :
    ∀ j : ℕ, Q ≤ (stepFn^[j] s).1 ∧ (stepFn^[j] s).1 < 2 * Q ∧
      phi 0 s - (2 - 2 / (2 : ℝ) ^ j) / (Q : ℝ) ≤ phi j (stepFn^[j] s) ∧
      phi j (stepFn^[j] s) ≤ phi 0 s
  | 0 => by
    simp [hlo, hhi]
  | j + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := iter_inv s hlo hhi j
    obtain ⟨h1', h2', hstep⟩ := step_inv (stepFn^[j] s) h1 h2
    obtain ⟨hs_lo, hs_hi⟩ := hstep j
    rw [Function.iterate_succ_apply']
    refine ⟨h1', h2', ?_, le_trans hs_hi h4⟩
    have heq : (2 - 2 / (2 : ℝ) ^ (j + 1)) / (Q : ℝ) =
        (2 - 2 / (2 : ℝ) ^ j) / (Q : ℝ) + 1 / ((Q : ℝ) * (2 : ℝ) ^ j) := by
      rw [pow_succ]
      have hQne : (Q : ℝ) ≠ 0 := by norm_num [Q]
      have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
      field_simp
      ring
    linarith

theorem solution_H1 :
    OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro m hm1 hm2
  dsimp only
  let k : ℕ := m.log2
  let s : ℕ × ℕ := (Q * m / 2 ^ k, k)
  have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hm_lo : 2 ^ k ≤ m := Nat.log2_self_le (by omega)
  have hm_hi : m < 2 ^ (k + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self k)
  have hs_lo : Q ≤ s.1 := by
    dsimp only [s]
    rw [Nat.le_div_iff_mul_le h2k_pos]
    exact Nat.mul_le_mul_left Q hm_lo
  have hs_hi : s.1 < 2 * Q := by
    dsimp only [s]
    rw [Nat.div_lt_iff_lt_mul h2k_pos]
    have hQ_pos : 0 < Q := by decide
    rw [pow_succ] at hm_hi
    nlinarith
  have hQ_rpos : (0 : ℝ) < (Q : ℝ) := by norm_num [Q]
  have h2k_rpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hdiv_le : 2 ^ k * s.1 ≤ Q * m := by
    dsimp only [s]; exact Nat.mul_div_le _ _
  have hdiv_gt : Q * m < 2 ^ k * (s.1 + 1) := by
    dsimp only [s]
    rw [mul_add, mul_one]
    have := Nat.div_add_mod (Q * m) (2 ^ k)
    have := Nat.mod_lt (Q * m) h2k_pos
    omega
  have hs_rle : (s.1 : ℝ) / (Q : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ k := by
    have h1 : (2 : ℝ) ^ k * (s.1 : ℝ) ≤ (Q : ℝ) * (m : ℝ) := by exact_mod_cast hdiv_le
    rw [div_le_div_iff₀ hQ_rpos h2k_rpos]
    nlinarith
  have hs_rge : (1 - 1 / (Q : ℝ)) * ((m : ℝ) / (2 : ℝ) ^ k) ≤ (s.1 : ℝ) / (Q : ℝ) := by
    have h1 : (Q : ℝ) * (m : ℝ) ≤ (2 : ℝ) ^ k * (s.1 : ℝ) + (2 : ℝ) ^ k := by
      have : Q * m ≤ 2 ^ k * s.1 + 2 ^ k := by rw [mul_add, mul_one] at hdiv_gt; omega
      exact_mod_cast this
    have h2 : (1 : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ k := by
      rw [one_le_div h2k_rpos]; exact_mod_cast hm_lo
    have h3 : (m : ℝ) / (2 : ℝ) ^ k - 1 / (Q : ℝ) ≤ (s.1 : ℝ) / (Q : ℝ) := by
      have : ((m : ℝ) * (Q : ℝ) - (2 : ℝ) ^ k) / ((2 : ℝ) ^ k * (Q : ℝ)) ≤ (s.1 : ℝ) / (Q : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hQ_rpos]
        nlinarith
      have heq : (m : ℝ) / (2 : ℝ) ^ k - 1 / (Q : ℝ) =
          ((m : ℝ) * (Q : ℝ) - (2 : ℝ) ^ k) / ((2 : ℝ) ^ k * (Q : ℝ)) := by
        field_simp
      linarith
    nlinarith
  have hs_rpos : 0 < (s.1 : ℝ) / (Q : ℝ) := by
    have : 0 < s.1 := lt_of_lt_of_le (by decide : 0 < Q) hs_lo
    positivity
  have hphi0_le : phi 0 s ≤ Real.log (m : ℝ) := by
    simp only [phi, pow_zero, div_one]
    have h1 := Real.log_le_log hs_rpos hs_rle
    rw [Real.log_div (ne_of_gt hm_rpos) (ne_of_gt h2k_rpos), Real.log_pow] at h1
    change Real.log ((s.1 : ℝ) / (Q : ℝ)) + (k : ℝ) * Real.log 2 ≤ Real.log (m : ℝ)
    linarith
  have hphi0_ge : Real.log (m : ℝ) - 2 / (Q : ℝ) ≤ phi 0 s := by
    simp only [phi, pow_zero, div_one]
    have h1m : 0 < 1 - 1 / (Q : ℝ) := by
      have : (2 : ℝ) ≤ (Q : ℝ) := by norm_num [Q]
      have : 1 / (Q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
      linarith
    have h1 := Real.log_le_log (by positivity) hs_rge
    rw [Real.log_mul (ne_of_gt h1m) (by positivity),
      Real.log_div (ne_of_gt hm_rpos) (ne_of_gt h2k_rpos), Real.log_pow] at h1
    change Real.log (m : ℝ) - 2 / (Q : ℝ) ≤ Real.log ((s.1 : ℝ) / (Q : ℝ)) + (k : ℝ) * Real.log 2
    linarith [log_one_sub_inv_Q]
  obtain ⟨h52_lo, h52_hi, hphi52_lo, hphi52_hi⟩ := iter_inv s hs_lo hs_hi 52
  let v : ℕ := (stepFn^[52] s).2
  have hx52_lo : (1 : ℝ) ≤ ((stepFn^[52] s).1 : ℝ) / (Q : ℝ) := by
    rw [one_le_div hQ_rpos]; exact_mod_cast h52_lo
  have hx52_hi : ((stepFn^[52] s).1 : ℝ) / (Q : ℝ) < 2 := by
    rw [div_lt_iff₀ hQ_rpos]; exact_mod_cast h52_hi
  have hlogx_lo : 0 ≤ Real.log (((stepFn^[52] s).1 : ℝ) / (Q : ℝ)) :=
    Real.log_nonneg hx52_lo
  have hlogx_hi : Real.log (((stepFn^[52] s).1 : ℝ) / (Q : ℝ)) ≤ Real.log 2 :=
    Real.log_le_log (by linarith) (le_of_lt hx52_hi)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_bounds := abs_le.mp log_two_approx
  have hlog2_lo : (0.693147180559945299 : ℝ) ≤ Real.log 2 := by linarith
  have hlog2_hi : Real.log 2 ≤ (0.693147180559945319 : ℝ) := by linarith
  have hv_upper : ((v : ℝ) / (2 : ℝ) ^ 52) * Real.log 2 ≤ Real.log (m : ℝ) := by
    have h1 : phi 52 (stepFn^[52] s) ≤ Real.log (m : ℝ) := le_trans hphi52_hi hphi0_le
    dsimp only [phi] at h1
    change ((v : ℝ) / (2 : ℝ) ^ 52) * Real.log 2 ≤ Real.log (m : ℝ)
    have h2 : (v : ℝ) * Real.log 2 / (2 : ℝ) ^ 52 ≤ phi 52 (stepFn^[52] s) := by
      dsimp only [phi]
      have : (0 : ℝ) < (2 : ℝ) ^ 52 := by positivity
      rw [div_le_div_iff_of_pos_right this]
      linarith
    linarith [show ((v : ℝ) / (2 : ℝ) ^ 52) * Real.log 2 = (v : ℝ) * Real.log 2 / (2 : ℝ) ^ 52 by ring]
  have hv_lower : Real.log (m : ℝ) - 4 / (Q : ℝ) - Real.log 2 / (2 : ℝ) ^ 52 ≤
      ((v : ℝ) / (2 : ℝ) ^ 52) * Real.log 2 := by
    have h1 : Real.log (m : ℝ) - 4 / (Q : ℝ) ≤ phi 52 (stepFn^[52] s) := by
      have hsub : (2 - 2 / (2 : ℝ) ^ 52) / (Q : ℝ) ≤ 2 / (Q : ℝ) := by
        rw [div_le_div_iff_of_pos_right hQ_rpos]
        have : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ 52 := by positivity
        linarith
      have h4Q : (4 : ℝ) / (Q : ℝ) = 2 / (Q : ℝ) + 2 / (Q : ℝ) := by ring
      linarith
    dsimp only [phi] at h1
    have h2 : (Real.log (((stepFn^[52] s).1 : ℝ) / (Q : ℝ)) + (v : ℝ) * Real.log 2) / (2 : ℝ) ^ 52 ≤
        Real.log 2 / (2 : ℝ) ^ 52 + ((v : ℝ) / (2 : ℝ) ^ 52) * Real.log 2 := by
      have : (0 : ℝ) < (2 : ℝ) ^ 52 := by positivity
      rw [show Real.log 2 / (2 : ℝ) ^ 52 + ((v : ℝ) / (2 : ℝ) ^ 52) * Real.log 2 =
        (Real.log 2 + (v : ℝ) * Real.log 2) / (2 : ℝ) ^ 52 by ring]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt this)
    linarith
  have hv_bound : (v : ℝ) / (2 : ℝ) ^ 52 ≤ 61 := by
    have hm_log : Real.log (m : ℝ) ≤ 60 * Real.log 2 := by
      have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ 60 := by
        have : m ≤ 2 ^ 60 := le_trans hm2 (by decide)
        exact_mod_cast this
      calc Real.log (m : ℝ) ≤ Real.log ((2 : ℝ) ^ 60) := Real.log_le_log hm_rpos hm_le
        _ = 60 * Real.log 2 := by rw [Real.log_pow]; norm_num
    nlinarith
  -- Now compare integer division L m with 10^15 * log m
  let num : ℕ := 693147180559945309 * v
  let den : ℕ := 4503599627370496000
  have hden_pos : (0 : ℝ) < (den : ℝ) := by norm_num [den]
  have hL_le : ((num / den : ℕ) : ℝ) ≤ (num : ℝ) / (den : ℝ) := by
    rw [le_div_iff₀ hden_pos]
    exact_mod_cast Nat.div_mul_le_self num den
  have hL_ge : (num : ℝ) / (den : ℝ) - 1 < ((num / den : ℕ) : ℝ) := by
    have h1 : num < den * (num / den + 1) := by
      rw [mul_add, mul_one]
      have := Nat.div_add_mod num den
      have := Nat.mod_lt num (by decide : 0 < den)
      omega
    have h2 : (num : ℝ) < (den : ℝ) * (((num / den : ℕ) : ℝ) + 1) := by exact_mod_cast h1
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hden_pos]
    linarith
  have hratio : (num : ℝ) / (den : ℝ) =
      1000000000000000 * (((v : ℝ) / (2 : ℝ) ^ 52) *
        ((693147180559945309 : ℝ) / 1000000000000000000)) := by
    dsimp only [num, den]
    push_cast
    ring
  have happrox_err :
      |((v : ℝ) / (2 : ℝ) ^ 52) * ((693147180559945309 : ℝ) / 1000000000000000000) -
        ((v : ℝ) / (2 : ℝ) ^ 52) * Real.log 2| ≤ 61 / 10 ^ 17 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (v : ℝ) / (2 : ℝ) ^ 52),
      abs_sub_comm]
    calc
      ((v : ℝ) / (2 : ℝ) ^ 52) * |Real.log 2 - (693147180559945309 : ℝ) / 1000000000000000000|
        ≤ 61 * ((1 : ℝ) / 10 ^ 17) := by
          exact mul_le_mul hv_bound log_two_approx (abs_nonneg _) (by norm_num)
      _ = 61 / 10 ^ 17 := by ring
  have herr_bounds := abs_le.mp happrox_err
  have hQ_val : (Q : ℝ) = 18446744073709551616 := by norm_num [Q]
  rw [hQ_val] at hv_lower
  change |(((num / den : ℕ) : ℝ)) - 1000000000000000 * Real.log (m : ℝ)| ≤ 2
  rw [abs_le]
  constructor
  · linarith
  · linarith

end OMA.P_Erdos402_H1

theorem OMA.solution :
    OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 :=
  OMA.P_Erdos402_H1.solution_H1

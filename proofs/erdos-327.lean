import OMAStatements.S_erdos_327
/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Irving, Pietro Monticone, Robby Sneiderman, Guiseppe Sorge, Terence Tao,
Yan Yablonovskiy, Yi Yuan
-/
-- Mertens 第二定理。只需倒数和的显式余项。
namespace Mertens
open Nat hiding log log_pos
open Finset Filter Real Chebyshev intervalIntegral Asymptotics MeasureTheory Topology
open ArithmeticFunction hiding log
open scoped Nat.Prime
theorem sum_log_eq_log_factorial (N : ℕ) : ∑ n ∈ Ioc 0 N, log n = log N.factorial := by
  rw [← prod_Ico_id_eq_factorial, ← log_prod (by intros; simp; grind), prod_natCast]
  rfl
theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have (n : ℕ) : log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← floor_div_natCast]
theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) : ∑ n ∈ Ioc 0 ⌊x⌋₊, log n ≤ x * log x - x + log x + 1
    := by
  have h1 := floor_le (by linarith : 0 ≤ x)
  have h2 : 1 ≤ ⌊x⌋₊ := by simpa
  calc
    _ ≤ (∫ t in (1:ℕ)..⌊x⌋₊, log t) + log x := by
      rw [← Icc_add_one_left_eq_Ioc, ← sum_Ico_add_eq_sum_Icc (by simpa)]
      gcongr
      exact (strictMonoOn_log.monotoneOn.mono (by grind)).sum_le_integral_Ico h2
    _ ≤ (∫ t in 1..x, log t) + log x := by
      norm_cast; gcongr
      apply integral_mono_interval (by rfl) (mod_cast h2) h1 _ intervalIntegrable_log'
      exact ae_restrict_of_forall_mem (by measurability) (fun _ _ ↦ (log_pos (by grind)).le)
    _ = _ := by simp; ring
theorem sum_log_le' {x : ℝ} (hx : 1 ≤ x) : ∑ n ∈ Ioc 0 ⌊x⌋₊, log n ≤ x * log x := by
  linarith [sum_log_le hx, log_le_sub_one_of_pos (by linarith)]
theorem le_sum_log {x : ℝ} (hx : 1 ≤ x) :
    x * log x - x - log x + 1 ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, log n := by
  have : 1 ≤ ⌊x⌋₊ := by simpa
  calc
    _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
      rw [← Icc_add_one_left_eq_Ioc, zero_add, ← add_sum_Ioc_eq_sum_Icc this, cast_one,
      log_one, ← Ico_add_one_add_one_eq_Ioc, zero_add, ← sum_Ico_add']
      exact_mod_cast ((strictMonoOn_log.mono (by grind)).monotoneOn.integral_le_sum_Ico this).ge
    _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
      nth_rw 3 [integral_symm]
      rw [sub_neg_eq_add, integral_add_adjacent_intervals] <;> simp
    _ ≥ (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log x := by
      gcongr
      apply integral_mono_on (floor_le (by linarith)) (by simp) (by simp)
      intro _ _; rify at this; gcongr <;> grind
    _ ≥ _ := by
      have : 0 ≤ log x := log_nonneg hx
      have : x - ⌊x⌋₊ ≤ 1 := by linarith [lt_floor_add_one x]
      grw [integral_log, log_one, intervalIntegral.integral_const, smul_eq_mul, this]
      linarith
theorem le_sum_log' {x : ℝ} (hx : 1 ≤ x) : x * log x - 2 * x ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, log n := by
  linarith [le_sum_log hx, log_le_self (by linarith)]
theorem le_sum_log_nat {N : ℕ} : N * log N - N ≤ ∑ n ∈ Ioc 0 N, log n := by
  by_cases! hN : N = 0
  · simp [hN]
  have : 0 ≤ log N := by positivity
  have : 0 ≤ log (2 * Real.pi) := log_nonneg (by linarith [two_le_pi])
  grw [sum_log_eq_log_factorial, ← Stirling.le_log_factorial_stirling hN]
  linarith
private lemma inv_div_log_sq_nonneg {x t : ℝ} (ht : t ∈ Set.Ioi x) (hx : 1 < x)
    : 0 ≤ t⁻¹ / (log t)^2 := by
  have : 0 < t := by grind
  positivity
private lemma integrable_const_div_mul_log_sq {x : ℝ} (C : ℝ) (hx : 2 ≤ x) :
    IntegrableOn (fun t ↦ (t⁻¹ / (log t)^2) * C) (.Ioi x) volume :=
  (integrableOn_inv_div_log_sq_Ioi (by linarith)).mul_const _
private lemma integ_div_mul_log_sq {x : ℝ} (C : ℝ) (hx : 2 ≤ x) :
    ∫ (t : ℝ) in .Ioi x, (t⁻¹ / (log t)^2) * C = C / log x := by
  rw [MeasureTheory.integral_mul_const, integral_inv_div_log_sq_Ioi (by linarith)]
  field
class Weight where
  toFun : ℕ → ℝ
  map_zero' : toFun 0 = 0
  map_one' : toFun 1 = 0
  lowerBound : ℝ
  upperBound : ℝ
  le_first' : ∀ x ≥ 1, lowerBound ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, toFun n - log x
  first_le' : ∀ x ≥ 1, ∑ n ∈ Ioc 0 ⌊x⌋₊, toFun n - log x ≤ upperBound
  C₀ : ℝ
  toFun_bound (n : ℕ) : |toFun n| ≤ C₀ * log n / n
namespace Weight
noncomputable instance instCoefn : CoeFun Weight (fun _ ↦ ℕ → ℝ) where
  coe f := f.toFun
open intervalIntegral
variable [f : Weight] (x : ℝ) (N : ℕ)
@[simp]
lemma map_zero : f 0 = 0 := f.map_zero'
@[simp]
theorem map_one : f 1 = 0 := f.map_one'
noncomputable def E₁ := ∑ n ∈ Ioc 0 ⌊x⌋₊, f n - log x
lemma sum_eq : ∑ n ∈ Ioc 0 ⌊x⌋₊, f n = log x + E₁ x := by grind [E₁]
lemma sum_eq' : ∑ n ∈ Icc 0 ⌊x⌋₊, f n = log x + E₁ x := by
  simpa [← add_sum_Ioc_eq_sum_Icc] using sum_eq x
lemma sum_eq_nat : ∑ n ∈ Ioc 0 N, f n = log N + E₁ N := by simpa using sum_eq N
lemma le_first {t : ℝ} (ht : t ≥ 1) : lowerBound ≤ E₁ t := le_first' t ht
lemma first_le {t : ℝ} (ht : t ≥ 1) : E₁ t ≤ upperBound := first_le' t ht
lemma apply_bound (n : ℕ) : |f n| ≤ C₀ * log n / n := f.toFun_bound n
lemma hi_nonneg : 0 ≤ upperBound := by
  simpa [(by rfl : Icc 0 1 = {0, 1})] using first_le' 1 (by rfl)
lemma lo_nonpos : lowerBound ≤ 0 := by
  simpa [(by rfl : Icc 0 1 = {0, 1})] using le_first' 1 (by rfl)
lemma C₀_nonneg : 0 ≤ C₀ := by
  refine le_of_mul_le_mul_of_pos_right ?_ (by positivity : 0 < log (2 : ℕ) / (2 : ℕ))
  grw [← mul_div_assoc C₀, ← apply_bound 2]
  simp
noncomputable def C₁ := max (-lowerBound) upperBound
noncomputable def C₂ := upperBound - lowerBound
lemma C₁_nonneg : 0 ≤ C₁ := by simp [C₁, hi_nonneg, lo_nonpos]
lemma C₂_nonneg : 0 ≤ C₂ := by grind [C₂, hi_nonneg, lo_nonpos]
theorem E₁_bound {x : ℝ} (hx : 1 ≤ x) : |E₁ x| ≤ C₁ := by
  grw [abs_le, ← le_first hx, first_le hx]; grind [C₁]
theorem sum_sub_log_bound {x : ℝ} (hx : 1 ≤ x) : |∑ n ∈ Ioc 0 ⌊x⌋₊, f n - log x| ≤ C₁ := by
  simpa [sum_eq x] using E₁_bound hx
theorem sum_sub_log_bound_nat : |∑ n ∈ Ioc 0 N, f n - log N| ≤ C₁ := by
  by_cases! hN : N = 0
  · simp [hN, C₁_nonneg]
  simpa using sum_sub_log_bound (mod_cast (by omega) : 1 ≤ (N : ℝ))
theorem sum_sub_log_bounded : (fun x ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, f n - log x)
    =O[atTop] fun _ ↦ (1 : ℝ) := by
  simp only [isBigO_iff, norm_eq_abs, norm_one, mul_one, eventually_atTop]
  exact ⟨C₁, 1, fun _ ↦ sum_sub_log_bound⟩
theorem sum_sub_log_bounded_nat : (fun N ↦ ∑ n ∈ Ioc 0 N, f n - log N)
    =O[atTop] fun _ ↦ (1 : ℝ) := by
  convert! sum_sub_log_bounded.comp_tendsto tendsto_natCast_atTop_atTop
  simp
theorem sum_asymp : (∑ n ∈ Ioc 0 ⌊·⌋₊, f n) ~[atTop] log :=
  sum_sub_log_bounded.trans_isLittleO (isLittleO_const_log_atTop)|>.isEquivalent
theorem sum_asymp_nat : (∑ n ∈ Ioc 0 ·, f n) ~[atTop] (log ↑·) := by
  convert! sum_asymp.comp_tendsto tendsto_natCast_atTop_atTop
  simp
noncomputable def M := (∫ t in .Ioi 2, (t⁻¹ / (log t)^2) * E₁ t) + 1 - log (log 2)
noncomputable def E₂ := ∑ n ∈ Icc 0 ⌊x⌋₊, (log n)⁻¹ * f n - log (log x) - M
lemma sum_div_log_eq' : ∑ n ∈ Icc 0 ⌊x⌋₊, (log n)⁻¹ * f n = log (log x) + M + E₂ x := by
  grind [E₂]
lemma sum_div_log_eq : ∑ n ∈ Ioc 0 ⌊x⌋₊, (log n)⁻¹ * f n = log (log x) + M + E₂ x := by
  simpa [← add_sum_Ioc_eq_sum_Icc, map_zero] using sum_div_log_eq' x
lemma integrable_mul_E₁ {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn (fun t ↦ (t⁻¹ / (log t)^2) * E₁ t) (.Ioi x) volume := by
  apply Integrable.mono (integrable_const_div_mul_log_sq C₁ hx)
  · exact Measurable.aestronglyMeasurable (by unfold E₁; fun_prop)
  filter_upwards [ae_restrict_mem (by measurability)] with t ht
  simp only [Set.mem_Ioi, norm_mul, norm_eq_abs] at ht ⊢
  have : 0 < log t := log_pos (by linarith)
  grw [f.E₁_bound (by linarith), le_abs_self f.C₁]
theorem M_bounds :
    M ≤ upperBound / log 2 + 1 - log (log 2) ∧ lowerBound / log 2 + 1 - log (log 2) ≤ M := by
  unfold M
  rw [← integ_div_mul_log_sq _ (by rfl), ← integ_div_mul_log_sq _ (by rfl)]
  have := integrable_mul_E₁ (by rfl)
  have : NullMeasurableSet (.Ioi (2 : ℝ)) volume := by measurability
  constructor <;> gcongr with t ht
  exacts [integrable_const_div_mul_log_sq _ (by rfl),
          inv_div_log_sq_nonneg ht (by norm_num), first_le (by grind),
          integrable_const_div_mul_log_sq _ (by rfl),
          inv_div_log_sq_nonneg ht (by norm_num), le_first (by grind)]
theorem E₂_eq {x : ℝ} (hx : 2 ≤ x) :
    E₂ x = (log x)⁻¹ * E₁ x - ∫ t in .Ioi x, (t⁻¹ / (log t)^2) * E₁ t := by
  have hcont : ContinuousOn (fun t ↦  -t⁻¹ / log t ^ 2) (.Icc 2 x) := by
    fun_prop (disch := grind [log_ne_zero])
  have : 0 < log x := log_pos (by linarith)
  suffices ∫ t in 2..x, (t⁻¹ / (log t)^2) * E₁ t = ∑ n ∈ Icc 0 ⌊x⌋₊, (log n)⁻¹ * f n -
    (log x)⁻¹ * (∑ n ∈ Icc 0 ⌊x⌋₊, f n) - log (log x) + log (log 2) by
    have := integral_interval_add_Ioi (integrable_mul_E₁ (by rfl)) (integrable_mul_E₁ hx)
    have : (log x)⁻¹ * E₁ x = (log x)⁻¹ * (∑ n ∈ Icc 0 ⌊x⌋₊, f n) - 1 := by
      rw [sum_eq']; field_simp; abel
    unfold E₂ M; linarith
  have : ∫ (t : ℝ) in 2..x, (t⁻¹ / (log t)^2) * ∑ n ∈ Icc 0 ⌊t⌋₊, f n =
      (∫ (t : ℝ) in 2..x, (t⁻¹ / (log t)^2) * log t)
      + ∫ (t : ℝ) in 2..x, (t⁻¹ / (log t)^2) * E₁ t := by
    simp only [sum_eq', mul_add]
    apply intervalIntegral.integral_add
    <;> rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    · apply (ContinuousOn.integrableOn_Icc _).mono_set Set.Ioc_subset_Icc_self
      fun_prop (disch := grind [log_ne_zero])
    · apply Integrable.mono (g := fun t ↦ t⁻¹ / (log 2 ^ 2) * C₁)
      · apply (ContinuousOn.integrableOn_Icc _).mono_set Set.Ioc_subset_Icc_self
        fun_prop (disch := grind)
      · exact Measurable.aestronglyMeasurable (by unfold E₁; fun_prop)
      · filter_upwards [ae_restrict_mem (by measurability)] with t ht
        simp only [norm_mul, norm_eq_abs, Set.mem_Ioc] at ht ⊢
        grw [f.E₁_bound (by linarith), le_abs_self f.C₁]
        have : 0 < t := by linarith
        gcongr; order
  have : ∫ (t : ℝ) in 2..x, (t⁻¹ / (log t)^2) * log t = log (log x) - log (log 2) := by
    rw [← integral_inv_div_log (by norm_num) (by linarith)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by grind [Set.uIcc_of_le, log_pos]
  rw [sum_mul_eq_sub_integral_mul₁ _ map_zero map_one x (f := fun t ↦ (log t)⁻¹)]
  · suffices ∫ t in .Ioc 2 x, deriv (fun t ↦ (log t)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, f k =
        - ∫ t in 2..x, (t⁻¹ / (log t)^2) * ∑ n ∈ Icc 0 ⌊t⌋₊, f n by linarith
    rw [← intervalIntegral.integral_neg, integral_of_le hx]
    exact setIntegral_congr_fun (by measurability) (fun _ _ ↦ by simp [field])
  · intro t _
    have : log t ≠ 0 := log_ne_zero.mpr (by grind)
    fun_prop (disch := grind)
  · exact ContinuousOn.integrableOn_Icc (by simpa using hcont)
theorem E₂_bound {x : ℝ} (hx : 2 ≤ x) : |f.E₂ x| ≤ C₂ / log x := by
  have hx' : 1 < x := by linarith
  have := log_pos hx'
  have := f.integrable_mul_E₁ hx
  have : NullMeasurableSet (.Ioi x) volume := by measurability
  rw [f.E₂_eq hx, abs_le, C₂]
  constructor
  · calc
      _ ≥ (log x)⁻¹ * lowerBound - ∫ t in .Ioi x, (t⁻¹ / (log t)^2) * upperBound := by
        gcongr with t ht
        exacts [le_first hx'.le, integrable_const_div_mul_log_sq _ hx,
          inv_div_log_sq_nonneg ht hx', first_le (by grind)]
      _ = _ := by rw [integ_div_mul_log_sq _ hx]; simp [field]
  · calc
      _ ≤ (log x)⁻¹ * upperBound - ∫ t in .Ioi x, (t⁻¹ / (log t)^2) * lowerBound := by
        gcongr with t ht
        exacts [first_le hx'.le, integrable_const_div_mul_log_sq _ hx,
          inv_div_log_sq_nonneg ht hx', le_first (by grind)]
      _ = _ := by rw [integ_div_mul_log_sq _ hx]; simp [field]
private theorem E₂_bound_weak {x : ℝ} (hx : 1 ≤ x) :
   |f.E₂ x| ≤ |log (log x)| + |M| + C₂ / log 2 := by
  have := C₂_nonneg
  rcases le_or_gt 2 x with hx' | hx'
  · grw [E₂_bound hx', hx', le_add_iff_nonneg_left]
    positivity
  unfold E₂
  grw [abs_sub, abs_sub, sum_eq_zero, abs_zero, zero_add, le_add_iff_nonneg_right]
  · exact div_nonneg C₂_nonneg (log_nonneg (by grind))
  intro n hn
  grw [mem_Icc, le_floor_iff (by linarith), hx'] at hn
  have : n = 0 ∨ n = 1 := by norm_cast at hn; omega
  rcases this with rfl | rfl <;> simp
theorem sum_div_log_sub_sub_bound {x : ℝ} (hx : 2 ≤ x) :
    |∑ n ∈ Ioc 0 ⌊x⌋₊, (log n)⁻¹ * f n - log (log x) - M| ≤ C₂ / log x := by
  grw [← E₂_bound hx, sum_div_log_eq x]; ring_nf; simp
theorem sum_div_log_sub_sub_bound_nat (hN : 2 ≤ N) :
    |∑ n ∈ Ioc 0 N, (log n)⁻¹ * f n - log (log N) - M| ≤ C₂ / log N := by
  simpa using sum_div_log_sub_sub_bound (mod_cast (by omega) : 2 ≤ (N : ℝ))
end Weight
section ConstructWeights
variable (x : ℝ) (N : ℕ)
noncomputable def vonMangoldtFun : ℕ → ℝ := fun n ↦ Λ n / n
noncomputable def primeFun : ℕ → ℝ := fun n ↦ if n.Prime then log n / n else 0
private lemma sum_prime_eq' : ∑ n ∈ Ioc 0 N, primeFun n = ∑ p ∈ primesLE N, log p / p := by
  simp [primeFun, primesLE_eq_filter_Ioc_zero, sum_filter]
private lemma le_mul_sum_vonMangoldt {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n ≤ x * ∑ n ∈ Ioc 0 ⌊x⌋₊, vonMangoldtFun n := calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by simp [mul_sum, vonMangoldtFun]; ring_nf
  _ ≥ _ := by
    rw [sum_log_eq_sum_mangoldt]
    gcongr
    exact floor_le <| div_nonneg (by linarith) (by linarith)
private lemma mul_sum_prime_le :
    x * ∑ n ∈ Ioc 0 ⌊x⌋₊, primeFun n ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, log n + θ x := calc
  _ = ∑ p ∈ primesLE ⌊x⌋₊, log p * (x / p) := by rw [sum_prime_eq', mul_sum]; ring_nf
  _ ≤ ∑ p ∈ primesLE ⌊x⌋₊, log p * (⌊x / p⌋₊ + 1) := by gcongr; exact lt_floor_add_one _|>.le
  _ = ∑ p ∈ primesLE ⌊x⌋₊, log p * ⌊x / p⌋₊ + θ x := by
    simp [mul_add, sum_add_distrib, theta, primesLE_eq_filter_Ioc_zero]
  _ ≤ _ := by
    rw [sum_log_eq_sum_mangoldt, primesLE_eq_filter_Ioc_zero, sum_filter]
    gcongr
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    positivity
private lemma sum_prime_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, primeFun n ≤ log x + log 4 := by
  apply le_of_mul_le_mul_left _ (by linarith : 0 < x)
  grw [mul_sum_prime_le, theta_le_log4_mul_x (by linarith), sum_log_le' hx]
  simp [field]
noncomputable def e₁ : ℕ → ℝ := fun p ↦ if p.Prime then log p / (p * (p - 1)) else 0
noncomputable def E₁ : ℝ := ∑' p : ℕ, e₁ p
theorem e₁_nonneg (p : ℕ) : 0 ≤ e₁ p := by
  unfold e₁
  split_ifs with h
  · have : 1 ≤ (p : ℝ) := mod_cast h.one_le
    positivity
  simp
theorem e₁_summable : Summable e₁ := by
  refine (summable_one_div_nat_rpow.mpr (by norm_num : 1 < (3 : ℝ) / 2) |>.const_div
    4).of_nonneg_of_le e₁_nonneg fun p ↦ ?_
  unfold e₁
  split_ifs with h
  · have : 2 ≤ (p : ℝ) := mod_cast h.two_le
    have denom : p * ((p : ℝ) - 1) ≥ p ^ 2 / 2 := by nlinarith
    grw [log_le_rpow_div (cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2), denom]
    · field_simp
      rw [mul_assoc, ← rpow_add (by positivity)]
      ring_nf; norm_cast
    grind
  · positivity
theorem E₁_nonneg : 0 ≤ E₁ := tsum_nonneg e₁_nonneg
theorem E₁_le : E₁ ≤ 1 := by
  refine e₁_summable.tsum_le_of_sum_range_le (fun N ↦ ?_)
  have : ∑ n ∈ range N, _ ≤ ∑ n ∈ range (2 * N + 5), _ :=
    sum_le_sum_of_subset_of_nonneg (by grind) (fun n _ _ ↦ e₁_nonneg n)
  have : ∑ n ∈ range (2 * N + 5), e₁ n = log 2 / 2 + log 3 / 6 + ∑ n ∈ .Ico 5 (2 * N + 5), e₁ n
      := by
    convert sum_union (s₁ := {0,1,2,3,4}) (s₂ := .Ico 5 (2 * N + 5)) (by grind [disjoint_left])
    · ext; simp; omega
    norm_num [e₁]
  have : ∑ n ∈ .Ico 5 (2 * N + 5), e₁ n = ∑ n ∈ .range N, e₁ (2 * n + 5) := by
    apply (sum_of_injOn (2 * · + 5) (by intro; grind) (by intro; grind) _ (by simp)).symm
    simp only [mem_Ico, coe_range, Set.mem_image, Set.mem_Iio, not_exists, e₁, ite_eq_right_iff]
    intro p _ h hp
    obtain ⟨ m, rfl ⟩ := hp.odd_of_ne_two (by omega)
    specialize h (m - 2)
    omega
  let g : ℝ → ℝ := fun t ↦ log (2 * t + 3) / (2 * t + 3) ^ 2
  have : ∑ n ∈ .range N, e₁ (2 * n + 5) ≤ (5 / 4) * ∑ n ∈ .range N, g (n + 1) := by
    simp only [e₁, g, cast_add, cast_mul, cast_ofNat, mul_sum]
    gcongr with i _
    ring_nf
    have : 0 ≤ log (5 + (i : ℝ) * 2) := log_nonneg (by norm_cast; omega)
    split_ifs
    · field_simp; ring_nf; gcongr <;> norm_num
    positivity
  have : ∑ n ∈ .range N, g (n + 1) ≤ ∫ x in 0..N, g x := by
    convert (antitoneOn_of_deriv_nonpos (convex_Icc 0 _) ..).sum_le_integral (a := N) (f := g)
        using 1
    · simp
    · simp
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      simp only [Set.mem_Icc, g] at ht ⊢
      have : (2 * t + 3) ≠ 0 := by linarith
      fun_prop (disch := grind)
    · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
      rw [interior_Icc, Set.mem_Ioo] at ht
      have : (2 * t + 3) ^ 2 ≠ 0 := by simp; linarith
      fun_prop (disch := grind)
    · intro t ht
      simp at ht
      rw [deriv_fun_div (by fun_prop (disch := grind)) (by fun_prop) (by simp; grind),
        deriv_comp_mul_left 2 (fun t ↦ log (t + 3)), deriv_comp_add_const,
        deriv_comp_mul_left 2 (fun t ↦ (t + 3) ^ 2)]
      simp
      field_simp
      have : 0 ≤ 2 * t + 3 := by linarith
      have : 1 ≤ 2 * log (2 * t + 3) := by grw [← ht.1]; simp; linarith [log_three_gt_d9]
      grw [this]; simp
  have : ∫ x in 0..N, g x ≤ (log 3 + 1) / 6 := by
    let f : ℝ → ℝ := fun t ↦ (-log (2 * t + 3) - 1) / (2 * (2 * t + 3))
    have {x : ℝ} (hx : 0 ≤ x) : HasDerivAt f (g x) x := by
      have : HasDerivAt (2 * · + 3) 2 x := HasDerivAt.add_const _ (hasDerivAt_const_mul 2)
      convert! HasDerivAt.comp x ?_ this (h₂ := fun t ↦ (-log t - 1) / (2 * t))
        (h₂' := log (2 * x + 3) / (2 * (2 * x + 3)^2)) using 1
      · grind
      convert! HasDerivAt.fun_div (c' := -1 / (2 * x + 3)) _ (hasDerivAt_const_mul 2) _ using 1
      · field
      · convert! hasDerivAt_log (by linarith : 2 * x + 3 ≠ 0)|>.neg.sub_const _ using 1
        grind
      linarith
    have hN : 0 ≤ (N : ℝ) := cast_nonneg' N
    rw [integral_eq_sub_of_hasDerivAt (f := f)]
    · simp [f]; field_simp; grind [log_nonneg]
    · simp; grind
    · exact ContinuousOn.log (f := (2 * · + 3)) (by fun_prop) (by simp; grind)|>.div₀
        (by fun_prop) (by simp; grind)|>.intervalIntegrable
  linarith [log_two_lt_d9, log_three_lt_d9]
theorem sum_vonMangoldt_le_sum_prime_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ primesLE ⌊x⌋₊, log p / p + E₁ := by
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, sum_PrimePow_eq_sum_sum _
    (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ primesLE ⌊x ^ (1 / (k : ℝ))⌋₊, log p / (p ^ k : ℕ) := by
    simp only [primesLE_eq_filter_Ioc_zero]
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Prime.pow_minFac (by simp_all) (by grind)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ primesLE ⌊x⌋₊, log p / (p ^ k : ℕ) := by
    simp only [primesLE_eq_filter_Ioc_zero]
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    rw [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ primesLE ⌊x⌋₊, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg _ fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
    grw [← le_max_right]
  _ = ∑ p ∈ primesLE ⌊x⌋₊, log p / p +
      ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ primesLE ⌊x⌋₊, log p / (p ^ k : ℕ) := by
    simp [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
  _ ≤ _ := by
    gcongr
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊, e₁ p := by
      unfold e₁
      rw [← sum_filter, ← primesLE_eq_filter_Ioc_zero, sum_comm]
      gcongr with p hp
      simp_rw [← mul_one_div (log p), cast_pow, ← one_div_pow, ← mul_sum]
      rw [primesLE_eq_filter_Ioc_zero, mem_filter, mem_Ioc] at hp
      gcongr
      grw [← Ico_add_one_add_one_eq_Ioc, geom_sum_Ico_le_of_lt_one (by simp)]
      · have : 0 < (p : ℝ) := mod_cast hp.1.1.pos
        norm_num; field_simp; simp
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := e₁_summable.sum_le_tsum _ fun p _ ↦ e₁_nonneg p
noncomputable abbrev Weight.vonMangoldt : Weight := {
  toFun := vonMangoldtFun
  map_zero' := by simp [vonMangoldtFun]
  map_one' := by simp [vonMangoldtFun]
  lowerBound := -2
  upperBound := log 4 + 1
  le_first' x hx := by
    suffices x * (log x - 2) ≤ x * ∑ n ∈ Ioc 0 ⌊x⌋₊, vonMangoldtFun n by
      linarith [le_of_mul_le_mul_left this (by linarith)]
    grw [← le_mul_sum_vonMangoldt (by linarith), ← le_sum_log' hx]
    grind [Real.log_le_self]
  first_le' x hx := by
    unfold vonMangoldtFun
    linarith [sum_prime_le hx, E₁_le, sum_vonMangoldt_le_sum_prime_add_E₁ hx, sum_prime_eq' ⌊x⌋₊]
  C₀ := 1
  toFun_bound n := by
    unfold vonMangoldtFun
    grw [abs_of_nonneg (by positivity), one_mul, vonMangoldt_le_log]
}
@[simp]
lemma Weight.vonMangoldt_apply : vonMangoldt N = Λ N / N := rfl
@[simp]
lemma Weight.vonMangoldt_lowerBound_eq : vonMangoldt.lowerBound = -2 := rfl
@[simp]
lemma Weight.vonMangoldt_upperBound_eq : vonMangoldt.upperBound = log 4 + 1 := rfl
@[simp]
lemma Weight.vonMangoldt_C₁_eq : vonMangoldt.C₁ = log 4 + 1 := by
  simp [C₁]; linarith [log_four_eq, log_two_gt_d9]
@[simp]
lemma Weight.vonMangoldt_C₂_eq : vonMangoldt.C₂ = log 4 + 3 := by simp [C₂]; linarith
noncomputable abbrev Weight.prime : Weight := {
  toFun := primeFun
  map_zero' := by simp [primeFun]
  map_one' := by simp [primeFun]
  lowerBound := -3
  upperBound := log 4
  le_first' x hx := by
    have : -2 ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n - log x := Weight.vonMangoldt.le_first' x hx
    linarith [E₁_le, sum_vonMangoldt_le_sum_prime_add_E₁ hx, sum_prime_eq' ⌊x⌋₊]
  first_le' x hx := by linarith [sum_prime_le hx]
  C₀ := 1
  toFun_bound n := by
    unfold primeFun
    split_ifs
    · rw [abs_of_nonneg, one_mul]; positivity
    · rw [abs_zero]; positivity
}
lemma sum_prime_eq : ∑ n ∈ Ioc 0 N, Weight.prime n = ∑ p ∈ primesLE N, log p / p :=
  sum_prime_eq' N
@[simp]
lemma Weight.prime_apply : prime N = if N.Prime then log N / N else 0 := rfl
@[simp]
lemma Weight.prime_lowerBound_eq : prime.lowerBound = -3 := rfl
@[simp]
lemma Weight.prime_upperBound_eq : prime.upperBound = log 4 := rfl
@[simp]
lemma Weight.prime_C₁_eq : prime.C₁ = 3 := by simp [C₁]; linarith [log_four_eq, log_two_lt_d9]
@[simp]
lemma Weight.prime_C₂_eq : prime.C₂ = log 4 + 3 := by simp [C₂]
end ConstructWeights
open Weight
section SecondTheorem
variable {x : ℝ} {N : ℕ}
private lemma Weight.prime_sum_inv_log_mul_eq :
    ∑ n ∈ Ioc 0 N, (log n)⁻¹ * Weight.prime n = ∑ p ∈ primesLE N, 1 / (p : ℝ) := by
  simp only [prime_apply, mul_ite, mul_zero, primesLE_eq_filter_Ioc_zero, sum_filter]
  congr! 2 with p _ hp
  have := hp.log_pos
  field_simp (disch := positivity)
theorem sum_prime_inv_sub_sub_bound (hx : 2 ≤ x) :
    |∑ p ∈ primesLE ⌊x⌋₊, 1 / (p : ℝ) - log (log x) - prime.M| ≤ (log 4 + 3) / log x := by
  simpa only [prime_sum_inv_log_mul_eq, prime_C₂_eq] using prime.sum_div_log_sub_sub_bound hx
theorem sum_prime_inv_sub_sub_bound_nat (hN : 2 ≤ N) :
    |∑ p ∈ primesLE N, 1 / (p : ℝ) - log (log N) - prime.M| ≤ (log 4 + 3) / log N := by
  simpa using sum_prime_inv_sub_sub_bound (x := N) (mod_cast hN)
end SecondTheorem
end Mertens

/-
本题的构造和以下形式化推导改编自 Donald Della Pietra 的
A positive-density improvement over the odd numbers in Erdős Problem 327
https://github.com/donalddellapietra/erdos-327-proof (a7201442f71af90a8e7b930f993c8eec69f685cf).
依赖裁剪并重排至单文件，缩短标识符，另证 Euler 乘积下界。
上方 Mertens 引理节选、改编自 teorth/mathlib4, Mathlib/NumberTheory/Mertens.lean
(da1f94df976c7cd38117281c57d6ee3046c8d104)。

证明路线
在 [1,2N] 中保留一批奇数，并加入 2B。B 取自 [N/2,N] 中不含小素因子的数。
按带重数的素因子个数给冲突边定向，删除有低秩邻点的端点，再删去与 2B 冲突的奇数。
对两种冲突分别参数化，分块筛法给出删去的元素数上界。总损失小于加入的偶数数目。
最后在 ⌊X/2⌋ 处应用这一构造，并减小常数以吸收取整误差。
为满足单文件大小限制，章节名沿用来源模块名。dy j = 2^j，rho L 是粗数密度。
A2 为截断素因子计数，A6 为筛半径，AD 为筛界，A8 与 AU 为两类素因子计数的斜率。
-/
noncomputable section

-- Mertens
namespace E3.A3
open Real Finset
def B2:ℝ:=
 exp (-(Mertens.Weight.prime.M)-(log 4+3)/log 2-2)
lemma Ds:0<B2:=exp_pos _
lemma JU {N:ℕ} (hN:2≤ N):
  B2/log N≤ ∏p∈Nat.primesLE N,(1-(1:ℝ)/p):=by
 have h:(2:ℝ)≤ N:=by exact_mod_cast hN
 have hl:0<log (N:ℝ):=log_pos (by linarith)
 have hm:=(abs_le.mp (Mertens.sum_prime_inv_sub_sub_bound_nat hN)).2
 have hp (p:ℕ) (hp:p∈Nat.primesLE N):(2:ℝ)≤ p:=
  by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
 have he:(log 4+3)/log N≤ (log 4+3)/log 2:=
  div_le_div_of_nonneg_left (by positivity) (log_pos (by norm_num)) (log_le_log (by norm_num) h)
 have hs:(∑p∈Nat.primesLE N,((p:ℝ)^2)⁻¹)≤ 1:=by
  have hB:Nat.primesLE N⊆Ioc 1 N:=by
   intro p hA
   obtain ⟨a,b⟩:=Nat.mem_primesLE.mp hA
   exact mem_Ioc.mpr ⟨b.one_lt,a⟩
  refine (sum_le_sum_of_subset_of_nonneg hB (fun i _ _=>by positivity)).trans ?_
  refine (sum_Ioc_inv_sq_le_sub (α:=ℝ) one_ne_zero (show 1≤ N by omega)).trans ?_
  simp
 have hb:(∑p∈Nat.primesLE N,(-1/(p:ℝ)-2*((p:ℝ)^2)⁻¹))≤
   ∑p∈Nat.primesLE N,log (1-1/(p:ℝ)):=by
  apply sum_le_sum
  intro p hA
  have h2:=hp p hA
  have h3:0<1-1/(p:ℝ):=sub_pos.mpr ((div_lt_iff₀ (by linarith)).mpr (by linarith))
  have hh:=log_le_sub_one_of_pos (inv_pos.mpr h3)
  rw [log_inv] at hh
  have hi:(1-1/(p:ℝ))⁻¹-1≤ 1/(p:ℝ)+2*((p:ℝ)^2)⁻¹:=by
   have ht:0<(p:ℝ):=by linarith
   rw [show 1-1/(p:ℝ)=(p-1:ℝ)/p by field_simp]
   have:0<(p:ℝ)-1:=by linarith
   field_simp
   linarith
  rw [neg_div]
  linarith
 simp only [neg_div,sum_sub_distrib,sum_neg_distrib,←mul_sum] at hb
 unfold B2
 rw [←exp_log hl,←exp_sub,←log_le_log_iff (exp_pos _) (prod_pos (fun p hA=>
  sub_pos.mpr ((div_lt_iff₀ (by linarith [hp p hA])).mpr (by linarith [hp p hA])))),
  log_exp,log_prod]
 ·linarith
 intro p hA
 exact (sub_pos.mpr ((div_lt_iff₀ (by linarith [hp p hA])).mpr (by linarith [hp p hA]))).ne'
end E3.A3

-- MeanValue
namespace E3.A3
open Finset Real
def Bs (g:ℕ→ℝ) (Y:ℕ):ℝ:=
 ∑n∈Icc 1 Y,g n
def Bq (g:ℕ→ℝ) (Y:ℕ):ℝ:=
 ∑n∈Icc 1 Y,g n/n
def C7 (g:ℕ→ℝ):
  ArithmeticFunction ℝ where
 toFun n:=if n=0 then 0 else g n/n
 map_zero':=by simp
@[simp] lemma RJ (g:ℕ→ℝ):
  C7 g 0=0:=by
 simp [C7]
lemma EW {g:ℕ→ℝ}
  {n:ℕ} (hn:n≠0):
  C7 g n=g n/n:=by
 simp [C7,hn]
lemma JV
  {g:ℕ→ℝ} (hC:g 1=1)
  (hD:∀ {a b:ℕ},Nat.Coprime a b→
   g (a*b)=g a*g b):
  (C7 g).IsMultiplicative:=by
 refine ⟨by simp [C7,hC],?_⟩
 intro a b hA
 by_cases ha:a=0
 ·subst a
  simp [C7]
 by_cases hb:b=0
 ·subst b
  simp [C7]
 have hB:a*b≠0:=Nat.mul_ne_zero ha hb
 simp only [EW hB,
  EW ha,EW hb,
  hD hA]
 push_cast
 field_simp
def F3 (Y:ℕ):Finset (ℕ×ℕ):=
 ((Icc 1 Y)×ˢ (Icc 1 Y)).filter fun x↦x.1*x.2≤ Y
@[simp] lemma FP {Y:ℕ} {x:ℕ×ℕ}:
  x∈F3 Y↔
   1≤ x.1∧1≤ x.2∧x.1*x.2≤ Y:=by
 simp only [F3,mem_filter,mem_product,mem_Icc]
 constructor
 ·rintro ⟨⟨⟨hB,_hxY1⟩,⟨hC,_hxY2⟩⟩,hA⟩
  exact ⟨hB,hC,hA⟩
 ·rintro ⟨hB,hC,hA⟩
  exact ⟨⟨⟨hB,le_trans (Nat.le_mul_of_pos_right _ hC) hA⟩,
   ⟨hC,le_trans (Nat.le_mul_of_pos_left _ hB) hA⟩⟩,hA⟩
lemma JW
  (f:ℕ×ℕ→ℝ) (Y:ℕ):
  (∑n∈Icc 1 Y,∑x∈n.divisorsAntidiagonal,f x)=
   ∑x∈F3 Y,f x:=by
 rw [Finset.sum_sigma']
 apply Finset.sum_bij (fun x _↦x.2)
 ·intro x hx
  rw [mem_sigma] at hx
  rw [FP]
  have hC:=Nat.mem_divisorsAntidiagonal.mp hx.2
  have hn:=mem_Icc.mp hx.1
  have hD:x.2.1*x.2.2≠0:=by
   intro hH
   apply hC.2
   rw [←hC.1,hH]
  exact ⟨Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero_iff.mp hD).1,
   Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero_iff.mp hD).2,
   by simpa [hC.1] using hn.2⟩
 ·intro x₁ hF x₂ hG hA
  rw [mem_sigma] at hF hG
  have h₁:=(Nat.mem_divisorsAntidiagonal.mp hF.2).1
  have h₂:=(Nat.mem_divisorsAntidiagonal.mp hG.2).1
  apply Sigma.ext
  ·exact h₁.symm.trans
    ((congrArg (fun z:ℕ×ℕ↦z.1*z.2) hA).trans h₂)
  ·exact heq_of_eq hA
 ·intro x hx
  have hE:=FP.mp hx
  refine ⟨⟨x.1*x.2,x⟩,?_,rfl⟩
  rw [mem_sigma]
  have hB:=Nat.mul_ne_zero
   (Nat.one_le_iff_ne_zero.mp hE.1)
   (Nat.one_le_iff_ne_zero.mp hE.2.1)
  exact ⟨mem_Icc.mpr
    ⟨Nat.one_le_iff_ne_zero.mpr hB,hE.2.2⟩,
   Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hB⟩⟩
 ·intro x hx
  rfl
lemma JX
  (f:ℕ→ℕ→ℝ) (Y:ℕ):
  (∑x∈F3 Y,f x.1 x.2)=
   ∑m∈Icc 1 Y,∑d∈Icc 1 (Y/m),f d m:=by
 rw [Finset.sum_sigma']
 symm
 apply Finset.sum_bij (fun x _↦(x.2,x.1))
 ·intro x hx
  rw [mem_sigma] at hx
  have hm:=mem_Icc.mp hx.1
  have hd:=mem_Icc.mp hx.2
  rw [FP]
  exact ⟨hd.1,hm.1,(Nat.le_div_iff_mul_le hm.1).mp hd.2⟩
 ·intro x₁ hC x₂ hD hA
  cases x₁
  cases x₂
  simp_all
 ·intro x hx
  have hB:=FP.mp hx
  refine ⟨⟨x.2,x.1⟩,?_,by simp⟩
  rw [mem_sigma]
  exact ⟨mem_Icc.mpr ⟨hB.2.1,
   le_trans (Nat.le_mul_of_pos_left _ hB.1) hB.2.2⟩,
   mem_Icc.mpr ⟨hB.1,
    (Nat.le_div_iff_mul_le hB.2.1).mpr hB.2.2⟩⟩
 ·intro x hx
  rfl
lemma JY
  {g:ℕ→ℝ} (hg:∀ n,0≤ g n) (Y:ℕ):
  Bq g Y≤
   ∑d∈Y.factorial.divisors,C7 g d:=by
 unfold Bq
 calc
  (∑n∈Icc 1 Y,g n/n)
    =∑n∈Icc 1 Y,C7 g n:=by
     apply sum_congr rfl
     intro n hn
     exact (EW
      (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hn).1)).symm
  _≤ ∑d∈Y.factorial.divisors,C7 g d:=by
   apply sum_le_sum_of_subset_of_nonneg
   ·intro n hn
    rw [Nat.mem_divisors]
    exact ⟨Nat.dvd_factorial (mem_Icc.mp hn).1 (mem_Icc.mp hn).2,
     Nat.factorial_ne_zero Y⟩
   ·intro n hA _
    have hB:0<n:=Nat.pos_of_dvd_of_pos
     (Nat.dvd_of_mem_divisors hA) (Nat.factorial_pos Y)
    rw [EW hB.ne']
    exact div_nonneg (hg n) (by positivity)
lemma JZ
  {f:ArithmeticFunction ℝ} (hf:f.IsMultiplicative)
  (Y:ℕ):
  (∑d∈Y.factorial.divisors,f d)=
   Y.factorial.factorization.prod fun p e↦
    ∑k∈range (e+1),f (p^k):=by
 rw [←ArithmeticFunction.coe_mul_zeta_apply,
  (hf.mul ArithmeticFunction.isMultiplicative_zeta.natCast).multiplicative_factorization
   (f*(ArithmeticFunction.zeta:ArithmeticFunction ℝ))
   (Nat.factorial_ne_zero Y)]
 apply Finsupp.prod_congr
 intro p hp
 rw [ArithmeticFunction.coe_mul_zeta_apply,
  Nat.sum_divisors_prime_pow
   (Nat.prime_of_mem_primeFactors
    (by simpa [Nat.support_factorization] using hp))]
lemma Ja
  {g:ℕ→ℝ} (hg:∀ n,0≤ g n)
  (hA:g 1=1)
  (hB:∀ {a b:ℕ},Nat.Coprime a b→
   g (a*b)=g a*g b)
  (Y:ℕ):
  Bq g Y≤
   Y.factorial.factorization.prod fun p e↦
    ∑k∈range (e+1),C7 g (p^k):=by
 calc
  Bq g Y
    ≤ ∑d∈Y.factorial.divisors,C7 g d:=
   JY hg Y
  _=_:=JZ
   (JV hA hB) Y
lemma Jc
  {g:ℕ→ℝ} (hC:∀ a b,g (a*b)≤ g a*g b)
  {n:ℕ} (_hn:n≠0):
  g n*log n≤
   ∑x∈n.divisorsAntidiagonal,
    g x.1*g x.2*ArithmeticFunction.vonMangoldt x.1:=by
 rw [←ArithmeticFunction.vonMangoldt_sum,mul_sum,
  Nat.sum_divisorsAntidiagonal
   (fun d m↦g d*g m*ArithmeticFunction.vonMangoldt d)]
 apply sum_le_sum
 intro d hd
 have hA:d∣n:=Nat.dvd_of_mem_divisors hd
 have hB:d*(n/d)=n:=Nat.mul_div_cancel' hA
 have hD:=hC d (n/d)
 rw [hB] at hD
 exact mul_le_mul_of_nonneg_right hD
  ArithmeticFunction.vonMangoldt_nonneg
lemma Je
  {g:ℕ→ℝ} {C:ℝ}
  (hg:∀ n,0≤ g n)
  (hB:∀ a b,g (a*b)≤ g a*g b)
  (hC:0≤ C)
  (hA:
   ∀ X:ℕ,
    (∑d∈Icc 1 X,
     g d*ArithmeticFunction.vonMangoldt d)≤ C*X)
  (Y:ℕ):
  (∑n∈Icc 1 Y,g n*log n)
   ≤ C*Y*Bq g Y:=by
 calc
  (∑n∈Icc 1 Y,g n*log n)
    ≤ ∑n∈Icc 1 Y,
      ∑x∈n.divisorsAntidiagonal,
       g x.1*g x.2*
        ArithmeticFunction.vonMangoldt x.1:=by
     apply sum_le_sum
     intro n hn
     exact Jc hB
      (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hn).1)
  _=∑x∈F3 Y,
     g x.1*g x.2*
      ArithmeticFunction.vonMangoldt x.1:=
   JW _ _
  _=∑m∈Icc 1 Y,
     ∑d∈Icc 1 (Y/m),
      g d*g m*ArithmeticFunction.vonMangoldt d:=by
   simpa [mul_assoc,mul_left_comm,mul_comm] using
    JX
     (fun d m↦
      g d*g m*ArithmeticFunction.vonMangoldt d) Y
  _=∑m∈Icc 1 Y,
     g m*(∑d∈Icc 1 (Y/m),
      g d*ArithmeticFunction.vonMangoldt d):=by
   apply sum_congr rfl
   intro m _
   rw [mul_sum]
   apply sum_congr rfl
   intro d _
   ring
  _≤ ∑m∈Icc 1 Y,g m*(C*(Y/m:ℕ)):=by
   apply sum_le_sum
   intro m _
   exact mul_le_mul_of_nonneg_left (hA (Y/m)) (hg m)
  _≤ ∑m∈Icc 1 Y,C*Y*(g m/m):=by
   apply sum_le_sum
   intro m _
   calc
    g m*(C*(Y/m:ℕ))
      ≤ g m*(C*((Y:ℝ)/m)):=by
       exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
         (Nat.cast_div_le (α:=ℝ) (m:=Y) (n:=m)) hC)
        (hg m)
    _=C*Y*(g m/m):=by ring
  _=C*Y*Bq g Y:=by
   unfold Bq
   rw [mul_sum]
lemma Jf
  {g:ℕ→ℝ} {C:ℝ} (hg:∀ n,0≤ g n)
  {Y:ℕ} (hY:2≤ Y)
  (hC:
   (∑n∈Icc 1 Y,g n*log n)
    ≤ C*Y*Bq g Y):
  Bs g Y
   ≤ ((C+1)*Y/log Y)*Bq g Y:=by
 have hD:0<log (Y:ℝ):=log_pos (by norm_num;omega)
 have hJ:
   (∑n∈Icc 1 Y,g n*(log Y-log n))
    ≤ (Y:ℝ)*Bq g Y:=by
  unfold Bq
  calc
   (∑n∈Icc 1 Y,g n*(log Y-log n))
     ≤ ∑n∈Icc 1 Y,g n*((Y:ℝ)/n):=by
      apply sum_le_sum
      intro n hn
      have hG:=mem_Icc.mp hn
      have hH:(0:ℝ)<n:=by
       exact_mod_cast hG.1
      have hA:(0:ℝ)<Y:=by
       exact_mod_cast (lt_of_lt_of_le (by omega:0<2) hY)
      have hI:0<(Y:ℝ)/n:=div_pos hA hH
      have hE:
        log (Y:ℝ)-log (n:ℝ)=
         log ((Y:ℝ)/n):=by
       rw [log_div hA.ne' hH.ne']
      rw [hE]
      exact mul_le_mul_of_nonneg_left
       ((log_le_sub_one_of_pos hI).trans
        (sub_le_self _ zero_le_one))
       (hg n)
   _=(Y:ℝ)*∑n∈Icc 1 Y,g n/n:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro n _
      ring
 have hB:
   Bs g Y*log Y=
    (∑n∈Icc 1 Y,g n*log n)+
    ∑n∈Icc 1 Y,g n*(log Y-log n):=by
  unfold Bs
  rw [sum_mul,←sum_add_distrib]
  apply sum_congr rfl
  intro n _
  ring
 have hF:
   Bs g Y*log Y
    ≤ (C+1)*(Y:ℝ)*Bq g Y:=by
  rw [hB]
  calc
   _≤ C*Y*Bq g Y+
     Y*Bq g Y:=add_le_add hC hJ
   _=(C+1)*Y*Bq g Y:=by ring
 calc
  Bs g Y
    ≤ ((C+1)*Y*Bq g Y)/log Y:=
   (le_div_iff₀ hD).2 hF
  _=((C+1)*Y/log Y)*Bq g Y:=by ring
lemma Jg
  {g:ℕ→ℝ} {C:ℝ}
  (hg:∀ n,0≤ g n)
  (hB:∀ a b,g (a*b)≤ g a*g b)
  (hC:0≤ C)
  (hA:
   ∀ X:ℕ,
    (∑d∈Icc 1 X,
     g d*ArithmeticFunction.vonMangoldt d)≤ C*X)
  {Y:ℕ} (hY:2≤ Y):
  Bs g Y
   ≤ ((C+1)*Y/log Y)*Bq g Y:=
 Jf hg hY
  (Je hg hB hC hA Y)
lemma Gx
  {g:ℕ→ℝ} {C:ℝ}
  (hg:∀ n,0≤ g n)
  (hB:g 1=1)
  (hD:∀ {a b:ℕ},Nat.Coprime a b→
   g (a*b)=g a*g b)
  (hE:∀ a b,g (a*b)≤ g a*g b)
  (hC:0≤ C)
  (hA:
   ∀ X:ℕ,
    (∑d∈Icc 1 X,
     g d*ArithmeticFunction.vonMangoldt d)≤ C*X)
  {Y:ℕ} (hY:2≤ Y):
  Bs g Y≤
   ((C+1)*Y/log Y)*
    Y.factorial.factorization.prod (fun p e↦
     ∑k∈range (e+1),C7 g (p^k)):=by
 calc
  Bs g Y
    ≤ ((C+1)*Y/log Y)*Bq g Y:=
   Jg hg hE hC hA hY
  _≤ _:=by
   gcongr
   exact Ja hg hB hD Y
end E3.A3

-- PrimeWeight
namespace E3.A3
open Finset Real
def AY (w:ℕ→ℝ):
  ArithmeticFunction ℝ where
 toFun n:=
  if n=0 then 0 else (n.primeFactorsList.map w).prod
 map_zero':=by simp
@[simp] lemma RK (w:ℕ→ℝ):
  AY w 0=0:=by
 simp [AY]
lemma DB {w:ℕ→ℝ} {n:ℕ} (hn:n≠0):
  AY w n=(n.primeFactorsList.map w).prod:=by
 simp [AY,hn]
@[simp] lemma G8 (w:ℕ→ℝ):
  AY w 1=1:=by
 simp [AY]
lemma Gy {w:ℕ→ℝ} {a b:ℕ}
  (ha:a≠0) (hb:b≠0):
  AY w (a*b)=
   AY w a*AY w b:=by
 rw [DB (Nat.mul_ne_zero ha hb),
  DB ha,DB hb]
 simpa [List.map_append,List.prod_append] using
  ((Nat.perm_primeFactorsList_mul ha hb).map w).prod_eq
lemma Gz (w:ℕ→ℝ):
  (AY w).IsMultiplicative:=by
 rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
 refine ⟨G8 w,?_⟩
 intro a b ha hb _
 exact Gy ha hb
lemma G9 {w:ℕ→ℝ}
  (hw:∀ p,0≤ w p) (n:ℕ):
  0≤ AY w n:=by
 by_cases hn:n=0
 ·subst n
  simp
 rw [DB hn]
 apply List.prod_nonneg
 intro x hx
 rcases List.mem_map.mp hx with ⟨p,_hp,rfl⟩
 exact hw p
lemma Jh {w:ℕ→ℝ}
  (hC:∀ p,0≤ w p) (hD:∀ p,w p≤ 1)
  (n:ℕ):
  AY w n≤ 1:=by
 by_cases hn:n=0
 ·subst n
  simp
 rw [DB hn]
 induction n.primeFactorsList with
 | nil=>simp
 | cons p l ih=>
   simp only [List.map_cons,List.prod_cons]
   have hB:0≤ w p:=hC p
   have hA:0≤ (l.map w).prod:=by
    apply List.prod_nonneg
    intro x hx
    rcases List.mem_map.mp hx with ⟨q,_hq,rfl⟩
    exact hC q
   nlinarith [hD p]
lemma Ji {w:ℕ→ℝ} (a b:ℕ):
  AY w (a*b)=
   AY w a*AY w b:=by
 by_cases ha:a=0
 ·subst a
  simp
 by_cases hb:b=0
 ·subst b
  simp
 exact Gy ha hb
lemma H0 {w:ℕ→ℝ} (a b:ℕ):
  AY w (a*b)≤
   AY w a*AY w b:=
 (Ji a b).le
lemma GA {w:ℕ→ℝ}
  {p k:ℕ} (hp:p.Prime):
  AY w (p^k)=(w p)^k:=by
 rw [DB (pow_ne_zero k hp.ne_zero),
  hp.primeFactorsList_pow,List.map_replicate,List.prod_replicate]
lemma Jj {w:ℕ→ℝ}
  {p:ℕ} (hp:p.Prime):
  AY w p=w p:=by
 simpa using GA (w:=w) hp (k:=1)
lemma Jk
  {w:ℕ→ℝ} {p k:ℕ} (hp:p.Prime):
  C7 (AY w) (p^k)=
   ((w p)/p)^k:=by
 rw [EW (pow_ne_zero k hp.ne_zero),
  GA hp]
 push_cast
 rw [div_pow]
lemma H1 (w:ℕ→ℝ) (Y:ℕ):
  Y.factorial.factorization.prod (fun p e↦
   ∑k∈range (e+1),
    C7 (AY w) (p^k))=
  Y.factorial.factorization.prod (fun p e↦
   ∑k∈range (e+1),((w p)/p)^k):=by
 apply Finsupp.prod_congr
 intro p hp
 apply sum_congr rfl
 intro k _
 exact Jk
  (Nat.prime_of_mem_primeFactors
   (by simpa [Nat.support_factorization] using hp))
lemma Jl
  {w:ℕ→ℝ}
  (hA:∀ p,0≤ w p) (hB:∀ p,w p≤ 1)
  (X:ℕ):
  (∑d∈Icc 1 X,
   AY w d*ArithmeticFunction.vonMangoldt d)
   ≤ (log 4+4)*X:=by
 calc
  (∑d∈Icc 1 X,
    AY w d*ArithmeticFunction.vonMangoldt d)
    ≤ ∑d∈Icc 1 X,
      ArithmeticFunction.vonMangoldt d:=by
     apply sum_le_sum
     intro d _
     simpa using mul_le_of_le_one_left
      ArithmeticFunction.vonMangoldt_nonneg
      (Jh hA hB d)
  _=Chebyshev.psi X:=by
   simp [Chebyshev.psi,←Icc_succ_left_eq_Ioc]
  _≤ (log 4+4)*X:=
   Chebyshev.psi_le_const_mul_self (by positivity)
lemma Jm
  {w:ℕ→ℝ}
  (hA:∀ p,0≤ w p) (hB:∀ p,w p≤ 1)
  {Y:ℕ} (hY:2≤ Y):
  Bs (AY w) Y≤
   ((log 4+5)*Y/log Y)*
    Y.factorial.factorization.prod (fun p e↦
     ∑k∈range (e+1),((w p)/p)^k):=by
 have h:=Gx
  (g:=AY w) (C:=log 4+4)
  (G9 hA)
  (G8 w)
  (Gz w).2
  H0
  (by positivity)
  (Jl hA hB)
  hY
 rw [H1] at h
 have hc:(log 4+4)+1=log 4+5:=by ring
 simpa only [hc] using h
end E3.A3

-- PrimeRangeWeight
namespace E3.A3
open Finset
def A2 (L X n:ℕ):ℕ:=
 (n.primeFactorsList.filter fun p↦L≤ p∧p≤ X).length
private lemma Jn
  {α:Type*} (l:List α) (P Q:α→Prop)
  [DecidablePred P] [DecidablePred Q]
  (hA:∀ a∈l,P a→Q a):
  (l.filter P).length≤ (l.filter Q).length:=by
 induction l with
 | nil=>simp
 | cons p l ih=>
   have ih':(l.filter P).length≤ (l.filter Q).length:=
    ih (fun a ha↦hA a (by simp [ha]))
   by_cases hp:P p
   ·have hq:Q p:=hA p (by simp) hp
    simp [hp,hq,ih']
   ·by_cases hq:Q p
    ·have hB:=Nat.le_succ_of_le ih'
     simpa [hp,hq,Nat.succ_eq_add_one] using hB
    ·simp [hp,hq,ih']
private lemma Jo
  (l:List ℕ) (L X X':ℕ) (hA:X≤ X'):
  (l.filter fun p↦L≤ p∧p≤ X).length≤
   (l.filter fun p↦L≤ p∧p≤ X').length:=by
 apply Jn
 intro p hp hB
 exact ⟨hB.1,hB.2.trans hA⟩
lemma FQ
  (L n:ℕ) {X X':ℕ} (hA:X≤ X'):
  A2 L X n≤
   A2 L X' n:=by
 unfold A2
 exact Jo n.primeFactorsList L X X' hA
lemma EC
  {L X a b:ℕ} (ha:a≠0) (hb:b≠0):
  A2 L X (a*b)=
   A2 L X a+
    A2 L X b:=by
 unfold A2
 have hA:=
  (Nat.perm_primeFactorsList_mul ha hb).filter
   (fun p↦L≤ p∧p≤ X)
 simpa using hA.length_eq
lemma H2
  {L X n:ℕ} (hL:3≤ L) (hn:n≠0):
  A2 L X (2*n)=
   A2 L X n:=by
 rw [EC (by norm_num) hn]
 have hA:A2 L X 2=0:=by
  unfold A2
  simp
  omega
 rw [hA,zero_add]
def B3 (L X:ℕ) (q:ℝ) (p:ℕ):ℝ:=
 if L≤ p∧p≤ X then q else 1
private lemma Jp
  (L X:ℕ) (q:ℝ) (l:List ℕ):
  (l.map (B3 L X q)).prod=
   q^(l.filter fun p↦L≤ p∧p≤ X).length:=by
 induction l with
 | nil=>simp
 | cons p l ih=>
   by_cases hp:L≤ p∧p≤ X
   ·simp [B3,hp,ih,pow_succ']
   ·simp [B3,hp,ih]
lemma Jq
  {L X n:ℕ} {q:ℝ} (hn:n≠0):
  AY (B3 L X q) n=
   q^A2 L X n:=by
 rw [DB hn]
 exact Jp L X q n.primeFactorsList
def Al (L X:ℕ) (q:ℝ) (p:ℕ):ℝ:=
 if 2<p∧p<L then 0
 else if L≤ p∧p≤ X then q
 else 1
lemma FR
  {L X:ℕ} {q:ℝ} (hq:0≤ q) (p:ℕ):
  0≤ Al L X q p:=by
 simp only [Al]
 split_ifs<;>positivity
lemma FS
  {L X:ℕ} {q C:ℝ} (hq:q≤ C) (hC:1≤ C) (p:ℕ):
  Al L X q p≤ C:=by
 simp only [Al]
 split_ifs<;>linarith
@[simp] lemma GB
  {L X:ℕ} {q:ℝ} (hL:2<L):
  Al L X q 2=1:=by
 simp [Al,Nat.not_le.mpr hL]
def B6 (L n:ℕ):Prop:=
 ∀ p,p.Prime→2<p→p<L→¬p∣n
instance oddRoughDecidable (L n:ℕ):
  Decidable (B6 L n):=
 Classical.propDecidable _
private lemma Jr
  {L X:ℕ} {q:ℝ} (l:List ℕ)
  (hA:∀ p∈l,p.Prime):
  (l.map (Al L X q)).prod=
   if ∃ p∈l,2<p∧p<L then 0
   else q^(l.filter fun p↦L≤ p∧p≤ X).length:=by
 induction l with
 | nil=>simp
 | cons p l ih=>
   have hD:p.Prime:=hA p (by simp)
   have hB:∀ r∈l,r.Prime:=by
    intro r hr
    exact hA r (by simp [hr])
   simp only [List.map_cons,List.prod_cons]
   rw [ih hB]
   by_cases hF:2<p∧p<L
   ·simp [Al,hF]
   ·by_cases hC:∃ r∈l,2<r∧r<L
    ·simp [hC]
    ·by_cases hE:L≤ p∧p≤ X
     ·simp [Al,hF,hE,hC,pow_succ']
     ·simp [Al,hF,hE,hC]
lemma Ju
  {L X n:ℕ} {q:ℝ} (hn:n≠0):
  AY (Al L X q) n=
   if B6 L n then q^A2 L X n else 0:=by
 rw [DB hn]
 have hG:
   ∀ p∈n.primeFactorsList,p.Prime:=
  fun p hp↦Nat.prime_of_mem_primeFactorsList hp
 rw [Jr n.primeFactorsList hG]
 by_cases hH:B6 L n
 ·rw [if_pos hH]
  rw [if_neg]
  ·simp [A2]
  ·rintro ⟨p,hD,hB,hC⟩
   exact hH p
    (Nat.prime_of_mem_primeFactorsList hD) hB hC
    (Nat.dvd_of_mem_primeFactorsList hD)
 ·rw [if_neg hH]
  simp only [B6] at hH
  push Not at hH
  rcases hH with ⟨p,hE,hB,hC,hF⟩
  have hA:
    ∃ p∈n.primeFactorsList,2<p∧p<L:=
   ⟨p,(Nat.mem_primeFactorsList hn).mpr ⟨hE,hF⟩,hB,hC⟩
  rw [if_pos hA]
end E3.A3

-- RoughCount
namespace E3.A3
open Finset
def FT (L:ℕ):Finset ℕ:=
 Nat.primesLE (L-1)
lemma FU {L p:ℕ}:
  p∈FT L↔p.Prime∧p<L:=by
 simp only [FT,Nat.mem_primesLE]
 constructor
 ·rintro ⟨hA,hC⟩
  exact ⟨hC,by
   have hB:=hC.pos
   omega⟩
 ·rintro ⟨hC,hA⟩
  exact ⟨by omega,hC⟩
def Rough (L n:ℕ):Prop:=
 ∀ p,p.Prime→p<L→¬p∣n
lemma Rough.of_dvd
  {L n d:ℕ} (hn:Rough L n) (hd:d∣n):
  Rough L d:=by
 intro p hp hA hB
 exact hn p hp hA (hB.trans hd)
instance roughDecidable (L n:ℕ):Decidable (Rough L n):=
 Classical.propDecidable _
def AL (L:ℕ):ℕ:=
 ∏p∈FT L,p
lemma GC (L:ℕ):
  0<AL L:=by
 unfold AL
 apply Finset.prod_pos
 intro p hp
 exact (FU.mp hp).1.pos
lemma Jv {L n:ℕ}:
  Rough L n↔(AL L).Coprime n:=by
 unfold AL
 rw [Nat.coprime_prod_left_iff]
 constructor
 ·intro h p hB
  have hp:=FU.mp hB
  exact hp.1.coprime_iff_not_dvd.mpr (h p hp.1 hp.2)
 ·intro h p hC hA
  exact hC.coprime_iff_not_dvd.mp
   (h p (FU.mpr ⟨hC,hA⟩))
lemma H3 {L n:ℕ} (hL:2<L) (hn:Rough L n):
  Odd n:=by
 rw [←Nat.not_even_iff_odd]
 intro hA
 exact hn 2 Nat.prime_two hL (even_iff_two_dvd.mp hA)
lemma Jw
  (P:Finset ℕ) (hE:∀ p∈P,p.Prime):
  (∏p∈P,p).totient=∏p∈P,(p-1):=by
 induction P using Finset.induction with
 | empty=>simp
 | @insert p P hB ih=>
   have hC:p.Prime:=hE p (by simp)
   have hF:∀ q∈P,q.Prime:=by
    intro q hq
    exact hE q (by simp [hq])
   have hA:p.Coprime (∏q∈P,q):=by
    rw [Nat.coprime_prod_right_iff]
    intro q hq
    exact (Nat.coprime_primes hC (hF q hq)).2
     (by
      intro hD
      subst q
      exact hB hq)
   rw [prod_insert hB,Nat.totient_mul hA,
    Nat.totient_prime hC,ih hF,prod_insert hB]
lemma Jx
  (P:Finset ℕ) (hC:∀ p∈P,p.Prime):
  (((∏p∈P,p).totient:ℕ):ℝ)/(∏p∈P,p)=
   ∏p∈P,(1-(1:ℝ)/p):=by
 rw [Jw P hC]
 push_cast
 rw [←Finset.prod_div_distrib]
 apply Finset.prod_congr rfl
 intro p hp
 have hB:=hC p hp
 have hA:(p:ℝ)≠0:=by
  exact_mod_cast hB.ne_zero
 rw [Nat.cast_sub hB.one_le]
 field_simp
 ring
lemma Jy
  (a k q:ℕ):
  ((Ico k (k+a*q)).filter fun n↦a.Coprime n).card=
   q*a.totient:=by
 induction q with
 | zero=>simp
 | succ q ih=>
   have h₁:k≤ k+a*q:=by omega
   have h₂:k+a*q≤ k+a*q+a:=by omega
   have hA:k+a*(q+1)=k+a*q+a:=by
    simp [Nat.mul_succ,add_assoc]
   have hB:
     Ico k (k+a*(q+1))=
      Ico k (k+a*q)∪
       Ico (k+a*q) (k+a*q+a):=by
    rw [hA]
    exact (Finset.Ico_union_Ico_eq_Ico h₁ h₂).symm
   rw [hB,filter_union]
   rw [card_union_of_disjoint]
   ·rw [ih,Nat.filter_coprime_Ico_eq_totient]
    simp [Nat.succ_mul]
   ·exact (Finset.Ico_disjoint_Ico_consecutive k
     (k+a*q) (k+a*q+a)).mono
      (filter_subset _ _) (filter_subset _ _)
lemma Jz
  (a k n:ℕ):
  (n/a)*a.totient≤
   ((Ico k (k+n)).filter fun x↦a.Coprime x).card:=by
 let q:=n/a
 have hA:a*q≤ n:=by
  dsimp [q]
  exact Nat.mul_div_le n a
 have hB:
   (Ico k (k+a*q)).filter (fun x↦a.Coprime x)⊆
    (Ico k (k+n)).filter (fun x↦a.Coprime x):=by
  intro x hx
  rw [mem_filter,mem_Ico] at hx ⊢
  exact ⟨⟨hx.1.1,hx.1.2.trans_le (by omega)⟩,hx.2⟩
 calc
  (n/a)*a.totient=
    ((Ico k (k+a*q)).filter fun x↦a.Coprime x).card:=by
     symm
     simpa [q] using Jy a k q
  _≤ ((Ico k (k+n)).filter fun x↦a.Coprime x).card:=
   card_le_card hB
lemma K0
  {a:ℕ} (ha:0<a) (k n:ℕ):
  (n:ℝ)*(a.totient:ℝ)/a-a.totient≤
   (((Ico k (k+n)).filter fun x↦a.Coprime x).card:ℝ):=by
 have hE:=Jz a k n
 have hB:
   (((n/a)*a.totient:ℕ):ℝ)≤
    (((Ico k (k+n)).filter fun x↦a.Coprime x).card:ℝ):=by
  exact_mod_cast hE
 refine le_trans ?_ hB
 push_cast
 have hC:(n:ℝ)/a-1≤ ((n/a:ℕ):ℝ):=by
  have hD:n % a<a:=Nat.mod_lt n ha
  have hF:n<a*(n/a+1):=by
   calc
    n=n % a+a*(n/a):=(Nat.mod_add_div n a).symm
    _<a+a*(n/a):=Nat.add_lt_add_right hD _
    _=a*(n/a+1):=by ring
  have hA:(0:ℝ)<a:=by exact_mod_cast ha
  have hG:
    (n:ℝ)<(a:ℝ)*(((n/a:ℕ):ℝ)+1):=by
   exact_mod_cast hF
  have hH:
    (n:ℝ)/a<((n/a:ℕ):ℝ)+1:=
   (div_lt_iff₀ hA).2 (by
    simpa [mul_comm] using hG)
  linarith
 have hI:(0:ℝ)≤ a.totient:=by positivity
 calc
  (n:ℝ)*(a.totient:ℝ)/a-a.totient=
    ((n:ℝ)/a-1)*a.totient:=by ring
  _≤ (n/a:ℕ)*a.totient:=
   mul_le_mul_of_nonneg_right hC hI
def roughSourceInterval (L N:ℕ):Finset ℕ:=
 (Icc (N/2) N).filter fun n↦Rough L n
@[simp] lemma H4 {L N n:ℕ}:
  n∈roughSourceInterval L N↔
   N/2≤ n∧n≤ N∧Rough L n:=by
 simp only [roughSourceInterval,mem_filter,mem_Icc]
 tauto
lemma H5
  {L N:ℕ} (hN:4*AL L≤ N):
  (N:ℝ)/4*
    ((AL L).totient:ℝ)/AL L≤
   ((roughSourceInterval L N).card:ℝ):=by
 let D:=AL L
 let k:=N/2
 let len:=N+1-k
 have hD:0<D:=GC L
 have hk:k≤ N+1:=by
  dsimp [k]
  omega
 have hC:k+len=N+1:=by
  dsimp [len]
  omega
 have hE:
   roughSourceInterval L N=
    (Ico k (k+len)).filter fun n↦D.Coprime n:=by
  ext n
  simp only [roughSourceInterval,mem_filter,mem_Icc,mem_Ico]
  rw [hC]
  simp only [Nat.lt_succ_iff]
  rw [Jv]
 have hJ:=
  K0 hD k len
 rw [←hE] at hJ
 have hI:(N:ℝ)/2≤ (len:ℝ):=by
  have hG:N≤ 2*len:=by
   dsimp [len,k]
   omega
  have hH:(N:ℝ)≤ 2*(len:ℝ):=by
   exact_mod_cast hG
  nlinarith
 let ρ:ℝ:=(D.totient:ℝ)/D
 have hρ:0≤ ρ:=by
  dsimp [ρ]
  positivity
 have hA:(D:ℝ)*ρ=D.totient:=by
  dsimp [ρ]
  field_simp
 have hB:4*(D:ℝ)≤ (N:ℝ):=by
  exact_mod_cast hN
 have hL:
   (D.totient:ℝ)≤ (N:ℝ)/4*ρ:=by
  rw [←hA]
  exact mul_le_mul_of_nonneg_right (by linarith) hρ
 have hF:
   (N:ℝ)/2*ρ≤ (len:ℝ)*ρ:=
  mul_le_mul_of_nonneg_right hI hρ
 have hK:
   (len:ℝ)*ρ-D.totient≤
    (roughSourceInterval L N).card:=by
  convert hJ using 1<;>dsimp [ρ]<;>ring
 calc
  (N:ℝ)/4*
     ((AL L).totient:ℝ)/AL L=
    (N:ℝ)/4*ρ:=by
     dsimp [ρ,D]
     ring
  _≤ ((roughSourceInterval L N).card:ℝ):=by
   nlinarith
lemma K1 (L:ℕ):
  ((AL L).totient:ℝ)/AL L=
   ∏p∈FT L,(1-(1:ℝ)/p):=by
 unfold AL
 exact Jx _ fun p hp↦
  (FU.mp hp).1
lemma EX
  {L:ℕ} (hL:3≤ L):
  B2/Real.log L≤
   ((AL L).totient:ℝ)/AL L:=by
 have hA:2≤ L-1:=by omega
 have hE:=
  JU hA
 rw [K1]
 change B2/Real.log (L:ℝ)≤
  ∏p∈Nat.primesLE (L-1),(1-(1:ℝ)/p)
 refine le_trans ?_ hE
 have hC:0<Real.log ((L-1:ℕ):ℝ):=
  Real.log_pos (by exact_mod_cast (by omega:1<L-1))
 have hD:
   Real.log ((L-1:ℕ):ℝ)≤ Real.log (L:ℝ):=by
  apply Real.log_le_log
  ·positivity
  ·exact_mod_cast Nat.sub_le L 1
 have hB:
   1/Real.log (L:ℝ)≤
    1/Real.log ((L-1:ℕ):ℝ):=
  one_div_le_one_div_of_le hC hD
 have hc:0≤ B2:=
  Ds.le
 simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hB hc
end E3.A3

-- Defs
namespace E3
def upto (N:ℕ):Finset ℕ:=Finset.Icc 1 N
@[simp] lemma Da {N n:ℕ}:
  n∈upto N↔1≤ n∧n≤ N:=by
 simp [upto]
def ConflictOne (a b:ℕ):Prop:=
 a+b∣a*b
def ConflictTwo (a b:ℕ):Prop:=
 a+b∣2*a*b
def FV (a b:ℕ):Prop:=
 a+2*b∣a*b
def Erdos327Conclusion:Prop:=
 ∃ ε:ℝ,0<ε∧
  ∃ N₀:ℕ,∀ N≥ N₀,
   ∃ A:Finset ℕ,
    A⊆upto N∧
    OMA.S_erdos_327.IsAdmissible 1 A∧
    (1/2+ε)*(N:ℝ)≤ (A.card:ℝ)
def Erdos327SecondConclusion:Prop:=
 ∃ c:ℝ,0<c∧
  ∃ N₀:ℕ,∀ N≥ N₀,
   ∃ A:Finset ℕ,
    A⊆upto N∧
    OMA.S_erdos_327.IsAdmissible 2 A∧
    c*(N:ℝ)≤ (A.card:ℝ)
def Erdos327FullConclusion:Prop:=
 Erdos327Conclusion∧Erdos327SecondConclusion
def EvenEndpointConclusion:Prop:=
 ∃ η:ℝ,0<η∧
  ∃ N₀:ℕ,∀ N≥ N₀,
   ∃ A:Finset ℕ,
    A⊆upto (2*N)∧
    OMA.S_erdos_327.IsAdmissible 1 A∧
    (1+η)*(N:ℝ)≤ (A.card:ℝ)
end E3

-- Regularity
namespace E3.A3
open Finset Real
def Bg (L:ℕ) (A K:ℝ) (n:ℕ):Prop:=
 ∀ x:ℕ,L≤ x→
  (A2 L x n:ℝ)≤
   A*log (log x/log L)+K
instance cutoffRegularDecidable
  (L:ℕ) (A K:ℝ) (n:ℕ):
  Decidable (Bg L A K n):=
 Classical.propDecidable _
lemma K2 {L n:ℕ} {A K:ℝ}:
  ¬Bg L A K n↔
   ∃ x:ℕ,L≤ x∧
    A*log (log x/log L)+K<
     (A2 L x n:ℝ):=by
 unfold Bg
 push Not
 rfl
def H7:ℕ ↪ ℕ where
 toFun k:=k+k+1
 inj':=by
  intro a b h
  have hA:a+a=b+b:=Nat.add_right_cancel h
  exact Nat.mul_left_cancel (by omega:0<2)
   (by simpa [two_mul] using hA)
@[simp] lemma H8 (k:ℕ):
  H7 k=k+k+1:=rfl
def oddHost (N:ℕ):Finset ℕ:=
 (range N).map H7
@[simp] lemma FX {N a:ℕ}:
  a∈oddHost N↔∃ k<N,2*k+1=a:=by
 constructor
 ·intro ha
  rcases Finset.mem_map.mp ha with ⟨k,hk,hA⟩
  refine ⟨k,mem_range.mp hk,?_⟩
  rw [H8] at hA
  simpa [two_mul] using hA
 ·rintro ⟨k,hk,rfl⟩
  apply Finset.mem_map.mpr
  refine ⟨k,mem_range.mpr hk,?_⟩
  rw [H8]
  simp [two_mul]
@[simp] lemma H9 (N:ℕ):
  (oddHost N).card=N:=by
 simp [oddHost]
lemma HA (N:ℕ):
  oddHost N⊆E3.upto (2*N):=by
 intro a ha
 rcases FX.mp ha with ⟨k,hk,rfl⟩
 apply E3.Da.mpr
 omega
lemma K3 {N a:ℕ} (ha:a∈oddHost N):
  Odd a:=by
 rcases FX.mp ha with ⟨k,_hk,rfl⟩
 exact ⟨k,by omega⟩
def regularSource
  (L:ℕ) (A K:ℝ) (N:ℕ):Finset ℕ:=
 (roughSourceInterval L N).filter (Bg L A K)
@[simp] lemma EE
  {L N n:ℕ} {A K:ℝ}:
  n∈regularSource L A K N↔
   N/2≤ n∧n≤ N∧Rough L n∧
    Bg L A K n:=by
 simp only [regularSource,mem_filter,H4]
 tauto
lemma HB
  (L:ℕ) (A K:ℝ) (N:ℕ) (hN:2≤ N):
  regularSource L A K N⊆E3.upto N:=by
 intro n hn
 have h:=EE.mp hn
 exact E3.Da.mpr ⟨by omega,h.2.1⟩
def irregularRoughSource
  (L:ℕ) (A K:ℝ) (N:ℕ):Finset ℕ:=
 (roughSourceInterval L N).filter
  (fun n↦¬Bg L A K n)
lemma K4
  (L:ℕ) (A K:ℝ) (N:ℕ):
  regularSource L A K N=
   roughSourceInterval L N \ irregularRoughSource L A K N:=by
 classical
 ext n
 simp only [regularSource,irregularRoughSource,mem_filter,
  Finset.mem_sdiff]
 tauto
lemma HC
  (L:ℕ) (A K:ℝ) (N:ℕ):
  irregularRoughSource L A K N⊆roughSourceInterval L N:=by
 intro n hn
 exact (mem_filter.mp hn).1
lemma HD
  (L:ℕ) (A K:ℝ) (N:ℕ):
  (regularSource L A K N).card+
    (irregularRoughSource L A K N).card=
   (roughSourceInterval L N).card:=by
 rw [K4,
  card_sdiff_of_subset (HC L A K N)]
 exact Nat.sub_add_cancel
  (card_le_card (HC L A K N))
def regularOddHost
  (L:ℕ) (A K:ℝ) (N:ℕ):Finset ℕ:=
 (oddHost N).filter (Bg L A K)
@[simp] lemma F5
  {L N a:ℕ} {A K:ℝ}:
  a∈regularOddHost L A K N↔
   a∈oddHost N∧Bg L A K a:=by
 simp [regularOddHost]
lemma HF
  (L:ℕ) (A K:ℝ) (N:ℕ):
  regularOddHost L A K N⊆E3.upto (2*N):=
 (filter_subset _ _).trans (HA N)
lemma HG
  {L N a:ℕ} {A K:ℝ}
  (ha:a∈regularOddHost L A K N):
  Odd a:=
 K3 (F5.mp ha).1
def irregularOddHost
  (L:ℕ) (A K:ℝ) (N:ℕ):Finset ℕ:=
 (oddHost N).filter (fun a↦¬Bg L A K a)
lemma K5
  (L:ℕ) (A K:ℝ) (N:ℕ):
  regularOddHost L A K N=
   oddHost N \ irregularOddHost L A K N:=by
 classical
 ext n
 simp only [regularOddHost,irregularOddHost,mem_filter,
  Finset.mem_sdiff]
 tauto
lemma HH
  (L:ℕ) (A K:ℝ) (N:ℕ):
  irregularOddHost L A K N⊆oddHost N:=by
 intro n hn
 exact (mem_filter.mp hn).1
lemma K6
  (L:ℕ) (A K:ℝ) (N:ℕ):
  (regularOddHost L A K N).card+
    (irregularOddHost L A K N).card=N:=by
 rw [K5,
  card_sdiff_of_subset (HH L A K N),
  H9]
 exact Nat.sub_add_cancel
  (by
   simpa [H9] using
    card_le_card (HH L A K N))
end E3.A3

-- Basic
namespace E3
lemma K7 (a b:ℕ):
  ConflictOne a b↔ConflictOne b a:=by
 simp only [ConflictOne]
 rw [add_comm,mul_comm]
lemma K8 (a b:ℕ):
  ConflictTwo a b↔ConflictTwo b a:=by
 simp only [ConflictTwo]
 constructor<;>intro h
 ·simpa [add_comm,mul_comm,mul_left_comm,mul_assoc] using h
 ·simpa [add_comm,mul_comm,mul_left_comm,mul_assoc] using h
lemma K9
  {a b:ℕ} (ha:Odd a) (hb:Odd b):
  ¬ ConflictOne a b:=by
 intro h
 have hC:Even (a+b):=ha.add_odd hb
 have hA:Even (a*b):=
  hC.trans_dvd h
 have hB:Odd (a*b):=ha.mul hb
 exact (Nat.not_even_iff_odd.mpr hB) hA
lemma conflictOne_double_iff_conflictTwo (b d:ℕ):
  ConflictOne (2*b) (2*d)↔ConflictTwo b d:=by
 change 2*b+2*d∣(2*b)*(2*d)↔
  b+d∣2*b*d
 have hA:(2:ℕ)≠0:=by norm_num
 calc
  2*b+2*d∣(2*b)*(2*d)↔
    2*(b+d)∣2*(2*b*d):=by ring_nf
  _↔b+d∣2*b*d:=mul_dvd_mul_iff_left hA
lemma KB
  {a b:ℕ} (ha:Odd a):
  ConflictOne a (2*b)↔a+2*b∣a*b:=by
 have hB:Odd (a+2*b):=
  ha.add_even (even_two_mul b)
 have hA:Nat.Coprime (a+2*b) 2:=
  hB.coprime_two_right
 change a+2*b∣a*(2*b)↔a+2*b∣a*b
 rw [show a*(2*b)=2*(a*b) by ring]
 exact hA.dvd_mul_left
def HI:ℕ ↪ ℕ where
 toFun n:=2*n
 inj':=by
  intro a b h
  change 2*a=2*b at h
  omega
@[simp] lemma RL (n:ℕ):
  HI n=2*n:=rfl
def doubleSet (B:Finset ℕ):Finset ℕ:=
 B.map HI
@[simp] lemma EY {B:Finset ℕ} {n:ℕ}:
  n∈doubleSet B↔∃ b∈B,2*b=n:=by
 constructor
 ·intro h
  rcases Finset.mem_map.mp h with ⟨b,hb,hA⟩
  change 2*b=n at hA
  exact ⟨b,hb,hA⟩
 ·rintro ⟨b,hb,rfl⟩
  exact Finset.mem_map.mpr ⟨b,hb,rfl⟩
@[simp] lemma KC (B:Finset ℕ):
  (doubleSet B).card=B.card:=by
 simp [doubleSet]
lemma oneAdmissible_doubleSet
  {B:Finset ℕ} (hB:OMA.S_erdos_327.IsAdmissible 2 B):
  OMA.S_erdos_327.IsAdmissible 1 (doubleSet B):=by
 intro a ha d hd hA
 rw [one_mul]
 rcases EY.mp ha with ⟨b,hb,rfl⟩
 rcases EY.mp hd with ⟨c,hc,hE⟩
 subst hE
 have hC:b≠c:=by
  intro h
  apply hA
  simp [h]
 exact fun hD=>
  hB b hb c hc hC ((conflictOne_double_iff_conflictTwo b c).mp hD)
end E3

-- Assembly
namespace E3
def Bt (O B:Finset ℕ):Finset ℕ:=by
 classical
 exact O.filter fun a=>∃ b∈B,ConflictOne a (2*b)
@[simp] lemma GF {O B:Finset ℕ} {a:ℕ}:
  a∈Bt O B↔
   a∈O∧∃ b∈B,ConflictOne a (2*b):=by
 classical
 simp [Bt]
lemma HJ (O B:Finset ℕ):
  Bt O B⊆O:=by
 intro a ha
 exact (GF.mp ha).1
def assembledSet (O B:Finset ℕ):Finset ℕ:=
 (O \ Bt O B)∪doubleSet B
lemma HK
  {O B:Finset ℕ} {a b:ℕ}
  (ha:a∈O \ Bt O B) (hb:b∈B):
  ¬ ConflictOne a (2*b):=by
 intro hC
 have hB:a∈O:=(Finset.mem_sdiff.mp ha).1
 have hA:a∈Bt O B:=
  GF.mpr ⟨hB,b,hb,hC⟩
 exact (Finset.mem_sdiff.mp ha).2 hA
lemma KE
  {O B:Finset ℕ} (hE:∀ a∈O,Odd a):
  Disjoint O (doubleSet B):=by
 rw [Finset.disjoint_left]
 intro a hD hC
 rcases EY.mp hC with ⟨b,_hb,rfl⟩
 have hB:Odd (2*b):=hE (2*b) hD
 have hA:Even (2*b):=even_two_mul b
 exact (Nat.not_even_iff_odd.mpr hB) hA
lemma oneAdmissible_assembledSet
  {O B:Finset ℕ}
  (hH:∀ a∈O,Odd a)
  (hB:OMA.S_erdos_327.IsAdmissible 2 B):
  OMA.S_erdos_327.IsAdmissible 1 (assembledSet O B):=by
 intro a ha b hb hD
 rw [one_mul]
 simp only [assembledSet,Finset.mem_union] at ha hb
 rcases ha with hC | hA
 ·rcases hb with hF | hE
  ·exact K9
    (hH a (Finset.mem_sdiff.mp hC).1)
    (hH b (Finset.mem_sdiff.mp hF).1)
  ·rcases EY.mp hE with ⟨d,hd,rfl⟩
   exact HK hC hd
 ·rcases hb with hF | hE
  ·rcases EY.mp hA with ⟨d,hd,rfl⟩
   intro hG
   exact HK hF hd
    ((K7 b (2*d)).mpr hG)
  ·simpa only [one_mul] using oneAdmissible_doubleSet hB a hA b hE hD
lemma KG
  {N:ℕ} {O B:Finset ℕ}
  (hO:O⊆upto (2*N))
  (hB:B⊆upto N):
  assembledSet O B⊆upto (2*N):=by
 intro a ha
 simp only [assembledSet,Finset.mem_union] at ha
 rcases ha with hC | hA
 ·exact hO (Finset.mem_sdiff.mp hC).1
 ·rcases EY.mp hA with ⟨b,hb,rfl⟩
  have hD:=Da.mp (hB hb)
  apply Da.mpr
  constructor
  ·omega
  ·omega
lemma KH
  {O B:Finset ℕ} (hB:∀ a∈O,Odd a):
  (assembledSet O B).card=
   O.card-(Bt O B).card+B.card:=by
 have hA:Disjoint (O \ Bt O B) (doubleSet B):=
  (KE hB).mono_left Finset.sdiff_subset
 rw [assembledSet,Finset.card_union_of_disjoint hA]
 rw [Finset.card_sdiff_of_subset (HJ O B),KC]
lemma KI
  {O B:Finset ℕ} (hB:∀ a∈O,Odd a):
  (assembledSet O B).card+(Bt O B).card=
   O.card+B.card:=by
 rw [KH hB]
 have hA:
   (Bt O B).card≤ O.card:=
  Finset.card_le_card (HJ O B)
 omega
lemma KJ
  {N:ℕ} {ρ:ℝ} {O B:Finset ℕ}
  (hF:∀ a∈O,Odd a)
  (hB:
   (N:ℝ)-(N:ℝ)*ρ/32≤ (O.card:ℝ))
  (hC:
   ((Bt O B).card:ℝ)≤ (N:ℝ)*ρ/32)
  (hA:
   (N:ℝ)*ρ/8≤ (B.card:ℝ)):
  (1+ρ/16)*(N:ℝ)≤ ((assembledSet O B).card:ℝ):=by
 have hD:=
  KI (O:=O) (B:=B) hF
 have hE:
   ((assembledSet O B).card:ℝ)+
     ((Bt O B).card:ℝ)=
    (O.card:ℝ)+(B.card:ℝ):=by
  exact_mod_cast hD
 nlinarith
lemma KK
  {ρ:ℝ} (hρ:0<ρ) {N₀:ℕ}
  (hG:
   ∀ N≥ N₀,∃ O B:Finset ℕ,
    O⊆upto (2*N)∧
    B⊆upto N∧
    (∀ a∈O,Odd a)∧
    OMA.S_erdos_327.IsAdmissible 2 B∧
    ((N:ℝ)-(N:ℝ)*ρ/32≤ (O.card:ℝ))∧
    (((Bt O B).card:ℝ)≤ (N:ℝ)*ρ/32)∧
    ((N:ℝ)*ρ/8≤ (B.card:ℝ))):
  EvenEndpointConclusion:=by
 refine ⟨ρ/16,by positivity,N₀,?_⟩
 intro N hN
 rcases hG N hN with
  ⟨O,B,hO,hB,hF,hA,hD,hE,hC⟩
 refine ⟨assembledSet O B,KG hO hB,
  oneAdmissible_assembledSet hF hA,?_⟩
 exact KJ hF hD hE hC
end E3

-- Coordinates
namespace E3
lemma KL (t u w:ℕ):
  FV
   (t*w*(2*u+w))
   (t*u*(2*u+w)):=by
 unfold FV
 refine ⟨t*w*u,?_⟩
 ring
lemma KM
  {a b:ℕ} (ha:0<a) (_hb:0<b)
  (hA:Odd a) (hB:FV a b):
  ∃ t u w:ℕ,
   Nat.Coprime u w∧
   a=t*w*(2*u+w)∧
   b=t*u*(2*u+w):=by
 let g:=Nat.gcd a b
 let u:=b/g
 let w:=a/g
 have hg:0<g:=by
  exact Nat.gcd_pos_of_pos_left b ha
 have hJ:g*w=a:=by
  exact Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
 have hK:g*u=b:=by
  exact Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
 have hF:Nat.Coprime w u:=by
  simpa [g,u,w] using
   (Nat.coprime_div_gcd_div_gcd (m:=a) (n:=b) hg)
 have hE:Nat.Coprime u w:=hF.symm
 have hN:Odd w:=by
  have hM:Odd (g*w):=by simpa [hJ] using hA
  exact Nat.Odd.of_mul_right hM
 have hL:
   g*(2*u+w)∣g*(g*(w*u)):=by
  rw [←hJ,←hK] at hB
  simpa [FV,mul_add,add_comm,mul_assoc,mul_left_comm,mul_comm] using
   hB
 have hO:
   2*u+w∣g*(w*u):=by
  exact (mul_dvd_mul_iff_left hg.ne').mp hL
 have hH:Nat.Coprime (2*u+w) w:=by
  have hD:Nat.Coprime 2 w:=
   hN.coprime_two_right.symm
  have hC:Nat.Coprime (2*u) w:=
   Nat.Coprime.mul_left hD hE
  simpa [mul_one] using
   (Nat.coprime_add_mul_left_left (2*u) w 1).mpr hC
 have hG:Nat.Coprime (2*u+w) u:=by
  simpa using
   (Nat.coprime_mul_right_add_left w u 2).mpr hF
 have hI:Nat.Coprime (2*u+w) (w*u):=
  Nat.Coprime.mul_right hH hG
 have hP:2*u+w∣g:=
  hI.dvd_of_dvd_mul_right hO
 let t:=g/(2*u+w)
 have ht:t*(2*u+w)=g:=by
  rw [mul_comm]
  exact Nat.mul_div_cancel' hP
 refine ⟨t,u,w,hE,?_,?_⟩
 ·calc
   a=g*w:=hJ.symm
   _=t*w*(2*u+w):=by rw [←ht];ring
 ·calc
   b=g*u:=hK.symm
   _=t*u*(2*u+w):=by rw [←ht];ring
lemma KN
  {a b:ℕ} (ha:0<a) (hb:0<b) (hA:Odd a):
  ConflictOne a (2*b)↔
   ∃ t u w:ℕ,
    Nat.Coprime u w∧
    a=t*w*(2*u+w)∧
    b=t*u*(2*u+w):=by
 rw [KB hA]
 constructor
 ·exact KM ha hb hA
 ·rintro ⟨t,u,w,_hcop,rfl,rfl⟩
  exact KL t u w
end E3

-- MixedEdges
namespace E3
open Finset
def mixedEdges (O B:Finset ℕ):Finset (ℕ×ℕ):=by
 classical
 exact (O×ˢ B).filter fun e↦ConflictOne e.1 (2*e.2)
@[simp] lemma EG
  {O B:Finset ℕ} {a b:ℕ}:
  (a,b)∈mixedEdges O B↔
   a∈O∧b∈B∧ConflictOne a (2*b):=by
 classical
 simp [mixedEdges,and_assoc]
lemma KO
  (O B:Finset ℕ):
  Bt O B=(mixedEdges O B).image Prod.fst:=by
 classical
 ext a
 rw [GF]
 simp only [mem_image]
 constructor
 ·rintro ⟨hA,b,hC,hB⟩
  exact ⟨(a,b),EG.mpr ⟨hA,hC,hB⟩,rfl⟩
 ·rintro ⟨e,he,hG⟩
  rcases EG.mp he with ⟨hF,hD,hE⟩
  exact ⟨hG ▸ hF,e.2,hD,hG ▸ hE⟩
lemma KP
  (O B:Finset ℕ):
  (Bt O B).card≤ (mixedEdges O B).card:=by
 rw [KO]
 exact card_image_le
lemma KQ
  {L N a b:ℕ} {Ab Kb Ao Ko:ℝ}
  (hL:3≤ L) (hN:2≤ N)
  (hT:
   (a,b)∈mixedEdges
    (A3.regularOddHost L Ao Ko N)
    (A3.regularSource L Ab Kb N)):
  ∃ t u w:ℕ,
   0<t∧0<u∧0<w∧
   Nat.Coprime u w∧
   a=t*w*(2*u+w)∧
   b=t*u*(2*u+w)∧
   u≤ N∧w≤ 6*u∧2*u+w≤ 8*u∧
   A3.Rough L t∧A3.Rough L u∧
   A3.Rough L (2*u+w)∧
   Odd t∧Odd u∧Odd w∧Odd (2*u+w)∧
   A3.Bg L Ab Kb b∧
   A3.Bg L Ao Ko a:=by
 rcases EG.mp hT with ⟨hE,hK,hR⟩
 have hF:=A3.F5.mp hE
 have hM:=A3.EE.mp hK
 have hD:=
  Da.mp
   (A3.HF L Ao Ko N hE)
 have hG:Odd a:=
  A3.HG hE
 have hO:Odd b:=
  A3.H3 (by omega:2<L) hM.2.2.1
 have hH:0<a:=by omega
 have hP:0<b:=by omega
 rcases (KN
   hH hP hG).mp hR with
  ⟨t,u,w,hS,hI,hQ⟩
 have ht:0<t:=by
  by_contra h
  have:t=0:=Nat.eq_zero_of_not_pos h
  rw [hI,this,zero_mul] at hH
  omega
 have hu:0<u:=by
  by_contra h
  have:u=0:=Nat.eq_zero_of_not_pos h
  rw [hQ,this,mul_zero] at hP
  omega
 have hw:0<w:=by
  by_contra h
  have:w=0:=Nat.eq_zero_of_not_pos h
  rw [hI,this,mul_zero] at hH
  omega
 have hx:0<2*u+w:=by omega
 have hg:u≤ b:=by
  rw [hQ]
  have hf:0<t*(2*u+w):=Nat.mul_pos ht hx
  calc
   u≤ (t*(2*u+w))*u:=
    Nat.le_mul_of_pos_left u hf
   _=t*u*(2*u+w):=by ring
 have hi:u≤ N:=hg.trans hM.2.1
 have hA:N≤ 3*b:=by
  have hJ:=hM.1
  omega
 have hC:a≤ 6*b:=by
  have hB:=hD.2
  omega
 have hd:t*(2*u+w)*w≤
   t*(2*u+w)*(6*u):=by
  calc
   t*(2*u+w)*w=
     t*w*(2*u+w):=by ring
   _=a:=hI.symm
   _≤ 6*b:=hC
   _=t*(2*u+w)*(6*u):=by rw [hQ];ring
 have hX:0<t*(2*u+w):=Nat.mul_pos ht hx
 have hm:w≤ 6*u:=
  le_of_mul_le_mul_left hd (by exact_mod_cast hX)
 have ho:2*u+w≤ 8*u:=by omega
 have hW
   {r:ℕ} (hr:r∣b):A3.Rough L r:=by
  intro p hp hU hV
  exact hM.2.2.1 p hp hU (hV.trans hr)
 have hY:t∣b:=by
  rw [hQ]
  simpa [mul_assoc] using dvd_mul_right t (u*(2*u+w))
 have hh:u∣b:=by
  rw [hQ]
  exact ⟨t*(2*u+w),by ring⟩
 have hq:2*u+w∣b:=by
  rw [hQ]
  exact dvd_mul_left (2*u+w) (t*u)
 have ha:=hW hY
 have hk:=hW hh
 have hv:=hW hq
 have hb:Odd (t*u*(2*u+w)):=by
  simpa [hQ] using hO
 have hc:Odd (t*(u*(2*u+w))):=by
  simpa [mul_assoc] using hb
 have hZ:Odd t:=Nat.Odd.of_mul_left hc
 have hl:Odd (u*(2*u+w)):=
  Nat.Odd.of_mul_right hc
 have hj:Odd u:=Nat.Odd.of_mul_left hl
 have hs:Odd (2*u+w):=Nat.Odd.of_mul_right hl
 have hn:Odd w:=by
  have:Odd (t*w*(2*u+w)):=by
   simpa [hI] using hG
  have this':Odd (t*(w*(2*u+w))):=by
   simpa [mul_assoc] using this
  have he:Odd (w*(2*u+w)):=
   Nat.Odd.of_mul_right this'
  exact Nat.Odd.of_mul_left he
 exact ⟨t,u,w,ht,hu,hw,hS,hI,hQ,
  hi,hm,ho,ha,hk,hv,
  hZ,hj,hn,hs,hM.2.2.2,
  hF.2⟩
end E3

-- AsymptoticReduction
namespace E3
lemma erdos327Conclusion_of_evenEndpoint
  (h:EvenEndpointConclusion):Erdos327Conclusion:=by
 rcases h with ⟨η,hη,N₀,hE⟩
 obtain ⟨K,hK⟩:=exists_nat_ge (4*(1+η)/η)
 refine ⟨η/4,by positivity,max (2*N₀) K,?_⟩
 intro X hX
 have hP:2*N₀≤ X:=
  le_trans (le_max_left (2*N₀) K) hX
 have hN:N₀≤ X/2:=by omega
 rcases hE (X/2) hN with ⟨A,hA,hB,hG⟩
 refine ⟨A,?_,hB,?_⟩
 ·intro a ha
  have hF:=(Da.mp (hA ha))
  apply Da.mpr
  constructor
  ·exact hF.1
  ·have hI:2*(X/2)≤ X:=by omega
   exact le_trans hF.2 hI
 ·have hD:K≤ X:=
   le_trans (le_max_right (2*N₀) K) hX
  have hC:(K:ℝ)≤ (X:ℝ):=by exact_mod_cast hD
  have hO:4*(1+η)≤ η*(X:ℝ):=by
   have hH:4*(1+η)/η≤ (X:ℝ):=
    le_trans hK hC
   simpa [mul_comm] using (div_le_iff₀ hη).mp hH
  have hM:X≤ 2*(X/2)+1:=by omega
  have hJ:
    (X:ℝ)/2-1≤ ((X/2:ℕ):ℝ):=by
   have hL:
     (X:ℝ)≤ 2*((X/2:ℕ):ℝ)+1:=by
    exact_mod_cast hM
   linarith
  calc
   (1/2+η/4)*(X:ℝ)
     ≤ (1+η)*((X:ℝ)/2-1):=by
       nlinarith
   _≤ (1+η)*((X/2:ℕ):ℝ):=by
       gcongr
   _≤ (A.card:ℝ):=hG
end E3

-- SourceFilter
namespace E3
def rankFilteredSource
  (U S:Finset ℕ) (score:ℕ→ℕ):Finset ℕ:=by
 classical
 exact S.filter fun b=>
  ∀ d∈U,d≠b→score d≤ score b→¬ ConflictTwo b d
@[simp] lemma EH
  {U S:Finset ℕ} {score:ℕ→ℕ} {b:ℕ}:
  b∈rankFilteredSource U S score↔
   b∈S∧
   ∀ d∈U,d≠b→score d≤ score b→
    ¬ ConflictTwo b d:=by
 classical
 simp [rankFilteredSource]
lemma HL
  (U S:Finset ℕ) (score:ℕ→ℕ):
  rankFilteredSource U S score⊆S:=by
 intro b hb
 exact (EH.mp hb).1
lemma HN
  {U S:Finset ℕ} {score:ℕ→ℕ}
  (hA:S⊆U):
  OMA.S_erdos_327.IsAdmissible 2 (rankFilteredSource U S score):=by
 intro b hb d hd hC
 have hB:=(EH.mp hb)
 have hF:=(EH.mp hd)
 rcases le_total (score d) (score b) with hG | hD
 ·exact hB.2 d (hA hF.1) hC.symm hG
 ·intro hE
  exact hF.2 b (hA hB.1) hC hD
   ((K8 d b).mpr hE)
end E3

-- AnalyticAssembly
namespace E3
def rankBad
  (U S:Finset ℕ) (score:ℕ→ℕ):Finset ℕ:=by
 classical
 exact S.filter fun b↦
  ∃ d∈U,d≠b∧score d≤ score b∧ConflictTwo b d
@[simp] lemma mem_rankBad
  {U S:Finset ℕ} {score:ℕ→ℕ} {b:ℕ}:
  b∈rankBad U S score↔
   b∈S∧
    ∃ d∈U,d≠b∧score d≤ score b∧ConflictTwo b d:=by
 classical
 simp [rankBad]
lemma rankFilteredSource_eq_sdiff_rankBad
  (U S:Finset ℕ) (score:ℕ→ℕ):
  rankFilteredSource U S score=S \ rankBad U S score:=by
 classical
 ext b
 simp only [EH,Finset.mem_sdiff,mem_rankBad]
 constructor
 ·rintro ⟨hA,hE⟩
  refine ⟨hA,?_⟩
  rintro ⟨_,d,hC,hD,hG,hB⟩
  exact hE d hC hD hG hB
 ·rintro ⟨hA,hF⟩
  refine ⟨hA,?_⟩
  intro d hC hD hG hB
  exact hF ⟨hA,d,hC,hD,hG,hB⟩
lemma HO
  (U S:Finset ℕ) (score:ℕ→ℕ):
  rankBad U S score⊆S:=by
 intro b hb
 exact (mem_rankBad.mp hb).1
lemma card_rankFilteredSource_add_rankBad
  (U S:Finset ℕ) (score:ℕ→ℕ):
  (rankFilteredSource U S score).card+
    (rankBad U S score).card=
   S.card:=by
 rw [rankFilteredSource_eq_sdiff_rankBad,
  Finset.card_sdiff_of_subset (HO U S score)]
 exact Nat.sub_add_cancel
  (Finset.card_le_card (HO U S score))
lemma rankFilteredSource_card_lower
  {U S:Finset ℕ} {score:ℕ→ℕ} {sLoss sSize:ℝ}
  (hD:sSize≤ (S.card:ℝ))
  (hC:((rankBad U S score).card:ℝ)≤ sLoss):
  sSize-sLoss≤ (rankFilteredSource U S score).card:=by
 have hA:=card_rankFilteredSource_add_rankBad U S score
 have hB:
   ((rankFilteredSource U S score).card:ℝ)+
     ((rankBad U S score).card:ℝ)=
    (S.card:ℝ):=by
  exact_mod_cast hA
 linarith
lemma KU
  {ρ:ℝ} (hρ:0<ρ) {N₀:ℕ}
  (hG:
   ∀ N≥ N₀,∃ S:Finset ℕ,
    S⊆upto N∧
    (N:ℝ)*ρ/4≤ (S.card:ℝ)∧
    ((rankBad (upto N) S
     ArithmeticFunction.cardFactors).card:ℝ)≤
      (N:ℝ)*ρ/8):
  Erdos327SecondConclusion:=by
 refine ⟨ρ/8,by positivity,N₀,?_⟩
 intro N hN
 rcases hG N hN with ⟨S,hS,hE,hF⟩
 let B:=
  rankFilteredSource (upto N) S
   ArithmeticFunction.cardFactors
 have hD:B⊆S:=
  HL (upto N) S
   ArithmeticFunction.cardFactors
 have hC:B⊆upto N:=hD.trans hS
 have hA:OMA.S_erdos_327.IsAdmissible 2 B:=
  HN hS
 have hB:
   (N:ℝ)*ρ/8≤ (B.card:ℝ):=by
  dsimp [B]
  have h:=rankFilteredSource_card_lower
   (U:=upto N) (S:=S)
   (score:=ArithmeticFunction.cardFactors)
   hE hF
  linarith
 refine ⟨B,hC,hA,?_⟩
 convert hB using 1<;>ring
lemma KV
  {ρ:ℝ} (hρ:0<ρ) {N₀:ℕ}
  (hJ:
   ∀ N≥ N₀,∃ S O:Finset ℕ,
    S⊆upto N∧
    O⊆upto (2*N)∧
    (∀ a∈O,Odd a)∧
    (N:ℝ)*ρ/4≤ (S.card:ℝ)∧
    ((rankBad (upto N) S
     ArithmeticFunction.cardFactors).card:ℝ)≤
      (N:ℝ)*ρ/8∧
    (N:ℝ)-(N:ℝ)*ρ/32≤ (O.card:ℝ)∧
    ((Bt O
     (rankFilteredSource (upto N) S
      ArithmeticFunction.cardFactors)).card:ℝ)≤
       (N:ℝ)*ρ/32):
  EvenEndpointConclusion:=by
 apply KK hρ
 intro N hN
 rcases hJ N hN with
  ⟨S,O,hS,hO,hI,hG,hH,hF,hE⟩
 let B:=
  rankFilteredSource (upto N) S
   ArithmeticFunction.cardFactors
 have hD:B⊆S:=
  HL (upto N) S
   ArithmeticFunction.cardFactors
 have hC:B⊆upto N:=hD.trans hS
 have hA:OMA.S_erdos_327.IsAdmissible 2 B:=
  HN hS
 have hB:
   (N:ℝ)*ρ/8≤ (B.card:ℝ):=by
  dsimp [B]
  have h:=rankFilteredSource_card_lower
   (U:=upto N) (S:=S)
   (score:=ArithmeticFunction.cardFactors)
   hG hH
  linarith
 exact ⟨O,B,hO,hC,hI,hA,
  hF,hE,hB⟩
lemma erdos327Conclusion_of_analytic_sets
  {ρ:ℝ} (hρ:0<ρ) {N₀:ℕ}
  (hA:
   ∀ N≥ N₀,∃ S O:Finset ℕ,
    S⊆upto N∧
    O⊆upto (2*N)∧
    (∀ a∈O,Odd a)∧
    (N:ℝ)*ρ/4≤ (S.card:ℝ)∧
    ((rankBad (upto N) S
     ArithmeticFunction.cardFactors).card:ℝ)≤
      (N:ℝ)*ρ/8∧
    (N:ℝ)-(N:ℝ)*ρ/32≤ (O.card:ℝ)∧
    ((Bt O
     (rankFilteredSource (upto N) S
      ArithmeticFunction.cardFactors)).card:ℝ)≤
       (N:ℝ)*ρ/32):
  Erdos327Conclusion:=
 erdos327Conclusion_of_evenEndpoint
  (KV hρ hA)
end E3

-- SourceCoordinates
namespace E3
lemma KX
  {b c:ℕ} (hb:0<b)
  (hA:ConflictTwo b c):
  ∃ g u v:ℕ,
   g=Nat.gcd b c∧
   b=g*u∧
   c=g*v∧
   Nat.Coprime u v∧
   u*(u+v)∣2*b:=by
 let g:=Nat.gcd b c
 let u:=b/g
 let v:=c/g
 have hg:0<g:=
  Nat.gcd_pos_of_pos_left c hb
 have hD:g*u=b:=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left b c)
 have hE:g*v=c:=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right b c)
 have hB:Nat.Coprime u v:=by
  simpa [g,u,v] using
   (Nat.coprime_div_gcd_div_gcd (m:=b) (n:=c) hg)
 have hF:
   g*(u+v)∣g*(2*g*(u*v)):=by
  rw [←hD,←hE] at hA
  simpa [ConflictTwo,mul_add,add_comm,mul_assoc,mul_left_comm,
   mul_comm] using hA
 have hJ:
   u+v∣2*g*(u*v):=
  (mul_dvd_mul_iff_left hg.ne').mp hF
 have hH:Nat.Coprime (u+v) v:=
  Nat.coprime_add_self_left.mpr hB
 have hI:u+v∣2*b:=by
  have:u+v∣(2*g*u)*v:=by
   simpa [mul_assoc,mul_left_comm,mul_comm] using hJ
  have:u+v∣2*g*u:=
   hH.dvd_of_dvd_mul_right this
  simpa [←hD,mul_assoc,mul_left_comm,mul_comm] using this
 have hK:u∣2*b:=by
  refine ⟨2*g,?_⟩
  rw [←hD]
  ring
 have hC:Nat.Coprime u (u+v):=
  Nat.coprime_self_add_right.mpr hB
 have hG:u*(u+v)∣2*b:=
  hC.mul_dvd_of_dvd_of_dvd hK hI
 exact ⟨g,u,v,rfl,hD.symm,hE.symm,hB,hG⟩
end E3

-- SourceBadCoordinates
namespace E3
open Finset
open scoped ArithmeticFunction.Omega
lemma KY
  {L N b:ℕ} {A K:ℝ} (hN:2≤ N)
  (hb:b∈rankBad (upto N)
   (A3.regularSource L A K N)
   ArithmeticFunction.cardFactors):
  ∃ g u v d:ℕ,
   0<g∧0<u∧0<v∧0<d∧
   Nat.Coprime u v∧
   b=g*u∧
   2*b=u*(u+v)*d∧
   u≤ N∧v≤ 3*u∧u+v≤ 4*u∧
   ArithmeticFunction.cardFactors v≤
    ArithmeticFunction.cardFactors u∧
   (u,v)≠(1,1)∧
   A3.Rough L b∧
   A3.Bg L A K b:=by
 rcases mem_rankBad.mp hb with
  ⟨hE,c,hJ,hK,hU,hL⟩
 have hC:=A3.EE.mp hE
 have hF:0<b:=by omega
 have hI:=Da.mp hJ
 have hO:0<c:=by omega
 rcases KX hF hL with
  ⟨g,u,v,_hgcd,hG,hP,hM,hT⟩
 have hg:0<g:=by
  by_contra h
  have:g=0:=Nat.eq_zero_of_not_pos h
  rw [hG,this,zero_mul] at hF
  omega
 have hu:0<u:=by
  by_contra h
  have:u=0:=Nat.eq_zero_of_not_pos h
  rw [hG,this,mul_zero] at hF
  omega
 have hv:0<v:=by
  by_contra h
  have:v=0:=Nat.eq_zero_of_not_pos h
  rw [hP,this,mul_zero] at hO
  omega
 rcases hT with ⟨d,hQ⟩
 have hV:2*b=u*(u+v)*d:=hQ
 have hd:0<d:=by
  by_contra h
  have:d=0:=Nat.eq_zero_of_not_pos h
  have hW:0<2*b:=by omega
  rw [hV,this,mul_zero] at hW
  omega
 have hY:u≤ b:=by
  rw [hG]
  exact Nat.le_mul_of_pos_left u hg
 have hZ:u≤ N:=hY.trans hC.2.1
 have hA:N≤ 3*b:=by
  have hD:=hC.1
  omega
 have hH:c≤ 3*b:=hI.2.trans hA
 have hR:g*v≤ g*(3*u):=by
  calc
   g*v=c:=hP.symm
   _≤ 3*b:=hH
   _=g*(3*u):=by rw [hG];ring
 have he:v≤ 3*u:=
  le_of_mul_le_mul_left hR (by exact_mod_cast hg)
 have hf:u+v≤ 4*u:=by omega
 have hB:ArithmeticFunction.cardFactors v≤
   ArithmeticFunction.cardFactors u:=by
  rw [hG,hP,
   ArithmeticFunction.cardFactors_mul hg.ne' hu.ne',
   ArithmeticFunction.cardFactors_mul hg.ne' hv.ne'] at hU
  omega
 have hS:(u,v)≠(1,1):=by
  intro ha
  have hX:u=1:=congrArg Prod.fst ha
  have hc:v=1:=congrArg Prod.snd ha
  apply hK
  rw [hG,hP,hX,hc]
 exact ⟨g,u,v,d,hg,hu,hv,hd,hM,hG,hV,
  hZ,he,hf,hB,hS,hC.2.2.1,
  hC.2.2.2⟩
end E3

-- CoordinateCounting
namespace E3.A3
open Finset
abbrev Bz:=(ℕ×ℕ)×ℕ
def AA (q:Bz):ℕ:=q.1.1
def AH (q:Bz):ℕ:=q.1.2
def Az (q:Bz):ℕ:=q.2
def Bu (q:Bz):ℕ:=
 AA q*(AA q+AH q)*Az q/2
lemma GG
  {L b r:ℕ} (hr:r∣2*b) (hb:Rough L b):
  B6 L r:=by
 intro p hE hA hD hH
 have hG:p∣2*b:=hH.trans hr
 rcases hE.dvd_mul.mp hG with hF | hB
 ·have hC:p=2:=
   (Nat.prime_dvd_prime_iff_eq hE Nat.prime_two).mp hF
  omega
 ·exact hb p hE hD hB
lemma KZ
  {L b u v d:ℕ} (hL:3≤ L)
  (hu:0<u) (hv:0<v) (hR:(u,v)≠(1,1))
  (hA:2*b=u*(u+v)*d)
  (hS:Rough L b):
  L≤ u+v:=by
 by_contra hE
 have hW:u+v<L:=Nat.lt_of_not_ge hE
 have hT:2<u+v:=by
  have hX:2≤ u+v:=by omega
  by_contra hF
  have hV:u+v=2:=by omega
  have hY:u=1:=by omega
  have hZ:v=1:=by omega
  exact hR (by simp [hY,hZ])
 have hG:Odd b:=H3 (by omega) hS
 have hU:u+v∣u*(u+v)*d:=
  ⟨u*d,by ring⟩
 rcases Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt hT with
  hB | ⟨p,hM,hO,hK⟩
 ·have hC:4∣u*(u+v)*d:=
   hB.trans hU
  have hD:4∣2*b:=by
   rwa [←hA] at hC
  rcases hD with ⟨k,hk⟩
  rcases hG with ⟨r,hr⟩
  omega
 ·have hN:p∣u*(u+v)*d:=
   hO.trans hU
  have hQ:p∣2*b:=by
   rwa [←hA] at hN
  rcases hM.dvd_mul.mp hQ with hP | hH
  ·have hI:p=2:=
    (Nat.prime_dvd_prime_iff_eq hM Nat.prime_two).mp hP
   rcases hK with ⟨r,hr⟩
   omega
  ·have hJ:p≤ u+v:=
    Nat.le_of_dvd (by omega) hO
   exact hS p hM (hJ.trans_lt hW) hH
def BG
  (L N:ℕ) (A K:ℝ):Finset Bz:=
 (((Icc 1 N)×ˢ (Icc 1 (3*N)))×ˢ (Icc 1 (2*N))).filter fun q↦
  Nat.Coprime (AA q) (AH q)∧
   AH q≤ 3*AA q∧
   ArithmeticFunction.cardFactors (AH q)≤
    ArithmeticFunction.cardFactors (AA q)∧
   (AA q,AH q)≠(1,1)∧
   2*Bu q=
    AA q*(AA q+AH q)*Az q∧
   L≤ AA q+AH q∧
   N/2≤ Bu q∧Bu q≤ N∧
   B6 L (AA q)∧
   B6 L (AA q+AH q)∧
   B6 L (Az q)∧
   Rough L (Bu q)∧
   Bg L A K (Bu q)
lemma HR
  {L N b:ℕ} {A K:ℝ} (hL:3≤ L) (hN:2≤ N)
  (hb:b∈E3.rankBad (E3.upto N)
   (regularSource L A K N)
   ArithmeticFunction.cardFactors):
  ∃ q∈BG L N A K,
   Bu q=b:=by
 rcases E3.KY hN hb with
  ⟨g,u,v,d,hg,hu,hv,hd,hE,hC,hK,
   hV,hY,_huv4u,hQ,hJ,hP,hO⟩
 have hB:=
  (E3.mem_rankBad.mp hb).1
 have hA:=EE.mp hB
 have hX:v≤ 3*N:=by omega
 have hD:0<u*(u+v):=
  Nat.mul_pos hu (Nat.add_pos_left hu v)
 have hI:d≤ u*(u+v)*d:=by
  exact Nat.le_mul_of_pos_left d hD
 have hM:u*(u+v)*d≤ 2*N:=by
  rw [←hK]
  omega
 have hF:d≤ 2*N:=hI.trans hM
 let q:Bz:=((u,v),d)
 have hZ:Bu q=b:=by
  dsimp [q,Bu,AA,AH,Az]
  omega
 have hS:L≤ u+v:=
  KZ hL hu hv hJ hK hP
 have hU:u∣2*b:=by
  rw [hK]
  exact ⟨(u+v)*d,by ring⟩
 have hR:u+v∣2*b:=by
  rw [hK]
  exact ⟨u*d,by ring⟩
 have hG:d∣2*b:=by
  rw [hK]
  exact ⟨u*(u+v),by ring⟩
 have hW:=GG hU hP
 have hT:=GG hR hP
 have hH:=GG hG hP
 refine ⟨q,?_,hZ⟩
 rw [BG,mem_filter]
 refine ⟨?_,?_⟩
 ·exact mem_product.mpr
   ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨hu,hV⟩,
     mem_Icc.mpr ⟨hv,hX⟩⟩,
    mem_Icc.mpr ⟨hd,hF⟩⟩
 ·dsimp [q,AA,AH]
  rw [hZ]
  exact ⟨hE,hY,hQ,hJ,hK,hS,
   hA.1,hA.2.1,
   hW,hT,hH,hP,hO⟩
lemma card_rankBad_le_sourceCoordinateSet
  {L N:ℕ} {A K:ℝ} (hL:3≤ L) (hN:2≤ N):
  (E3.rankBad (E3.upto N)
   (regularSource L A K N)
   ArithmeticFunction.cardFactors).card≤
    (BG L N A K).card:=by
 classical
 let bad:=
  E3.rankBad (E3.upto N)
   (regularSource L A K N)
   ArithmeticFunction.cardFactors
 let f:ℕ→Bz:=fun b↦
  if hb:b∈bad then
   Classical.choose (HR hL hN hb)
  else ((0,0),0)
 have hD {b:ℕ} (hb:b∈bad):
   f b∈BG L N A K∧
    Bu (f b)=b:=by
  dsimp [f]
  rw [dif_pos hb]
  exact Classical.choose_spec (HR hL hN hb)
 apply card_le_card_of_injOn f
 ·intro b hb
  exact (hD hb).1
 ·intro b₁ hA b₂ hB hC
  have h₁:=(hD hA).2
  have h₂:=(hD hB).2
  rw [hC] at h₁
  exact h₁.symm.trans h₂
abbrev B8:=(ℕ×ℕ)×ℕ
def At (q:B8):ℕ:=q.1.1
def AP (q:B8):ℕ:=q.1.2
def Ag (q:B8):ℕ:=q.2
def AE (q:B8):ℕ:=2*AP q+Ag q
def Cy (q:B8):ℕ:=
 At q*Ag q*AE q
def Cz (q:B8):ℕ:=
 At q*AP q*AE q
def BB
  (L N:ℕ) (Ab Kb Ao Ko:ℝ):Finset B8:=
 (((Icc 1 N)×ˢ (Icc 1 N))×ˢ (Icc 1 (6*N))).filter fun q↦
  Nat.Coprime (AP q) (Ag q)∧
   Ag q≤ 6*AP q∧
   AE q≤ 8*AP q∧
   Cy q∈oddHost N∧
   N/2≤ Cz q∧Cz q≤ N∧
   Rough L (At q)∧Rough L (AP q)∧
   Rough L (AE q)∧
   Odd (At q)∧Odd (AP q)∧Odd (Ag q)∧
   Odd (AE q)∧
   Bg L Ab Kb (Cz q)∧
   Bg L Ao Ko (Cy q)
lemma Kc
  {L N a b:ℕ} {Ab Kb Ao Ko:ℝ}
  (hL:3≤ L) (hN:2≤ N)
  (hG:
   (a,b)∈E3.mixedEdges
    (regularOddHost L Ao Ko N)
    (E3.rankFilteredSource (E3.upto N)
     (regularSource L Ab Kb N)
     ArithmeticFunction.cardFactors)):
  ∃ q∈BB L N Ab Kb Ao Ko,
   Cy q=a∧Cz q=b:=by
 have hH:=E3.EG.mp hG
 have hC:
   b∈regularSource L Ab Kb N:=
  (E3.EH.mp hH.2.1).1
 have hI:
   (a,b)∈E3.mixedEdges
    (regularOddHost L Ao Ko N)
    (regularSource L Ab Kb N):=
  E3.EG.mpr
   ⟨hH.1,hC,hH.2.2⟩
 rcases E3.KQ hL hN hI with
  ⟨t,u,w,ht,hu,hw,hF,ha,hb,hR,hV,hX,
   hQ,hT,hZ,hP,hS,hW,hY,
   hD,hA⟩
 have hB:=EE.mp hC
 have hM:t≤ b:=by
  rw [hb]
  have hE:0<u*(2*u+w):=
   Nat.mul_pos hu (by omega)
  calc
   t≤ t*(u*(2*u+w)):=
    Nat.le_mul_of_pos_right t hE
   _=t*u*(2*u+w):=by ring
 have hO:t≤ N:=hM.trans hB.2.1
 have hU:w≤ 6*N:=by omega
 let q:B8:=((t,u),w)
 have hJ:Cy q=a:=by
  dsimp [q,Cy,At,Ag,AE,AP]
  exact ha.symm
 have hK:Cz q=b:=by
  dsimp [q,Cz,At,AP,AE,Ag]
  exact hb.symm
 refine ⟨q,?_,hJ,hK⟩
 rw [BB,mem_filter]
 refine ⟨?_,?_⟩
 ·exact mem_product.mpr
   ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨ht,hO⟩,
     mem_Icc.mpr ⟨hu,hR⟩⟩,
    mem_Icc.mpr ⟨hw,hU⟩⟩
 ·dsimp [q,AP,Ag,AE,At]
  rw [hJ,hK]
  exact ⟨hF,hV,hX,
   (F5.mp hH.1).1,
   hB.1,hB.2.1,hQ,hT,hZ,
   hP,hS,hW,hY,hD,hA⟩
end E3.A3

-- FactorCounts
namespace E3.A3
open scoped ArithmeticFunction.Omega ArithmeticFunction.omega
lemma F6
  {L X n:ℕ} (hn:0<n) (hA:n≤ X)
  (hH:Rough L n):
  A2 L X n=
   ArithmeticFunction.cardFactors n:=by
 unfold A2
 rw [ArithmeticFunction.cardFactors_apply]
 congr 1
 apply List.filter_eq_self.mpr
 intro p hD
 have hG:=Nat.prime_of_mem_primeFactorsList hD
 have hB:=Nat.dvd_of_mem_primeFactorsList hD
 have hC:L≤ p:=by
  by_contra hF
  exact hH p hG (Nat.lt_of_not_ge hF) hB
 have hE:p≤ n:=Nat.le_of_dvd hn hB
 simpa using (show L≤ p∧p≤ X from ⟨hC,hE.trans hA⟩)
lemma Kd
  (L X n:ℕ):
  A2 L X n≤
   ArithmeticFunction.cardFactors n:=by
 unfold A2
 rw [ArithmeticFunction.cardFactors_apply]
 exact List.length_filter_le _ _
lemma F7
  {q:ℝ} (hA:0≤ q) (hB:q≤ 1)
  (L X n:ℕ):
  q^ArithmeticFunction.cardFactors n≤
   q^A2 L X n:=
 pow_le_pow_of_le_one hA hB
  (Kd L X n)
end E3.A3

-- SourceIndicator
namespace E3.A3
open Finset Real
open scoped ArithmeticFunction.Omega
section
lemma HT
  {L X b n:ℕ}
  (hL:3≤ L) (hn:0<n) (hK:n≤ X)
  (hO:Rough L b) (hM:n∣2*b):
  ArithmeticFunction.cardFactors n≤
   A2 L X n+1:=by
 rcases Nat.even_or_odd n with hB | hN
 ·rcases hB with ⟨k,hk⟩
  have hI:n=2*k:=by omega
  have hC:0<k:=by omega
  have hF:k≤ X:=by omega
  rcases hM with ⟨c,hc⟩
  have hA:b=k*c:=by
   have hP:2*b=2*(k*c):=by
    rw [hc,hI]
    ring
   exact Nat.eq_of_mul_eq_mul_left (by omega) hP
  have hD:k∣b:=⟨c,hA⟩
  have hE:Rough L k:=hO.of_dvd hD
  have hG:=
   F6
    hC hF hE
  rw [hI,
   ArithmeticFunction.cardFactors_mul (by norm_num) hC.ne',
   ArithmeticFunction.cardFactors_apply_prime Nat.prime_two,
   H2 hL hC.ne',
   hG]
  omega
 ·have hH:n∣b:=
   hN.coprime_two_right.dvd_of_dvd_mul_left hM
  have hJ:Rough L n:=hO.of_dvd hH
  have hG:=
   F6
    hn hK hJ
  omega
lemma Ke
  {L N:ℕ} {A K:ℝ} {q:Bz}
  (hL:3≤ L) (hq:q∈BG L N A K):
  ArithmeticFunction.cardFactors (AA q)+
     ArithmeticFunction.cardFactors (AA q+AH q)+
     A2 L (AA q+AH q)
      (Az q)≤
   A2 L (AA q+AH q)
     (Bu q)+2:=by
 rw [BG,mem_filter] at hq
 rcases hq with
  ⟨hH,hB,_hv3u,_hscore,_hpair,hF,_hLsum,
   _hbLower,_hbUpper,_hoddU,_hoddSum,_hoddD,
   hJ,_hregular⟩
 rcases mem_product.mp hH with ⟨hT,hE⟩
 rcases mem_product.mp hT with ⟨hP,hV⟩
 have hO:0<AA q:=(mem_Icc.mp hP).1
 have hU:0<AH q:=(mem_Icc.mp hV).1
 have hD:0<Az q:=(mem_Icc.mp hE).1
 have hK:0<AA q+AH q:=by omega
 have hA:0<Bu q:=by
  have hI:
    0<AA q*(AA q+AH q)*Az q:=
   Nat.mul_pos (Nat.mul_pos hO hK) hD
  have:0<2*Bu q:=by
   rw [hF]
   exact hI
  omega
 have hR:AA q∣2*Bu q:=by
  refine ⟨(AA q+AH q)*Az q,?_⟩
  rw [hF]
  ring
 have hN:
   AA q+AH q∣2*Bu q:=by
  refine ⟨AA q*Az q,?_⟩
  rw [hF]
  ring
 have hS:AA q≤ AA q+AH q:=by omega
 have hQ:=
  HT
   hL hO hS hJ hR
 have hM:=
  HT
   hL hK le_rfl hJ hN
 have hG:
   A2 L (AA q+AH q)
     (AA q*(AA q+AH q)*Az q)=
    A2 L (AA q+AH q)
      (AA q)+
     A2 L (AA q+AH q)
      (AA q+AH q)+
     A2 L (AA q+AH q)
      (Az q):=by
  rw [EC
   (Nat.mul_ne_zero hO.ne' hK.ne') hD.ne',
   EC hO.ne' hK.ne']
 have hC:
   A2 L (AA q+AH q)
      (AA q)+
     A2 L (AA q+AH q)
      (AA q+AH q)+
     A2 L (AA q+AH q)
      (Az q)=
    A2 L (AA q+AH q)
     (Bu q):=by
  calc
   _=A2 L (AA q+AH q)
     (AA q*(AA q+AH q)*
      Az q):=hG.symm
   _=A2 L (AA q+AH q)
     (2*Bu q):=by rw [hF]
   _=_:=
    H2 hL hA.ne'
 omega
lemma Kf
  {L N:ℕ} {A K:ℝ} {q:Bz}
  (hL:3≤ L) (hq:q∈BG L N A K):
  ((ArithmeticFunction.cardFactors (AA q)+
    ArithmeticFunction.cardFactors (AA q+AH q)+
    A2 L (AA q+AH q)
     (Az q):ℕ):ℝ)≤
   A*log
     (log (AA q+AH q)/log L)+
    K+2:=by
 have hB:=
  Ke hL hq
 have hD:=hq
 rw [BG,mem_filter] at hD
 rcases hD.2 with
  ⟨_hcop,_hv3u,_hscore,_hpair,_hexact,hA,
   _hbLower,_hbUpper,_hoddU,_hoddSum,_hoddD,
   _hrough,hF⟩
 have hE:=
  hF (AA q+AH q) hA
 have hC:
   ((ArithmeticFunction.cardFactors (AA q)+
     ArithmeticFunction.cardFactors
      (AA q+AH q)+
     A2 L (AA q+AH q)
      (Az q):ℕ):ℝ)≤
    ((A2 L
      (AA q+AH q) (Bu q)+2:ℕ):
     ℝ):=by
  exact_mod_cast hB
 push_cast at hC
 push_cast at hE ⊢
 linarith
lemma Kg
  {L N:ℕ} {A K:ℝ} {q:Bz}
  (hL:3≤ L) (hq:q∈BG L N A K):
  (1:ℝ)≤
   exp (log 4*
    (A*log
      (log (AA q+AH q)/log L)+
     K+2 -
     (ArithmeticFunction.cardFactors (AA q)+
      ArithmeticFunction.cardFactors
       (AA q+AH q)+
      A2 L (AA q+AH q)
       (Az q):ℕ))):=by
 apply one_le_exp
 apply mul_nonneg (log_pos (by norm_num)).le
 exact sub_nonneg.mpr
  (Kf hL hq)
def Db
  (L:ℕ) (A K:ℝ) (q:Bz):ℝ:=
 exp (log 4*
   (A*log
     (log (AA q+AH q)/log L)+
    K+2))*
  (1/4:ℝ)^
   ArithmeticFunction.cardFactors (AA q)*
  (1/4:ℝ)^
   ArithmeticFunction.cardFactors (AA q+AH q)*
  (1/4:ℝ)^
   A2 L (AA q+AH q)
    (Az q)
lemma Kh
  {L N:ℕ} {A K:ℝ} {q:Bz}
  (hL:3≤ L) (hq:q∈BG L N A K):
  (1:ℝ)≤ Db L A K q:=by
 let countU:=ArithmeticFunction.cardFactors (AA q)
 let countSum:=
  ArithmeticFunction.cardFactors (AA q+AH q)
 let countD:=
  A2 L (AA q+AH q) (Az q)
 let budget:ℝ:=
  A*log (log (AA q+AH q)/log L)+K+2
 have hC (n:ℕ):
   (1/4:ℝ)^n=exp (-(n:ℝ)*log 4):=by
  have hA:exp (-log 4)=(1/4:ℝ):=by
   rw [exp_neg,exp_log (by norm_num:(0:ℝ)<4)]
   norm_num
  calc
   (1/4:ℝ)^n=exp (-log 4)^n:=by rw [hA]
   _=exp ((n:ℝ)*(-log 4)):=
    (exp_nat_mul (-log 4) n).symm
   _=exp (-(n:ℝ)*log 4):=by ring_nf
 have hB:
   Db L A K q=
    exp (log 4*(budget -
     ((countU+countSum+countD:ℕ):ℝ))):=by
  unfold Db
  dsimp [budget,countU,countSum,countD]
  rw [hC,hC,hC,←exp_add,←exp_add,←exp_add]
  congr 1
  push_cast
  ring
 rw [hB]
 exact Kg hL hq
end
end E3.A3

-- EulerProductBounds
namespace E3.A3
open Filter Real Finset
open scoped BigOperators
def pSum (N:ℕ):ℝ:=
 ∑p∈Nat.primesLE N,1/(p:ℝ)
lemma Ki (N:ℕ):
  0≤ pSum N:=by
 unfold pSum
 positivity
lemma FZ {N:ℕ} (hN:2≤ N):
  pSum N≤
   log (log N)+
    Mertens.Weight.prime.M+
    (log 4+3)/log N:=by
 have h:=Mertens.sum_prime_inv_sub_sub_bound_nat hN
 rw [abs_le] at h
 unfold pSum
 linarith
lemma HU {N:ℕ} (hN:2≤ N):
  log (log N)+
    Mertens.Weight.prime.M -
    (log 4+3)/log N≤
   pSum N:=by
 have h:=Mertens.sum_prime_inv_sub_sub_bound_nat hN
 rw [abs_le] at h
 unfold pSum
 linarith
lemma Kj {L X:ℕ} (hA:L≤ X):
  Nat.primesLE L⊆Nat.primesLE X:=by
 intro p hp
 rw [Nat.mem_primesLE] at hp ⊢
 exact ⟨hp.1.trans hA,hp.2⟩
def Dt (L X:ℕ):ℝ:=
 ∑p∈Nat.primesLE X \ Nat.primesLE L,1/(p:ℝ)
lemma Kk {L X:ℕ} (hA:L≤ X):
  Dt L X=pSum X-pSum L:=by
 unfold Dt pSum
 exact Finset.sum_sdiff_eq_sub (Kj hA)
lemma Kl {L X:ℕ} (hL:2≤ L) (hA:L≤ X):
  Dt L X≤
   log (log X)-log (log L)+
    (log 4+3)/log X+(log 4+3)/log L:=by
 rw [Kk hA]
 have hX:2≤ X:=hL.trans hA
 linarith [FZ hX,HU hL]
lemma HV (s:Finset ℕ)
  (hs:∀ p∈s,p.Prime):
  (∑p∈s,((p:ℝ)^2)⁻¹)≤ 1:=by
 by_cases hD:s=∅
 ·simp [hD]
 let X:=s.max' (nonempty_iff_ne_empty.mpr hD)
 have hE:s⊆Ioc 1 X:=by
  intro p hp
  have hB:=hs p hp
  exact mem_Ioc.mpr ⟨hB.one_lt,le_max' s p hp⟩
 calc
  (∑p∈s,((p:ℝ)^2)⁻¹)
    ≤ ∑n∈Ioc 1 X,((n:ℝ)^2)⁻¹:=by
     apply sum_le_sum_of_subset_of_nonneg hE
     intro i _ _
     positivity
  _≤ (1:ℝ)⁻¹-(X:ℝ)⁻¹:=
   by
    simpa using
     (sum_Ioc_inv_sq_le_sub (α:=ℝ) one_ne_zero
      (Nat.one_le_iff_ne_zero.mpr (by
       intro hX
       have hA:=max'_mem s (nonempty_iff_ne_empty.mpr hD)
       have hC:=hs X hA
       exact hC.ne_zero hX)))
  _≤ 1:=by
   simp only [inv_one]
   exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg X))
lemma Fa {r:ℝ} (hA:0≤ r) (hB:r<1)
  (n:ℕ):
  (∑k∈range n,r^k)≤ (1-r)⁻¹:=by
 rw [inv_eq_one_div,le_div_iff₀ (sub_pos.mpr hB)]
 rw [geom_sum_mul_neg]
 exact sub_le_self 1 (pow_nonneg hA n)
lemma Km
  {w p:ℝ} (hw:0≤ w) (hp:w<p) (n:ℕ):
  (∑k∈range n,(w/p)^k)≤
   1+w/p+w^2/(p*(p-w)):=by
 have hA:0<p:=hw.trans_lt hp
 have hD:0≤ w/p:=div_nonneg hw hA.le
 have hE:w/p<1:=(div_lt_one hA).mpr hp
 calc
  (∑k∈range n,(w/p)^k)≤ (1-w/p)⁻¹:=
   Fa hD hE n
  _=1+w/p+w^2/(p*(p-w)):=by
   have hB:p≠0:=ne_of_gt hA
   have hC:p-w≠0:=ne_of_gt (sub_pos.mpr hp)
   field_simp [hB,hC]
   ring
lemma Kn
  {w p:ℝ} (hF:0≤ w) (hG:w≤ 5/2) (hp:3≤ p)
  (n:ℕ):
  (∑k∈range n,(w/p)^k)≤
   1+w/p+38/p^2:=by
 have hC:0<p:=by linarith
 have hI:w<p:=by linarith
 refine (Km hF hI n).trans ?_
 have hA:0<p*(p-w):=mul_pos hC (sub_pos.mpr hI)
 have hD:0<p^2:=sq_pos_of_pos hC
 have hE:
   w^2/(p*(p-w))≤ 38/p^2:=by
  rw [div_le_div_iff₀ hA hD]
  have hJ:0≤ w*(5/2-w):=
   mul_nonneg hF (sub_nonneg.mpr hG)
  have hH:w^2≤ 25/4:=by nlinarith
  have hB:w^2*p≤ 38*(p-w):=by
   calc
    w^2*p≤ (25/4)*p:=
     mul_le_mul_of_nonneg_right hH hC.le
    _≤ 38*(p-w):=by nlinarith
  have:=mul_le_mul_of_nonneg_left hB hC.le
  ring_nf at this ⊢
  exact this
 linarith
end E3.A3

-- Bonferroni
namespace E3.A3
open scoped BigOperators
open Finset
variable {ι:Type*}
def BM
  (s:Finset ι) (x:ι→ℝ) (k:ℕ):ℝ:=
 ∑t∈s.powersetCard k,∏i∈t,x i
def BN
  (s:Finset ι) (x:ι→ℝ) (m:ℕ):ℝ:=
 ∑k∈range m,(-1:ℝ)^k*BM s x k
def Cc
  (s:Finset ι) (x:ι→ℝ) (m:ℕ):ℝ:=
 (-1:ℝ)^m*
  ((∏i∈s,(1-x i))-BN s x m)
@[simp] lemma Kp (s:Finset ι) (x:ι→ℝ):
  BM s x 0=1:=by
 simp [BM]
@[simp] lemma RM (x:ι→ℝ) (k:ℕ):
  BM ∅ x (k+1)=0:=by
 rw [BM]
 have hA:
   (∅:Finset ι).powersetCard (k+1)=∅:=
  powersetCard_eq_empty.mpr (by simp)
 simp [hA]
@[simp] lemma RN (x:ι→ℝ) (k:ℕ):
  BM ∅ x k=if k=0 then 1 else 0:=by
 cases k<;>simp
lemma GH
  [DecidableEq ι] {a:ι} {s:Finset ι}
  (ha:a∉s) (x:ι→ℝ) (k:ℕ):
  BM (insert a s) x (k+1)=
   BM s x (k+1)+
    x a*BM s x k:=by
 classical
 rw [BM,BM,
  powersetCard_succ_insert ha,sum_union]
 ·rw [sum_image]
  ·simp only [Nat.succ_eq_add_one]
   rw [BM,mul_sum]
   congr 1
   apply sum_congr rfl
   intro u hu
   have hA:a∉u:=
    fun h↦ha ((mem_powersetCard.mp hu).1 h)
   rw [prod_insert hA]
  ·intro u hu v hv hE
   have hA:a∉u:=
    fun h↦ha ((mem_powersetCard.mp hu).1 h)
   have hB:a∉v:=
    fun h↦ha ((mem_powersetCard.mp hv).1 h)
   have hC:=
    congrArg (fun q:Finset ι↦q.erase a) hE
   simpa [hA,hB] using hC
 ·rw [disjoint_left]
  intro u hu hD
  have hA:a∉u:=
   fun h↦ha ((mem_powersetCard.mp hu).1 h)
  rcases mem_image.mp hD with ⟨v,_hv,rfl⟩
  exact hA (mem_insert_self _ _)
@[simp] lemma RO
  (s:Finset ι) (x:ι→ℝ):
  BN s x 0=0:=by
 simp [BN]
lemma EZ
  (s:Finset ι) (x:ι→ℝ) (m:ℕ):
  BN s x (m+1)=
   BN s x m+
    (-1:ℝ)^m*BM s x m:=by
 simp [BN,sum_range_succ]
lemma Kq
  [DecidableEq ι] {a:ι} {s:Finset ι}
  (ha:a∉s) (x:ι→ℝ) (m:ℕ):
  BN (insert a s) x (m+1)=
   BN s x (m+1) -
    x a*BN s x m:=by
 induction m with
 | zero=>
   simp [EZ]
 | succ m ih=>
   rw [EZ (insert a s) x (m+1),
    EZ s x (m+1),ih,
    GH ha,
    EZ s x m]
   ring
@[simp] lemma RP
  (x:ι→ℝ) (m:ℕ):
  BN ∅ x (m+1)=1:=by
 induction m with
 | zero=>
   simp [EZ]
 | succ m ih=>
   rw [EZ]
   simp [ih]
@[simp] lemma Kr
  (s:Finset ι) (x:ι→ℝ):
  Cc s x 0=∏i∈s,(1-x i):=by
 simp [Cc]
lemma Ks
  [DecidableEq ι] {a:ι} {s:Finset ι}
  (ha:a∉s) (x:ι→ℝ) (m:ℕ):
  Cc (insert a s) x (m+1)=
   Cc s x (m+1)+
    x a*Cc s x m:=by
 classical
 rw [Cc,Cc,
  Cc,prod_insert ha,
  Kq ha]
 simp only [pow_succ]
 ring
lemma HW
  (s:Finset ι) (x:ι→ℝ)
  (hB:∀ i∈s,0≤ x i)
  (hC:∀ i∈s,x i≤ 1) (m:ℕ):
  0≤ Cc s x m∧
   Cc s x m≤ BM s x m:=by
 classical
 induction s using Finset.induction generalizing m with
 | empty=>
   cases m with
   | zero=>simp [Cc]
   | succ m=>
     simp [Cc]
 | @insert a s ha ih=>
   have hD:0≤ x a:=hB a (mem_insert_self _ _)
   have hE:x a≤ 1:=hC a (mem_insert_self _ _)
   have hF:∀ i∈s,0≤ x i:=
    fun i hi↦hB i (mem_insert_of_mem hi)
   have hG:∀ i∈s,x i≤ 1:=
    fun i hi↦hC i (mem_insert_of_mem hi)
   cases m with
   | zero=>
     simp only [Kr,
      Kp]
     constructor
     ·exact prod_nonneg fun i hi↦sub_nonneg.mpr
       (hC i hi)
     ·exact prod_le_one
       (fun i hi↦sub_nonneg.mpr
        (hC i hi))
       (fun i hi↦sub_le_self _ (hB i hi))
   | succ m=>
     rw [Ks ha,
      GH ha]
     have hm:=ih hF hG (m+1)
     have hA:=ih hF hG m
     constructor
     ·exact add_nonneg hm.1 (mul_nonneg hD hA.1)
     ·exact add_le_add hm.2 (mul_le_mul_of_nonneg_left hA.2 hD)
lemma Kt
  (s:Finset ι) (x:ι→ℝ)
  (hC:∀ i∈s,0≤ x i) (m:ℕ):
  (m.factorial:ℝ)*BM s x m≤
   (∑i∈s,x i)^m:=by
 classical
 induction s using Finset.induction generalizing m with
 | empty=>
   cases m<;>simp
 | @insert a s ha ih=>
   have hD:0≤ x a:=hC a (mem_insert_self _ _)
   have hE:∀ i∈s,0≤ x i:=
    fun i hi↦hC i (mem_insert_of_mem hi)
   have hB:0≤ ∑i∈s,x i:=
    sum_nonneg fun i hi↦hE i hi
   cases m with
   | zero=>simp
   | succ m=>
     rw [GH ha,sum_insert ha]
     calc
      ((m+1).factorial:ℝ)*
         (BM s x (m+1)+
          x a*BM s x m)=
        ((m+1).factorial:ℝ)*
          BM s x (m+1)+
         (m+1:ℝ)*x a*
          ((m.factorial:ℝ)*
           BM s x m):=by
        simp only [Nat.factorial_succ,Nat.cast_mul,
         Nat.cast_add,Nat.cast_one]
        ring
      _≤ (∑i∈s,x i)^(m+1)+
         (m+1:ℝ)*x a*
          (∑i∈s,x i)^m:=by
        gcongr
        ·exact ih hE (m+1)
        ·exact ih hE m
      _≤ (x a+∑i∈s,x i)^(m+1):=by
        have hA:=
         pow_add_mul_le_add_pow
          (a:=∑i∈s,x i) (b:=x a)
          hB (by positivity) (m+1)
        simpa [Nat.succ_sub_one,add_comm,mul_comm,
         mul_left_comm,mul_assoc] using hA
lemma Ku
  (s:Finset ι) (x:ι→ℝ)
  (hA:∀ i∈s,0≤ x i) (m:ℕ):
  BM s x m≤
   (∑i∈s,x i)^m/(m.factorial:ℝ):=by
 rw [le_div_iff₀]
 ·simpa [mul_comm] using
   Kt s x hA m
 ·positivity
lemma Kv
  (s:Finset ι) (x:ι→ℝ)
  (hB:∀ i∈s,0≤ x i)
  (hC:∀ i∈s,x i≤ 1) (R:ℕ):
  (∏i∈s,(1-x i))≤
   BN s x (2*R+1):=by
 have h:=
  (HW s x hB hC (2*R+1)).1
 have hA:(-1:ℝ)^(2*R+1)=-1:=by
  rw [pow_add,pow_mul]
  norm_num
 rw [Cc,hA] at h
 linarith
lemma Kw
  (s:Finset ι) (x:ι→ℝ)
  (hB:∀ i∈s,0≤ x i)
  (hC:∀ i∈s,x i≤ 1) (R:ℕ):
  BN s x (2*R+1) -
    (∏i∈s,(1-x i))≤
   BM s x (2*R+1):=by
 have h:=
  (HW s x hB hC (2*R+1)).2
 have hA:(-1:ℝ)^(2*R+1)=-1:=by
  rw [pow_add,pow_mul]
  norm_num
 rw [Cc,hA] at h
 linarith
lemma Kx
  (s:Finset ι) (x:ι→ℝ)
  (hA:∀ i∈s,0≤ x i)
  (hB:∀ i∈s,x i≤ 1) (R:ℕ):
  BN s x (2*R+1) -
    (∏i∈s,(1-x i))≤
   (∑i∈s,x i)^(2*R+1)/
    ((2*R+1).factorial:ℝ):=
 (Kw s x hA hB R).trans
  (Ku
   s x hA (2*R+1))
end E3.A3

-- PeriodicLattice
namespace E3.A3
open Finset
def Cr (d a X r:ℕ):Finset ℕ:=
 (Ico a (a+X)).filter fun n↦n % d=r % d
@[simp] lemma Ea {d a X r n:ℕ}:
  n∈Cr d a X r↔
   a≤ n∧n<a+X∧n % d=r % d:=by
 simp only [Cr,mem_filter,mem_Ico]
 tauto
lemma Ky
  {d:ℕ} (_hd:0<d) (a X r:ℕ):
  (Cr d a X r).card≤ X/d+1:=by
 let q:ℕ→ℕ:=fun n↦(n-a)/d
 have hA:
   (Cr d a X r).card≤ (range (X/d+1)).card:=by
  refine Finset.card_le_card_of_injOn q ?_ ?_
  ·intro n hn
   have hG:=Ea.mp hn
   simp only [Finset.mem_coe,mem_range,q]
   have hH:n-a<X:=by omega
   exact Nat.lt_succ_of_le (Nat.div_le_div_right hH.le)
  ·intro n hn m hm hq
   have hG:=Ea.mp hn
   have hD:=Ea.mp hm
   change (n-a)/d=(m-a)/d at hq
   have hE:n % d=m % d:=hG.2.2.trans hD.2.2.symm
   have hF:(n-a) % d=(m-a) % d:=by
    have hB:n ≡ m [MOD d]:=hE
    have hC:a+(n-a) ≡ a+(m-a) [MOD d]:=by
     simpa [Nat.add_sub_of_le hG.1,Nat.add_sub_of_le hD.1] using hB
    exact Nat.ModEq.add_left_cancel' a hC
   have hI:n-a=m-a:=by
    calc
     n-a=(n-a) % d+d*((n-a)/d):=
      (Nat.mod_add_div (n-a) d).symm
     _=(m-a) % d+d*((m-a)/d):=by
      rw [hF,hq]
     _=m-a:=Nat.mod_add_div (m-a) d
   omega
 simpa using hA
def CN (d a X:ℕ) (r:ZMod d):Finset ℕ:=
 (Ico a (a+X)).filter fun n↦(n:ZMod d)=r
@[simp] lemma GI {d a X n:ℕ} {r:ZMod d}:
  n∈CN d a X r↔
   a≤ n∧n<a+X∧(n:ZMod d)=r:=by
 simp only [CN,mem_filter,mem_Ico]
 tauto
lemma Kz
  {d:ℕ} (hd:0<d) (a X:ℕ) (r:ZMod d):
  (CN d a X r).card≤ X/d+1:=by
 letI:NeZero d:=⟨hd.ne'⟩
 have hA:
   CN d a X r=Cr d a X r.val:=by
  ext n
  simp only [GI,Ea]
  refine and_congr_right fun _↦and_congr_right fun _↦?_
  calc
   (n:ZMod d)=r↔
     (n:ZMod d)=(r.val:ZMod d):=by
      rw [ZMod.natCast_zmod_val]
   _↔n % d=r.val % d:=ZMod.natCast_eq_natCast_iff' n r.val d
 rw [hA]
 exact Ky hd a X r.val
def Cd (d au Xu av Xv:ℕ) (r:ZMod d×ZMod d):
  Finset (ℕ×ℕ):=
 CN d au Xu r.1×ˢ CN d av Xv r.2
@[simp] lemma HX
  {d au Xu av Xv:ℕ} {r:ZMod d×ZMod d} {x:ℕ×ℕ}:
  x∈Cd d au Xu av Xv r↔
   au≤ x.1∧x.1<au+Xu∧
   av≤ x.2∧x.2<av+Xv∧
   ((x.1:ZMod d),(x.2:ZMod d))=r:=by
 simp only [Cd,mem_product,GI]
 aesop
@[simp] lemma L0
  (d au Xu av Xv:ℕ) (r:ZMod d×ZMod d):
  (Cd d au Xu av Xv r).card=
   (CN d au Xu r.1).card*
    (CN d av Xv r.2).card:=by
 simp [Cd]
def HY (d X:ℕ) (r:ZMod d×ZMod d):
  Finset (ℕ×ℕ):=
 Cd d X X 1 (8*X) r
@[simp] lemma RQ
  {d X:ℕ} {r:ZMod d×ZMod d} {x:ℕ×ℕ}:
  x∈HY d X r↔
   X≤ x.1∧x.1<2*X∧
   1≤ x.2∧x.2≤ 8*X∧
   ((x.1:ZMod d),(x.2:ZMod d))=r:=by
 simp only [HY,HX]
 constructor
 ·rintro ⟨hA,hB,hC,hD,hr⟩
  exact ⟨hA,by omega,hC,by omega,hr⟩
 ·rintro ⟨hA,hB,hC,hD,hr⟩
  exact ⟨hA,by omega,hC,by omega,hr⟩
def F8
  (d au Xu av Xv:ℕ) (h:ZMod d×ZMod d→ℝ):ℝ:=
 ∑x∈Ico au (au+Xu)×ˢ Ico av (av+Xv),
  h ((x.1:ZMod d),(x.2:ZMod d))
lemma L1
  (d au Xu av Xv:ℕ) [NeZero d]
  (h:ZMod d×ZMod d→ℝ):
  F8 d au Xu av Xv h=
   ∑r:ZMod d×ZMod d,
    (Cd d au Xu av Xv r).card*h r:=by
 classical
 let box:Finset (ℕ×ℕ):=
  Ico au (au+Xu)×ˢ Ico av (av+Xv)
 let residue:ℕ×ℕ→ZMod d×ZMod d:=
  fun x↦((x.1:ZMod d),(x.2:ZMod d))
 have hB (r:ZMod d×ZMod d):
   box.filter (fun x↦residue x=r)=
    Cd d au Xu av Xv r:=by
  ext x
  simp only [box,residue,mem_filter,mem_product,mem_Ico,
   HX]
  aesop
 have hA:=Finset.sum_fiberwise_of_maps_to
  (s:=box) (t:=(univ:Finset (ZMod d×ZMod d)))
  (g:=residue) (fun _ _↦mem_univ _) (fun x↦h (residue x))
 unfold F8
 change (∑x∈box,h (residue x))=
  ∑r,(Cd d au Xu av Xv r).card*h r
 rw [←hA]
 apply sum_congr rfl
 intro r _
 rw [←hB]
 calc
  (∑x∈box with residue x=r,h (residue x))=
    ∑_x∈box.filter (fun x↦residue x=r),h r:=by
     apply sum_congr rfl
     intro x hx
     rw [(mem_filter.mp hx).2]
  _=(box.filter (fun x↦residue x=r)).card*h r:=by
     simp
def Av
  (d:ℕ) [NeZero d] (h:ZMod d×ZMod d→ℝ):
  Finset (ZMod d×ZMod d):=
 univ.filter fun r↦h r≠0
@[simp] lemma F9
  {d:ℕ} [NeZero d]
  {h:ZMod d×ZMod d→ℝ} {r:ZMod d×ZMod d}:
  r∈Av d h↔h r≠0:=by
 simp [Av]
lemma L2
  {d:ℕ} [NeZero d] {h:ZMod d×ZMod d→ℝ}
  (hA:∀ r,h r≤ 1):
  (∑r,h r)≤ (Av d h).card:=by
 classical
 have hB:
   (∑r∈Av d h,h r)=∑r,h r:=by
  apply sum_subset (by simp [Av])
  intro r _ hr
  simpa [F9] using hr
 rw [←hB]
 calc
  (∑r∈Av d h,h r)≤
    ∑_r∈Av d h,(1:ℝ):=
   sum_le_sum fun r _↦hA r
  _=(Av d h).card:=by simp
end E3.A3

-- WeightedLinearSieveLocal
namespace E3.A3
open scoped BigOperators
def C9 (p:ℕ) [NeZero p]:Finset (ZMod p×ZMod p):=
 Finset.univ.filter fun x=>x.1=0
def CA (p:ℕ) [NeZero p]:Finset (ZMod p×ZMod p):=
 Finset.univ.filter fun x=>x.2=0
def CB (p:ℕ) [NeZero p]:Finset (ZMod p×ZMod p):=
 Finset.univ.filter fun x=>x.1+x.2=0
def CC (p:ℕ) [NeZero p]:Finset (ZMod p×ZMod p):=
 Finset.univ.filter fun x=>x.1=0
def CD (p:ℕ) [NeZero p]:Finset (ZMod p×ZMod p):=
 Finset.univ.filter fun x=>x.2=0
def CF (p:ℕ) [NeZero p]:Finset (ZMod p×ZMod p):=
 Finset.univ.filter fun x=>2*x.1+x.2=0
@[simp] lemma HZ {p:ℕ} [NeZero p] {x:ZMod p×ZMod p}:
  x∈C9 p↔x.1=0:=by
 simp [C9]
@[simp] lemma Ha {p:ℕ} [NeZero p] {x:ZMod p×ZMod p}:
  x∈CA p↔x.2=0:=by
 simp [CA]
@[simp] lemma Hb {p:ℕ} [NeZero p] {x:ZMod p×ZMod p}:
  x∈CB p↔x.1+x.2=0:=by
 simp [CB]
@[simp] lemma Hc {p:ℕ} [NeZero p] {x:ZMod p×ZMod p}:
  x∈CC p↔x.1=0:=by
 simp [CC]
@[simp] lemma Hd {p:ℕ} [NeZero p] {x:ZMod p×ZMod p}:
  x∈CD p↔x.2=0:=by
 simp [CD]
@[simp] lemma He {p:ℕ} [NeZero p] {x:ZMod p×ZMod p}:
  x∈CF p↔2*x.1+x.2=0:=by
 simp [CF]
private lemma Fb (p:ℕ) [NeZero p] (f:ZMod p→ZMod p):
  (Finset.univ.filter fun x:ZMod p×ZMod p=>x.2=f x.1).card=p:=by
 calc
  (Finset.univ.filter fun x:ZMod p×ZMod p=>x.2=f x.1).card=
    (Finset.univ:Finset (ZMod p)).card:=by
   refine Finset.card_bij (fun x _=>x.1) (fun _ _=>Finset.mem_univ _) ?_ ?_
   ·intro a ha b hb hB
    have hA:a.2=f a.1:=(Finset.mem_filter.mp ha).2
    have hC:b.2=f b.1:=(Finset.mem_filter.mp hb).2
    apply Prod.ext hB
    simp [hA,hC,hB]
   ·intro u hu
    exact ⟨(u,f u),by simp,rfl⟩
  _=p:=by simp [ZMod.card]
private lemma Hf (p:ℕ) [NeZero p] (f:ZMod p→ZMod p):
  (Finset.univ.filter fun x:ZMod p×ZMod p=>x.1=f x.2).card=p:=by
 calc
  (Finset.univ.filter fun x:ZMod p×ZMod p=>x.1=f x.2).card=
    (Finset.univ:Finset (ZMod p)).card:=by
   refine Finset.card_bij (fun x _=>x.2) (fun _ _=>Finset.mem_univ _) ?_ ?_
   ·intro a ha b hb hB
    have hA:a.1=f a.2:=(Finset.mem_filter.mp ha).2
    have hC:b.1=f b.2:=(Finset.mem_filter.mp hb).2
    apply Prod.ext
    ·simp [hA,hC,hB]
    ·exact hB
   ·intro v hv
    exact ⟨(f v,v),by simp,rfl⟩
  _=p:=by simp [ZMod.card]
@[simp] lemma Hg (p:ℕ) [NeZero p]:
  (C9 p).card=p:=by
 simpa [C9] using Hf p (fun _=>0)
@[simp] lemma Hh (p:ℕ) [NeZero p]:
  (CA p).card=p:=by
 simpa [CA] using Fb p (fun _=>0)
@[simp] lemma Hi (p:ℕ) [NeZero p]:
  (CB p).card=p:=by
 simpa [CB,eq_neg_iff_add_eq_zero,add_comm] using
  Fb p (fun u=>-u)
@[simp] lemma Hj (p:ℕ) [NeZero p]:
  (CC p).card=p:=by
 simpa [CC] using Hf p (fun _=>0)
@[simp] lemma Hk (p:ℕ) [NeZero p]:
  (CD p).card=p:=by
 simpa [CD] using Fb p (fun _=>0)
@[simp] lemma Hl (p:ℕ) [NeZero p]:
  (CF p).card=p:=by
 simpa [CF,eq_neg_iff_add_eq_zero,add_comm] using
  Fb p (fun u=>-(2*u))
lemma GJ {p:ℕ} (x:ZMod p×ZMod p):
  ((x.1=0∧x.2=0)∨
   (x.1=0∧x.1+x.2=0)∨
   (x.2=0∧x.1+x.2=0))↔x=(0,0):=by
 rcases x with ⟨u,v⟩
 simp only [Prod.mk.injEq]
 constructor
 ·rintro (h | h | h)
  ·exact h
  ·exact ⟨h.1,by simpa [h.1] using h.2⟩
  ·exact ⟨by simpa [h.1] using h.2,h.1⟩
 ·rintro ⟨rfl,rfl⟩
  simp
lemma GK {p:ℕ} (hp:p.Prime)
  (hD:p≠2) (x:ZMod p×ZMod p):
  ((x.1=0∧x.2=0)∨
   (x.1=0∧2*x.1+x.2=0)∨
   (x.2=0∧2*x.1+x.2=0))↔x=(0,0):=by
 letI:Fact p.Prime:=⟨hp⟩
 have hE:(2:ZMod p)≠0:=by
  intro hF
  change ((2:ℕ):ZMod p)=0 at hF
  have hA:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).mp hF
  have hB:2≤ p:=hp.two_le
  have hC:p≤ 2:=Nat.le_of_dvd (by omega) hA
  omega
 rcases x with ⟨u,w⟩
 simp only [Prod.mk.injEq]
 constructor
 ·rintro (h | h | h)
  ·exact h
  ·exact ⟨h.1,by simpa [h.1] using h.2⟩
  ·refine ⟨?_,h.1⟩
   have:(2:ZMod p)*u=0:=by simpa [h.1] using h.2
   exact (mul_eq_zero.mp this).resolve_left hE
 ·rintro ⟨rfl,rfl⟩
  simp
def Eb (p:ℕ) [NeZero p]:Finset (ZMod p×ZMod p):=
 C9 p∪CA p∪CB p
def Ec (p:ℕ) [NeZero p]:Finset (ZMod p×ZMod p):=
 CC p∪CD p∪CF p
lemma Hm (p:ℕ) [NeZero p]:
  C9 p∩CA p={(0,0)}:=by
 ext x
 constructor
 ·intro hx
  have hA:=(GJ x).mp
   (Or.inl ⟨HZ.mp (Finset.mem_inter.mp hx).1,
    Ha.mp (Finset.mem_inter.mp hx).2⟩)
  simpa using hA
 ·intro hx
  have:x=(0,0):=by simpa using hx
  subst x
  simp
lemma Hn (p:ℕ) [NeZero p]:
  C9 p∩CB p={(0,0)}:=by
 ext x
 constructor
 ·intro hx
  have hA:=(GJ x).mp
   (Or.inr (Or.inl ⟨HZ.mp (Finset.mem_inter.mp hx).1,
    Hb.mp (Finset.mem_inter.mp hx).2⟩))
  simpa using hA
 ·intro hx
  have:x=(0,0):=by simpa using hx
  subst x
  simp
lemma Ho (p:ℕ) [NeZero p]:
  CA p∩CB p={(0,0)}:=by
 ext x
 constructor
 ·intro hx
  have hA:=(GJ x).mp
   (Or.inr (Or.inr ⟨Ha.mp (Finset.mem_inter.mp hx).1,
    Hb.mp (Finset.mem_inter.mp hx).2⟩))
  simpa using hA
 ·intro hx
  have:x=(0,0):=by simpa using hx
  subst x
  simp
lemma Hp (p:ℕ) [NeZero p]
  (hp:p.Prime) (hA:p≠2):
  CC p∩CD p={(0,0)}:=by
 ext x
 constructor
 ·intro hx
  have hB:=(GK hp hA x).mp
   (Or.inl ⟨Hc.mp (Finset.mem_inter.mp hx).1,
    Hd.mp (Finset.mem_inter.mp hx).2⟩)
  simpa using hB
 ·intro hx
  have:x=(0,0):=by simpa using hx
  subst x
  simp
lemma Hq (p:ℕ) [NeZero p]
  (hp:p.Prime) (hA:p≠2):
  CC p∩CF p={(0,0)}:=by
 ext x
 constructor
 ·intro hx
  have hB:=(GK hp hA x).mp
   (Or.inr (Or.inl ⟨Hc.mp (Finset.mem_inter.mp hx).1,
    He.mp (Finset.mem_inter.mp hx).2⟩))
  simpa using hB
 ·intro hx
  have:x=(0,0):=by simpa using hx
  subst x
  simp
lemma Hr (p:ℕ) [NeZero p]
  (hp:p.Prime) (hA:p≠2):
  CD p∩CF p={(0,0)}:=by
 ext x
 constructor
 ·intro hx
  have hB:=(GK hp hA x).mp
   (Or.inr (Or.inr ⟨Hd.mp (Finset.mem_inter.mp hx).1,
    He.mp (Finset.mem_inter.mp hx).2⟩))
  simpa using hB
 ·intro hx
  have:x=(0,0):=by simpa using hx
  subst x
  simp
lemma L3 (p:ℕ) [NeZero p]:
  (Eb p).card=3*p-2:=by
 have hA:=Finset.card_union_add_card_inter (C9 p) (CA p)
 rw [Hm] at hA
 simp only [Hg,Hh,Finset.card_singleton] at hA
 have hB:
   (C9 p∪CA p)∩CB p={(0,0)}:=by
  ext x
  simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_singleton]
  constructor
  ·rintro ⟨h | h,hc⟩
   ·have hx:x∈C9 p∩CB p:=
     Finset.mem_inter.mpr ⟨h,hc⟩
    simpa [Hn] using hx
   ·have hx:x∈CA p∩CB p:=
     Finset.mem_inter.mpr ⟨h,hc⟩
    simpa [Ho] using hx
  ·intro hx
   subst x
   simp
 have hC:=Finset.card_union_add_card_inter
  (C9 p∪CA p) (CB p)
 rw [hB] at hC
 simp only [Hi,Finset.card_singleton] at hC
 change (C9 p∪CA p∪CB p).card=3*p-2
 omega
lemma L4 (p:ℕ) [NeZero p]
  (hp:p.Prime) (hD:p≠2):
  (Ec p).card=3*p-2:=by
 have hA:=Finset.card_union_add_card_inter (CC p) (CD p)
 rw [Hp p hp hD] at hA
 simp only [Hj,Hk,Finset.card_singleton] at hA
 have hB:
   (CC p∪CD p)∩CF p={(0,0)}:=by
  ext x
  simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_singleton]
  constructor
  ·rintro ⟨h | h,hc⟩
   ·have hx:x∈CC p∩CF p:=
     Finset.mem_inter.mpr ⟨h,hc⟩
    simpa [Hq p hp hD] using hx
   ·have hx:x∈CD p∩CF p:=
     Finset.mem_inter.mpr ⟨h,hc⟩
    simpa [Hr p hp hD] using hx
  ·intro hx
   subst x
   simp
 have hC:=Finset.card_union_add_card_inter
  (CC p∪CD p) (CF p)
 rw [hB] at hC
 simp only [Hl,Finset.card_singleton] at hC
 change (CC p∪CD p∪CF p).card=3*p-2
 omega
def DD {p:ℕ} {R:Type*} [One R] [Mul R]
  (qU qV qSum:R) (x:ZMod p×ZMod p):R:=
 (if x.1=0 then qU else 1)*
  (if x.2=0 then qV else 1)*
  (if x.1+x.2=0 then qSum else 1)
def DE {p:ℕ} {R:Type*} [One R] [Mul R]
  (qU qW ql:R) (x:ZMod p×ZMod p):R:=
 (if x.1=0 then qU else 1)*
  (if x.2=0 then qW else 1)*
  (if 2*x.1+x.2=0 then ql else 1)
private lemma EI
  {X R:Type*} [Fintype X] [CommRing R]
  (P:X→Prop) [DecidablePred P] (c:R):
  (∑x:X,if P x then c else 0)=
   ((Finset.univ.filter P).card:R)*c:=by
 rw [Finset.sum_ite]
 simp
private lemma Hs
  {X R:Type*} [Fintype X] [CommRing R]
  (P₁ P₂ P₃:X→Prop)
  [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃]
  (q₁ q₂ q₃:R) (n₁ n₂ n₃:ℕ)
  (h₁:(Finset.univ.filter P₁).card=n₁)
  (h₂:(Finset.univ.filter P₂).card=n₂)
  (h₃:(Finset.univ.filter P₃).card=n₃)
  (hC:(Finset.univ.filter fun x=>P₁ x∧P₂ x).card=1)
  (hE:(Finset.univ.filter fun x=>P₁ x∧P₃ x).card=1)
  (hG:(Finset.univ.filter fun x=>P₂ x∧P₃ x).card=1)
  (hD:(Finset.univ.filter fun x=>P₁ x∧P₂ x∧P₃ x).card=1):
  (∑x:X,
    (if P₁ x then q₁ else 1)*
     (if P₂ x then q₂ else 1)*
     (if P₃ x then q₃ else 1))=
   (Fintype.card X:R)+
    (n₁:R)*(q₁-1)+
    (n₂:R)*(q₂-1)+
    (n₃:R)*(q₃-1)+
    (q₁-1)*(q₂-1)+
    (q₁-1)*(q₃-1)+
    (q₂-1)*(q₃-1)+
    (q₁-1)*(q₂-1)*(q₃-1):=by
 classical
 have hA (x:X):
   (if P₁ x then q₁ else 1)*
     (if P₂ x then q₂ else 1)*
     (if P₃ x then q₃ else 1)=
    1+
     (if P₁ x then q₁-1 else 0)+
     (if P₂ x then q₂-1 else 0)+
     (if P₃ x then q₃-1 else 0)+
     (if P₁ x∧P₂ x then (q₁-1)*(q₂-1) else 0)+
     (if P₁ x∧P₃ x then (q₁-1)*(q₃-1) else 0)+
     (if P₂ x∧P₃ x then (q₂-1)*(q₃-1) else 0)+
     (if P₁ x∧P₂ x∧P₃ x then
      (q₁-1)*(q₂-1)*(q₃-1) else 0):=by
  by_cases hB:P₁ x<;>by_cases hF:P₂ x<;>by_cases hH:P₃ x<;>
   simp [hB,hF,hH]<;>ring
 calc
  _=∑x:X,
    (1+
     (if P₁ x then q₁-1 else 0)+
     (if P₂ x then q₂-1 else 0)+
     (if P₃ x then q₃-1 else 0)+
     (if P₁ x∧P₂ x then (q₁-1)*(q₂-1) else 0)+
     (if P₁ x∧P₃ x then (q₁-1)*(q₃-1) else 0)+
     (if P₂ x∧P₃ x then (q₂-1)*(q₃-1) else 0)+
     (if P₁ x∧P₂ x∧P₃ x then
      (q₁-1)*(q₂-1)*(q₃-1) else 0)):=by
     exact Finset.sum_congr rfl fun x _=>hA x
  _=_:=by
   rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib]
   rw [EI,EI,EI,
    EI,EI,EI,
    EI]
   simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,h₁,h₂,h₃,
    hC,hE,hG,hD,Nat.cast_one,one_mul,mul_one]
@[simp] lemma RR
  {p:ℕ} {R:Type*} [Monoid R] (qU qV qSum:R):
  DD qU qV qSum ((0,0):ZMod p×ZMod p)=
   qU*qV*qSum:=by
 simp [DD]
@[simp] lemma RS
  {p:ℕ} {R:Type*} [Monoid R] (qU qW ql:R):
  DE qU qW ql ((0,0):ZMod p×ZMod p)=
   qU*qW*ql:=by
 simp [DE]
lemma L5
  {R:Type*} [CommRing R] (p:ℕ) [NeZero p] (qU qV qSum:R):
  (∑x:ZMod p×ZMod p,DD qU qV qSum x)=
   (p:R)^2-3*(p:R)+2+
    ((p:R)-1)*(qU+qV+qSum)+qU*qV*qSum:=by
 classical
 have hA:
   (Finset.univ.filter fun x:ZMod p×ZMod p=>
    x.1=0∧x.2=0).card=1:=by
  have hE:
    (Finset.univ.filter fun x:ZMod p×ZMod p=>x.1=0∧x.2=0)=
     C9 p∩CA p:=by
   ext x
   simp
  rw [hE,Hm]
  simp
 have hC:
   (Finset.univ.filter fun x:ZMod p×ZMod p=>
    x.1=0∧x.1+x.2=0).card=1:=by
  have hE:
    (Finset.univ.filter fun x:ZMod p×ZMod p=>
     x.1=0∧x.1+x.2=0)=
     C9 p∩CB p:=by
   ext x
   simp
  rw [hE,Hn]
  simp
 have hD:
   (Finset.univ.filter fun x:ZMod p×ZMod p=>
    x.2=0∧x.1+x.2=0).card=1:=by
  have hE:
    (Finset.univ.filter fun x:ZMod p×ZMod p=>
     x.2=0∧x.1+x.2=0)=
     CA p∩CB p:=by
   ext x
   simp
  rw [hE,Ho]
  simp
 have hB:
   (Finset.univ.filter fun x:ZMod p×ZMod p=>
    x.1=0∧x.2=0∧x.1+x.2=0).card=1:=by
  have hE:
    (Finset.univ.filter fun x:ZMod p×ZMod p=>
     x.1=0∧x.2=0∧x.1+x.2=0)={(0,0)}:=by
   ext x
   simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
   constructor
   ·rintro ⟨hU,hV,_⟩
    exact Prod.ext hU hV
   ·rintro rfl
    simp
  rw [hE]
  simp
 have hF:=Hs
  (X:=ZMod p×ZMod p) (R:=R)
  (fun x=>x.1=0) (fun x=>x.2=0) (fun x=>x.1+x.2=0)
  qU qV qSum p p p
  (by simpa [C9] using Hg p)
  (by simpa [CA] using Hh p)
  (by simpa [CB] using Hi p)
  hA hC hD hB
 rw [show (∑x:ZMod p×ZMod p,DD qU qV qSum x)=
   ∑x:ZMod p×ZMod p,
    (if x.1=0 then qU else 1)*
     (if x.2=0 then qV else 1)*
     (if x.1+x.2=0 then qSum else 1) by
   rfl]
 rw [hF]
 simp only [Fintype.card_prod,ZMod.card,Nat.cast_mul]
 ring
lemma L6
  {R:Type*} [CommRing R] (p:ℕ) [NeZero p]
  (hp:p.Prime) (hF:p≠2) (qU qW ql:R):
  (∑x:ZMod p×ZMod p,DE qU qW ql x)=
   (p:R)^2-3*(p:R)+2+
    ((p:R)-1)*(qU+qW+ql)+qU*qW*ql:=by
 classical
 have hA:
   (Finset.univ.filter fun x:ZMod p×ZMod p=>
    x.1=0∧x.2=0).card=1:=by
  have hE:
    (Finset.univ.filter fun x:ZMod p×ZMod p=>x.1=0∧x.2=0)=
     CC p∩CD p:=by
   ext x
   simp
  rw [hE,Hp p hp hF]
  simp
 have hC:
   (Finset.univ.filter fun x:ZMod p×ZMod p=>
    x.1=0∧2*x.1+x.2=0).card=1:=by
  have hE:
    (Finset.univ.filter fun x:ZMod p×ZMod p=>
     x.1=0∧2*x.1+x.2=0)=
     CC p∩CF p:=by
   ext x
   simp
  rw [hE,Hq p hp hF]
  simp
 have hD:
   (Finset.univ.filter fun x:ZMod p×ZMod p=>
    x.2=0∧2*x.1+x.2=0).card=1:=by
  have hE:
    (Finset.univ.filter fun x:ZMod p×ZMod p=>
     x.2=0∧2*x.1+x.2=0)=
     CD p∩CF p:=by
   ext x
   simp
  rw [hE,Hr p hp hF]
  simp
 have hB:
   (Finset.univ.filter fun x:ZMod p×ZMod p=>
    x.1=0∧x.2=0∧2*x.1+x.2=0).card=1:=by
  have hE:
    (Finset.univ.filter fun x:ZMod p×ZMod p=>
     x.1=0∧x.2=0∧2*x.1+x.2=0)={(0,0)}:=by
   ext x
   simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
   constructor
   ·rintro ⟨hU,hW,_⟩
    exact Prod.ext hU hW
   ·rintro rfl
    simp
  rw [hE]
  simp
 have hG:=Hs
  (X:=ZMod p×ZMod p) (R:=R)
  (fun x=>x.1=0) (fun x=>x.2=0) (fun x=>2*x.1+x.2=0)
  qU qW ql p p p
  (by simpa [CC] using Hj p)
  (by simpa [CD] using Hk p)
  (by simpa [CF] using Hl p)
  hA hC hD hB
 rw [show (∑x:ZMod p×ZMod p,DE qU qW ql x)=
   ∑x:ZMod p×ZMod p,
    (if x.1=0 then qU else 1)*
     (if x.2=0 then qW else 1)*
     (if 2*x.1+x.2=0 then ql else 1) by
   rfl]
 rw [hG]
 simp only [Fintype.card_prod,ZMod.card,Nat.cast_mul]
 ring
end E3.A3

-- WeightedLinearSieveFinite
namespace E3.A3
open scoped BigOperators
open Finset
variable {ι:Type*}
def FA (P:Finset ℕ):ℕ:=
 ∏p:P,(p:ℕ)
lemma Ht (P:Finset ℕ) (p:P):
  (p:ℕ)∣FA P:=by
 exact Finset.dvd_prod_of_mem (fun q:P↦(q:ℕ)) (mem_univ p)
lemma Fc
  (P:Finset ℕ) (hC:∀ p∈P,p.Prime):
  Pairwise (Function.onFun Nat.Coprime fun p:P↦(p:ℕ)):=by
 intro p q hA
 apply (Nat.coprime_primes
  (hC p p.property) (hC q q.property)).2
 intro hB
 exact hA (Subtype.ext hB)
def Fd {κ:Type*} (A B:κ→Type*):
  ((∀ i,A i)×(∀ i,B i)) ≃ (∀ i,A i×B i) where
 toFun z i:=(z.1 i,z.2 i)
 invFun z:=(fun i↦(z i).1,fun i↦(z i).2)
 left_inv z:=by
  apply Prod.ext<;>funext i<;>rfl
 right_inv z:=by
  funext i
  exact Prod.ext rfl rfl
def Hu
  (P:Finset ℕ) (hA:∀ p∈P,p.Prime):
  (ZMod (FA P)×ZMod (FA P)) ≃
   (∀ p:P,ZMod p×ZMod p):=
 (Equiv.prodCongr
   (ZMod.prodEquivPi (fun p:P↦(p:ℕ))
    (Fc P hA)).toEquiv
   (ZMod.prodEquivPi (fun p:P↦(p:ℕ))
    (Fc P hA)).toEquiv).trans
  (Fd (fun p:P↦ZMod p) (fun p:P↦ZMod p))
@[simp] lemma RT
  (P:Finset ℕ) (hA:∀ p∈P,p.Prime)
  (r:ZMod (FA P)×ZMod (FA P)) (p:P):
  Hu P hA r p=
   (ZMod.castHom (Ht P p) (ZMod p) r.1,
    ZMod.castHom (Ht P p) (ZMod p) r.2):=by
 unfold Hu Fd
 apply Prod.ext
 ·exact ZMod.prodEquivPi_apply
   (fun q:P↦(q:ℕ))
   (Fc P hA) r.1 p
 ·exact ZMod.prodEquivPi_apply
   (fun q:P↦(q:ℕ))
   (Fc P hA) r.2 p
private lemma Hv
  (P₁ P₂ P₃:Prop) [Decidable P₁] [Decidable P₂] [Decidable P₃]
  (q₁ q₂ q₃:ℝ)
  (hG:0≤ q₁) (hH:q₁≤ 1)
  (hI:0≤ q₂) (hJ:q₂≤ 1)
  (hK:0≤ q₃) (hL:q₃≤ 1):
  0≤ (if P₁ then q₁ else 1)*
    (if P₂ then q₂ else 1)*
    (if P₃ then q₃ else 1)∧
   (if P₁ then q₁ else 1)*
    (if P₂ then q₂ else 1)*
    (if P₃ then q₃ else 1)≤ 1:=by
 let a:ℝ:=if P₁ then q₁ else 1
 let b:ℝ:=if P₂ then q₂ else 1
 let c:ℝ:=if P₃ then q₃ else 1
 have hA:0≤ a:=by
  dsimp [a]
  split<;>simp_all
 have hB:a≤ 1:=by
  dsimp [a]
  split<;>simp_all
 have hC:0≤ b:=by
  dsimp [b]
  split<;>simp_all
 have hD:b≤ 1:=by
  dsimp [b]
  split<;>simp_all
 have hE:0≤ c:=by
  dsimp [c]
  split<;>simp_all
 have hF:c≤ 1:=by
  dsimp [c]
  split<;>simp_all
 change 0≤ a*b*c∧a*b*c≤ 1
 exact ⟨mul_nonneg (mul_nonneg hA hC) hE,
  mul_le_one₀ (mul_le_one₀ hB hC hD) hE hF⟩
lemma GLX
  {p:ℕ} (qU qV qSum:ℝ)
  (hC:0≤ qU) (hD:qU≤ 1)
  (hE:0≤ qV) (hF:qV≤ 1)
  (hA:0≤ qSum) (hB:qSum≤ 1)
  (r:ZMod p×ZMod p):
  0≤ DD qU qV qSum r∧
   DD qU qV qSum r≤ 1:=by
 exact Hv
  (r.1=0) (r.2=0) (r.1+r.2=0)
  qU qV qSum hC hD hE hF hA hB
lemma GM
  {p:ℕ} (qU qW ql:ℝ)
  (hC:0≤ qU) (hD:qU≤ 1)
  (hE:0≤ qW) (hF:qW≤ 1)
  (hA:0≤ ql) (hB:ql≤ 1)
  (r:ZMod p×ZMod p):
  0≤ DE qU qW ql r∧
   DE qU qW ql r≤ 1:=by
 exact Hv
  (r.1=0) (r.2=0) (2*r.1+r.2=0)
  qU qW ql hC hD hE hF
  hA hB
lemma L7
  {d:ℕ} (hd:0<d) (a q r:ℕ):
  (Cr d a (q*d) r).card=q:=by
 let pred:ℕ→Prop:=fun n↦n % d=r % d
 have hG:Function.Periodic pred d:=by
  intro n
  simp [pred,Nat.add_mod_right]
 have hA:(q*d).count pred=q:=by
  rw [Nat.count_eq_card_filter_range]
  calc
   ((range (q*d)).filter pred).card=(range q).card:=by
    refine Finset.card_bij (fun n _↦n/d) ?_ ?_ ?_
    ·intro n hn
     have hF:=(mem_filter.mp hn).1
     rw [mem_range] at hF ⊢
     exact (Nat.div_lt_iff_lt_mul hd).2 hF
    ·intro n hn m hm hB
     have hE:=(mem_filter.mp hn).2
     have hC:=(mem_filter.mp hm).2
     calc
      n=n % d+d*(n/d):=(Nat.mod_add_div n d).symm
      _=m % d+d*(m/d):=by rw [hE,hC,hB]
      _=m:=Nat.mod_add_div m d
    ·intro k hk
     let n:=d*k+r % d
     have hH:r % d<d:=Nat.mod_lt r hd
     have hD:n<q*d:=by
      calc
       n=d*k+r % d:=rfl
       _<d*k+d:=Nat.add_lt_add_left hH _
       _=(k+1)*d:=by ring
       _≤ q*d:=
        Nat.mul_le_mul_right d (Nat.succ_le_iff.mpr (mem_range.mp hk))
     refine ⟨n,?_,?_⟩
     ·rw [mem_filter]
      constructor
      ·exact mem_range.mpr hD
      ·simp [pred,n]
     ·simp [n,Nat.mul_add_div hd,Nat.div_eq_of_lt hH]
   _=q:=by simp
 change ((Ico a (a+q*d)).filter pred).card=q
 rw [Nat.filter_Ico_card_eq_of_periodic]
 ·exact hA
 ·simpa [nsmul_eq_mul] using hG.nsmul q
lemma L8
  {d:ℕ} (hd:0<d) (a X r:ℕ):
  X/d≤ (Cr d a X r).card:=by
 have hA:
   Cr d a ((X/d)*d) r⊆
    Cr d a X r:=by
  intro n hn
  rw [Ea] at hn ⊢
  exact ⟨hn.1,lt_of_lt_of_le hn.2.1
   (Nat.add_le_add_left (Nat.div_mul_le_self X d) a),hn.2.2⟩
 calc
  X/d=(Cr d a ((X/d)*d) r).card:=
   (L7 hd a (X/d) r).symm
  _≤ (Cr d a X r).card:=card_le_card hA
lemma Hw
  {d:ℕ} (hd:0<d) (a X:ℕ) (r:ZMod d):
  (X:ℝ)/d-1≤ (CN d a X r).card:=by
 letI:NeZero d:=⟨hd.ne'⟩
 have hD:
   CN d a X r=Cr d a X r.val:=by
  ext n
  simp only [GI,Ea]
  refine and_congr_right fun _↦and_congr_right fun _↦?_
  calc
   (n:ZMod d)=r↔
     (n:ZMod d)=(r.val:ZMod d):=by
      rw [ZMod.natCast_zmod_val]
   _↔n % d=r.val % d:=
    ZMod.natCast_eq_natCast_iff' n r.val d
 have hC:
   X/d≤ (CN d a X r).card:=by
  rw [hD]
  exact L8 hd a X r.val
 have hB:X<(X/d+1)*d:=by
  calc
   X=X % d+d*(X/d):=(Nat.mod_add_div X d).symm
   _<d+d*(X/d):=
    Nat.add_lt_add_right (Nat.mod_lt X hd) _
   _=(X/d+1)*d:=by ring
 have hA:
   (X:ℝ)/d-1≤ (X/d:ℕ):=by
  rw [sub_le_iff_le_add,div_le_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast hB.le
 exact hA.trans (by exact_mod_cast hC)
lemma Hx
  {d:ℕ} (hd:0<d) (a X:ℕ) (r:ZMod d):
  ((CN d a X r).card:ℝ)≤ (X:ℝ)/d+1:=by
 have hA:=Kz hd a X r
 calc
  ((CN d a X r).card:ℝ)≤
    ((X/d+1:ℕ):ℝ):=by exact_mod_cast hA
  _=((X/d:ℕ):ℝ)+1:=by push_cast;rfl
  _≤ (X:ℝ)/d+1:=by
   gcongr
   exact Nat.cast_div_le
lemma L9
  {d:ℕ} (hd:0<d) (au Xu av Xv:ℕ)
  (r:ZMod d×ZMod d):
  |((Cd d au Xu av Xv r).card:ℝ) -
    ((Xu:ℝ)/d)*((Xv:ℝ)/d)|≤
   (Xu:ℝ)/d+(Xv:ℝ)/d+1:=by
 let A:ℝ:=(CN d au Xu r.1).card
 let B:ℝ:=(CN d av Xv r.2).card
 let a:ℝ:=(Xu:ℝ)/d
 let b:ℝ:=(Xv:ℝ)/d
 have hI:0≤ a:=by positivity
 have hJ:0≤ b:=by positivity
 have hA:0≤ A:=by positivity
 have hE:0≤ B:=by positivity
 have hD:A≤ a+1:=
  Hx hd au Xu r.1
 have hH:B≤ b+1:=
  Hx hd av Xv r.2
 have hC:a-1≤ A:=
  Hw hd au Xu r.1
 have hG:b-1≤ B:=
  Hw hd av Xv r.2
 have hB:|A-a|≤ 1:=by
  rw [abs_le]
  constructor<;>linarith
 have hF:|B-b|≤ 1:=by
  rw [abs_le]
  constructor<;>linarith
 rw [L0]
 push_cast
 change |A*B-a*b|≤ a+b+1
 calc
  |A*B-a*b|=|(A-a)*B+a*(B-b)|:=by ring_nf
  _≤ |(A-a)*B|+|a*(B-b)|:=abs_add_le _ _
  _=|A-a| *|B|+|a| *|B-b|:=by
   rw [abs_mul,abs_mul]
  _≤ 1*(b+1)+a*1:=by
   apply add_le_add
   ·exact mul_le_mul hB
     (by simpa [abs_of_nonneg hE] using hH)
     (abs_nonneg B) zero_le_one
   ·simpa [abs_of_nonneg hI] using
     mul_le_mul_of_nonneg_left hF hI
  _=a+b+1:=by ring
lemma LA
  {d:ℕ} [NeZero d] (hd:0<d) (au Xu av Xv:ℕ)
  (h:ZMod d×ZMod d→ℝ)
  (hC:∀ r,0≤ h r) (hB:∀ r,h r≤ 1):
  |F8 d au Xu av Xv h -
    ((Xu:ℝ)/d)*((Xv:ℝ)/d)*(∑r,h r)|≤
   ((Xu:ℝ)/d+(Xv:ℝ)/d+1)*
    (Av d h).card:=by
 rw [L1]
 let E:ℝ:=(Xu:ℝ)/d+(Xv:ℝ)/d+1
 have hA:0≤ E:=by positivity
 have hD (r:ZMod d×ZMod d):
   |((Cd d au Xu av Xv r).card:ℝ) -
     ((Xu:ℝ)/d)*((Xv:ℝ)/d)| *h r≤
    E*if h r=0 then 0 else 1:=by
  by_cases hr:h r=0
  ·simp [hr]
  ·simp only [if_neg hr]
   exact mul_le_mul
    (L9 hd au Xu av Xv r)
    (hB r) (hC r) hA
 calc
  |(∑r,((Cd d au Xu av Xv r).card:ℝ)*h r) -
    ((Xu:ℝ)/d)*((Xv:ℝ)/d)*(∑r,h r)|=
   |∑r,((((Cd d au Xu av Xv r).card:ℝ) -
     ((Xu:ℝ)/d)*((Xv:ℝ)/d))*h r)|:=by
    congr 1
    rw [mul_sum,←sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    ring
  _≤ ∑r,|(((Cd d au Xu av Xv r).card:ℝ) -
     ((Xu:ℝ)/d)*((Xv:ℝ)/d))*h r|:=
   abs_sum_le_sum_abs _ _
  _=∑r,|((Cd d au Xu av Xv r).card:ℝ) -
     ((Xu:ℝ)/d)*((Xv:ℝ)/d)| *h r:=by
    apply Finset.sum_congr rfl
    intro r _
    rw [abs_mul,abs_of_nonneg (hC r)]
  _≤ ∑r,E*if h r=0 then 0 else 1:=
   sum_le_sum fun r _↦hD r
  _=E*(Av d h).card:=by
   rw [←mul_sum]
   congr 1
   simpa [Av] using
    (Finset.sum_boole (R:=ℝ) (fun r=>h r≠0)
     (univ:Finset (ZMod d×ZMod d)))
def AK {P:Finset ℕ} (T:Finset P):ℕ:=
 ∏p:T,((p:P):ℕ)
lemma Fe
  {P:Finset ℕ} (T:Finset P) (p:T):
  (((p:T):P):ℕ)∣AK T:=by
 exact Finset.dvd_prod_of_mem
  (fun q:T↦(((q:T):P):ℕ)) (mem_univ p)
lemma Ff
  {P:Finset ℕ} (hA:∀ p∈P,p.Prime)
  (T:Finset P):
  0<AK T:=by
 unfold AK
 exact Finset.prod_pos fun p _↦
  (hA p.val.val p.val.property).pos
lemma Fg
  {P:Finset ℕ} (hC:∀ p∈P,p.Prime)
  (T:Finset P):
  Pairwise (Function.onFun Nat.Coprime
   fun p:T↦(((p:T):P):ℕ)):=by
 intro p q hA
 apply (Nat.coprime_primes
  (hC p.val.val p.val.property)
  (hC q.val.val q.val.property)).2
 intro hB
 exact hA (Subtype.ext (Subtype.ext hB))
def Dc
  {P:Finset ℕ} (hA:∀ p∈P,p.Prime)
  (T:Finset P):
  (ZMod (AK T)×ZMod (AK T)) ≃
   (∀ p:T,ZMod (((p:T):P):ℕ)×
    ZMod (((p:T):P):ℕ)):=
 (Equiv.prodCongr
   (ZMod.prodEquivPi
    (fun p:T↦(((p:T):P):ℕ))
    (Fg hA T)).toEquiv
   (ZMod.prodEquivPi
    (fun p:T↦(((p:T):P):ℕ))
    (Fg hA T)).toEquiv).trans
  (Fd
   (fun p:T↦ZMod (((p:T):P):ℕ))
   (fun p:T↦ZMod (((p:T):P):ℕ)))
@[simp] lemma LB
  {P:Finset ℕ} (hA:∀ p∈P,p.Prime)
  (T:Finset P)
  (r:ZMod (AK T)×ZMod (AK T))
  (p:T):
  Dc hA T r p=
   (ZMod.castHom (Fe T p)
     (ZMod (((p:T):P):ℕ)) r.1,
    ZMod.castHom (Fe T p)
     (ZMod (((p:T):P):ℕ)) r.2):=by
 unfold Dc Fd
 apply Prod.ext
 ·exact ZMod.prodEquivPi_apply
   (fun q:T↦(((q:T):P):ℕ))
   (Fg hA T) r.1 p
 ·exact ZMod.prodEquivPi_apply
   (fun q:T↦(((q:T):P):ℕ))
   (Fg hA T) r.2 p
def C0
  {P:Finset ℕ}
  (T:Finset P)
  (ell:∀ p:P,ZMod (p:ℕ)×ZMod (p:ℕ)→ℝ)
  (r:ZMod (AK T)×ZMod (AK T)):ℝ:=
 ∏p:T,
  ell p
   (ZMod.castHom (Fe T p)
     (ZMod (((p:T):P):ℕ)) r.1,
    ZMod.castHom (Fe T p)
     (ZMod (((p:T):P):ℕ)) r.2)
lemma Hy
  {P:Finset ℕ} (hA:∀ p∈P,p.Prime)
  (T:Finset P)
  (ell:∀ p:P,ZMod (p:ℕ)×ZMod (p:ℕ)→ℝ)
  (r:ZMod (AK T)×ZMod (AK T)):
  C0 T ell r=
   ∏p:T,ell p (Dc hA T r p):=by
 classical
 apply Finset.prod_congr rfl
 intro p _
 rw [LB]
lemma LC
  {P:Finset ℕ} (hA:∀ p∈P,p.Prime)
  (T:Finset P)
  [NeZero (AK T)]
  [∀ p:T,NeZero ((((p:T):P):ℕ))]
  (ell:∀ p:P,ZMod (p:ℕ)×ZMod (p:ℕ)→ℝ):
  (∑r:ZMod (AK T)×ZMod (AK T),
    C0 T ell r)=
   ∏p:T,
    ∑z:ZMod (((p:T):P):ℕ)×
      ZMod (((p:T):P):ℕ),ell p z:=by
 classical
 calc
  (∑r:ZMod (AK T)×ZMod (AK T),
    C0 T ell r)=
   ∑r:ZMod (AK T)×ZMod (AK T),
    ∏p:T,ell p (Dc hA T r p):=by
     apply Finset.sum_congr rfl
     intro r _
     exact Hy hA T ell r
  _=∑z:(∀ p:T,
     ZMod (((p:T):P):ℕ)×
      ZMod (((p:T):P):ℕ)),
    ∏p:T,ell p (z p):=
   (Dc hA T).sum_comp
    (fun z↦∏p:T,ell p (z p))
  _=_:=(Fintype.prod_sum (fun p:T↦ell p)).symm
lemma LD
  {P:Finset ℕ} (hB:∀ p∈P,p.Prime)
  (T:Finset P)
  [NeZero (AK T)]
  [∀ p:T,NeZero ((((p:T):P):ℕ))]
  (ell:∀ p:P,ZMod (p:ℕ)×ZMod (p:ℕ)→ℝ):
  (Av (AK T)
   (C0 T ell)).card≤
    ∏p:T,
     (Av (((p:T):P):ℕ)
      (ell p)).card:=by
 classical
 let targets:∀ p:T,
   Finset (ZMod (((p:T):P):ℕ)×
    ZMod (((p:T):P):ℕ)):=
  fun p↦Av (((p:T):P):ℕ) (ell p)
 have hA:
   (Av (AK T)
    (C0 T ell)).card≤
     (Fintype.piFinset targets).card:=by
  refine Finset.card_le_card_of_injOn
   (Dc hB T) ?_ ?_
  ·intro r hr
   change Dc hB T r∈Fintype.piFinset targets
   rw [Fintype.mem_piFinset]
   intro p
   rw [F9]
   have hC:
     (∏q:T,ell q (Dc hB T r q))≠0:=by
    rw [←Hy hB T ell r]
    exact F9.mp hr
   exact (Finset.prod_ne_zero_iff.mp hC) p (mem_univ p)
  ·intro r _ s _ hD
   exact (Dc hB T).injective hD
 simpa [targets] using hA
def B4
  {P:Finset ℕ} [∀ p:P,NeZero (p:ℕ)]
  (ell:∀ p:P,ZMod (p:ℕ)×ZMod (p:ℕ)→ℝ)
  (p:P):ℝ:=
 (∑z:ZMod (p:ℕ)×ZMod (p:ℕ),ell p z)/
  (p:ℝ)^2
def Fh
  {P:Finset ℕ} (T:Finset P)
  (ell:∀ p:P,ZMod (p:ℕ)×ZMod (p:ℕ)→ℝ)
  (x:ℕ×ℕ):ℝ:=
 ∏p:T,ell p
  ((x.1:ZMod ((p:P):ℕ)),
   (x.2:ZMod ((p:P):ℕ)))
def CG
  {P:Finset ℕ} (T:Finset P)
  (ell:∀ p:P,ZMod (p:ℕ)×ZMod (p:ℕ)→ℝ)
  (X:ℕ):ℝ:=
 ∑x∈Ico X (2*X)×ˢ Icc 1 (8*X),
  Fh T ell x
lemma LEX
  {P:Finset ℕ} (T:Finset P)
  (ell:∀ p:P,ZMod (p:ℕ)×ZMod (p:ℕ)→ℝ)
  (u v:ℕ):
  C0 T ell
    ((u:ZMod (AK T)),
     (v:ZMod (AK T)))=
   Fh T ell (u,v):=by
 classical
 unfold C0 Fh
 apply Finset.prod_congr rfl
 intro p _
 simp
lemma LF
  {P:Finset ℕ} (T:Finset P)
  [NeZero (AK T)]
  (ell:∀ p:P,ZMod (p:ℕ)×ZMod (p:ℕ)→ℝ)
  (X:ℕ):
  CG T ell X=
   F8 (AK T) X X 1 (8*X)
    (C0 T ell):=by
 unfold CG F8
 apply Finset.sum_congr
 ·ext x
  simp only [mem_product,mem_Ico,mem_Icc]
  omega
 ·intro x _
  exact (LEX T ell x.1 x.2).symm
lemma LG
  {P:Finset ℕ} (hA:∀ p∈P,p.Prime)
  [∀ p:P,NeZero (p:ℕ)]
  (T:Finset P)
  [NeZero (AK T)]
  [∀ p:T,NeZero ((((p:T):P):ℕ))]
  (ell:∀ p:P,ZMod (p:ℕ)×ZMod (p:ℕ)→ℝ)
  (hB:∀ p:P,
   (Av (p:ℕ) (ell p)).card≤ 3*(p:ℕ)):
  (Av (AK T)
   (C0 T ell)).card≤
    3^T.card*AK T:=by
 calc
  (Av (AK T)
    (C0 T ell)).card≤
   ∏p:T,
    (Av (((p:T):P):ℕ)
     (ell p)).card:=
   LD hA T ell
  _≤ ∏p:T,3*(((p:T):P):ℕ):=by
   exact Finset.prod_le_prod' fun p _↦hB p
  _=3^T.card*AK T:=by
   rw [Finset.prod_mul_distrib]
   simp [AK]
lemma LH
  {P:Finset ℕ} (hC:∀ p∈P,p.Prime)
  [∀ p:P,NeZero (p:ℕ)]
  (T:Finset P)
  (ell:∀ p:P,ZMod (p:ℕ)×ZMod (p:ℕ)→ℝ)
  (X:ℕ):
  ((X:ℝ)/AK T)*
    ((8*X:ℕ):ℝ)/AK T*
    (∏p:T,
     ∑z:ZMod (((p:T):P):ℕ)×
       ZMod (((p:T):P):ℕ),ell p z)=
   8*(X:ℝ)^2*
    ∏p:T,B4 ell p:=by
 have hB:(AK T:ℝ)≠0:=by
  exact_mod_cast (Ff hC T).ne'
 unfold B4
 rw [Finset.prod_div_distrib,Finset.prod_pow]
 have hA:
   (∏p:T,(((p:T):P):ℝ))=
    (AK T:ℝ):=by
  simp [AK]
 rw [hA]
 push_cast
 field_simp
lemma LI
  {P:Finset ℕ} (hG:∀ p∈P,p.Prime)
  [∀ p:P,NeZero (p:ℕ)]
  (T:Finset P)
  (ell:∀ p:P,ZMod (p:ℕ)×ZMod (p:ℕ)→ℝ)
  (hB:∀ (p:P) z,0≤ ell p z)
  (hC:∀ (p:P) z,ell p z≤ 1)
  (hJ:∀ p:P,
   (Av (p:ℕ) (ell p)).card≤ 3*(p:ℕ))
  (X:ℕ):
  |CG T ell X -
    8*(X:ℝ)^2*
     ∏p:T,B4 ell p|≤
   (3:ℝ)^T.card*
    (9*(X:ℝ)+AK T):=by
 letI:NeZero (AK T):=
  ⟨(Ff hG T).ne'⟩
 letI:∀ p:T,NeZero ((((p:T):P):ℕ)):=
  fun p↦inferInstance
 have hH:
   ∀ r:ZMod (AK T)×ZMod (AK T),
    0≤ C0 T ell r:=by
  intro r
  unfold C0
  exact Finset.prod_nonneg fun p _↦hB p _
 have hI:
   ∀ r:ZMod (AK T)×ZMod (AK T),
    C0 T ell r≤ 1:=by
  intro r
  unfold C0
  exact Finset.prod_le_one
   (fun p _↦hB p _) (fun p _↦hC p _)
 have hF:=
  LA
   (Ff hG T) X X 1 (8*X)
   (C0 T ell) hH hI
 rw [←LF T ell X,
  LC hG T ell] at hF
 have hD:
   ((X:ℝ)/AK T)*
     (((8*X:ℕ):ℝ)/AK T)*
     (∏p:T,
      ∑z:ZMod (((p:T):P):ℕ)×
        ZMod (((p:T):P):ℕ),ell p z)=
    8*(X:ℝ)^2*
     ∏p:T,B4 ell p:=by
  calc
   ((X:ℝ)/AK T)*
     (((8*X:ℕ):ℝ)/AK T)*
     (∏p:T,
      ∑z:ZMod (((p:T):P):ℕ)×
        ZMod (((p:T):P):ℕ),ell p z)=
    ((X:ℝ)/AK T)*
     ((8*X:ℕ):ℝ)/AK T*
     (∏p:T,
      ∑z:ZMod (((p:T):P):ℕ)×
        ZMod (((p:T):P):ℕ),ell p z):=by ring
   _=_:=LH hG T ell X
 rw [hD] at hF
 have hK:=
  LG
   hG T ell hJ
 have hL:
   ((Av (AK T)
    (C0 T ell)).card:ℝ)≤
     (3:ℝ)^T.card*AK T:=by
  exact_mod_cast hK
 have hA:0≤
   (X:ℝ)/AK T+
    ((8*X:ℕ):ℝ)/AK T+1:=by
  positivity
 calc
  |CG T ell X -
    8*(X:ℝ)^2*
     ∏p:T,B4 ell p|≤
   ((X:ℝ)/AK T+
    ((8*X:ℕ):ℝ)/AK T+1)*
     (Av (AK T)
      (C0 T ell)).card:=hF
  _≤ ((X:ℝ)/AK T+
    ((8*X:ℕ):ℝ)/AK T+1)*
     ((3:ℝ)^T.card*AK T):=
   mul_le_mul_of_nonneg_left hL hA
  _=(3:ℝ)^T.card*
    (9*(X:ℝ)+AK T):=by
   have hE:(AK T:ℝ)≠0:=by
    exact_mod_cast (Ff hG T).ne'
   push_cast
   field_simp
   ring
def Au
  {P:Finset ℕ} [∀ p:P,NeZero (p:ℕ)]
  (w:∀ p:P,ZMod (p:ℕ)×ZMod (p:ℕ)→ℝ)
  (p:P):ℝ:=
 (∑z:ZMod (p:ℕ)×ZMod (p:ℕ),w p z)/
  (p:ℝ)^2
def CO
  {P:Finset ℕ}
  (f:∀ p:P,ZMod (p:ℕ)×ZMod (p:ℕ)→ℝ)
  (x:ℕ×ℕ) (p:P):ℝ:=
 f p ((x.1:ZMod (p:ℕ)),(x.2:ZMod (p:ℕ)))
def B9
  {P:Finset ℕ}
  (w:∀ p:P,ZMod (p:ℕ)×ZMod (p:ℕ)→ℝ)
  (X:ℕ):ℝ:=
 ∑x∈Ico X (2*X)×ˢ Icc 1 (8*X),
  ∏p:P,CO w x p
lemma LJ
  {P:Finset ℕ}
  (ell:∀ p:P,ZMod (p:ℕ)×ZMod (p:ℕ)→ℝ)
  (X m:ℕ):
  (∑x∈Ico X (2*X)×ˢ Icc 1 (8*X),
    BN univ (CO ell x) m)=
   ∑k∈range m,
    ∑T∈(univ:Finset P).powersetCard k,
     (-1:ℝ)^k*CG T ell X:=by
 unfold BN BM
 rw [sum_comm]
 apply Finset.sum_congr rfl
 intro k _
 simp_rw [mul_sum]
 rw [sum_comm]
 apply Finset.sum_congr rfl
 intro T _
 rw [←mul_sum]
 congr 1
 unfold CG Fh CO
 apply Finset.sum_congr rfl
 intro x _
 exact (Finset.prod_attach T
  (fun p↦ell p
   ((x.1:ZMod (p:ℕ)),(x.2:ZMod (p:ℕ))))).symm
lemma LK
  {P:Finset ℕ} (hD:∀ p∈P,p.Prime)
  [∀ p:P,NeZero (p:ℕ)]
  (w ell:∀ p:P,ZMod (p:ℕ)×ZMod (p:ℕ)→ℝ)
  (hA:∀ (p:P) z,w p z+ell p z=1)
  (p:P):
  Au w p+B4 ell p=1:=by
 have hC:0<(p:ℝ):=by
  exact_mod_cast (hD p p.property).pos
 have hB:(p:ℝ)^2≠0:=by
  positivity
 unfold Au B4
 rw [←add_div]
 have hE:
   (∑z:ZMod (p:ℕ)×ZMod (p:ℕ),w p z)+
     ∑z:ZMod (p:ℕ)×ZMod (p:ℕ),ell p z=
    (p:ℝ)^2:=by
  rw [←Finset.sum_add_distrib]
  calc
   (∑z:ZMod (p:ℕ)×ZMod (p:ℕ),
     (w p z+ell p z))=∑_z,(1:ℝ):=by
      apply Finset.sum_congr rfl
      intro z _
      exact hA p z
   _=(p:ℝ)^2:=by
    simp [ZMod.card,pow_two]
 rw [hE,div_self hB]
lemma GN
  {P:Finset ℕ} (hE:∀ p∈P,p.Prime)
  [∀ p:P,NeZero (p:ℕ)]
  (ell:∀ p:P,ZMod (p:ℕ)×ZMod (p:ℕ)→ℝ)
  (hA:∀ (p:P) z,0≤ ell p z)
  (hB:∀ (p:P) z,ell p z≤ 1)
  (p:P):
  0≤ B4 ell p∧B4 ell p≤ 1:=by
 have hD:0<(p:ℝ):=by
  exact_mod_cast (hE p p.property).pos
 have hC:0<(p:ℝ)^2:=by positivity
 unfold B4
 constructor
 ·exact div_nonneg (sum_nonneg fun z _↦hA p z) hC.le
 ·rw [div_le_one hC]
  calc
   (∑z:ZMod (p:ℕ)×ZMod (p:ℕ),ell p z)≤
     ∑_z,(1:ℝ):=
    sum_le_sum fun z _↦hB p z
   _=(p:ℝ)^2:=by simp [ZMod.card,pow_two]
lemma LL
  {P:Finset ℕ}
  (w ell:∀ p:P,ZMod (p:ℕ)×ZMod (p:ℕ)→ℝ)
  (hA:∀ (p:P) z,w p z+ell p z=1)
  (hB:∀ (p:P) z,0≤ ell p z)
  (hC:∀ (p:P) z,ell p z≤ 1)
  (x:ℕ×ℕ) (R:ℕ):
  (∏p:P,CO w x p)≤
   BN univ (CO ell x) (2*R+1):=by
 have hD:
   (∏p:P,CO w x p)=
    ∏p∈(univ:Finset P),(1-CO ell x p):=by
  apply Finset.prod_congr rfl
  intro p _
  unfold CO
  linarith [hA p
   ((x.1:ZMod (p:ℕ)),(x.2:ZMod (p:ℕ)))]
 rw [hD]
 exact Kv (univ:Finset P)
  (CO ell x)
  (fun p _↦hB p _)
  (fun p _↦hC p _) R
lemma LM
  {P:Finset ℕ} (mu:P→ℝ) (k:ℕ):
  (∑T∈(univ:Finset P).powersetCard k,
    ∏p:T,mu p)=
   BM (univ:Finset P) mu k:=by
 unfold BM
 apply Finset.sum_congr rfl
 intro T _
 exact Finset.prod_attach T mu
lemma LN
  {P:Finset ℕ} (hJ:∀ p∈P,p.Prime)
  [∀ p:P,NeZero (p:ℕ)]
  (w ell:∀ p:P,ZMod (p:ℕ)×ZMod (p:ℕ)→ℝ)
  (hB:∀ (p:P) z,w p z+ell p z=1)
  (hE:∀ (p:P) z,0≤ ell p z)
  (hF:∀ (p:P) z,ell p z≤ 1)
  (hN:∀ p:P,
   (Av (p:ℕ) (ell p)).card≤ 3*(p:ℕ))
  (X R:ℕ):
  B9 w X≤
   8*(X:ℝ)^2*(∏p:P,Au w p)+
    8*(X:ℝ)^2*
     ((∑p:P,B4 ell p)^(2*R+1)/
      ((2*R+1).factorial:ℝ))+
    ∑k∈range (2*R+1),
     ∑T∈(univ:Finset P).powersetCard k,
      (3:ℝ)^T.card*
       (9*(X:ℝ)+AK T):=by
 let mu:P→ℝ:=fun p↦B4 ell p
 let box:Finset (ℕ×ℕ):=
  Ico X (2*X)×ˢ Icc 1 (8*X)
 have hA:
   B9 w X≤
    ∑x∈box,
     BN univ (CO ell x)
      (2*R+1):=by
  unfold B9
  exact sum_le_sum fun x _↦
   LL
    w ell hB hE hF x R
 have hD (T:Finset P):
   |CG T ell X -
     8*(X:ℝ)^2*∏p:T,mu p|≤
    (3:ℝ)^T.card*
     (9*(X:ℝ)+AK T):=by
  exact LI
   hJ T ell hE hF hN X
 have hM (k:ℕ) (T:Finset P):
   (-1:ℝ)^k*CG T ell X≤
    (-1:ℝ)^k*
      (8*(X:ℝ)^2*∏p:T,mu p)+
     (3:ℝ)^T.card*
      (9*(X:ℝ)+AK T):=by
  have hC:
    (-1:ℝ)^k*
      (CG T ell X -
       8*(X:ℝ)^2*∏p:T,mu p)≤
     (3:ℝ)^T.card*
      (9*(X:ℝ)+AK T):=by
   calc
    (-1:ℝ)^k*
      (CG T ell X -
       8*(X:ℝ)^2*∏p:T,mu p)≤
     |(-1:ℝ)^k*
      (CG T ell X -
       8*(X:ℝ)^2*∏p:T,mu p)|:=
      le_abs_self _
    _=|CG T ell X -
       8*(X:ℝ)^2*∏p:T,mu p|:=by
      rw [abs_mul]
      simp
    _≤ _:=hD T
  calc
   (-1:ℝ)^k*CG T ell X=
     (-1:ℝ)^k*
       (8*(X:ℝ)^2*∏p:T,mu p)+
      (-1:ℝ)^k*
       (CG T ell X -
        8*(X:ℝ)^2*∏p:T,mu p):=by ring
   _≤ _:=add_le_add_right hC _
 have hO:
   (∑x∈box,
     BN univ (CO ell x)
      (2*R+1))≤
    8*(X:ℝ)^2*
      BN univ mu (2*R+1)+
     ∑k∈range (2*R+1),
      ∑T∈(univ:Finset P).powersetCard k,
       (3:ℝ)^T.card*
        (9*(X:ℝ)+AK T):=by
  rw [show (∑x∈box,
    BN univ (CO ell x)
     (2*R+1))=
   ∑k∈range (2*R+1),
    ∑T∈(univ:Finset P).powersetCard k,
     (-1:ℝ)^k*CG T ell X by
   exact LJ
    ell X (2*R+1)]
  calc
   (∑k∈range (2*R+1),
     ∑T∈(univ:Finset P).powersetCard k,
      (-1:ℝ)^k*CG T ell X)≤
    ∑k∈range (2*R+1),
     ∑T∈(univ:Finset P).powersetCard k,
      ((-1:ℝ)^k*
        (8*(X:ℝ)^2*∏p:T,mu p)+
       (3:ℝ)^T.card*
        (9*(X:ℝ)+AK T)):=
     sum_le_sum fun k _↦sum_le_sum fun T _↦hM k T
   _=8*(X:ℝ)^2*
      BN univ mu (2*R+1)+
     ∑k∈range (2*R+1),
      ∑T∈(univ:Finset P).powersetCard k,
       (3:ℝ)^T.card*
        (9*(X:ℝ)+AK T):=by
     simp_rw [sum_add_distrib]
     congr 1
     unfold BN
     rw [mul_sum]
     apply Finset.sum_congr rfl
     intro k _
     calc
      (∑T∈(univ:Finset P).powersetCard k,
        (-1:ℝ)^k*
         (8*(X:ℝ)^2*∏p:T,mu p))=
       (8*(X:ℝ)^2*(-1:ℝ)^k)*
        ∑T∈(univ:Finset P).powersetCard k,
         ∏p:T,mu p:=by
          rw [mul_sum]
          apply Finset.sum_congr rfl
          intro T _
          ring
      _=8*(X:ℝ)^2*
        ((-1:ℝ)^k*
         BM univ mu k):=by
          rw [LM]
          ring
 have hH:∀ p∈(univ:Finset P),0≤ mu p:=
  fun p _↦(GN
   hJ ell hE hF p).1
 have hI:∀ p∈(univ:Finset P),mu p≤ 1:=
  fun p _↦(GN
   hJ ell hE hF p).2
 have hL:=
  Kx
   (univ:Finset P) mu hH hI R
 have hG:
   (∏p∈(univ:Finset P),(1-mu p))=
    ∏p:P,Au w p:=by
  apply Finset.prod_congr rfl
  intro p _
  dsimp [mu]
  linarith [LK
   hJ w ell hB p]
 have hK:
   BN univ mu (2*R+1)≤
    (∏p:P,Au w p)+
     (∑p:P,B4 ell p)^(2*R+1)/
      ((2*R+1).factorial:ℝ):=by
  rw [←hG]
  dsimp [mu] at hL ⊢
  linarith
 calc
  B9 w X≤
    ∑x∈box,
     BN univ (CO ell x)
      (2*R+1):=hA
  _≤ 8*(X:ℝ)^2*
      BN univ mu (2*R+1)+
     ∑k∈range (2*R+1),
      ∑T∈(univ:Finset P).powersetCard k,
       (3:ℝ)^T.card*
        (9*(X:ℝ)+AK T):=hO
  _≤ 8*(X:ℝ)^2*
      ((∏p:P,Au w p)+
       (∑p:P,B4 ell p)^(2*R+1)/
        ((2*R+1).factorial:ℝ))+
     ∑k∈range (2*R+1),
      ∑T∈(univ:Finset P).powersetCard k,
       (3:ℝ)^T.card*
        (9*(X:ℝ)+AK T):=by
     gcongr
  _=_:=by ring
def Bh
  {P:Finset ℕ} (qU qV qSum:ℕ→ℝ)
  (p:P) (z:ZMod (p:ℕ)×ZMod (p:ℕ)):ℝ:=
 DD (qU p) (qV p) (qSum p) z
def Du
  {P:Finset ℕ} (qU qV qSum:ℕ→ℝ)
  (p:P) (z:ZMod (p:ℕ)×ZMod (p:ℕ)):ℝ:=
 1-Bh qU qV qSum p z
def BH
  {P:Finset ℕ} (qU qW ql:ℕ→ℝ)
  (p:P) (z:ZMod (p:ℕ)×ZMod (p:ℕ)):ℝ:=
 DE (qU p) (qW p) (ql p) z
def Dv
  {P:Finset ℕ} (qU qW ql:ℕ→ℝ)
  (p:P) (z:ZMod (p:ℕ)×ZMod (p:ℕ)):ℝ:=
 1-BH qU qW ql p z
lemma LO
  {P:Finset ℕ} [∀ p:P,NeZero (p:ℕ)]
  (qU qV qSum:ℕ→ℝ) (p:P):
  Av (p:ℕ)
    (Du qU qV qSum p)⊆
   Eb (p:ℕ):=by
 intro z hz
 rw [F9] at hz
 by_contra hB
 have hU:z.1≠0:=by
  intro h
  exact hB (by simp [Eb,C9,h])
 have hV:z.2≠0:=by
  intro h
  exact hB (by simp [Eb,CA,h])
 have hA:z.1+z.2≠0:=by
  intro h
  exact hB (by simp [Eb,CB,h])
 apply hz
 simp [Du,Bh,
  DD,hU,hV,hA]
lemma Hz
  {P:Finset ℕ} [∀ p:P,NeZero (p:ℕ)]
  (qU qV qSum:ℕ→ℝ) (p:P):
  (Av (p:ℕ)
   (Du qU qV qSum p)).card≤ 3*(p:ℕ):=by
 calc
  (Av (p:ℕ)
    (Du qU qV qSum p)).card≤
   (Eb (p:ℕ)).card:=
    card_le_card
     (LO qU qV qSum p)
  _=3*(p:ℕ)-2:=L3 (p:ℕ)
  _≤ 3*(p:ℕ):=Nat.sub_le _ _
lemma LP
  {P:Finset ℕ} [∀ p:P,NeZero (p:ℕ)]
  (qU qW ql:ℕ→ℝ) (p:P):
  Av (p:ℕ)
    (Dv qU qW ql p)⊆
   Ec (p:ℕ):=by
 intro z hz
 rw [F9] at hz
 by_contra hB
 have hU:z.1≠0:=by
  intro h
  exact hB (by simp [Ec,CC,h])
 have hW:z.2≠0:=by
  intro h
  exact hB (by simp [Ec,CD,h])
 have hA:2*z.1+z.2≠0:=by
  intro h
  exact hB (by simp [Ec,CF,h])
 apply hz
 simp [Dv,BH,
  DE,hU,hW,hA]
lemma I0
  {P:Finset ℕ} (hB:∀ p∈P,p.Prime)
  (hA:∀ p∈P,p≠2)
  [∀ p:P,NeZero (p:ℕ)]
  (qU qW ql:ℕ→ℝ) (p:P):
  (Av (p:ℕ)
   (Dv qU qW ql p)).card≤ 3*(p:ℕ):=by
 calc
  (Av (p:ℕ)
    (Dv qU qW ql p)).card≤
   (Ec (p:ℕ)).card:=
    card_le_card
     (LP qU qW ql p)
  _=3*(p:ℕ)-2:=
   L4 (p:ℕ)
    (hB p p.property) (hA p p.property)
  _≤ 3*(p:ℕ):=Nat.sub_le _ _
lemma I1
  {P:Finset ℕ} [∀ p:P,NeZero (p:ℕ)]
  (qU qV qSum:ℕ→ℝ) (p:P):
  Au
    (Bh (P:=P) qU qV qSum) p=
   ((p:ℝ)^2-3*(p:ℝ)+2+
    ((p:ℝ)-1)*(qU p+qV p+qSum p)+
    qU p*qV p*qSum p)/(p:ℝ)^2:=by
 unfold Au Bh
 rw [L5]
lemma I2
  {P:Finset ℕ} (hB:∀ p∈P,p.Prime)
  (hA:∀ p∈P,p≠2)
  [∀ p:P,NeZero (p:ℕ)]
  (qU qW ql:ℕ→ℝ) (p:P):
  Au
    (BH (P:=P) qU qW ql) p=
   ((p:ℝ)^2-3*(p:ℝ)+2+
    ((p:ℝ)-1)*(qU p+qW p+ql p)+
    qU p*qW p*ql p)/(p:ℝ)^2:=by
 unfold Au BH
 rw [L6 (p:ℕ)
  (hB p p.property) (hA p p.property)]
end E3.A3

-- WeightedLinearSieveCutoff
namespace E3.A3
open scoped BigOperators
open Finset
lemma LQ
  {P:Finset ℕ} {z:ℕ}
  (hA:∀ p∈P,p≤ z) (T:Finset P):
  AK T≤ z^T.card:=by
 unfold AK
 calc
  (∏p:T,(((p:T):P):ℕ))≤
    ∏_p:T,z:=by
   exact Finset.prod_le_prod' fun p _↦
    hA p.val.val p.val.property
  _=z^T.card:=by simp
lemma LR
  {P:Finset ℕ} {z X m:ℕ}
  (hD:∀ p∈P,p≤ z):
  (∑k∈range m,
    ∑T∈(univ:Finset P).powersetCard k,
     (3:ℝ)^T.card*
      (9*(X:ℝ)+AK T))≤
   ∑k∈range m,
    (Nat.choose P.card k:ℝ)*
     ((3:ℝ)^k*(9*(X:ℝ)+(z:ℝ)^k)):=by
 apply sum_le_sum
 intro k _
 calc
  (∑T∈(univ:Finset P).powersetCard k,
    (3:ℝ)^T.card*
     (9*(X:ℝ)+AK T))≤
   ∑_T∈(univ:Finset P).powersetCard k,
    (3:ℝ)^k*
     (9*(X:ℝ)+(z:ℝ)^k):=by
   apply sum_le_sum
   intro T hT
   have hA:T.card=k:=(mem_powersetCard.mp hT).2
   have hC:=LQ hD T
   have hB:
     (AK T:ℝ)≤ (z:ℝ)^k:=by
    rw [←hA]
    exact_mod_cast hC
   rw [hA]
   gcongr
  _=(Nat.choose P.card k:ℝ)*
    ((3:ℝ)^k*(9*(X:ℝ)+(z:ℝ)^k)):=by
   rw [sum_const]
   simp [card_powersetCard]
lemma LS
  {P:Finset ℕ} {z:ℕ}
  [∀ p:P,NeZero (p:ℕ)]
  (ell:∀ p:P,ZMod (p:ℕ)×ZMod (p:ℕ)→ℝ)
  (hA:P⊆Nat.primesLE z)
  (hB:∀ p:P,
   B4 ell p≤ 3/(p:ℝ)):
  (∑p:P,B4 ell p)≤
   3*pSum z:=by
 calc
  (∑p:P,B4 ell p)≤
    ∑p:P,3/(p:ℝ):=
   sum_le_sum fun p _↦hB p
  _=∑p∈P,3/(p:ℝ):=by
   simpa using
    (sum_coe_sort P (fun p:ℕ↦3/(p:ℝ)))
  _=3*∑p∈P,1/(p:ℝ):=by
   rw [mul_sum]
   apply sum_congr rfl
   intro p _
   ring
  _≤ 3*∑p∈Nat.primesLE z,1/(p:ℝ):=by
   apply mul_le_mul_of_nonneg_left _ (by norm_num)
   exact sum_le_sum_of_subset_of_nonneg hA
    (fun _ _ _↦by positivity)
  _=3*pSum z:=by
   rfl
lemma LTX
  {P:Finset ℕ} {z R:ℕ}
  [∀ p:P,NeZero (p:ℕ)]
  (ell:∀ p:P,ZMod (p:ℕ)×ZMod (p:ℕ)→ℝ)
  (hC:∀ p:P,0≤ B4 ell p)
  (hA:P⊆Nat.primesLE z)
  (hB:∀ p:P,
   B4 ell p≤ 3/(p:ℝ)):
  (∑p:P,B4 ell p)^(2*R+1)/
     ((2*R+1).factorial:ℝ)≤
   (3*pSum z)^(2*R+1)/
     ((2*R+1).factorial:ℝ):=by
 apply div_le_div_of_nonneg_right _ (by positivity)
 apply pow_le_pow_left₀
 ·exact sum_nonneg fun p _↦hC p
 ·exact LS ell hA hB
end E3.A3

-- WeightedLinearSieveBridge
namespace E3.A3
open Finset
open scoped BigOperators
def CH (L X:ℕ):Finset ℕ:=
 (Nat.primesLE X).filter fun p↦L≤ p
@[simp] lemma FB {L X p:ℕ}:
  p∈CH L X↔L≤ p∧p≤ X∧p.Prime:=by
 simp only [CH,mem_filter,Nat.mem_primesLE]
 aesop
def D0 (L X n:ℕ):ℕ:=
 (n.primeFactors.filter fun p↦L≤ p∧p≤ X).card
lemma LU
  (L X n:ℕ):
  D0 L X n≤
   A2 L X n:=by
 unfold D0 A2
 have hA:
   n.primeFactors.filter (fun p↦L≤ p∧p≤ X)=
    (n.primeFactorsList.filter
     (fun p↦decide (L≤ p∧p≤ X))).toFinset:=by
  ext p
  simp only [Nat.primeFactors,mem_filter,List.mem_toFinset,
   List.mem_filter,decide_eq_true_eq]
 rw [hA]
 exact (n.primeFactorsList.filter
  (fun p↦decide (L≤ p∧p≤ X))).toFinset_card_le
lemma Ed
  {q:ℝ} (hA:0≤ q) (hB:q≤ 1) (L X n:ℕ):
  q^A2 L X n≤
   q^D0 L X n:=
 pow_le_pow_of_le_one hA hB
  (LU L X n)
lemma Ee
  {L X n:ℕ} (hn:n≠0):
  D0 L X n=
   ((CH L X).filter fun p↦p∣n).card:=by
 unfold D0
 congr 1
 ext p
 simp only [mem_filter,FB]
 simp only [Nat.mem_primeFactors]
 aesop
lemma Ef
  (P:Finset ℕ) (q:ℝ) (n:ℕ):
  (∏p∈P,if p∣n then q else 1)=
   q^(P.filter fun p↦p∣n).card:=by
 rw [←Finset.prod_filter]
 simp
def BZ
  (P:Finset ℕ) (qU qV qSum:ℕ→ℝ) (u v:ℕ):ℝ:=
 ∏p∈P,
  (if p∣u then qU p else 1)*
   (if p∣v then qV p else 1)*
   (if p∣u+v then qSum p else 1)
def Ba
  (P:Finset ℕ) (qU qW ql:ℕ→ℝ) (u w:ℕ):ℝ:=
 ∏p∈P,
  (if p∣u then qU p else 1)*
   (if p∣w then qW p else 1)*
   (if p∣2*u+w then ql p else 1)
lemma LV
  (P:Finset ℕ) (qU qV qSum:ℝ) (u v:ℕ):
  BZ P (fun _↦qU) (fun _↦qV)
    (fun _↦qSum) u v=
   qU^(P.filter fun p↦p∣u).card*
    qV^(P.filter fun p↦p∣v).card*
    qSum^(P.filter fun p↦p∣u+v).card:=by
 unfold BZ
 simp_rw [Finset.prod_mul_distrib]
 rw [Ef,Ef,
  Ef]
lemma LW
  {L X u v:ℕ} (hu:u≠0) (hv:v≠0) (hA:u+v≠0)
  (qU qV qSum:ℝ):
  BZ (CH L X)
    (fun _↦qU) (fun _↦qV) (fun _↦qSum) u v=
   qU^D0 L X u*
    qV^D0 L X v*
    qSum^D0 L X (u+v):=by
 rw [LV,
  ←Ee hu,
  ←Ee hv,
  ←Ee hA]
lemma LX
  {L X u v:ℕ} (hu:u≠0) (hv:v≠0) (hH:u+v≠0)
  {qU qV qSum:ℝ}
  (hD:0≤ qU) (hE:qU≤ 1)
  (hF:0≤ qV) (hG:qV≤ 1)
  (hB:0≤ qSum) (hC:qSum≤ 1):
  qU^A2 L X u*
    qV^A2 L X v*
    qSum^A2 L X (u+v)≤
   BZ (CH L X)
    (fun _↦qU) (fun _↦qV) (fun _↦qSum) u v:=by
 rw [LW hu hv hH]
 have hU:=
  Ed
   hD hE L X u
 have hV:=
  Ed
   hF hG L X v
 have hA:=
  Ed
   hB hC L X (u+v)
 exact mul_le_mul
  (mul_le_mul hU hV (pow_nonneg hF _) (pow_nonneg hD _))
  hA (pow_nonneg hB _)
  (mul_nonneg (pow_nonneg hD _) (pow_nonneg hF _))
lemma LY
  (P:Finset ℕ) (qU qV qSum:ℕ→ℝ) (X:ℕ):
  B9
    (Bh (P:=P) qU qV qSum) X=
   ∑x∈Ico X (2*X)×ˢ Icc 1 (8*X),
    BZ P qU qV qSum x.1 x.2:=by
 classical
 unfold B9 CO Bh
 apply Finset.sum_congr rfl
 intro x _
 unfold BZ
 calc
  (∏p:P,
    DD (qU p) (qV p) (qSum p)
     ((x.1:ZMod (p:ℕ)),(x.2:ZMod (p:ℕ))))=
   ∏p:P,
    (if (p:ℕ)∣x.1 then qU p else 1)*
     (if (p:ℕ)∣x.2 then qV p else 1)*
     (if (p:ℕ)∣x.1+x.2 then qSum p else 1):=by
      apply Fintype.prod_congr
      intro p
      unfold DD
      simp only [←Nat.cast_add,ZMod.natCast_eq_zero_iff]
  _=_:=by
   simpa using
    (Finset.prod_coe_sort P
     (fun p:ℕ↦
      (if p∣x.1 then qU p else 1)*
       (if p∣x.2 then qV p else 1)*
       (if p∣x.1+x.2 then qSum p else 1)))
lemma LZ
  (P:Finset ℕ) (qU qW ql:ℝ) (u w:ℕ):
  Ba P (fun _↦qU) (fun _↦qW)
    (fun _↦ql) u w=
   qU^(P.filter fun p↦p∣u).card*
    qW^(P.filter fun p↦p∣w).card*
    ql^(P.filter fun p↦p∣2*u+w).card:=by
 unfold Ba
 simp_rw [Finset.prod_mul_distrib]
 rw [Ef,Ef,
  Ef]
lemma La
  {L X u w:ℕ} (hu:u≠0) (hw:w≠0)
  (hA:2*u+w≠0) (qU qW ql:ℝ):
  Ba (CH L X)
    (fun _↦qU) (fun _↦qW) (fun _↦ql) u w=
   qU^D0 L X u*
    qW^D0 L X w*
    ql^D0 L X (2*u+w):=by
 rw [LZ,
  ←Ee hu,
  ←Ee hw,
  ←Ee hA]
lemma Lb
  {L X u w:ℕ} (hu:u≠0) (hw:w≠0)
  (hB:2*u+w≠0)
  {qU qW ql:ℝ}
  (hE:0≤ qU) (hF:qU≤ 1)
  (hG:0≤ qW) (hH:qW≤ 1)
  (hC:0≤ ql) (hD:ql≤ 1):
  qU^A2 L X u*
    qW^A2 L X w*
    ql^A2 L X (2*u+w)≤
   Ba (CH L X)
    (fun _↦qU) (fun _↦qW) (fun _↦ql) u w:=by
 rw [La hu hw hB]
 have hU:=
  Ed
   hE hF L X u
 have hW:=
  Ed
   hG hH L X w
 have hA:=
  Ed
   hC hD L X (2*u+w)
 exact mul_le_mul
  (mul_le_mul hU hW (pow_nonneg hG _) (pow_nonneg hE _))
  hA (pow_nonneg hC _)
  (mul_nonneg (pow_nonneg hE _) (pow_nonneg hG _))
lemma I3
  (P:Finset ℕ) (qU qW ql:ℕ→ℝ) (X:ℕ):
  B9
    (BH (P:=P) qU qW ql) X=
   ∑x∈Ico X (2*X)×ˢ Icc 1 (8*X),
    Ba P qU qW ql x.1 x.2:=by
 classical
 unfold B9 CO BH
 apply Finset.sum_congr rfl
 intro x _
 unfold Ba
 calc
  (∏p:P,
    DE (qU p) (qW p) (ql p)
     ((x.1:ZMod (p:ℕ)),(x.2:ZMod (p:ℕ))))=
   ∏p:P,
    (if (p:ℕ)∣x.1 then qU p else 1)*
     (if (p:ℕ)∣x.2 then qW p else 1)*
     (if (p:ℕ)∣2*x.1+x.2 then ql p else 1):=by
      apply Fintype.prod_congr
      intro p
      unfold DE
      have hA:
        (2:ZMod (p:ℕ))*(x.1:ZMod (p:ℕ))+
          (x.2:ZMod (p:ℕ))=
         ((2*x.1+x.2:ℕ):ZMod (p:ℕ)):=by
       push_cast
       rfl
      rw [hA]
      simp only [ZMod.natCast_eq_zero_iff]
  _=_:=by
   simpa using
    (Finset.prod_coe_sort P
     (fun p:ℕ↦
      (if p∣x.1 then qU p else 1)*
       (if p∣x.2 then qW p else 1)*
       (if p∣2*x.1+x.2 then ql p else 1)))
end E3.A3

-- ThreeFormProductBounds
namespace E3.A3
open Real Finset
open scoped BigOperators
section
def A5 (X:ℕ):Finset ℕ:=
 (Nat.primesLE X).erase 2
@[simp] lemma BI {X p:ℕ}:
  p∈A5 X↔p.Prime∧p≤ X∧p≠2:=by
 simp only [A5,mem_erase,Nat.mem_primesLE]
 aesop
instance oddPrimesUpTo_neZero (X:ℕ) (p:A5 X):
  NeZero (p:ℕ):=
 ⟨(BI.mp p.property).1.ne_zero⟩
def Am (L p:ℕ):ℝ:=
 if p<L then 0 else 1/2
def An (_L _p:ℕ):ℝ:=1/2
def Ap (L p:ℕ):ℝ:=
 if p<L then 0 else 1/4
def Aa (L:ℕ) (al:ℝ) (p:ℕ):ℝ:=
 if p<L then 0 else al
def Ac (L:ℕ) (bt:ℝ) (p:ℕ):ℝ:=
 if p<L then 1 else bt
def Ad (L:ℕ) (s:ℝ) (p:ℕ):ℝ:=
 if p<L then 0 else s
lemma EJ (L p:ℕ):
  0≤ Am L p∧Am L p≤ 1:=by
 unfold Am
 split_ifs<;>norm_num
lemma EK (L p:ℕ):
  0≤ An L p∧An L p≤ 1:=by
 norm_num [An]
lemma EL (L p:ℕ):
  0≤ Ap L p∧Ap L p≤ 1:=by
 unfold Ap
 split_ifs<;>norm_num
lemma Eg
  {al:ℝ} (hA:0≤ al) (hB:al≤ 1)
  (L p:ℕ):
  0≤ Aa L al p∧Aa L al p≤ 1:=by
 unfold Aa
 split_ifs<;>simp_all
lemma Eh
  {bt:ℝ} (hA:0≤ bt) (hB:bt≤ 1)
  (L p:ℕ):
  0≤ Ac L bt p∧Ac L bt p≤ 1:=by
 unfold Ac
 split_ifs<;>simp_all
lemma Ei
  {s:ℝ} (hA:0≤ s) (hB:s≤ 1)
  (L p:ℕ):
  0≤ Ad L s p∧Ad L s p≤ 1:=by
 unfold Ad
 split_ifs<;>simp_all
lemma Lc
  {L X:ℕ} (p:A5 X) (hB:(p:ℕ)<L):
  Au
    (Bh (P:=A5 X)
     (Am L) (An L) (Ap L)) p=
   1-(5/2:ℝ)/(p:ℝ)+
    (3/2:ℝ)/(p:ℝ)^2:=by
 rw [I1]
 simp only [Am,An,Ap,if_pos hB]
 have hA:(p:ℝ)≠0:=by
  exact_mod_cast (BI.mp p.property).1.ne_zero
 field_simp [hA]
 ring
lemma Ld
  {L X:ℕ} (p:A5 X) (hB:L≤ (p:ℕ)):
  Au
    (Bh (P:=A5 X)
     (Am L) (An L) (Ap L)) p=
   1-(7/4:ℝ)/(p:ℝ)+
    (13/16:ℝ)/(p:ℝ)^2:=by
 rw [I1]
 simp only [Am,An,Ap,
  if_neg (not_lt_of_ge hB)]
 have hA:(p:ℝ)≠0:=by
  exact_mod_cast (BI.mp p.property).1.ne_zero
 field_simp [hA]
 ring
lemma Le
  {L X:ℕ} {al bt s:ℝ}
  (p:A5 X) (hB:(p:ℕ)<L):
  Au
    (BH (P:=A5 X)
     (Aa L al) (Ac L bt)
     (Ad L s)) p=
   1-2/(p:ℝ)+1/(p:ℝ)^2:=by
 rw [I2
  (fun q hq↦(BI.mp hq).1)
  (fun q hq↦(BI.mp hq).2.2)]
 simp only [Aa,Ac,Ad,if_pos hB]
 have hA:(p:ℝ)≠0:=by
  exact_mod_cast (BI.mp p.property).1.ne_zero
 field_simp [hA]
 ring
lemma Lf
  {L X:ℕ} {al bt s:ℝ}
  (p:A5 X) (hB:L≤ (p:ℕ)):
  Au
    (BH (P:=A5 X)
     (Aa L al) (Ac L bt)
     (Ad L s)) p=
   1+(al+bt+s-3)/(p:ℝ)+
    (2-al-bt-s+al*bt*s)/
     (p:ℝ)^2:=by
 rw [I2
  (fun q hq↦(BI.mp hq).1)
  (fun q hq↦(BI.mp hq).2.2)]
 simp only [Aa,Ac,Ad,
  if_neg (not_lt_of_ge hB)]
 have hA:(p:ℝ)≠0:=by
  exact_mod_cast (BI.mp p.property).1.ne_zero
 field_simp [hA]
 ring
def Ci (X:ℕ):ℝ:=
 ∑p∈A5 X,1/(p:ℝ)
def DF (L X:ℕ):ℝ:=
 ∑p∈(A5 X).filter (fun p↦p<L),
  1/(p:ℝ)
def Dw (X:ℕ):ℝ:=
 ∑p∈A5 X,1/(p:ℝ)^2
lemma Ej
  {X:ℕ} (hX:2≤ X):
  Ci X=pSum X-1/2:=by
 have h2:2∈Nat.primesLE X:=
  Nat.mem_primesLE.mpr ⟨hX,Nat.prime_two⟩
 have hA:=sum_erase_add (Nat.primesLE X)
  (fun p:ℕ↦1/(p:ℝ)) h2
 unfold Ci A5 pSum
 norm_num at hA ⊢
 linarith
lemma Lg
  {L X:ℕ}:
  DF L X≤ Ci L:=by
 unfold DF Ci
 apply sum_le_sum_of_subset_of_nonneg
 ·intro p hp
  rw [mem_filter] at hp
  rw [BI] at hp ⊢
  exact ⟨hp.1.1,hp.2.le,hp.1.2.2⟩
 ·intro p _ _
  positivity
lemma Lh
  {L X:ℕ} (hA:L≤ X):
  Ci L-1/(L:ℝ)≤
   DF L X:=by
 let sL:=A5 L
 let low:=(A5 X).filter (fun p↦p<L)
 have hG:sL.erase L⊆low:=by
  intro p hp
  have hD:p∈A5 L:=mem_of_mem_erase hp
  have hE:p≠L:=ne_of_mem_erase hp
  rw [mem_filter,BI]
  rw [BI] at hD
  exact ⟨⟨hD.1,hD.2.1.trans hA,hD.2.2⟩,
   lt_of_le_of_ne hD.2.1 hE⟩
 have hB:
   (∑p∈sL.erase L,1/(p:ℝ))≤
    ∑p∈low,1/(p:ℝ):=
  sum_le_sum_of_subset_of_nonneg hG
   (fun _ _ _↦by positivity)
 have hF:
   (∑p∈sL,1/(p:ℝ))≤
    1/(L:ℝ)+
     ∑p∈sL.erase L,1/(p:ℝ):=by
  by_cases hC:L∈sL
  ·have hH:=sum_erase_add sL
    (fun p:ℕ↦1/(p:ℝ)) hC
   linarith
  ·simp only [Finset.erase_eq_self.mpr hC]
   exact le_add_of_nonneg_left (by positivity)
 change (∑p∈sL,1/(p:ℝ))-1/(L:ℝ)≤
  ∑p∈low,1/(p:ℝ)
 linarith
lemma I4
  {L X:ℕ} (hL:2≤ L) (hA:L≤ X):
  pSum L-1/2-1/(L:ℝ)≤
   DF L X:=by
 rw [←Ej hL]
 exact Lh hA
lemma Fi (X:ℕ):
  Dw X≤ 1:=by
 unfold Dw
 simpa using HV (A5 X)
  (fun p hp↦(BI.mp hp).1)
lemma I5
  {P:Finset ℕ} [∀ p:P,NeZero (p:ℕ)]
  (w:∀ p:P,ZMod (p:ℕ)×ZMod (p:ℕ)→ℝ)
  (hA:∀ (p:P) u,0≤ w p u) (p:P):
  0≤ Au w p:=by
 unfold Au
 exact div_nonneg (sum_nonneg fun u _↦hA p u) (sq_nonneg _)
lemma Fj
  {P:Finset ℕ} (hC:∀ p∈P,p.Prime)
  [∀ p:P,NeZero (p:ℕ)]
  (ell:∀ p:P,ZMod (p:ℕ)×ZMod (p:ℕ)→ℝ)
  (hA:∀ (p:P) u,ell p u≤ 1)
  (hD:∀ p:P,
   (Av (p:ℕ) (ell p)).card≤
    3*(p:ℕ))
  (p:P):
  B4 ell p≤ 3/(p:ℝ):=by
 have hB:0<(p:ℝ):=by
  exact_mod_cast (hC p p.property).pos
 unfold B4
 calc
  (∑u:ZMod (p:ℕ)×ZMod (p:ℕ),ell p u)/
     (p:ℝ)^2≤
    ((Av (p:ℕ) (ell p)).card:ℝ)/
     (p:ℝ)^2:=by
   exact div_le_div_of_nonneg_right
    (L2 (hA p)) (by positivity)
  _≤ (3*(p:ℕ):ℕ)/(p:ℝ)^2:=by
   gcongr
   exact_mod_cast hD p
  _=3/(p:ℝ):=by
   push_cast
   field_simp
def Dx (L X:ℕ):ℝ:=
 -(7/4:ℝ)*Ci X -
  (3/4:ℝ)*DF L X+
  (3/2:ℝ)*Dw X
lemma Li
  {L X:ℕ} (p:A5 X):
  Au
    (Bh (P:=A5 X)
     (Am L) (An L) (Ap L)) p≤
   exp (-(7/4:ℝ)/(p:ℝ) -
    (if (p:ℕ)<L then
     (3/4:ℝ)/(p:ℝ) else 0)+
    (3/2:ℝ)/(p:ℝ)^2):=by
 by_cases hB:(p:ℕ)<L
 ·rw [Lc p hB]
  simp only [if_pos hB]
  let t:=-(7/4:ℝ)/(p:ℝ) -
   (3/4:ℝ)/(p:ℝ)+
   (3/2:ℝ)/(p:ℝ)^2
  calc
   1-(5/2:ℝ)/(p:ℝ)+
     (3/2:ℝ)/(p:ℝ)^2=
    1+t:=by dsimp [t];ring
   _≤ exp t:=by
    simpa [add_comm] using add_one_le_exp t
 ·have hA:L≤ (p:ℕ):=Nat.le_of_not_gt hB
  rw [Ld p hA]
  simp only [if_neg hB,sub_zero]
  let t:=-(7/4:ℝ)/(p:ℝ)+
   (3/2:ℝ)/(p:ℝ)^2
  have hC:
    (13/16:ℝ)/(p:ℝ)^2≤
     (3/2:ℝ)/(p:ℝ)^2:=by
   have hD:0≤ 1/(p:ℝ)^2:=by positivity
   linear_combination (11/16:ℝ)*hD
  calc
   1-(7/4:ℝ)/(p:ℝ)+
     (13/16:ℝ)/(p:ℝ)^2≤
    1-(7/4:ℝ)/(p:ℝ)+
     (3/2:ℝ)/(p:ℝ)^2:=by
      linarith
   _=1+t:=by dsimp [t];ring
   _≤ exp t:=by
    simpa [add_comm] using add_one_le_exp t
lemma I6
  (L X:ℕ):
  (∏p:A5 X,
    Au
     (Bh (P:=A5 X)
      (Am L) (An L) (Ap L)) p)≤
   exp (Dx L X):=by
 let w:=Bh (P:=A5 X)
  (Am L) (An L) (Ap L)
 have hA:∀ (p:A5 X) u,0≤ w p u:=by
  intro p u
  exact (GLX
   (Am L p) (An L p) (Ap L p)
   (EJ L p).1
   (EJ L p).2
   (EK L p).1
   (EK L p).2
   (EL L p).1
   (EL L p).2 u).1
 calc
  (∏p:A5 X,Au w p)≤
   ∏p:A5 X,
    exp (-(7/4:ℝ)/(p:ℝ) -
     (if (p:ℕ)<L then
      (3/4:ℝ)/(p:ℝ) else 0)+
     (3/2:ℝ)/(p:ℝ)^2):=by
   apply prod_le_prod
   ·intro p hp
    exact I5 w hA p
   ·intro p hp
    exact Li (L:=L) p
  _=exp (∑p:A5 X,
    (-(7/4:ℝ)/(p:ℝ) -
     (if (p:ℕ)<L then
      (3/4:ℝ)/(p:ℝ) else 0)+
     (3/2:ℝ)/(p:ℝ)^2)):=by
   rw [exp_sum]
  _=exp (Dx L X):=by
   congr 1
   rw [show
    (∑p:A5 X,
     (-(7/4:ℝ)/(p:ℝ) -
      (if (p:ℕ)<L then
       (3/4:ℝ)/(p:ℝ) else 0)+
      (3/2:ℝ)/(p:ℝ)^2))=
     ∑p∈A5 X,
      (-(7/4:ℝ)/(p:ℝ) -
       (if p<L then
        (3/4:ℝ)/(p:ℝ) else 0)+
       (3/2:ℝ)/(p:ℝ)^2) by
    simpa using sum_coe_sort (A5 X)
     (fun p:ℕ↦
      (-(7/4:ℝ)/(p:ℝ) -
       (if p<L then
        (3/4:ℝ)/(p:ℝ) else 0)+
       (3/2:ℝ)/(p:ℝ)^2))]
   unfold Dx Ci DF
    Dw
   rw [sum_add_distrib,sum_sub_distrib,←sum_filter]
   simp_rw [div_eq_mul_inv]
   rw [←mul_sum,←mul_sum,←mul_sum]
   ring_nf
lemma Lj
  {L X:ℕ} (hL:2≤ L) (hA:L≤ X):
  Dx L X≤
   -(7/4:ℝ)*pSum X -
    (3/4:ℝ)*pSum L+
    11/4+3/(4*(L:ℝ)):=by
 have hX:2≤ X:=hL.trans hA
 have hB:=Ej hX
 have hC:=
  I4 hL hA
 have hD:=Fi X
 unfold Dx
 rw [hB]
 ring_nf at hC ⊢
 linarith
lemma Lk
  {L X:ℕ} (hL:2≤ L) (hA:L≤ X):
  (∏p:A5 X,
    Au
     (Bh (P:=A5 X)
      (Am L) (An L) (Ap L)) p)≤
   exp (-(7/4:ℝ)*pSum X -
    (3/4:ℝ)*pSum L+
    11/4+3/(4*(L:ℝ))):=by
 exact (I6 L X).trans
  (exp_le_exp.mpr (Lj hL hA))
def Cj (N:ℕ):ℝ:=
 log (log N)+Mertens.Weight.prime.M
def Ck (N:ℕ):ℝ:=
 (log 4+3)/log N
lemma Ek
  {N:ℕ} (hN:2≤ N) (c:ℝ):
  c*pSum N≤
   c*Cj N+
    |c| *Ck N:=by
 by_cases hc:0≤ c
 ·have h:=mul_le_mul_of_nonneg_left (FZ hN) hc
  rw [abs_of_nonneg hc]
  unfold Cj Ck
  calc
   c*pSum N≤
     c*(log (log N)+
      Mertens.Weight.prime.M+
      (log 4+3)/log N):=h
   _=_:=by ring
 ·have hA:c≤ 0:=le_of_lt (lt_of_not_ge hc)
  have h:=mul_le_mul_of_nonpos_left (HU hN) hA
  rw [abs_of_nonpos hA]
  unfold Cj Ck
  calc
   c*pSum N≤
     c*(log (log N)+
      Mertens.Weight.prime.M -
      (log 4+3)/log N):=h
   _=_:=by ring
def DG (L X:ℕ):ℝ:=
 -(7/4:ℝ)*Cj X+
  (7/4:ℝ)*Ck X -
  (3/4:ℝ)*Cj L+
  (3/4:ℝ)*Ck L+
  11/4+3/(4*(L:ℝ))
lemma Ll
  {L X:ℕ} (hL:2≤ L) (hA:L≤ X):
  (∏p:A5 X,
    Au
     (Bh (P:=A5 X)
      (Am L) (An L) (Ap L)) p)≤
   exp (DG L X):=by
 have hX:2≤ X:=hL.trans hA
 have hC:=Ek
  hX (-(7/4:ℝ))
 have hB:=Ek
  hL (-(3/4:ℝ))
 refine (Lk hL hA).trans ?_
 apply exp_le_exp.mpr
 unfold DG
 norm_num at hC hB ⊢
 linarith
end
end E3.A3

-- ThreeFormBoxBounds
namespace E3.A3
open Real Finset
open scoped BigOperators
section
lemma Lm
  {x center err c:ℝ}
  (hD:center-err≤ x) (hC:x≤ center)
  (hB:0≤ err):
  c*x≤ c*center+|c| *err:=by
 by_cases hc:0≤ c
 ·rw [abs_of_nonneg hc]
  have h:=mul_le_mul_of_nonneg_left hC hc
  nlinarith [mul_nonneg hc hB]
 ·have hA:c≤ 0:=le_of_lt (lt_of_not_ge hc)
  rw [abs_of_nonpos hA]
  have h:=mul_le_mul_of_nonpos_left hD hA
  nlinarith [mul_nonneg (neg_nonneg.mpr hA) hB]
lemma Ln
  {al bt s:ℝ}
  (hA:0≤ al)
  (hB:0≤ bt) (hC:bt≤ 1)
  (hF:0≤ s) (hG:s≤ 1):
  2-al-bt-s+al*bt*s≤ 2:=by
 have hD:bt*s≤ 1:=mul_le_one₀ hC hF hG
 have hE:al*bt*s≤ al:=by
  rw [mul_assoc]
  exact mul_le_of_le_one_right hA hD
 linarith
def Dy
  (L X:ℕ) (al bt s:ℝ):ℝ:=
 (al+bt+s-3)*Ci X+
  (1-al-bt-s)*DF L X+
  2*Dw X
lemma Lo
  {L X:ℕ} {al bt s:ℝ}
  (hB:0≤ al)
  (hC:0≤ bt) (hD:bt≤ 1)
  (hG:0≤ s) (hH:s≤ 1)
  (p:A5 X):
  Au
    (BH (P:=A5 X)
     (Aa L al) (Ac L bt)
     (Ad L s)) p≤
   exp ((al+bt+s-3)/(p:ℝ)+
    (if (p:ℕ)<L then
     (1-al-bt-s)/(p:ℝ) else 0)+
    2/(p:ℝ)^2):=by
 by_cases hE:(p:ℕ)<L
 ·rw [Le p hE]
  simp only [if_pos hE]
  let t:ℝ:=
   (al+bt+s-3)/(p:ℝ)+
    (1-al-bt-s)/(p:ℝ)+
    2/(p:ℝ)^2
  have hF:
    1/(p:ℝ)^2≤ 2/(p:ℝ)^2:=by
   have hI:0≤ 1/(p:ℝ)^2:=by positivity
   calc
    1/(p:ℝ)^2≤
      1/(p:ℝ)^2+1/(p:ℝ)^2:=
     le_add_of_nonneg_right hI
    _=2/(p:ℝ)^2:=by ring
  calc
   1-2/(p:ℝ)+1/(p:ℝ)^2≤
     1-2/(p:ℝ)+2/(p:ℝ)^2:=by
    linarith
   _=1+t:=by
    dsimp [t]
    ring
   _≤ exp t:=by
    simpa [add_comm] using add_one_le_exp t
 ·have hA:L≤ (p:ℕ):=Nat.le_of_not_gt hE
  rw [Lf p hA]
  simp only [if_neg hE,add_zero]
  let c:ℝ:=
   2-al-bt-s+al*bt*s
  let t:ℝ:=
   (al+bt+s-3)/(p:ℝ)+
    2/(p:ℝ)^2
  have hc:c≤ 2:=by
   dsimp [c]
   exact Ln
    hB hC hD hG hH
  have hI:0≤ 1/(p:ℝ)^2:=by positivity
  have hF:
    c/(p:ℝ)^2≤ 2/(p:ℝ)^2:=by
   simpa [div_eq_mul_inv] using
    mul_le_mul_of_nonneg_right hc hI
  calc
   1+(al+bt+s-3)/(p:ℝ)+
     (2-al-bt-s+al*bt*s)/
      (p:ℝ)^2≤
    1+(al+bt+s-3)/(p:ℝ)+
     2/(p:ℝ)^2:=by
      dsimp [c] at hF
      linarith
   _=1+t:=by
    dsimp [t]
    ring
   _≤ exp t:=by
    simpa [add_comm] using add_one_le_exp t
lemma I7
  {al bt s:ℝ}
  (hA:0≤ al) (hB:al≤ 1)
  (hC:0≤ bt) (hD:bt≤ 1)
  (hG:0≤ s) (hH:s≤ 1)
  (L X:ℕ):
  (∏p:A5 X,
    Au
     (BH (P:=A5 X)
      (Aa L al) (Ac L bt)
      (Ad L s)) p)≤
   exp (Dy L X al bt s):=by
 let w:=BH (P:=A5 X)
  (Aa L al) (Ac L bt) (Ad L s)
 have hF:∀ p∈A5 X,p.Prime:=
  fun p hp↦(BI.mp hp).1
 have hE:∀ p∈A5 X,p≠2:=
  fun p hp↦(BI.mp hp).2.2
 have hI:∀ (p:A5 X) u,0≤ w p u:=by
  intro p u
  exact (GM
   (Aa L al p) (Ac L bt p)
   (Ad L s p)
   (Eg hA hB L p).1
   (Eg hA hB L p).2
   (Eh hC hD L p).1
   (Eh hC hD L p).2
   (Ei hG hH L p).1
   (Ei hG hH L p).2 u).1
 calc
  (∏p:A5 X,Au w p)≤
   ∏p:A5 X,
    exp ((al+bt+s-3)/(p:ℝ)+
     (if (p:ℕ)<L then
      (1-al-bt-s)/(p:ℝ) else 0)+
     2/(p:ℝ)^2):=by
   apply prod_le_prod
   ·intro p _
    exact I5 w hI p
   ·intro p _
    exact Lo
     hA hC hD hG hH p
  _=exp (∑p:A5 X,
    ((al+bt+s-3)/(p:ℝ)+
     (if (p:ℕ)<L then
      (1-al-bt-s)/(p:ℝ) else 0)+
     2/(p:ℝ)^2)):=by
   rw [exp_sum]
  _=exp (Dy L X al bt s):=by
   congr 1
   rw [show
    (∑p:A5 X,
     ((al+bt+s-3)/(p:ℝ)+
      (if (p:ℕ)<L then
       (1-al-bt-s)/(p:ℝ) else 0)+
      2/(p:ℝ)^2))=
     ∑p∈A5 X,
      ((al+bt+s-3)/(p:ℝ)+
       (if p<L then
        (1-al-bt-s)/(p:ℝ) else 0)+
       2/(p:ℝ)^2) by
    simpa using sum_coe_sort (A5 X)
     (fun p:ℕ↦
      ((al+bt+s-3)/(p:ℝ)+
       (if p<L then
        (1-al-bt-s)/(p:ℝ) else 0)+
       2/(p:ℝ)^2))]
   unfold Dy Ci DF
    Dw
   rw [sum_add_distrib,sum_add_distrib,←sum_filter]
   simp_rw [div_eq_mul_inv]
   rw [←mul_sum,←mul_sum,←mul_sum]
   ring_nf
lemma Lp
  {L X:ℕ} {al bt s:ℝ}
  (hL:2≤ L) (hA:L≤ X):
  Dy L X al bt s≤
   (al+bt+s-3)*pSum X+
    (1-al-bt-s)*pSum L+
    3+|1-al-bt-s|/(L:ℝ):=by
 have hX:2≤ X:=hL.trans hA
 have hB:=Ej hX
 have hE:=
  I4 hL hA
 have hD:=Lg
  (L:=L) (X:=X)
 rw [Ej hL] at hD
 have hC:=Lm
  hE hD (show 0≤ 1/(L:ℝ) by positivity)
  (c:=1-al-bt-s)
 have hF:=Fi X
 unfold Dy
 rw [hB]
 ring_nf at hC ⊢
 nlinarith
lemma Lq
  {L X:ℕ} {al bt s:ℝ}
  (hB:0≤ al) (hC:al≤ 1)
  (hD:0≤ bt) (hE:bt≤ 1)
  (hF:0≤ s) (hG:s≤ 1)
  (hL:2≤ L) (hA:L≤ X):
  (∏p:A5 X,
    Au
     (BH (P:=A5 X)
      (Aa L al) (Ac L bt)
      (Ad L s)) p)≤
   exp ((al+bt+s-3)*pSum X+
    (1-al-bt-s)*pSum L+
    3+|1-al-bt-s|/(L:ℝ)):=by
 exact (I7
  hB hC hD hE hF hG L X).trans
   (exp_le_exp.mpr (Lp hL hA))
def DH
  (L X:ℕ) (al bt s:ℝ):ℝ:=
 (al+bt+s-3)*Cj X+
  |al+bt+s-3| *Ck X+
  (1-al-bt-s)*Cj L+
  |1-al-bt-s| *Ck L+
  3+|1-al-bt-s|/(L:ℝ)
lemma Lr
  {L X:ℕ} {al bt s:ℝ}
  (hD:0≤ al) (hE:al≤ 1)
  (hF:0≤ bt) (hG:bt≤ 1)
  (hH:0≤ s) (hI:s≤ 1)
  (hL:2≤ L) (hA:L≤ X):
  (∏p:A5 X,
    Au
     (BH (P:=A5 X)
      (Aa L al) (Ac L bt)
      (Ad L s)) p)≤
   exp (DH L X al bt s):=by
 have hX:2≤ X:=hL.trans hA
 have hC:=Ek hX
  (al+bt+s-3)
 have hB:=Ek hL
  (1-al-bt-s)
 refine (Lq
  hD hE hF hG hH hI hL hA).trans ?_
 apply exp_le_exp.mpr
 unfold DH
 linarith
end
end E3.A3

-- ThreeFormWeightBridge
namespace E3.A3
open Finset
open scoped ArithmeticFunction.Omega BigOperators
section
lemma Ls (z:ℕ):
  A5 z=CH 3 z:=by
 ext p
 simp only [BI,FB]
 constructor
 ·rintro ⟨hp,hD,hA⟩
  have hC:=hp.two_le
  exact ⟨by omega,hD,hp⟩
 ·rintro ⟨hB,hD,hp⟩
  exact ⟨hp,hD,by omega⟩
lemma Lt
  {L z u v:ℕ}
  (hu:B6 L u) (hG:B6 L (u+v)):
  BZ (A5 z)
    (Am L) (An L) (Ap L) u v=
   BZ (A5 z)
    (fun _↦(1/2:ℝ)) (fun _↦(1/2:ℝ))
    (fun _↦(1/4:ℝ)) u v:=by
 unfold BZ
 apply prod_congr rfl
 intro p hp
 have hB:=BI.mp hp
 have hA:2<p:=by
  have hD:=hB.1.two_le
  omega
 by_cases hC:p<L
 ·have hF:¬p∣u:=hu p hB.1 hA hC
  have hE:¬p∣u+v:=hG p hB.1 hA hC
  simp [Am,An,Ap,hC,hF,hE]
 ·simp [Am,An,Ap,hC]
lemma Lu
  {L z u v:ℕ}
  (hE:u≠0) (hF:v≠0) (hD:u+v≠0)
  (hu:B6 L u) (hC:B6 L (u+v)):
  (1/2:ℝ)^ArithmeticFunction.cardFactors u*
    (1/2:ℝ)^ArithmeticFunction.cardFactors v*
    (1/4:ℝ)^ArithmeticFunction.cardFactors (u+v)≤
   BZ (A5 z)
    (Am L) (An L) (Ap L) u v:=by
 have hU:=
  F7
   (by norm_num:(0:ℝ)≤ 1/2)
   (by norm_num:(1/2:ℝ)≤ 1) 3 z u
 have hV:=
  F7
   (by norm_num:(0:ℝ)≤ 1/2)
   (by norm_num:(1/2:ℝ)≤ 1) 3 z v
 have hA:=
  F7
   (by norm_num:(0:ℝ)≤ 1/4)
   (by norm_num:(1/4:ℝ)≤ 1) 3 z (u+v)
 have hB:=
  LX
   (L:=3) (X:=z) hE hF hD
   (qU:=(1/2:ℝ)) (qV:=(1/2:ℝ))
   (qSum:=(1/4:ℝ))
   (by norm_num) (by norm_num) (by norm_num)
   (by norm_num) (by norm_num) (by norm_num)
 calc
  (1/2:ℝ)^ArithmeticFunction.cardFactors u*
     (1/2:ℝ)^ArithmeticFunction.cardFactors v*
     (1/4:ℝ)^ArithmeticFunction.cardFactors (u+v)
    ≤ (1/2:ℝ)^A2 3 z u*
     (1/2:ℝ)^A2 3 z v*
     (1/4:ℝ)^A2 3 z (u+v):=by
   exact mul_le_mul
    (mul_le_mul hU hV (by positivity) (by positivity))
    hA (by positivity) (by positivity)
  _≤ BZ (CH 3 z)
     (fun _↦(1/2:ℝ)) (fun _↦(1/2:ℝ))
     (fun _↦(1/4:ℝ)) u v:=
   hB
  _=BZ (A5 z)
     (fun _↦(1/2:ℝ)) (fun _↦(1/2:ℝ))
     (fun _↦(1/4:ℝ)) u v:=by
   rw [Ls]
  _=BZ (A5 z)
     (Am L) (An L) (Ap L) u v:=
   (Lt hu hC).symm
lemma Lv
  {L z:ℕ} (hL:3≤ L):
  CH L z⊆A5 z:=by
 intro p hp
 have hA:=FB.mp hp
 exact BI.mpr
  ⟨hA.2.2,hA.2.1,by omega⟩
lemma Lw
  {L z u w:ℕ} {al bt s:ℝ}
  (hL:3≤ L)
  (hu:Rough L u) (hB:Rough L (2*u+w)):
  Ba (A5 z)
    (Aa L al) (Ac L bt)
    (Ad L s) u w=
   Ba (CH L z)
    (fun _↦al) (fun _↦bt) (fun _↦s) u w:=by
 let f:ℕ→ℝ:=fun p↦
  (if p∣u then Aa L al p else 1)*
   (if p∣w then Ac L bt p else 1)*
   (if p∣2*u+w then Ad L s p else 1)
 let g:ℕ→ℝ:=fun p↦
  (if p∣u then al else 1)*
   (if p∣w then bt else 1)*
   (if p∣2*u+w then s else 1)
 have hK:
   CH L z⊆A5 z:=
  Lv hL
 have hA:
   ∀ p∈A5 z,p∉CH L z→f p=1:=by
  intro p hH hG
  have hE:=BI.mp hH
  have hF:p<L:=by
   by_contra hC
   exact hG (FB.mpr
    ⟨Nat.le_of_not_gt hC,hE.2.1,hE.1⟩)
  have hJ:¬p∣u:=hu p hE.1 hF
  have hI:¬p∣2*u+w:=hB p hE.1 hF
  simp [f,Aa,Ac,Ad,hF,hJ,hI]
 have hD:
   ∀ p∈CH L z,f p=g p:=by
  intro p hp
  have hF:=(FB.mp hp).1
  simp [f,g,Aa,Ac,Ad,
   Nat.not_lt_of_ge hF]
 unfold Ba
 change (∏p∈A5 z,f p)=
  ∏p∈CH L z,g p
 rw [←prod_subset hK hA]
 exact prod_congr rfl hD
lemma Lx
  {L z u w:ℕ} {al bt s:ℝ}
  (hL:3≤ L)
  (hJ:u≠0) (hK:w≠0) (hG:2*u+w≠0)
  (hu:Rough L u) (hF:Rough L (2*u+w))
  (hA:0≤ al) (hB:al≤ 1)
  (hC:0≤ bt) (hD:bt≤ 1)
  (hH:0≤ s) (hI:s≤ 1):
  al^A2 L z u*
    bt^A2 L z w*
    s^A2 L z (2*u+w)≤
   Ba (A5 z)
    (Aa L al) (Ac L bt)
    (Ad L s) u w:=by
 have hE:=
  Lb
   (L:=L) (X:=z) hJ hK hG
   hA hB hC hD hH hI
 calc
  al^A2 L z u*
     bt^A2 L z w*
     s^A2 L z (2*u+w)≤
    Ba (CH L z)
     (fun _↦al) (fun _↦bt) (fun _↦s) u w:=
   hE
  _=Ba (A5 z)
     (Aa L al) (Ac L bt)
     (Ad L s) u w:=
   (Lw hL hu hF).symm
end
end E3.A3

-- SourceOuterWeight
namespace E3.A3
open Finset
open scoped ArithmeticFunction.Omega
section
lemma Ly
  {u v:ℕ}
  (hC:
   ArithmeticFunction.cardFactors v≤
    ArithmeticFunction.cardFactors u):
  (1/4:ℝ)^ArithmeticFunction.cardFactors u≤
   (1/2:ℝ)^ArithmeticFunction.cardFactors u*
    (1/2:ℝ)^ArithmeticFunction.cardFactors v:=by
 have hA:
   ArithmeticFunction.cardFactors u+
     ArithmeticFunction.cardFactors v≤
    2*ArithmeticFunction.cardFactors u:=by
  omega
 have hB:=
  pow_le_pow_of_le_one
   (by norm_num:(0:ℝ)≤ 1/2)
   (by norm_num:(1/2:ℝ)≤ 1)
   hA
 calc
  (1/4:ℝ)^ArithmeticFunction.cardFactors u=
    (1/2:ℝ)^
     (2*ArithmeticFunction.cardFactors u):=by
   rw [show (1/4:ℝ)=(1/2:ℝ)^2 by norm_num,
    pow_mul]
  _≤ (1/2:ℝ)^
     (ArithmeticFunction.cardFactors u+
      ArithmeticFunction.cardFactors v):=
   hB
  _=(1/2:ℝ)^ArithmeticFunction.cardFactors u*
     (1/2:ℝ)^ArithmeticFunction.cardFactors v:=by
   rw [pow_add]
lemma Lz
  {L N:ℕ} {A K:ℝ} {q:Bz} (z:ℕ)
  (hq:q∈BG L N A K):
  (1/4:ℝ)^ArithmeticFunction.cardFactors (AA q)*
    (1/4:ℝ)^
     ArithmeticFunction.cardFactors (AA q+AH q)≤
   BZ (A5 z)
    (Am L) (An L) (Ap L)
    (AA q) (AH q):=by
 have hD:=hq
 rw [BG,mem_filter] at hD
 rcases hD with
  ⟨hC,_hcop,_hv3u,hE,_hpair,_hexact,_hLsum,
   _hbLower,_hbUpper,hB,hA,_hoddD,
   _hrough,_hregular⟩
 rcases mem_product.mp hC with ⟨hK,_hdBox⟩
 rcases mem_product.mp hK with ⟨hJ,hM⟩
 have hI:AA q≠0:=
  Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hJ).1
 have hL:AH q≠0:=
  Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hM).1
 have hG:AA q+AH q≠0:=by omega
 have hF:=Ly hE
 have hH:=
  Lu
   hI hL hG hB hA (z:=z)
 calc
  (1/4:ℝ)^ArithmeticFunction.cardFactors (AA q)*
     (1/4:ℝ)^
      ArithmeticFunction.cardFactors (AA q+AH q)
    ≤ ((1/2:ℝ)^
       ArithmeticFunction.cardFactors (AA q)*
      (1/2:ℝ)^
       ArithmeticFunction.cardFactors (AH q))*
      (1/4:ℝ)^
       ArithmeticFunction.cardFactors
        (AA q+AH q):=by
   gcongr
  _≤ BZ (A5 z)
     (Am L) (An L) (Ap L)
     (AA q) (AH q):=hH
end
end E3.A3

-- WeightedMangoldt
namespace E3.A3
open Finset Real
open scoped ArithmeticFunction
def Bb
  (w:ℕ→ℝ) (n:ℕ):ℝ:=
 (if n.Prime then 0 else
  AY w n*ArithmeticFunction.vonMangoldt n)/n
def Fk
  (w:ℕ→ℝ) (pk:Nat.Primes×ℕ):ℝ:=
 Bb w (pk.1^(pk.2+2))
def Dz
  (w:ℕ→ℝ) (pk:Nat.Primes×ℕ):ℝ:=
 Bb w (pk.1^(pk.2+1))
lemma Fl
  {w:ℕ→ℝ} (hA:∀ p,0≤ w p) (n:ℕ):
  0≤ Bb w n:=by
 unfold Bb
 split_ifs
 ·positivity
 ·exact div_nonneg
   (mul_nonneg (G9 hA n)
    ArithmeticFunction.vonMangoldt_nonneg)
   (Nat.cast_nonneg n)
lemma M0
  {w:ℕ→ℝ} (hE:∀ p,0≤ w p)
  (hw:∀ p,w p≤ 5/2) (hF:w 2≤ 1)
  (p:Nat.Primes):
  0≤ w p/(p:ℝ)∧w p/(p:ℝ)≤ 5/6:=by
 have hD:(0:ℝ)<p:=by
  exact_mod_cast p.prop.pos
 refine ⟨div_nonneg (hE p) hD.le,?_⟩
 by_cases hA:(p:ℕ)=2
 ·rw [hA]
  norm_num
  linarith
 ·have hB:3≤ (p:ℕ):=by
   have:=p.prop.two_le
   omega
  have hC:(3:ℝ)≤ p:=by exact_mod_cast hB
  apply (div_le_div_iff₀ hD (by norm_num:(0:ℝ)<6)).2
  nlinarith [hw p]
def E0
  (pk:Nat.Primes×ℕ):ℝ:=
 (25/4)*
  (log (pk.1:ℝ)/(pk.1:ℝ)^2)*
   (5/6:ℝ)^pk.2
lemma M1
  {w:ℕ→ℝ} (hE:∀ p,0≤ w p)
  (hw:∀ p,w p≤ 5/2) (hG:w 2≤ 1)
  (pk:Nat.Primes×ℕ):
  Fk w pk≤ E0 pk:=by
 rcases pk with ⟨p,k⟩
 have hB:(0:ℝ)<p:=by exact_mod_cast p.prop.pos
 have hA:0≤ log (p:ℝ):=
  log_nonneg (by exact_mod_cast p.prop.one_le)
 have hC:=M0 hE hw hG p
 have hH:w p≤ 5/2:=hw p
 have hF:0≤ w p:=hE p
 have hD:
   w p/(p:ℝ)≤ (5/2:ℝ)/p:=
  div_le_div_of_nonneg_right hH hB.le
 change Bb w (p^(k+2))≤ _
 calc
  Bb w (p^(k+2))=
    log (p:ℝ)*(w p/(p:ℝ))^(k+2):=by
   simp only [Bb,
    Nat.Prime.not_prime_pow (by omega:2≤ k+2),
    ↓reduceIte,GA p.prop,
    ArithmeticFunction.vonMangoldt_apply_pow (by omega:k+2≠0),
    ArithmeticFunction.vonMangoldt_apply_prime p.prop,Nat.cast_pow,
    div_pow]
   ring
  _=log (p:ℝ)*
    ((w p/(p:ℝ))^k*(w p/(p:ℝ))^2):=by
   rw [pow_add]
  _≤ log (p:ℝ)*
    ((5/6:ℝ)^k*(((5/2:ℝ)/p)^2)):=by
   apply mul_le_mul_of_nonneg_left _ hA
   exact mul_le_mul
    (pow_le_pow_left₀ hC.1 hC.2 k)
    (pow_le_pow_left₀ hC.1 hD 2)
    (pow_nonneg hC.1 2)
    (pow_nonneg (by norm_num:(0:ℝ)≤ 5/6) k)
  _=E0 (p,k):=by
   unfold E0
   field_simp
   ring
lemma M2
  (pk:Nat.Primes×ℕ):
  0≤ E0 pk:=by
 unfold E0
 positivity [log_nonneg (by
  exact_mod_cast pk.1.prop.one_le:
   (1:ℝ)≤ (pk.1:ℝ))]
lemma M3:
  Summable (fun p:Nat.Primes↦log (p:ℝ)/(p:ℝ)^2):=by
 have hB:
   Summable (fun p:Nat.Primes↦
    (p:ℝ)^(-3/2:ℝ)):=
  Nat.Primes.summable_rpow.mpr (by norm_num)
 apply Summable.of_nonneg_of_le
  (fun (p:Nat.Primes)↦div_nonneg
   (log_nonneg (by
    exact_mod_cast p.prop.one_le:
     (1:ℝ)≤ (p:ℝ)))
   (sq_nonneg (p:ℝ)))
  (fun (p:Nat.Primes)↦?_)
  (hB.mul_left 2)
 have hA:(0:ℝ)<p:=by exact_mod_cast p.prop.pos
 calc
  log (p:ℝ)/(p:ℝ)^2=
    log (p:ℝ)*(p:ℝ)⁻¹^2:=by
   field_simp
  _≤ ((p:ℝ)^(1/2:ℝ)/(1/2))*
    (p:ℝ)⁻¹^2:=by
   gcongr
   exact Real.log_le_rpow_div hA.le (by norm_num)
  _=2*(p:ℝ)^(-3/2:ℝ):=by
   rw [div_eq_mul_inv,←Real.rpow_natCast,
    Real.inv_rpow hA.le,←Real.rpow_neg hA.le]
   rw [show (1/2:ℝ)⁻¹=2 by norm_num]
   ring_nf
   rw [←Real.rpow_add hA]
   norm_num
lemma M4:
  Summable E0:=by
 have hk:
   Summable (fun k:ℕ↦(5/6:ℝ)^k):=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)
 rw [summable_prod_of_nonneg M2]
 refine ⟨?_,?_⟩
 ·intro p
  exact hk.mul_left
   ((25/4)*(log (p:ℝ)/(p:ℝ)^2))
 ·have hp:=M3
  have hB:
    ∑' k:ℕ,(5/6:ℝ)^k=6:=by
   rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
   norm_num
  have hA:
    (fun p:Nat.Primes↦
     ∑' k:ℕ,E0 (p,k))=
    fun p:Nat.Primes↦
     (75/2:ℝ)*(log (p:ℝ)/(p:ℝ)^2):=by
   funext p
   simp only [E0,tsum_mul_left,hB]
   ring
  rw [hA]
  exact hp.mul_left (75/2:ℝ)
lemma M5
  {w:ℕ→ℝ} (hA:∀ p,0≤ w p)
  (hw:∀ p,w p≤ 5/2) (hB:w 2≤ 1):
  Summable (Fk w):=
 M4.of_nonneg_of_le
  (fun _pk↦Fl hA _)
  (M1 hA hw hB)
lemma GO
  {w:ℕ→ℝ} (hD:∀ p,0≤ w p)
  (hw:∀ p,w p≤ 5/2) (hE:w 2≤ 1):
  Summable (Bb w):=by
 have hB (p:Nat.Primes):
   Bb w p=0:=by
  simp [Bb,p.prop]
 refine (summable_subtype_iff_indicator
  (s:={n:ℕ | IsPrimePow n}).mp ?_).congr
   fun n↦Set.indicator_apply_eq_self.mpr
    fun (hn:¬ IsPrimePow n)↦?_
 swap
 ·simp [Bb,
   ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]
 have hA:
   Bb w ∘
     Subtype.val (p:=fun n:ℕ↦n∈{n | IsPrimePow n})=
    Dz w ∘ ⇑Nat.Primes.prodNatEquiv.symm:=by
  refine (Equiv.eq_comp_symm Nat.Primes.prodNatEquiv
   (Bb w ∘ Subtype.val)
   (Dz w)).mpr ?_
  ext n
  simp only [Function.comp_apply,Dz]
  congr
 rw [hA]
 refine (Nat.Primes.prodNatEquiv.symm.summable_iff
  (f:=Dz w)).mpr ?_
 have hF (p:Nat.Primes):
   Dz w (p,0)=0:=by
  simpa [Dz] using hB p
 have hC:
   Fk w=
    Dz w ∘
     (Prod.map _root_.id (·+1)):=by
  ext pk
  simp [Fk,Dz]
 refine (Function.Injective.summable_iff ?_ fun u hu↦?_).mp<|
  hC ▸ M5 hD hw hE
 ·exact Function.Injective.prodMap
   (fun ⦃a₁ a₂⦄ h↦h) (add_left_injective 1)
 ·simp only [Set.range_prodMap,Set.range_id,Set.mem_prod,
   Set.mem_univ,Set.mem_range,Nat.exists_add_one_eq,
   true_and,not_lt,nonpos_iff_eq_zero] at hu
  rw [←hF u.1,←hu]
def D1
  (w:ℕ→ℝ):ℝ:=
 ∑' n:ℕ,Bb w n
lemma M6
  {w:ℕ→ℝ} (hA:∀ p,0≤ w p):
  0≤ D1 w:=by
 unfold D1
 exact tsum_nonneg fun n↦
  Fl hA n
lemma M7
  {w:ℕ→ℝ} (hA:∀ p,0≤ w p)
  (hw:∀ p,w p≤ 5/2) (hB:w 2≤ 1)
  (s:Finset ℕ):
  (∑n∈s,Bb w n)≤
   D1 w:=by
 exact (GO hA hw hB).sum_le_tsum
  s (fun n _↦Fl hA n)
lemma M8
  {w:ℕ→ℝ} (hw:∀ p,w p≤ 5/2) (X:ℕ):
  (∑d∈(Icc 1 X).filter Nat.Prime,
   AY w d*ArithmeticFunction.vonMangoldt d)≤
    (5/2)*(log 4+4)*X:=by
 calc
  (∑d∈(Icc 1 X).filter Nat.Prime,
    AY w d*ArithmeticFunction.vonMangoldt d)≤
    ∑d∈(Icc 1 X).filter Nat.Prime,
     (5/2)*ArithmeticFunction.vonMangoldt d:=by
   apply sum_le_sum
   intro d hd
   have hA:d.Prime:=(mem_filter.mp hd).2
   rw [Jj hA]
   exact mul_le_mul_of_nonneg_right (hw d)
    ArithmeticFunction.vonMangoldt_nonneg
  _≤ ∑d∈Icc 1 X,
     (5/2)*ArithmeticFunction.vonMangoldt d:=by
   apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
   intro d _ _
   exact mul_nonneg (by norm_num)
    (@ArithmeticFunction.vonMangoldt_nonneg d)
  _=(5/2)*Chebyshev.psi X:=by
   rw [←mul_sum]
   congr 1
   simp [Chebyshev.psi,←Icc_succ_left_eq_Ioc]
  _≤ (5/2)*((log 4+4)*X):=by
   gcongr
   exact Chebyshev.psi_le_const_mul_self (by positivity)
  _=(5/2)*(log 4+4)*X:=by ring
lemma M9
  {w:ℕ→ℝ} (hE:∀ p,0≤ w p)
  (hw:∀ p,w p≤ 5/2) (hF:w 2≤ 1)
  (X:ℕ):
  (∑d∈(Icc 1 X).filter (fun d↦¬d.Prime),
   AY w d*ArithmeticFunction.vonMangoldt d)≤
    D1 w*X:=by
 calc
  (∑d∈(Icc 1 X).filter (fun d↦¬d.Prime),
    AY w d*ArithmeticFunction.vonMangoldt d)≤
    ∑d∈(Icc 1 X).filter (fun d↦¬d.Prime),
     X*Bb w d:=by
   apply sum_le_sum
   intro d hd
   have hA:=(mem_filter.mp hd).1
   have hB:=(mem_filter.mp hd).2
   have hC:(0:ℝ)<d:=by
    exact_mod_cast (mem_Icc.mp hA).1
   have hD:
     AY w d*ArithmeticFunction.vonMangoldt d=
      d*Bb w d:=by
    rw [Bb,if_neg hB]
    field_simp
   rw [hD]
   exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (mem_Icc.mp hA).2)
    (Fl hE d)
  _=X*∑d∈(Icc 1 X).filter (fun d↦¬d.Prime),
     Bb w d:=by
   rw [mul_sum]
  _≤ X*D1 w:=by
   exact mul_le_mul_of_nonneg_left
    (M7
     hE hw hF _) (Nat.cast_nonneg X)
  _=D1 w*X:=by ring
def Dd
  (w:ℕ→ℝ):ℝ:=
 (5/2)*(log 4+4)+D1 w
lemma MA
  {w:ℕ→ℝ} (hA:∀ p,0≤ w p):
  0≤ Dd w:=by
 unfold Dd
 positivity [M6 hA]
lemma MB
  {w:ℕ→ℝ} (hA:∀ p,0≤ w p)
  (hw:∀ p,w p≤ 5/2) (hB:w 2≤ 1)
  (X:ℕ):
  (∑d∈Icc 1 X,
   AY w d*ArithmeticFunction.vonMangoldt d)≤
    Dd w*X:=by
 rw [←sum_filter_add_sum_filter_not (Icc 1 X)
  Nat.Prime (fun d↦
   AY w d*ArithmeticFunction.vonMangoldt d)]
 calc
  (∑d∈(Icc 1 X).filter Nat.Prime,
    AY w d*ArithmeticFunction.vonMangoldt d)+
   ∑d∈(Icc 1 X).filter (fun d↦¬d.Prime),
    AY w d*ArithmeticFunction.vonMangoldt d≤
    ((5/2)*(log 4+4))*X+
     D1 w*X:=
   add_le_add (M8 hw X)
    (M9 hA hw hB X)
  _=Dd w*X:=by
   unfold Dd
   ring
end E3.A3

-- ResidualMean
namespace E3.A3
open Finset Real
def D2
  (w:ℕ→ℝ) (Y:ℕ):ℝ:=
 Y.factorial.factorization.prod (fun p e↦
  ∑k∈range (e+1),(w p/p)^k)
lemma MC (Y:ℕ):
  Y.factorial.primeFactors=Nat.primesLE Y:=by
 ext p
 rw [Nat.mem_primeFactors,Nat.mem_primesLE]
 constructor
 ·rintro ⟨hp,hB,_⟩
  exact ⟨hp.dvd_factorial.mp hB,hp⟩
 ·rintro ⟨hA,hp⟩
  exact ⟨hp,hp.dvd_factorial.mpr hA,Nat.factorial_ne_zero Y⟩
def Ce
  (w:ℕ→ℝ) (Y:ℕ):ℝ:=
 ∑p∈(Nat.primesLE Y).erase 2,w p/p
private lemma MD
  {w:ℕ→ℝ} (hD:0≤ w 2) (hE:w 2≤ 1)
  (e:ℕ):
  (∑k∈range (e+1),(w 2/(2:ℝ))^k)≤ 2:=by
 have hB:0≤ w 2/(2:ℝ):=by positivity
 have hC:w 2/(2:ℝ)<1:=by linarith
 calc
  (∑k∈range (e+1),(w 2/(2:ℝ))^k)
    ≤ (1-w 2/(2:ℝ))⁻¹:=
   Fa hB hC (e+1)
  _≤ 2:=by
   have hA:(1/2:ℝ)≤ 1-w 2/2:=by linarith
   calc
    (1-w 2/2)⁻¹≤ (1/2:ℝ)⁻¹:=
     inv_anti₀ (by norm_num) hA
    _=2:=by norm_num
private lemma I8
  {w:ℕ→ℝ} (hD:∀ p,0≤ w p)
  (hw:∀ p,w p≤ 5/2)
  {p e:ℕ} (hp:p.Prime) (hA:p≠2):
  (∑k∈range (e+1),(w p/p)^k)≤
   exp (w p/p+38/(p:ℝ)^2):=by
 have hC:3≤ p:=by
  have hB:=hp.two_le
  omega
 calc
  (∑k∈range (e+1),(w p/p)^k)
    ≤ 1+w p/p+38/(p:ℝ)^2:=
   Kn
    (hD p) (hw p) (by exact_mod_cast hC) (e+1)
  _≤ exp (w p/p+38/(p:ℝ)^2):=by
   linarith [add_one_le_exp (w p/p+38/(p:ℝ)^2)]
lemma GP
  {w:ℕ→ℝ} (hJ:∀ p,0≤ w p)
  (hw:∀ p,w p≤ 5/2) (hK:w 2≤ 1)
  (Y:ℕ):
  D2 w Y≤
   2*exp (Ce w Y+38):=by
 classical
 let s:=(Nat.primesLE Y).erase 2
 have hG:∀ p∈s,p.Prime:=by
  intro p hp
  exact Nat.prime_of_mem_primesLE (mem_of_mem_erase hp)
 have hH:
   (∑p∈s,1/(p:ℝ)^2)≤ 1:=by
  simpa [one_div] using HV s hG
 have hF:
   (∏p∈s,exp (w p/p+38/(p:ℝ)^2))≤
    exp (Ce w Y+38):=by
  rw [←exp_sum]
  apply exp_le_exp.mpr
  have hI:
    (∑p∈s,(w p/p+38/(p:ℝ)^2))=
     (∑p∈s,w p/p)+
      38*(∑p∈s,1/(p:ℝ)^2):=by
   rw [sum_add_distrib,mul_sum]
   congr 1
   apply sum_congr rfl
   intro p _
   ring
  rw [hI]
  change
   (∑p∈s,w p/p)+
     38*(∑p∈s,1/(p:ℝ)^2)≤
    Ce w Y+38
  unfold Ce
  change
   (∑p∈s,w p/p)+
     38*(∑p∈s,1/(p:ℝ)^2)≤
    (∑p∈s,w p/p)+38
  have hA:
    38*(∑p∈s,1/(p:ℝ)^2)≤ 38:=
   mul_le_of_le_one_right (by norm_num:(0:ℝ)≤ 38) hH
  linarith
 unfold D2
 change
  (∏p∈Y.factorial.primeFactors,
   ∑k∈range (Y.factorial.factorization p+1),
    (w p/p)^k)≤ _
 rw [MC]
 by_cases h2:2∈Nat.primesLE Y
 ·rw [←mul_prod_erase _ _ h2]
  have hC:
    0≤ ∏p∈s,
      ∑k∈range (Y.factorial.factorization p+1),
       (w p/p)^k:=by
   apply prod_nonneg
   intro p hp
   exact sum_nonneg fun k _↦
    pow_nonneg (div_nonneg (hJ p) (by positivity)) k
  have hD:
    (∏p∈s,
      ∑k∈range (Y.factorial.factorization p+1),
       (w p/p)^k)≤
     ∏p∈s,exp (w p/p+38/(p:ℝ)^2):=by
   apply prod_le_prod
   ·intro p hp
    exact sum_nonneg fun k _↦
     pow_nonneg (div_nonneg (hJ p) (by positivity)) k
   ·intro p hp
    exact I8 hJ hw
     (hG p hp) (ne_of_mem_erase hp)
  calc
   (∑k∈range (Y.factorial.factorization 2+1),
     (w 2/(2:ℝ))^k)*
     (∏p∈s,
      ∑k∈range (Y.factorial.factorization p+1),
       (w p/p)^k)
     ≤ 2*(∏p∈s,
       ∑k∈range (Y.factorial.factorization p+1),
        (w p/p)^k):=
      mul_le_mul_of_nonneg_right
       (MD (hJ 2) hK _) hC
   _≤ 2*(∏p∈s,
       exp (w p/p+38/(p:ℝ)^2)):=
      mul_le_mul_of_nonneg_left hD (by norm_num)
   _≤ 2*exp (Ce w Y+38):=by
    gcongr
 ·have hE:s=Nat.primesLE Y:=by
   simp [s,h2]
  rw [show Nat.primesLE Y=s by exact hE.symm]
  calc
   (∏p∈s,
     ∑k∈range (Y.factorial.factorization p+1),
      (w p/p)^k)
     ≤ ∏p∈s,
       exp (w p/p+38/(p:ℝ)^2):=by
      apply prod_le_prod
      ·intro p hp
       exact sum_nonneg fun k _↦
        pow_nonneg (div_nonneg (hJ p) (by positivity)) k
      ·intro p hp
       exact I8 hJ hw
        (hG p hp) (ne_of_mem_erase hp)
   _≤ 2*exp (Ce w Y+38):=by
    have hB:
      0≤ exp (Ce w Y+38):=
     (exp_pos _).le
    exact hF.trans (by linarith)
def C1
  (L X:ℕ) (q:ℝ) (Y:ℕ):ℝ:=
 q*Dt (L-1) (min X Y)+
  Dt (min X Y) Y
lemma I9
  {L X Y:ℕ} {q:ℝ}
  (hL:3≤ L) (hD:L≤ X) (hE:L≤ Y):
  Ce (Al L X q) Y=
   C1 L X q Y:=by
 classical
 let T:=min X Y
 let s:=(Nat.primesLE Y).erase 2
 let A:=Nat.primesLE T \ Nat.primesLE (L-1)
 let B:=Nat.primesLE Y \ Nat.primesLE T
 have hH:T≤ Y:=min_le_right _ _
 have hG:T≤ X:=min_le_left _ _
 have hC:L≤ T:=le_min hD hE
 have hF:2≤ L-1:=by omega
 have hA:A⊆s:=by
  intro p hp
  have hV:p∈Nat.primesLE T:=(mem_sdiff.mp hp).1
  have hU:=Nat.prime_of_mem_primesLE hV
  have hZ:p∈Nat.primesLE Y:=
   (Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_mem_primesLE hV).trans hH,hU⟩)
  have hK:p≠2:=by
   intro hR
   subst p
   exact (mem_sdiff.mp hp).2
    (Nat.mem_primesLE.mpr ⟨hF,Nat.prime_two⟩)
  exact mem_erase.mpr ⟨hK,hZ⟩
 have hB:B⊆s:=by
  intro p hp
  have hZ:p∈Nat.primesLE Y:=(mem_sdiff.mp hp).1
  have hU:=Nat.prime_of_mem_primesLE hZ
  have hX:p∉Nat.primesLE T:=(mem_sdiff.mp hp).2
  have hW:T<p:=by
   rw [Nat.mem_primesLE] at hX
   simp only [hU,and_true,not_le] at hX
   exact hX
  have hK:p≠2:=by
   intro hR
   subst p
   omega
  exact mem_erase.mpr ⟨hK,hZ⟩
 have hc:s.filter (fun p↦p∈A)=A:=by
  ext p
  simp only [mem_filter]
  constructor
  ·exact And.right
  ·intro hp
   exact ⟨hA hp,hp⟩
 have hd:s.filter (fun p↦p∈B)=B:=by
  ext p
  simp only [mem_filter]
  constructor
  ·exact And.right
  ·intro hp
   exact ⟨hB hp,hp⟩
 have hb (p:ℕ) (hp:p∈s):
   Al L X q p/p=
    (if p∈A then q/p else 0)+
     (if p∈B then 1/(p:ℝ) else 0):=by
  have ha:p∈Nat.primesLE Y:=mem_of_mem_erase hp
  have hZ:p≤ Y:=Nat.le_of_mem_primesLE ha
  have hU:=Nat.prime_of_mem_primesLE ha
  have hO:p≠2:=ne_of_mem_erase hp
  have hN:2<p:=by
   have hM:=hU.two_le
   omega
  have hP:p∈A↔L≤ p∧p≤ T:=by
   simp only [A,mem_sdiff,Nat.mem_primesLE,hU,and_true]
   omega
  have hQ:p∈B↔T<p∧p≤ Y:=by
   simp only [B,mem_sdiff,Nat.mem_primesLE,hU,and_true]
   omega
  simp only [hP,hQ]
  by_cases hS:L≤ p
  ·by_cases hV:p≤ T
   ·have hY:p≤ X:=hV.trans hG
    simp [Al,hS,hY,hV,
     not_lt_of_ge hS]
   ·have hI:T<p:=Nat.lt_of_not_ge hV
    have hJ:X<p:=by
     by_contra h
     have hY:p≤ X:=Nat.le_of_not_gt h
     exact hV (le_min hY hZ)
    simp [Al,hS,hI,hV,hZ,
     Nat.not_le.mpr hJ,not_lt_of_ge hS]
  ·have hT:p<L:=Nat.lt_of_not_ge hS
   have hV:p≤ T:=(Nat.le_of_lt hT).trans hC
   simp [Al,hN,hT,hS,hV,
    not_lt_of_ge hV]
 unfold Ce C1 Dt
 change
  (∑p∈s,Al L X q p/p)=
   q*(∑p∈A,1/(p:ℝ))+
    ∑p∈B,1/(p:ℝ)
 calc
  (∑p∈s,Al L X q p/p)=
    ∑p∈s,
     ((if p∈A then q/p else 0)+
      (if p∈B then 1/(p:ℝ) else 0)):=
   sum_congr rfl hb
  _=(∑p∈A,q/p)+
    ∑p∈B,1/(p:ℝ):=by
   rw [sum_add_distrib,Finset.sum_ite,Finset.sum_ite,
    sum_const_zero,sum_const_zero,add_zero,add_zero,hc,hd]
  _=q*(∑p∈A,1/(p:ℝ))+
    ∑p∈B,1/(p:ℝ):=by
   rw [mul_sum]
   congr 1
   ·apply sum_congr rfl
    intro p _
    ring
lemma ME
  {L X Y:ℕ} {q:ℝ}
  (hL:3≤ L) (hA:L≤ X) (hB:L≤ Y)
  (hC:0≤ q) (hD:q≤ 1):
  D2 (Al L X q) Y≤
   2*exp (C1 L X q Y+38):=by
 have hE:
   ∀ p,0≤ Al L X q p:=
  fun p↦FR hC p
 have hw:
   ∀ p,Al L X q p≤ 5/2:=
  fun p↦FS
   (hD.trans (by norm_num:(1:ℝ)≤ 5/2))
   (by norm_num) p
 have hF:
   Al L X q 2≤ 1:=by
  rw [GB (by omega:2<L)]
 calc
  D2 (Al L X q) Y
    ≤ 2*exp
      (Ce (Al L X q) Y+38):=
   GP hE hw hF Y
  _=2*exp (C1 L X q Y+38):=by
   rw [I9 hL hA hB]
lemma MF
  {L X Y:ℕ} {q:ℝ}
  (hL:3≤ L) (hA:L≤ X) (hB:L≤ Y)
  (hY:2≤ Y) (hG:0≤ q) (hH:q≤ 1):
  Bs (AY (Al L X q)) Y≤
   2*((log 4+5)*Y/log Y)*
    exp (C1 L X q Y+38):=by
 have hI:
   ∀ p,0≤ Al L X q p:=
  fun p↦FR hG p
 have hJ:
   ∀ p,Al L X q p≤ 1:=
  fun p↦FS hH le_rfl p
 have hC:=
  Jm hI hJ hY
 have hF:=
  ME
   hL hA hB hG hH
 have hE:0<log (Y:ℝ):=
  log_pos (by exact_mod_cast (show 1<Y by omega))
 have hD:0≤ (log 4+5)*(Y:ℝ)/log Y:=by
  positivity
 unfold D2 at hF
 calc
  Bs (AY (Al L X q)) Y
    ≤ ((log 4+5)*Y/log Y)*
      Y.factorial.factorization.prod (fun p e↦
       ∑k∈range (e+1),
        (Al L X q p/p)^k):=
   hC
  _≤ ((log 4+5)*Y/log Y)*
     (2*exp (C1 L X q Y+38)):=
   mul_le_mul_of_nonneg_left hF hD
  _=2*((log 4+5)*Y/log Y)*
     exp (C1 L X q Y+38):=by ring
lemma IA
  {L X Y:ℕ} {q:ℝ}:
  Bs (AY (Al L X q)) Y=
   ∑n∈Icc 1 Y,
    if B6 L n then q^A2 L X n else 0:=by
 unfold Bs
 apply sum_congr rfl
 intro n hn
 exact Ju
  (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hn).1)
lemma MG
  {L X Y:ℕ} {q:ℝ}
  (hL:3≤ L) (hA:L≤ X) (hB:L≤ Y)
  (hY:2≤ Y) (hC:0≤ q) (hD:q≤ 1):
  (∑n∈Icc 1 Y,
    if B6 L n then q^A2 L X n else 0)≤
   2*((log 4+5)*Y/log Y)*
    exp (C1 L X q Y+38):=by
 rw [←IA]
 exact MF
  hL hA hB hY hC hD
def Ah (L X:ℕ):ℝ:=
 log (log X)-log (log L)+
  (log 4+3)/log X+(log 4+3)/log L
lemma GQ
  {L X:ℕ} (hL:2≤ L) (hA:L≤ X):
  Dt L X≤ Ah L X:=by
 exact Kl hL hA
lemma IB
  {L X Y:ℕ} {q:ℝ}
  (hL:3≤ L) (hB:L≤ X) (hC:L≤ Y)
  (hG:0≤ q):
  C1 L X q Y≤
   q*Ah (L-1) (min X Y)+
    Ah (min X Y) Y:=by
 have hD:2≤ L-1:=by omega
 have hA:L-1≤ min X Y:=by
  omega
 have hF:min X Y≤ Y:=min_le_right _ _
 have hE:2≤ min X Y:=by omega
 unfold C1
 exact add_le_add
  (mul_le_mul_of_nonneg_left
   (GQ hD hA) hG)
  (GQ hE hF)
lemma IC
  {L X Y:ℕ} {q:ℝ}
  (hL:3≤ L) (hA:L≤ X) (hB:L≤ Y)
  (hY:2≤ Y) (hH:0≤ q) (hI:q≤ 1):
  (∑n∈Icc 1 Y,
    if B6 L n then q^A2 L X n else 0)≤
   2*((log 4+5)*Y/log Y)*
    exp
     (q*Ah (L-1) (min X Y)+
      Ah (min X Y) Y+38):=by
 have hC:=MG
  hL hA hB hY hH hI
 have hF:
   C1 L X q Y+38≤
    q*Ah (L-1) (min X Y)+
     Ah (min X Y) Y+38:=by
  linarith [IB hL hA hB hH]
 have hE:=exp_le_exp.mpr hF
 have hG:0<log (Y:ℝ):=
  log_pos (by exact_mod_cast (show 1<Y by omega))
 have hD:
   0≤ 2*((log 4+5)*(Y:ℝ)/log Y):=by
  positivity
 exact hC.trans (mul_le_mul_of_nonneg_left hE hD)
end E3.A3

-- WeightedLinearSieveBoundarySharp
namespace E3.A3
open Finset
open scoped BigOperators
lemma MH
  {P:Finset ℕ} {z:ℕ} (hB:P⊆Nat.primesLE z):
  P.card≤ z:=by
 have hA:P⊆Icc 1 z:=by
  intro p hp
  have hD:=Nat.mem_primesLE.mp (hB hp)
  exact mem_Icc.mpr ⟨hD.2.one_le,hD.1⟩
 have hC:=card_le_card hA
 simpa using hC
lemma MI
  {P:Finset ℕ} {z k:ℕ} (hA:P⊆Nat.primesLE z):
  Nat.choose P.card k≤ z^k:=by
 exact (Nat.choose_le_pow P.card k).trans
  (Nat.pow_le_pow_left
   (MH hA) k)
lemma MJ
  {P:Finset ℕ} {z X R:ℕ}
  (hz:1≤ z) (hB:P⊆Nat.primesLE z):
  (∑k∈range (2*R+1),
    ∑T∈(univ:Finset P).powersetCard k,
     (3:ℝ)^T.card*
      (9*(X:ℝ)+AK T))≤
   ((2*R+1:ℕ):ℝ)*
    (z:ℝ)^(2*R)*(3:ℝ)^(2*R)*
    (9*(X:ℝ)+(z:ℝ)^(2*R)):=by
 have hH:∀ p∈P,p≤ z:=fun p hp↦
  (Nat.mem_primesLE.mp (hB hp)).1
 have hC:=
  LR
   (P:=P) (z:=z) (X:=X) (m:=2*R+1) hH
 have hI (k:ℕ) (hk:k∈range (2*R+1)):
   (Nat.choose P.card k:ℝ)*
     ((3:ℝ)^k*
      (9*(X:ℝ)+(z:ℝ)^k))≤
    (z:ℝ)^(2*R)*
     ((3:ℝ)^(2*R)*
      (9*(X:ℝ)+(z:ℝ)^(2*R))):=by
  have hG:k≤ 2*R:=by
   rw [mem_range] at hk
   omega
  have hD:=MI
   (P:=P) (z:=z) (k:=k) hB
  have hK:z^k≤ z^(2*R):=
   Nat.pow_le_pow_right (by omega) hG
  have hE:
    (Nat.choose P.card k:ℝ)≤ (z:ℝ)^(2*R):=by
   exact_mod_cast hD.trans hK
  have hA:
    (3:ℝ)^k≤ (3:ℝ)^(2*R):=
   pow_le_pow_right₀ (by norm_num) hG
  have hJ:
    (z:ℝ)^k≤ (z:ℝ)^(2*R):=
   pow_le_pow_right₀ (by exact_mod_cast hz) hG
  have hF:
    (3:ℝ)^k*
      (9*(X:ℝ)+(z:ℝ)^k)≤
     (3:ℝ)^(2*R)*
      (9*(X:ℝ)+(z:ℝ)^(2*R)):=by
   exact mul_le_mul hA (add_le_add le_rfl hJ)
    (by positivity) (by positivity)
  exact mul_le_mul hE hF
   (by positivity) (by positivity)
 calc
  (∑k∈range (2*R+1),
    ∑T∈(univ:Finset P).powersetCard k,
     (3:ℝ)^T.card*
      (9*(X:ℝ)+AK T))≤
   ∑k∈range (2*R+1),
    (Nat.choose P.card k:ℝ)*
     ((3:ℝ)^k*
      (9*(X:ℝ)+(z:ℝ)^k)):=hC
  _≤ ∑_k∈range (2*R+1),
    (z:ℝ)^(2*R)*
     ((3:ℝ)^(2*R)*
      (9*(X:ℝ)+(z:ℝ)^(2*R))):=
   sum_le_sum fun k hk↦hI k hk
  _=_:=by
   simp
   ring
lemma Fm
  {P:Finset ℕ} {z:ℕ}
  (hH:∀ p∈P,p.Prime)
  [∀ p:P,NeZero (p:ℕ)]
  (w ell:∀ p:P,
   ZMod (p:ℕ)×ZMod (p:ℕ)→ℝ)
  (hC:∀ (p:P) u,w p u+ell p u=1)
  (hD:∀ (p:P) u,0≤ ell p u)
  (hE:∀ (p:P) u,ell p u≤ 1)
  (hI:∀ p:P,
   (Av (p:ℕ) (ell p)).card≤
    3*(p:ℕ))
  (hA:P⊆Nat.primesLE z)
  (hF:∀ p:P,
   B4 ell p≤ 3/(p:ℝ))
  (hz:1≤ z) (X R:ℕ):
  B9 w X≤
   8*(X:ℝ)^2*(∏p:P,Au w p)+
    8*(X:ℝ)^2*
     ((3*pSum z)^(2*R+1)/
      ((2*R+1).factorial:ℝ))+
    ((2*R+1:ℕ):ℝ)*
     (z:ℝ)^(2*R)*(3:ℝ)^(2*R)*
     (9*(X:ℝ)+(z:ℝ)^(2*R)):=by
 have hG:∀ p:P,0≤ B4 ell p:=fun p↦
  (GN
   hH ell hD hE p).1
 have hJ:=
  LTX
   ell hG hA hF (R:=R)
 have hK:
   8*(X:ℝ)^2*
     ((∑p:P,B4 ell p)^(2*R+1)/
      ((2*R+1).factorial:ℝ))≤
    8*(X:ℝ)^2*
     ((3*pSum z)^(2*R+1)/
      ((2*R+1).factorial:ℝ)):=
  mul_le_mul_of_nonneg_left hJ (by positivity)
 have hB:=
  MJ
   (P:=P) (X:=X) (R:=R) hz hA
 calc
  B9 w X≤
    8*(X:ℝ)^2*(∏p:P,Au w p)+
     8*(X:ℝ)^2*
      ((∑p:P,B4 ell p)^(2*R+1)/
       ((2*R+1).factorial:ℝ))+
     ∑k∈range (2*R+1),
      ∑T∈(univ:Finset P).powersetCard k,
       (3:ℝ)^T.card*
        (9*(X:ℝ)+AK T):=
   LN
    hH w ell hC hD hE hI X R
  _≤ _:=
   add_le_add (add_le_add le_rfl hK) hB
end E3.A3

-- FactorialTailBound
namespace E3.A3
open Real
lemma MK (R:ℕ):
  R^R≤ (2*R).factorial:=by
 have h:=
  Nat.factorial_mul_pow_sub_le_factorial
   (n:=R) (m:=2*R) (by omega)
 have hA:1≤ R.factorial:=Nat.factorial_pos R
 have hB:
   R^R≤ R.factorial*R^R:=
  Nat.le_mul_of_pos_left _ hA
 calc
  R^R≤ R.factorial*R^R:=hB
  _=R.factorial*R^(2*R-R):=by
   congr 2
   omega
  _≤ (2*R).factorial:=h
lemma ML (R:ℕ):
  (R:ℝ)^R≤ ((2*R).factorial:ℝ):=by
 exact_mod_cast MK R
lemma MM
  {μ:ℝ} {R:ℕ}
  (hJ:0≤ μ) (hR:1≤ R)
  (hK:μ≤ R) (hL:μ^2≤ (R:ℝ)/4):
  μ^(2*R+1)/((2*R+1).factorial:ℝ)≤
   (1/4:ℝ)^R:=by
 have hA:(0:ℝ)<R:=by exact_mod_cast hR
 have hI:(0:ℝ)<((2*R).factorial:ℝ):=by
  exact_mod_cast Nat.factorial_pos (2*R)
 have hH:(0:ℝ)<((2*R+1:ℕ):ℝ):=by
  exact_mod_cast (show 0<2*R+1 by omega)
 have hM:μ/(2*R+1:ℕ)≤ 1:=by
  apply (div_le_one₀ hH).mpr
  exact hK.trans (by exact_mod_cast (show R≤ 2*R+1 by omega))
 have hF:
   μ^(2*R)=(μ^2)^R:=by
  rw [←pow_mul]
 have hE:
   μ^(2*R)≤ ((R:ℝ)/4)^R:=by
  rw [hF]
  exact pow_le_pow_left₀ (sq_nonneg μ) hL R
 have hD:
   (R:ℝ)^R≤ ((2*R).factorial:ℝ):=
  ML R
 have hB:0<(R:ℝ)^R:=pow_pos hA R
 have hC:
   μ^(2*R)/((2*R).factorial:ℝ)≤
    (1/4:ℝ)^R:=by
  calc
   μ^(2*R)/((2*R).factorial:ℝ)≤
     ((R:ℝ)/4)^R/
      ((2*R).factorial:ℝ):=
    div_le_div_of_nonneg_right hE hI.le
   _≤ ((R:ℝ)/4)^R/(R:ℝ)^R:=by
    exact div_le_div_of_nonneg_left
     (by positivity) hB hD
   _=(1/4:ℝ)^R:=by
    rw [←div_pow]
    congr 1
    field_simp [hA.ne']
 have hG:
   μ^(2*R+1)/((2*R+1).factorial:ℝ)=
    (μ/(2*R+1:ℕ))*
     (μ^(2*R)/((2*R).factorial:ℝ)):=by
  rw [pow_succ,Nat.factorial_succ]
  push_cast
  field_simp
 rw [hG]
 exact (mul_le_mul hM hC
  (by positivity) (by norm_num)).trans (by simp)
end E3.A3

-- ThreeFormBoxSharp
namespace E3.A3
open Real Finset
open scoped BigOperators
section
lemma MN
  {L z X R:ℕ}
  (hL:2≤ L) (hLz:L≤ z):
  B9
    (Bh (P:=A5 z)
     (Am L) (An L) (Ap L)) X≤
   8*(X:ℝ)^2*exp (DG L z)+
    8*(X:ℝ)^2*
     ((3*pSum z)^(2*R+1)/
      ((2*R+1).factorial:ℝ))+
    ((2*R+1:ℕ):ℝ)*
     (z:ℝ)^(2*R)*(3:ℝ)^(2*R)*
     (9*(X:ℝ)+(z:ℝ)^(2*R)):=by
 let w:=Bh (P:=A5 z)
  (Am L) (An L) (Ap L)
 let ell:=Du (P:=A5 z)
  (Am L) (An L) (Ap L)
 have hH:∀ p∈A5 z,p.Prime:=
  fun p hp↦(BI.mp hp).1
 have hA:A5 z⊆Nat.primesLE z:=
  fun _ hp↦mem_of_mem_erase hp
 have hz:1≤ z:=by omega
 have hF (p:A5 z)
   (u:ZMod (p:ℕ)×ZMod (p:ℕ)):
   0≤ w p u∧w p u≤ 1:=by
  dsimp [w]
  exact GLX
   (Am L p) (An L p) (Ap L p)
   (EJ L p).1
   (EJ L p).2
   (EK L p).1
   (EK L p).2
   (EL L p).1
   (EL L p).2 u
 have hC:∀ (p:A5 z) u,
   w p u+ell p u=1:=by
  intro p u
  simp [w,ell,Du]
 have hD:∀ (p:A5 z) u,0≤ ell p u:=
  fun p u↦sub_nonneg.mpr (hF p u).2
 have hE:∀ (p:A5 z) u,ell p u≤ 1:=
  fun p u↦sub_le_self _ (hF p u).1
 have hK:∀ p:A5 z,
   (Av (p:ℕ) (ell p)).card≤
    3*(p:ℕ):=by
  intro p
  dsimp [ell]
  exact Hz
   (Am L) (An L) (Ap L) p
 have hG:∀ p:A5 z,
   B4 ell p≤ 3/(p:ℝ):=
  Fj hH ell hE hK
 have hB:=
  Fm
   (P:=A5 z) (z:=z)
   hH w ell hC hD hE hK
   hA hG hz X R
 have hI:
   (∏p:A5 z,Au w p)≤
    exp (DG L z):=by
  dsimp [w]
  exact Ll hL hLz
 have hJ:
   8*(X:ℝ)^2*
     (∏p:A5 z,Au w p)≤
    8*(X:ℝ)^2*
     exp (DG L z):=
  mul_le_mul_of_nonneg_left hI (by positivity)
 change B9 w X≤ _
 exact hB.trans
  (add_le_add (add_le_add hJ le_rfl) le_rfl)
lemma MO
  {L z X R:ℕ} {al bt s:ℝ}
  (hB:0≤ al) (hC:al≤ 1)
  (hD:0≤ bt) (hE:bt≤ 1)
  (hQ:0≤ s) (hR:s≤ 1)
  (hL:2≤ L) (hLz:L≤ z):
  B9
    (BH (P:=A5 z)
     (Aa L al) (Ac L bt)
     (Ad L s)) X≤
   8*(X:ℝ)^2*
     exp (DH L z al bt s)+
    8*(X:ℝ)^2*
     ((3*pSum z)^(2*R+1)/
      ((2*R+1).factorial:ℝ))+
    ((2*R+1:ℕ):ℝ)*
     (z:ℝ)^(2*R)*(3:ℝ)^(2*R)*
     (9*(X:ℝ)+(z:ℝ)^(2*R)):=by
 let w:=BH (P:=A5 z)
  (Aa L al) (Ac L bt) (Ad L s)
 let ell:=Dv (P:=A5 z)
  (Aa L al) (Ac L bt) (Ad L s)
 have hN:∀ p∈A5 z,p.Prime:=
  fun p hp↦(BI.mp hp).1
 have hM:∀ p∈A5 z,p≠2:=
  fun p hp↦(BI.mp hp).2.2
 have hA:A5 z⊆Nat.primesLE z:=
  fun _ hp↦mem_of_mem_erase hp
 have hz:1≤ z:=by omega
 have hJ (p:A5 z)
   (u:ZMod (p:ℕ)×ZMod (p:ℕ)):
   0≤ w p u∧w p u≤ 1:=by
  dsimp [w]
  exact GM
   (Aa L al p) (Ac L bt p)
   (Ad L s p)
   (Eg hB hC L p).1
   (Eg hB hC L p).2
   (Eh hD hE L p).1
   (Eh hD hE L p).2
   (Ei hQ hR L p).1
   (Ei hQ hR L p).2 u
 have hG:∀ (p:A5 z) u,
   w p u+ell p u=1:=by
  intro p u
  simp [w,ell,Dv]
 have hH:∀ (p:A5 z) u,0≤ ell p u:=
  fun p u↦sub_nonneg.mpr (hJ p u).2
 have hI:∀ (p:A5 z) u,ell p u≤ 1:=
  fun p u↦sub_le_self _ (hJ p u).1
 have hS:∀ p:A5 z,
   (Av (p:ℕ) (ell p)).card≤
    3*(p:ℕ):=by
  intro p
  dsimp [ell]
  exact I0 hN hM
   (Aa L al) (Ac L bt)
   (Ad L s) p
 have hK:∀ p:A5 z,
   B4 ell p≤ 3/(p:ℝ):=
  Fj hN ell hI hS
 have hF:=
  Fm
   (P:=A5 z) (z:=z)
   hN w ell hG hH hI hS
   hA hK hz X R
 have hO:
   (∏p:A5 z,Au w p)≤
    exp (DH L z al bt s):=by
  dsimp [w]
  exact Lr
   hB hC hD hE hQ hR hL hLz
 have hP:
   8*(X:ℝ)^2*
     (∏p:A5 z,Au w p)≤
    8*(X:ℝ)^2*
     exp (DH L z al bt s):=
  mul_le_mul_of_nonneg_left hO (by positivity)
 change B9 w X≤ _
 exact hF.trans
  (add_le_add (add_le_add hP le_rfl) le_rfl)
end
end E3.A3

-- SourceBoxAssembly
namespace E3.A3
open Finset Real
open scoped ArithmeticFunction.Omega BigOperators
section
def Bi
  (L N:ℕ) (A K:ℝ) (X:ℕ):Finset Bz:=
 (BG L N A K).filter fun q↦
  X≤ AA q∧AA q<2*X
def BC
  (L X:ℕ) (A K:ℝ):ℝ:=
 exp (log 4*
  (A*log (log (8*X)/log L)+K+2))
def BD
  (L X Y:ℕ):ℝ:=
 ∑d∈Icc 1 Y,
  if B6 L d then
   (1/4:ℝ)^A2 L X d
  else 0
lemma MP
  {L N:ℕ} {A K:ℝ} {X:ℕ} {q:Bz}
  (hX:0<X)
  (hq:q∈Bi L N A K X):
  Az q≤ 2*N/X^2:=by
 rw [Bi,mem_filter] at hq
 rcases hq with ⟨hG,hB,hI⟩
 have hF:=hG
 rw [BG,mem_filter] at hF
 rcases hF.2 with
  ⟨_hcop,_hv3u,_hscore,_hpair,hD,_hLsum,
   _hbLower,hC,_hoddU,_hoddSum,_hoddD,
   _hrough,_hregular⟩
 have hA:X≤ AA q+AH q:=
  hB.trans (Nat.le_add_right (AA q) (AH q))
 have hH:
   X^2≤ AA q*(AA q+AH q):=by
  simpa [pow_two] using Nat.mul_le_mul hB hA
 have hE:
   Az q*X^2≤ 2*N:=by
  calc
   Az q*X^2≤
     Az q*
      (AA q*(AA q+AH q)):=
    Nat.mul_le_mul_left _ hH
   _=AA q*(AA q+AH q)*Az q:=by
    ring
   _=2*Bu q:=hD.symm
   _≤ 2*N:=Nat.mul_le_mul_left 2 hC
 exact (Nat.le_div_iff_mul_le (by positivity:0<X^2)).2 hE
lemma MQ
  {L N:ℕ} {A K:ℝ} {X:ℕ} (hX:0<X):
  Bi L N A K X⊆
   (Ico X (2*X)×ˢ Icc 1 (8*X))×ˢ
    Icc 1 (2*N/X^2):=by
 intro q hq
 have hE:=hq
 rw [Bi,mem_filter] at hE
 rcases hE with ⟨hG,hA,hH⟩
 have hD:=hG
 rw [BG,mem_filter] at hD
 rcases hD with ⟨hF,hB⟩
 rcases hB with
  ⟨_hcop,hK,_hscore,_hpair,_hexact,_hLsum,
   _hbLower,_hbUpper,_hoddU,_hoddSum,_hoddD,
   _hrough,_hregular⟩
 rcases mem_product.mp hF with ⟨hJ,hC⟩
 rcases mem_product.mp hJ with ⟨hI,hL⟩
 have hM:AH q≤ 8*X:=by omega
 exact mem_product.mpr
  ⟨mem_product.mpr
   ⟨mem_Ico.mpr ⟨hA,hH⟩,
    mem_Icc.mpr ⟨(mem_Icc.mp hL).1,hM⟩⟩,
   mem_Icc.mpr
    ⟨(mem_Icc.mp hC).1,
     MP hX hq⟩⟩
lemma MR
  {L N:ℕ} {A K:ℝ} {X:ℕ} {q:Bz}
  (hL:3≤ L) (hA:0≤ A)
  (hq:q∈Bi L N A K X):
  exp (log 4*
    (A*log
      (log (AA q+AH q)/log L)+
     K+2))≤
   BC L X A K:=by
 rw [Bi,mem_filter] at hq
 rcases hq with ⟨hM,_hXu,hQ⟩
 have hK:=hM
 rw [BG,mem_filter] at hK
 rcases hK.2 with
  ⟨_hcop,hR,_hscore,_hpair,_hexact,hD,
   _hbLower,_hbUpper,_hoddU,_hoddSum,_hoddD,
   _hrough,_hregular⟩
 have hP:AA q+AH q≤ 8*X:=by
  omega
 have hC:(0:ℝ)<L:=by positivity
 have hO:(0:ℝ)<AA q+AH q:=by
  exact_mod_cast (lt_of_lt_of_le (by omega:0<L) hD)
 have hB:(0:ℝ)<8*X:=by
  have hX:0<X:=by omega
  positivity
 have hG:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hI:0<log (AA q+AH q:ℝ):=
  log_pos (by exact_mod_cast
   (show 1<AA q+AH q by omega))
 have hF:0<log (8*X:ℝ):=
  log_pos (by exact_mod_cast (show 1<8*X by omega))
 have hJ:
   log (AA q+AH q:ℝ)≤ log (8*X:ℝ):=
  Real.strictMonoOn_log.monotoneOn hO hB
   (by exact_mod_cast hP)
 have hN:
   log (AA q+AH q:ℝ)/log L≤
    log (8*X:ℝ)/log L:=
  (div_le_div_iff_of_pos_right hG).2 hJ
 have hH:
   log (log (AA q+AH q:ℝ)/log L)≤
    log (log (8*X:ℝ)/log L):=
  Real.strictMonoOn_log.monotoneOn
   (div_pos hI hG) (div_pos hF hG) hN
 unfold BC
 apply exp_le_exp.mpr
 have hE:0≤ log (4:ℝ):=
  (log_pos (by norm_num)).le
 exact mul_le_mul_of_nonneg_left
  (by
   have:=mul_le_mul_of_nonneg_left hH hA
   linarith)
  hE
lemma MS
  {L N z:ℕ} {A K:ℝ} {X:ℕ} {q:Bz}
  (hL:3≤ L) (hA:0≤ A)
  (hq:q∈Bi L N A K X):
  Db L A K q≤
   BC L X A K*
    BZ (A5 z)
     (Am L) (An L) (Ap L)
     (AA q) (AH q)*
    (if B6 L (Az q) then
     (1/4:ℝ)^
      A2 L X (Az q)
    else 0):=by
 have hM:=hq
 rw [Bi,mem_filter] at hM
 rcases hM with ⟨hN,hC,_hu2X⟩
 have hK:=hN
 rw [BG,mem_filter] at hK
 rcases hK.2 with
  ⟨_hcop,_hv3u,_hscore,_hpair,_hexact,_hLsum,
   _hbLower,_hbUpper,_hoddU,_hoddSum,hH,
   _hrough,_hregular⟩
 have hB:X≤ AA q+AH q:=
  hC.trans (Nat.le_add_right _ _)
 have hF:
   A2 L X (Az q)≤
    A2 L (AA q+AH q)
     (Az q):=
  FQ L (Az q) hB
 have hO:
   (1/4:ℝ)^
     A2 L (AA q+AH q)
      (Az q)≤
    (1/4:ℝ)^
     A2 L X (Az q):=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) hF
 rw [if_pos hH]
 unfold Db
 have hD:=
  MR hL hA hq
 have hI:=
  Lz (z:=z) hN
 have hJ:
   0≤
    (1/4:ℝ)^
      ArithmeticFunction.cardFactors (AA q)*
     (1/4:ℝ)^
      ArithmeticFunction.cardFactors
       (AA q+AH q):=by positivity
 have hP:
   0≤ BZ (A5 z)
    (Am L) (An L) (Ap L)
    (AA q) (AH q):=
  hJ.trans hI
 have hE:
   0≤ BC L X A K:=by
  unfold BC
  positivity
 have hG:
   exp (log 4*
     (A*log
       (log (AA q+AH q)/log L)+
      K+2))*
     ((1/4:ℝ)^
       ArithmeticFunction.cardFactors (AA q)*
      (1/4:ℝ)^
       ArithmeticFunction.cardFactors
        (AA q+AH q))≤
    BC L X A K*
     BZ (A5 z)
      (Am L) (An L) (Ap L)
      (AA q) (AH q):=
  mul_le_mul hD hI hJ hE
 calc
  exp (log 4*
     (A*log
       (log (AA q+AH q)/log L)+
      K+2))*
    (1/4:ℝ)^
     ArithmeticFunction.cardFactors (AA q)*
    (1/4:ℝ)^
     ArithmeticFunction.cardFactors
      (AA q+AH q)*
    (1/4:ℝ)^
     A2 L
      (AA q+AH q) (Az q)=
   (exp (log 4*
     (A*log
       (log (AA q+AH q)/log L)+
      K+2))*
    ((1/4:ℝ)^
      ArithmeticFunction.cardFactors (AA q)*
     (1/4:ℝ)^
      ArithmeticFunction.cardFactors
       (AA q+AH q)))*
    (1/4:ℝ)^
     A2 L
      (AA q+AH q) (Az q):=by ring
  _≤ (BC L X A K*
     BZ (A5 z)
      (Am L) (An L) (Ap L)
      (AA q) (AH q))*
    (1/4:ℝ)^
     A2 L X (Az q):=
   mul_le_mul hG hO (by positivity)
    (mul_nonneg hE hP)
  _=_:=by ring
lemma MT
  (L z u v:ℕ):
  0≤ BZ (A5 z)
   (Am L) (An L) (Ap L) u v:=by
 unfold BZ
 apply prod_nonneg
 intro p hp
 have hU:
   0≤ if p∣u then Am L p else (1:ℝ):=by
  split_ifs
  ·exact (EJ L p).1
  ·norm_num
 have hV:
   0≤ if p∣v then An L p else (1:ℝ):=by
  split_ifs
  ·exact (EK L p).1
  ·norm_num
 have hA:
   0≤ if p∣u+v then Ap L p else (1:ℝ):=by
  split_ifs
  ·exact (EL L p).1
  ·norm_num
 positivity
lemma MU
  {L N z X:ℕ} {A K:ℝ}
  (hL:3≤ L) (hX:0<X) (hA:0≤ A):
  ((Bi L N A K X).card:ℝ)≤
   BC L X A K*
    B9
     (Bh (P:=A5 z)
      (Am L) (An L) (Ap L)) X*
    BD L X (2*N/X^2):=by
 classical
 let S:=Bi L N A K X
 let pairBox:=Ico X (2*X)×ˢ Icc 1 (8*X)
 let residualBox:=Icc 1 (2*N/X^2)
 let W:ℕ×ℕ→ℝ:=fun x↦
  BZ (A5 z)
   (Am L) (An L) (Ap L) x.1 x.2
 let r:ℕ→ℝ:=fun d↦
  if B6 L d then
   (1/4:ℝ)^A2 L X d
  else 0
 let B:=BC L X A K
 have hF:S⊆pairBox×ˢ residualBox:=by
  exact MQ hX
 have hC:
   (S.card:ℝ)≤
    ∑q∈S,Db L A K q:=by
  calc
   (S.card:ℝ)=∑_q∈S,(1:ℝ):=by simp
   _≤ _:=by
    apply sum_le_sum
    intro q hq
    change q∈Bi L N A K X at hq
    rw [Bi,mem_filter] at hq
    exact Kh hL hq.1
 have hE:
   ∀ q∈S,
    Db L A K q≤
     B*W q.1*r q.2:=by
  intro q hq
  exact MS hL hA hq
 have hD:
   ∀ q∈pairBox×ˢ residualBox,0≤ B*W q.1*r q.2:=by
  intro q hq
  have hB:0≤ B:=by
   dsimp [B,BC]
   positivity
  have hW:0≤ W q.1:=by
   exact MT L z q.1.1 q.1.2
  have hr:0≤ r q.2:=by
   dsimp [r]
   split_ifs<;>positivity
  positivity
 have hG:
   (∑q∈S,Db L A K q)≤
    ∑q∈pairBox×ˢ residualBox,
     B*W q.1*r q.2:=by
  calc
   (∑q∈S,Db L A K q)≤
     ∑q∈S,B*W q.1*r q.2:=
    sum_le_sum hE
   _≤ ∑q∈pairBox×ˢ residualBox,
     B*W q.1*r q.2:=
    sum_le_sum_of_subset_of_nonneg hF
     (fun q hq _hqS↦hD q hq)
 calc
  ((Bi L N A K X).card:ℝ)=
    (S.card:ℝ):=rfl
  _≤ ∑q∈pairBox×ˢ residualBox,
     B*W q.1*r q.2:=
   hC.trans hG
  _=∑x∈pairBox,∑d∈residualBox,
     B*W x*r d:=by
   rw [sum_product]
  _=∑x∈pairBox,
     (B*W x)*(∑d∈residualBox,r d):=by
   apply sum_congr rfl
   intro x hx
   rw [mul_sum]
  _=(B*(∑x∈pairBox,W x))*
     (∑d∈residualBox,r d):=by
   rw [←sum_mul,←mul_sum]
  _=BC L X A K*
     B9
      (Bh (P:=A5 z)
       (Am L) (An L) (Ap L)) X*
     BD L X (2*N/X^2):=by
   dsimp [B,pairBox,residualBox,W,r,
    BD]
   rw [←LY]
end
end E3.A3

-- DyadicCover
namespace E3.A3
open Finset
def De {α:Type*} [DecidableEq α]
  (S:Finset α) (coord:α→ℕ) (j:ℕ):Finset α:=
 S.filter fun x↦
  2^j≤ coord x∧coord x<2*2^j
lemma MV
  {α:Type*} [DecidableEq α]
  {S:Finset α} {coord:α→ℕ} {N:ℕ}
  (hD:∀ x∈S,1≤ coord x)
  (hE:∀ x∈S,coord x≤ N):
  (range (Nat.log 2 N+1)).biUnion
    (De S coord)=S:=by
 ext x
 constructor
 ·intro hx
  rcases mem_biUnion.mp hx with ⟨j,_hj,hG⟩
  exact (mem_filter.mp hG).1
 ·intro hx
  let j:=Nat.log 2 (coord x)
  have hA:coord x≠0:=
   Nat.one_le_iff_ne_zero.mp (hD x hx)
  have hB:j≤ Nat.log 2 N:=
   Nat.log_mono_right (hE x hx)
  have hC:2^j≤ coord x:=by
   exact Nat.pow_log_le_self 2 hA
  have hF:coord x<2*2^j:=by
   have h:=
    Nat.lt_pow_succ_log_self Nat.one_lt_two (coord x)
   simpa [j,pow_succ,Nat.mul_comm] using h
  apply mem_biUnion.mpr
  exact ⟨j,mem_range.mpr (by omega),
   mem_filter.mpr ⟨hx,hC,hF⟩⟩
lemma MW
  {α:Type*} [DecidableEq α]
  {S:Finset α} {coord:α→ℕ} {N:ℕ}
  (hA:∀ x∈S,1≤ coord x)
  (hB:∀ x∈S,coord x≤ N):
  S.card≤
   ∑j∈range (Nat.log 2 N+1),
    (De S coord j).card:=by
 calc
  S.card=
    ((range (Nat.log 2 N+1)).biUnion
     (De S coord)).card:=by
   rw [MV hA hB]
  _≤ ∑j∈range (Nat.log 2 N+1),
     (De S coord j).card:=
   card_biUnion_le
lemma ID
  {α:Type*} [DecidableEq α]
  {S:Finset α} {coord:α→ℕ} {N:ℕ}
  (hA:∀ x∈S,1≤ coord x)
  (hB:∀ x∈S,coord x≤ N):
  (S.card:ℝ)≤
   ∑j∈range (Nat.log 2 N+1),
    ((De S coord j).card:ℝ):=by
 exact_mod_cast MW hA hB
lemma MX
  (L N:ℕ) (A K:ℝ) (j:ℕ):
  De (BG L N A K) AA j=
   Bi L N A K (2^j):=by
 ext q
 simp [De,Bi]
lemma MY
  (L N:ℕ) (A K:ℝ):
  ((BG L N A K).card:ℝ)≤
   ∑j∈range (Nat.log 2 N+1),
    ((Bi L N A K (2^j)).card:ℝ):=by
 have hA:
   ∀ q∈BG L N A K,1≤ AA q:=by
  intro q hq
  rw [BG,mem_filter] at hq
  exact (mem_Icc.mp (mem_product.mp (mem_product.mp hq.1).1).1).1
 have hB:
   ∀ q∈BG L N A K,AA q≤ N:=by
  intro q hq
  rw [BG,mem_filter] at hq
  exact (mem_Icc.mp (mem_product.mp (mem_product.mp hq.1).1).1).2
 simpa only [MX] using
  (ID hA hB)
end E3.A3

-- ThreeFormSmallCutoff
namespace E3.A3
open Real Finset
open scoped BigOperators
section
lemma IE
  {L X:ℕ} (hA:X<L):
  DF L X=Ci X:=by
 unfold DF Ci
 rw [filter_eq_self.mpr]
 intro p hp
 exact (BI.mp hp).2.1.trans_lt hA
lemma MZ
  {L X:ℕ} (hA:X<L):
  Dx L X=
   -(5/2:ℝ)*Ci X+
    (3/2:ℝ)*Dw X:=by
 unfold Dx
 rw [IE hA]
 ring
lemma Ma
  {L X:ℕ} (hX:2≤ X) (hA:X<L):
  Dx L X≤
   -(5/2:ℝ)*pSum X+11/4:=by
 rw [MZ hA,
  Ej hX]
 have hB:=Fi X
 nlinarith
def DI (X:ℕ):ℝ:=
 -(5/2:ℝ)*Cj X+
  (5/2:ℝ)*Ck X+11/4
lemma Mb
  {L X:ℕ} (hX:2≤ X) (hB:X<L):
  (∏p:A5 X,
    Au
     (Bh (P:=A5 X)
      (Am L) (An L) (Ap L)) p)≤
   exp (DI X):=by
 have hC:=
  (I6 L X).trans
   (exp_le_exp.mpr
    (Ma hX hB))
 have hA:=
  Ek
   hX (-(5/2:ℝ))
 refine hC.trans ?_
 apply exp_le_exp.mpr
 unfold DI
 norm_num at hA ⊢
 linarith
lemma Mc
  {L X:ℕ} {al bt s:ℝ} (hA:X<L):
  Dy L X al bt s=
   -2*Ci X+
    2*Dw X:=by
 unfold Dy
 rw [IE hA]
 ring
lemma Md
  {L X:ℕ} {al bt s:ℝ}
  (hX:2≤ X) (hA:X<L):
  Dy L X al bt s≤
   -2*pSum X+3:=by
 rw [Mc hA,
  Ej hX]
 have hB:=Fi X
 nlinarith
def DJ (X:ℕ):ℝ:=
 -2*Cj X+
  2*Ck X+3
lemma Me
  {L X:ℕ} {al bt s:ℝ}
  (hC:0≤ al) (hD:al≤ 1)
  (hE:0≤ bt) (hF:bt≤ 1)
  (hH:0≤ s) (hI:s≤ 1)
  (hX:2≤ X) (hB:X<L):
  (∏p:A5 X,
    Au
     (BH (P:=A5 X)
      (Aa L al) (Ac L bt)
      (Ad L s)) p)≤
   exp (DJ X):=by
 have hG:=
  (I7
   hC hD hE hF hH hI L X).trans
    (exp_le_exp.mpr
     (Md
      (al:=al) (bt:=bt) (s:=s) hX hB))
 have hA:=
  Ek hX (-2)
 refine hG.trans ?_
 apply exp_le_exp.mpr
 unfold DJ
 norm_num at hA ⊢
 linarith
end
end E3.A3

-- ThreeFormBoxAllCutoffs
namespace E3.A3
open Real Finset
open scoped BigOperators
section
lemma Mf
  {L z X R:ℕ} (hz:2≤ z) (hM:z<L):
  B9
    (Bh (P:=A5 z)
     (Am L) (An L) (Ap L)) X≤
   8*(X:ℝ)^2*
     exp (DI z)+
    8*(X:ℝ)^2*
     ((3*pSum z)^(2*R+1)/
      ((2*R+1).factorial:ℝ))+
    ((2*R+1:ℕ):ℝ)*
     (z:ℝ)^(2*R)*(3:ℝ)^(2*R)*
     (9*(X:ℝ)+(z:ℝ)^(2*R)):=by
 let w:=Bh (P:=A5 z)
  (Am L) (An L) (Ap L)
 let ell:=Du (P:=A5 z)
  (Am L) (An L) (Ap L)
 have hH:∀ p∈A5 z,p.Prime:=
  fun p hp↦(BI.mp hp).1
 have hA:A5 z⊆Nat.primesLE z:=
  fun _ hp↦mem_of_mem_erase hp
 have hL:1≤ z:=by omega
 have hF (p:A5 z)
   (u:ZMod (p:ℕ)×ZMod (p:ℕ)):
   0≤ w p u∧w p u≤ 1:=by
  dsimp [w]
  exact GLX
   (Am L p) (An L p) (Ap L p)
   (EJ L p).1
   (EJ L p).2
   (EK L p).1
   (EK L p).2
   (EL L p).1
   (EL L p).2 u
 have hC:∀ (p:A5 z) u,
   w p u+ell p u=1:=by
  intro p u
  simp [w,ell,Du]
 have hD:∀ (p:A5 z) u,0≤ ell p u:=
  fun p u↦sub_nonneg.mpr (hF p u).2
 have hE:∀ (p:A5 z) u,ell p u≤ 1:=
  fun p u↦sub_le_self _ (hF p u).1
 have hK:∀ p:A5 z,
   (Av (p:ℕ) (ell p)).card≤
    3*(p:ℕ):=by
  intro p
  dsimp [ell]
  exact Hz
   (Am L) (An L) (Ap L) p
 have hG:∀ p:A5 z,
   B4 ell p≤ 3/(p:ℝ):=
  Fj hH ell hE hK
 have hB:=
  Fm
   (P:=A5 z) (z:=z)
   hH w ell hC hD hE hK
   hA hG hL X R
 have hI:
   (∏p:A5 z,Au w p)≤
    exp (DI z):=by
  dsimp [w]
  exact Mb hz hM
 have hJ:
   8*(X:ℝ)^2*
     (∏p:A5 z,Au w p)≤
    8*(X:ℝ)^2*
     exp (DI z):=
  mul_le_mul_of_nonneg_left hI (by positivity)
 change B9 w X≤ _
 exact hB.trans
  (add_le_add (add_le_add hJ le_rfl) le_rfl)
lemma Mg
  {L z X R:ℕ} {al bt s:ℝ}
  (hB:0≤ al) (hC:al≤ 1)
  (hD:0≤ bt) (hE:bt≤ 1)
  (hP:0≤ s) (hQ:s≤ 1)
  (hz:2≤ z) (hT:z<L):
  B9
    (BH (P:=A5 z)
     (Aa L al) (Ac L bt)
     (Ad L s)) X≤
   8*(X:ℝ)^2*
     exp (DJ z)+
    8*(X:ℝ)^2*
     ((3*pSum z)^(2*R+1)/
      ((2*R+1).factorial:ℝ))+
    ((2*R+1:ℕ):ℝ)*
     (z:ℝ)^(2*R)*(3:ℝ)^(2*R)*
     (9*(X:ℝ)+(z:ℝ)^(2*R)):=by
 let w:=BH (P:=A5 z)
  (Aa L al) (Ac L bt) (Ad L s)
 let ell:=Dv (P:=A5 z)
  (Aa L al) (Ac L bt) (Ad L s)
 have hM:∀ p∈A5 z,p.Prime:=
  fun p hp↦(BI.mp hp).1
 have hL:∀ p∈A5 z,p≠2:=
  fun p hp↦(BI.mp hp).2.2
 have hA:A5 z⊆Nat.primesLE z:=
  fun _ hp↦mem_of_mem_erase hp
 have hS:1≤ z:=by omega
 have hJ (p:A5 z)
   (u:ZMod (p:ℕ)×ZMod (p:ℕ)):
   0≤ w p u∧w p u≤ 1:=by
  dsimp [w]
  exact GM
   (Aa L al p) (Ac L bt p)
   (Ad L s p)
   (Eg hB hC L p).1
   (Eg hB hC L p).2
   (Eh hD hE L p).1
   (Eh hD hE L p).2
   (Ei hP hQ L p).1
   (Ei hP hQ L p).2 u
 have hG:∀ (p:A5 z) u,
   w p u+ell p u=1:=by
  intro p u
  simp [w,ell,Dv]
 have hH:∀ (p:A5 z) u,0≤ ell p u:=
  fun p u↦sub_nonneg.mpr (hJ p u).2
 have hI:∀ (p:A5 z) u,ell p u≤ 1:=
  fun p u↦sub_le_self _ (hJ p u).1
 have hR:∀ p:A5 z,
   (Av (p:ℕ) (ell p)).card≤
    3*(p:ℕ):=by
  intro p
  dsimp [ell]
  exact I0 hM hL
   (Aa L al) (Ac L bt)
   (Ad L s) p
 have hK:∀ p:A5 z,
   B4 ell p≤ 3/(p:ℝ):=
  Fj hM ell hI hR
 have hF:=
  Fm
   (P:=A5 z) (z:=z)
   hM w ell hG hH hI hR
   hA hK hS X R
 have hN:
   (∏p:A5 z,Au w p)≤
    exp (DJ z):=by
  dsimp [w]
  exact Me
   hB hC hD hE hP hQ hz hT
 have hO:
   8*(X:ℝ)^2*
     (∏p:A5 z,Au w p)≤
    8*(X:ℝ)^2*
     exp (DJ z):=
  mul_le_mul_of_nonneg_left hN (by positivity)
 change B9 w X≤ _
 exact hF.trans
  (add_le_add (add_le_add hO le_rfl) le_rfl)
def D3
  (L z:ℕ):ℝ:=
 if L≤ z then DG L z
 else DI z
def Df
  (L z:ℕ) (al bt s:ℝ):ℝ:=
 if L≤ z then DH L z al bt s
 else DJ z
lemma Mh
  {L z X R:ℕ} (hL:2≤ L) (hz:2≤ z):
  B9
    (Bh (P:=A5 z)
     (Am L) (An L) (Ap L)) X≤
   8*(X:ℝ)^2*
     exp (D3 L z)+
    8*(X:ℝ)^2*
     ((3*pSum z)^(2*R+1)/
      ((2*R+1).factorial:ℝ))+
    ((2*R+1:ℕ):ℝ)*
     (z:ℝ)^(2*R)*(3:ℝ)^(2*R)*
     (9*(X:ℝ)+(z:ℝ)^(2*R)):=by
 by_cases hLz:L≤ z
 ·simpa [D3,hLz] using
   (MN
    (L:=L) (z:=z) (X:=X) (R:=R) hL hLz)
 ·have hA:z<L:=Nat.lt_of_not_ge hLz
  simpa [D3,hLz] using
   (Mf
    (L:=L) (z:=z) (X:=X) (R:=R) hz hA)
lemma IF
  {L z X R:ℕ} {al bt s:ℝ}
  (hA:0≤ al) (hB:al≤ 1)
  (hC:0≤ bt) (hD:bt≤ 1)
  (hE:0≤ s) (hF:s≤ 1)
  (hL:2≤ L) (hz:2≤ z):
  B9
    (BH (P:=A5 z)
     (Aa L al) (Ac L bt)
     (Ad L s)) X≤
   8*(X:ℝ)^2*
     exp (Df L z al bt s)+
    8*(X:ℝ)^2*
     ((3*pSum z)^(2*R+1)/
      ((2*R+1).factorial:ℝ))+
    ((2*R+1:ℕ):ℝ)*
     (z:ℝ)^(2*R)*(3:ℝ)^(2*R)*
     (9*(X:ℝ)+(z:ℝ)^(2*R)):=by
 by_cases hLz:L≤ z
 ·simpa [Df,hLz] using
   (MO
    (L:=L) (z:=z) (X:=X) (R:=R)
    hA hB hC hD hE hF hL hLz)
 ·have hG:z<L:=Nat.lt_of_not_ge hLz
  simpa [Df,hLz] using
   (Mg
    (L:=L) (z:=z) (X:=X) (R:=R)
    hA hB hC hD hE hF hz hG)
end
end E3.A3

-- SourceBoxAllCutoffs
namespace E3.A3
open Real
section
def FC
  (L z X R:ℕ):ℝ:=
 8*(X:ℝ)^2*
   exp (D3 L z)+
  8*(X:ℝ)^2*
   ((3*pSum z)^(2*R+1)/
    ((2*R+1).factorial:ℝ))+
  ((2*R+1:ℕ):ℝ)*
   (z:ℝ)^(2*R)*(3:ℝ)^(2*R)*
   (9*(X:ℝ)+(z:ℝ)^(2*R))
lemma Mi
  {L N z X R:ℕ} {A K:ℝ}
  (hL:3≤ L) (hX:0<X) (hz:2≤ z)
  (hA:0≤ A):
  ((Bi L N A K X).card:ℝ)≤
   BC L X A K*
    FC L z X R*
    BD L X (2*N/X^2):=by
 have hB:=
  MU
   (N:=N) (z:=z) (K:=K) hL hX hA
 have hE:=
  Mh
   (L:=L) (z:=z) (X:=X) (R:=R)
   (by omega:2≤ L) hz
 have hC:
   0≤ BC L X A K:=by
  unfold BC
  positivity
 have hD:
   0≤ BD L X (2*N/X^2):=by
  unfold BD
  positivity
 refine hB.trans ?_
 apply mul_le_mul_of_nonneg_right _ hD
 apply mul_le_mul_of_nonneg_left _ hC
 simpa [FC] using hE
end
end E3.A3

-- SieveSchedule
namespace E3.A3
def AV (j:ℕ):ℕ:=
 Nat.log 2 (j+1)+1
def A6 (j:ℕ):ℕ:=
 128*AV j^2
def Bv (j:ℕ):ℕ:=
 j/(16*A6 j)
def AD (j:ℕ):ℕ:=
 2^Bv j
def dy (j:ℕ):ℕ:=
 2^j
lemma El (j:ℕ):
  0<AV j:=by
 unfold AV
 omega
lemma Fn (j:ℕ):
  0<A6 j:=by
 have hh:=El j
 simp only [A6]
 exact Nat.mul_pos (by norm_num) (Nat.pow_pos hh)
lemma IG (j:ℕ):
  j+1<2^AV j:=by
 have h:=
  Nat.lt_pow_succ_log_self Nat.one_lt_two (j+1)
 simpa [AV] using h
lemma Mj (j:ℕ):
  AV j≤ j+1:=by
 have h:=
  Nat.log_lt_self 2 (show j+1≠0 by omega)
 unfold AV
 omega
lemma Fo
  {j:ℕ} (hA:32*A6 j≤ j):
  2≤ Bv j:=by
 unfold Bv
 have hR:=Fn j
 apply (Nat.le_div_iff_mul_le
  (Nat.mul_pos (by norm_num) hR)).2
 omega
lemma Mk (j:ℕ):
  16*A6 j*Bv j≤ j:=by
 unfold Bv
 have h:=
  Nat.div_mul_le_self j (16*A6 j)
 nlinarith
lemma Ml
  {j:ℕ} (hB:32*A6 j≤ j):
  j<32*A6 j*Bv j:=by
 let d:=16*A6 j
 let k:=Bv j
 have hd:0<d:=by
  dsimp [d]
  exact Nat.mul_pos (by norm_num) (Fn j)
 have hD:2≤ k:=
  Fo hB
 have hA:j % d+d*(j/d)=j:=
  Nat.mod_add_div j d
 have hE:j % d<d:=Nat.mod_lt j hd
 have hC:j<d*(k+1):=by
  have hk:j/d=k:=by
   rfl
  rw [hk] at hA
  calc
   j=j % d+d*k:=hA.symm
   _<d+d*k:=Nat.add_lt_add_right hE (d*k)
   _=d*(k+1):=by ring
 have hF:k+1≤ 2*k:=by omega
 calc
  j<d*(k+1):=hC
  _≤ d*(2*k):=Nat.mul_le_mul_left d hF
  _=32*A6 j*Bv j:=by
   dsimp [d,k]
   ring
lemma IH (j:ℕ):
  (AD j^(2*A6 j))^8≤
   dy j:=by
 have hA:=
  Mk j
 unfold AD dy
 rw [←pow_mul,←pow_mul]
 apply Nat.pow_le_pow_right (by norm_num)
 nlinarith
lemma Mm
  {j:ℕ} (hA:32*A6 j≤ j):
  ((3:ℕ)^(2*A6 j))^8≤
   dy j:=by
 unfold dy
 rw [←pow_mul]
 calc
  3^(2*A6 j*8)≤
    4^(2*A6 j*8):=
   Nat.pow_le_pow_left (by omega) _
  _=2^(32*A6 j):=by
   rw [show (4:ℕ)=2^2 by norm_num,←pow_mul]
   ring_nf
  _≤ 2^j:=
   Nat.pow_le_pow_right (by norm_num) hA
end E3.A3

-- SourceGlobalAssembly
namespace E3.A3
open Finset
section
def Em (j:ℕ):ℕ:=
 max 2 (AD j)
lemma Mn (j:ℕ):
  2≤ Em j:=by
 simp [Em]
lemma Mo
  {j:ℕ} (hj:2≤ AD j):
  Em j=AD j:=by
 exact max_eq_right hj
def Mp (L N j:ℕ):Prop:=
 2≤ AD j∧
  L≤ dy j∧
  2≤ 2*N/dy j^2
instance sourceScheduledGoodIndexDecidable (L N j:ℕ):
  Decidable (Mp L N j):=
 Classical.propDecidable _
def GR
  (L N:ℕ) (A K:ℝ) (j:ℕ):ℝ:=
 BC L (dy j) A K*
  FC
   L (Em j)
    (dy j) (A6 j)*
  BD
   L (dy j) (2*N/dy j^2)
lemma CP (j:ℕ):
  0<dy j:=by
 unfold dy
 positivity
lemma EM
  {j:ℕ} (hA:32*A6 j≤ j):
  2≤ AD j:=by
 have hk:2≤ Bv j:=
  Fo hA
 unfold AD
 calc
  2≤ 2^2:=by norm_num
  _≤ 2^Bv j:=
   Nat.pow_le_pow_right (by norm_num) hk
lemma Mq
  {L N j:ℕ} {A K:ℝ}
  (hL:3≤ L) (hA:0≤ A):
  ((Bi L N A K (dy j)).card:ℝ)≤
   GR L N A K j:=by
 exact Mi
  (L:=L) (N:=N) (z:=Em j)
  (X:=dy j) (R:=A6 j)
  (A:=A) (K:=K)
  hL (CP j)
  (Mn j) hA
end
end E3.A3

-- SourceSmallBlocks
namespace E3.A3
open Finset
section
lemma Mr
  {L N X:ℕ} {A K:ℝ} (hB:8*X<L):
  Bi L N A K X=∅:=by
 ext q
 constructor
 ·intro hq
  rw [Bi,mem_filter] at hq
  rcases hq with ⟨hC,_hXu,hD⟩
  rw [BG,mem_filter] at hC
  rcases hC.2 with
   ⟨_hcop,hE,_hscore,_hpair,_hexact,hA,
    _hbLower,_hbUpper,_hoddU,_hoddSum,_hoddD,
    _hrough,_hregular⟩
  omega
 ·simp
end
end E3.A3

-- SieveScheduleAsymptotic
namespace E3.A3
open Filter Real Asymptotics
section
def Dg:ℝ:=
 32768/log 2^2
lemma Ms:
  0<Dg:=by
 unfold Dg
 positivity [Real.log_pos (by norm_num:(1:ℝ)<2)]
lemma Mt
  {j:ℕ} (hj:1≤ j):
  (AV j:ℝ)≤
   2*(log (j+1:ℕ)/log 2):=by
 have hn:2≤ j+1:=by omega
 have hC:
   (Nat.log 2 (j+1):ℝ)≤
    log (j+1:ℕ)/log 2:=by
  simpa [Real.logb] using Real.natLog_le_logb (j+1) 2
 have hA:0<log (2:ℝ):=
  Real.log_pos (by norm_num)
 have hB:
   log (2:ℝ)≤ log (j+1:ℕ):=by
  exact Real.strictMonoOn_log.monotoneOn
   (by norm_num:(2:ℝ)∈Set.Ioi 0)
   (by
    simpa only [Set.mem_Ioi]
     using (show (0:ℝ)<(j+1:ℕ) by positivity))
   (by exact_mod_cast hn)
 have hD:
   (1:ℝ)≤ log (j+1:ℕ)/log 2:=by
  exact (le_div_iff₀ hA).2 (by simpa using hB)
 unfold AV
 push_cast
 norm_num [Nat.cast_add] at hC hD ⊢
 linarith
lemma GS
  {j:ℕ} (hj:1≤ j):
  (AV j:ℝ)^2≤
   4*log (j+1:ℕ)^2/log 2^2:=by
 have hA:=Mt hj
 have hB:0≤ (AV j:ℝ):=by positivity
 have hD:0<log (2:ℝ):=
  Real.log_pos (by norm_num)
 have hC:0≤ log (j+1:ℕ):=
  Real.log_natCast_nonneg _
 have hE:
   0≤ log (j+1:ℕ)/log 2:=by positivity
 have hF:=
  (sq_le_sq₀ hB
   (mul_nonneg (by norm_num) hE)).2 hA
 calc
  (AV j:ℝ)^2
    ≤ (2*(log (j+1:ℕ)/log 2))^2:=hF
  _=4*log (j+1:ℕ)^2/log 2^2:=by ring
lemma En:
  ∀ᶠ j:ℕ in atTop,32*A6 j≤ j:=by
 have hG:
   (fun x:ℝ↦Dg*log x^2)
     =o[atTop] (fun x:ℝ↦x):=
  Real.isLittleO_pow_log_id_atTop.const_mul_left
   Dg
 have hJ:
   ∀ᶠ x:ℝ in atTop,
    ‖Dg*log x^2‖≤ ‖x‖:=
  hG.eventuallyLE
 have hB:
   Tendsto (fun j:ℕ↦((j+1:ℕ):ℝ)) atTop atTop:=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
 have hK:
   ∀ᶠ j:ℕ in atTop,
    ‖Dg*
      log ((j+1:ℕ):ℝ)^2‖≤
     ‖((j+1:ℕ):ℝ)‖:=
  hJ.filter_mono hB
 filter_upwards [hK,eventually_ge_atTop 1] with j hL hj
 have hI:
   0<log ((j+1:ℕ):ℝ):=
  Real.log_pos (by exact_mod_cast (show 1<j+1 by omega))
 have hD:=Ms
 have hM:
   Dg*
     log ((j+1:ℕ):ℝ)^2≤
    ((j+1:ℕ):ℝ):=by
  simpa only [Real.norm_eq_abs,abs_mul,abs_pow,
   abs_of_pos hD,abs_of_pos hI,
   abs_of_pos (show (0:ℝ)<(j+1:ℕ) by positivity)]
   using hL
 have hF:=GS hj
 have hN:
   (32*A6 j:ℕ)<j+1:=by
  have hE:
    (4096:ℝ)*(AV j:ℝ)^2<
     Dg*
      log ((j+1:ℕ):ℝ)^2:=by
   unfold Dg
   have hH:
     0<log (2:ℝ)^2:=sq_pos_of_pos
      (Real.log_pos (by norm_num))
   calc
    (4096:ℝ)*(AV j:ℝ)^2
      ≤ 4096*
        (4*log ((j+1:ℕ):ℝ)^2/
         log 2^2):=
       mul_le_mul_of_nonneg_left hF (by norm_num)
    _=16384*log ((j+1:ℕ):ℝ)^2/
        log 2^2:=by ring
    _<32768/log 2^2*
       log ((j+1:ℕ):ℝ)^2:=by
       field_simp
       nlinarith [sq_pos_of_pos hI]
  have hC:
    ((32*A6 j:ℕ):ℝ)<
     ((j+1:ℕ):ℝ):=by
   have hA:=hE.trans_le hM
   norm_num [A6,Nat.cast_add] at hA ⊢
   nlinarith
  exact_mod_cast hC
 omega
end
end E3.A3

-- SieveScheduleErrors
namespace E3.A3
open Filter Real Asymptotics
open scoped BigOperators
section
lemma E1 (j:ℕ):
  AD j≤ dy j:=by
 unfold AD dy Bv
 exact Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)
def Fp:ℝ:=
 |Mertens.Weight.prime.M|+
  (log 4+3)/log 4
lemma Mu
  {j:ℕ} (hB:32*A6 j≤ j):
  pSum (AD j)≤
   (AV j:ℝ)+Fp:=by
 have hk:2≤ Bv j:=
  Fo hB
 have hS:4≤ AD j:=by
  unfold AD
  calc
   4=2^2:=by norm_num
   _≤ 2^Bv j:=
    Nat.pow_le_pow_right (by norm_num) hk
 have hT:(0:ℝ)<AD j:=by positivity
 have hE:(0:ℝ)<j:=by
  have hR:=Fn j
  exact_mod_cast (show 0<j by omega)
 have hM:0<log (AD j:ℝ):=
  Real.log_pos (by exact_mod_cast (show 1<AD j by omega))
 have hG:0<log (4:ℝ):=
  Real.log_pos (by norm_num)
 have hK:
   log (4:ℝ)≤ log (AD j:ℝ):=
  Real.strictMonoOn_log.monotoneOn
   (by norm_num)
   (by simpa only [Set.mem_Ioi] using hT)
   (by exact_mod_cast hS)
 have hF:log (2:ℝ)<1:=by
  linarith [Real.log_two_lt_d9]
 have hL:
   log (AD j:ℝ)≤ (j:ℝ):=by
  have hU:=E1 j
  have hQ:(0:ℝ)<dy j:=by
   simp [dy]
  have hN:
    log (AD j:ℝ)≤ log (dy j:ℝ):=
   Real.strictMonoOn_log.monotoneOn
    (by simpa only [Set.mem_Ioi] using hT)
    (by simpa only [Set.mem_Ioi] using hQ)
    (by exact_mod_cast hU)
  have hP:
    log (dy j:ℝ)=(j:ℝ)*log 2:=by
   simp [dy,Real.log_pow]
  rw [hP] at hN
  nlinarith [Real.log_pos (by norm_num:(1:ℝ)<2)]
 have hJ:
   log (log (AD j:ℝ))≤ log (j:ℝ):=
  Real.strictMonoOn_log.monotoneOn
   (by simpa only [Set.mem_Ioi] using hM)
   (by simpa only [Set.mem_Ioi] using hE)
   hL
 have hD:
   (j:ℝ)<((2^AV j:ℕ):ℝ):=by
  exact_mod_cast
   (show j<2^AV j by
    exact (Nat.lt_succ_self j).trans (IG j))
 have hI:
   log (j:ℝ)<(AV j:ℝ)*log 2:=by
  have hO:(0:ℝ)<((2^AV j:ℕ):ℝ):=by
   positivity
  have h:=
   Real.strictMonoOn_log
    (by simpa only [Set.mem_Ioi] using hE)
    (by simpa only [Set.mem_Ioi] using hO)
    hD
  simpa [Real.log_pow] using h
 have hH:
   log (j:ℝ)≤ (AV j:ℝ):=by
  have hh:(0:ℝ)<AV j:=by
   exact_mod_cast El j
  nlinarith
 have hC:
   (log 4+3)/log (AD j:ℝ)≤
    (log 4+3)/log 4:=by
  exact div_le_div_of_nonneg_left
   (by positivity [Real.log_pos (by norm_num:(1:ℝ)<4)])
   hG hK
 have hm:
   Mertens.Weight.prime.M≤
    |Mertens.Weight.prime.M|:=
  le_abs_self _
 have hA:=FZ (show 2≤ AD j by omega)
 unfold Fp
 linarith
lemma Mv:
  Tendsto AV atTop atTop:=by
 refine tendsto_atTop.2 ?_
 intro C
 filter_upwards [eventually_ge_atTop (2^C)] with j hj
 have hB:2^C≤ j+1:=hj.trans (Nat.le_succ j)
 have hA:
   C≤ Nat.log 2 (j+1):=
  (Nat.le_log_of_pow_le (by norm_num) hB)
 unfold AV
 omega
lemma Mw:
  ∀ᶠ j:ℕ in atTop,
   2*Fp≤ (AV j:ℝ):=by
 obtain ⟨C,hC⟩:=
  exists_nat_ge (2*Fp)
 have hA:
   ∀ᶠ j:ℕ in atTop,C≤ AV j:=
  (Mv.eventually (eventually_ge_atTop C))
 filter_upwards [hA] with j hj
 exact hC.trans (by exact_mod_cast hj)
lemma Mx:
  ∀ᶠ j:ℕ in atTop,
   3*pSum (AD j)≤
    (9/2:ℝ)*AV j:=by
 filter_upwards
  [En,
   Mw] with j hA hC
 have hB:=
  Mu hA
 linarith
def DK (j:ℕ):ℝ:=
 (3*pSum (AD j))^(2*A6 j+1)/
  ((2*A6 j+1).factorial:ℝ)
lemma My
  {j:ℕ}
  (hμ:
   3*pSum (AD j)≤
    (9/2:ℝ)*AV j):
  DK j≤
   (1/4:ℝ)^A6 j:=by
 let μ:ℝ:=3*pSum (AD j)
 let R:ℕ:=A6 j
 have hE:0≤ μ:=by
  dsimp [μ]
  exact mul_nonneg (by norm_num) (Ki _)
 have hh:(1:ℝ)≤ AV j:=by
  exact_mod_cast El j
 have hR:1≤ R:=by
  dsimp [R]
  exact Fn j
 have hA:
   (R:ℝ)=128*(AV j:ℝ)^2:=by
  simp [R,A6]
 have hF:μ≤ (R:ℝ):=by
  dsimp [μ] at hμ ⊢
  rw [hA]
  nlinarith [sq_nonneg ((AV j:ℝ)-1)]
 have hG:μ^2≤ (R:ℝ)/4:=by
  have hD:μ≤ (9/2:ℝ)*AV j:=by
   simpa [μ] using hμ
  have hB:
    μ^2≤ ((9/2:ℝ)*AV j)^2:=
   (sq_le_sq₀ hE
    (mul_nonneg (by norm_num)
     (by positivity:0≤ (AV j:ℝ)))).2 hD
  rw [hA]
  nlinarith [sq_nonneg (AV j:ℝ)]
 have hC:=
  MM
   hE hR hF hG
 change
  (3*pSum (AD j))^
     (2*A6 j+1)/
    ((2*A6 j+1).factorial:ℝ)≤
   (1/4:ℝ)^A6 j at hC
 exact hC
lemma Mz:
  ∀ᶠ j:ℕ in atTop,
   DK j≤
    (1/4:ℝ)^A6 j:=by
 filter_upwards
  [Mx] with j hj
 exact My hj
lemma N0 (j:ℕ):
  (1/4:ℝ)^A6 j≤
   1/((j+1:ℕ):ℝ)^8:=by
 have hB:=El j
 have hA:
   8*AV j≤ 2*A6 j:=by
  simp only [A6]
  nlinarith [show 1≤ AV j by omega]
 have hD:
   (j+1)^8≤ 4^A6 j:=by
  calc
   (j+1)^8≤ (2^AV j)^8:=
    Nat.pow_le_pow_left (Nat.le_of_lt (IG j)) _
   _=2^(8*AV j):=by
    rw [←pow_mul]
    congr 1
    omega
   _≤ 2^(2*A6 j):=
    Nat.pow_le_pow_right (by norm_num) hA
   _=4^A6 j:=by
    rw [show (4:ℕ)=2^2 by norm_num,←pow_mul]
 have hC:(0:ℝ)<(4:ℝ)^A6 j:=
  pow_pos (by norm_num) _
 have hE:(0:ℝ)<(((j+1:ℕ):ℝ)^8):=
  pow_pos (by exact_mod_cast (Nat.zero_lt_succ j)) _
 rw [div_pow]
 norm_num only [one_pow]
 apply (div_le_div_iff₀ hC hE).2
 norm_num only [one_mul]
 exact_mod_cast hD
lemma GTX:
  ∀ᶠ j:ℕ in atTop,
   DK j≤
    1/((j+1:ℕ):ℝ)^8:=by
 filter_upwards
  [Mz] with j hj
 exact hj.trans (N0 j)
lemma N1 (j:ℕ):
  ((AD j^(2*A6 j):ℕ):ℝ)≤
   (dy j:ℝ)^(1/8:ℝ):=by
 rw [show (1/8:ℝ)=(8:ℝ)⁻¹ by norm_num]
 apply (Real.le_rpow_inv_iff_of_pos
  (by positivity:0≤
   ((AD j^(2*A6 j):ℕ):ℝ))
  (by positivity:0≤ (dy j:ℝ))
  (by norm_num:(0:ℝ)<8)).2
 exact_mod_cast IH j
lemma N2
  {j:ℕ} (hA:32*A6 j≤ j):
  (((3:ℕ)^(2*A6 j):ℕ):ℝ)≤
   (dy j:ℝ)^(1/8:ℝ):=by
 rw [show (1/8:ℝ)=(8:ℝ)⁻¹ by norm_num]
 apply (Real.le_rpow_inv_iff_of_pos
  (by positivity:0≤
   (((3:ℕ)^(2*A6 j):ℕ):ℝ))
  (by positivity:0≤ (dy j:ℝ))
  (by norm_num:(0:ℝ)<8)).2
 exact_mod_cast Mm hA
lemma N3 (j:ℕ):
  AD j^(2*A6 j)≤ dy j:=by
 have hC:=IH j
 have hA:
   1≤ AD j^(2*A6 j):=by
  have hB:
    0<AD j^(2*A6 j):=
   Nat.pow_pos (by simp [AD])
  omega
 exact (le_self_pow hA (by norm_num:(8:ℕ)≠0)).trans hC
def Dh (j:ℕ):ℝ:=
 ((2*A6 j+1:ℕ):ℝ)*
  ((AD j:ℝ)^(2*A6 j))*
  ((3:ℝ)^(2*A6 j))*
  (9*(dy j:ℝ)+
   (AD j:ℝ)^(2*A6 j))
lemma N4:
  ∀ᶠ j:ℕ in atTop,
   2570*(((j+1:ℕ):ℝ)^10)≤
    (dy j:ℝ)^(3/4:ℝ):=by
 have hb:0<log (2:ℝ)/2:=by
  positivity [Real.log_pos (by norm_num:(1:ℝ)<2)]
 have hE:
   (fun x:ℝ↦2570*x^10)
     =o[atTop]
    (fun x:ℝ↦exp ((log 2/2)*x)):=
  (isLittleO_pow_exp_pos_mul_atTop 10 hb).const_mul_left 2570
 have hK:
   ∀ᶠ x:ℝ in atTop,
    ‖2570*x^10‖≤
     ‖exp ((log 2/2)*x)‖:=
  hE.eventuallyLE
 have hA:
   Tendsto (fun j:ℕ↦((j+1:ℕ):ℝ)) atTop atTop:=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
 have hL:
   ∀ᶠ j:ℕ in atTop,
    ‖2570*(((j+1:ℕ):ℝ)^10)‖≤
     ‖exp ((log 2/2)*((j+1:ℕ):ℝ))‖:=
  hK.filter_mono hA
 filter_upwards [hL,eventually_ge_atTop 2] with j hM hj
 have hG:
   0≤ 2570*(((j+1:ℕ):ℝ)^10):=by positivity
 have hB:
   0<exp ((log 2/2)*((j+1:ℕ):ℝ)):=
  exp_pos _
 have hN:
   2570*(((j+1:ℕ):ℝ)^10)≤
    exp ((log 2/2)*((j+1:ℕ):ℝ)):=by
  simpa only [Real.norm_eq_abs,abs_of_nonneg hG,
   abs_of_pos hB] using hM
 have hF:0<log (2:ℝ):=
  Real.log_pos (by norm_num)
 have hD:(2:ℝ)≤ j:=by exact_mod_cast hj
 have hH:
   0≤ ((j:ℝ)-2)*log 2:=
  mul_nonneg (sub_nonneg.mpr hD) hF.le
 have hC:
   (log 2/2)*((j+1:ℕ):ℝ)≤
    (3/4:ℝ)*((j:ℝ)*log 2):=by
  push_cast
  nlinarith
 have hJ:(0:ℝ)<(dy j:ℝ):=by
  simp [dy]
 have hI:
   (dy j:ℝ)^(3/4:ℝ)=
    exp ((3/4:ℝ)*((j:ℝ)*log 2)):=by
  rw [Real.rpow_def_of_pos hJ]
  congr 1
  simp [dy,Real.log_pow]
  ring
 rw [hI]
 exact hN.trans (Real.exp_le_exp.mpr hC)
lemma N5
  {j:ℕ}
  (hF:32*A6 j≤ j)
  (hK:
   2570*(((j+1:ℕ):ℝ)^10)≤
    (dy j:ℝ)^(3/4:ℝ)):
  Dh j≤
   (dy j:ℝ)^2/
    (((j+1:ℕ):ℝ)^8):=by
 have hD:(0:ℝ)<(dy j:ℝ):=by
  simp [dy]
 have hH:(0:ℝ)<((j+1:ℕ):ℝ):=by
  exact_mod_cast Nat.zero_lt_succ j
 have hA:
   (AD j:ℝ)^(2*A6 j)≤
    (dy j:ℝ)^(1/8:ℝ):=by
  simpa only [Nat.cast_pow] using
   N1 j
 have hC:
   (3:ℝ)^(2*A6 j)≤
    (dy j:ℝ)^(1/8:ℝ):=by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
   N2 hF
 have hB:
   (AD j:ℝ)^(2*A6 j)≤
    (dy j:ℝ):=by
  exact_mod_cast N3 j
 have hI:
   2*A6 j+1≤ 257*(j+1)^2:=by
  have hh:=Mj j
  have hM:
    AV j^2≤ (j+1)^2:=
   Nat.pow_le_pow_left hh 2
  have hG:
    1≤ AV j^2:=by
   have:=El j
   nlinarith
  calc
   2*A6 j+1=
     256*AV j^2+1:=by
      simp [A6]
      ring
   _≤ 257*AV j^2:=by
    omega
   _≤ 257*(j+1)^2:=
    Nat.mul_le_mul_left 257 hM
 have hm:
   (((2*A6 j+1:ℕ):ℝ))≤
    257*(((j+1:ℕ):ℝ)^2):=by
  exact_mod_cast hI
 have hE:
   9*(dy j:ℝ)+
     (AD j:ℝ)^(2*A6 j)≤
    10*(dy j:ℝ):=by
  linarith
 have hL:
   (dy j:ℝ)^(1/8:ℝ)*
     (dy j:ℝ)^(1/8:ℝ)*
     (dy j:ℝ)=
    (dy j:ℝ)^(5/4:ℝ):=by
  calc
   (dy j:ℝ)^(1/8:ℝ)*
      (dy j:ℝ)^(1/8:ℝ)*
      (dy j:ℝ)
     =
    (dy j:ℝ)^((1/8:ℝ)+1/8)*
      (dy j:ℝ)^(1:ℝ):=by
       rw [Real.rpow_add hD,Real.rpow_one]
   _=(dy j:ℝ)^
      (((1/8:ℝ)+1/8)+1):=by
       rw [←Real.rpow_add hD]
   _=(dy j:ℝ)^(5/4:ℝ):=by
       congr 1
       norm_num
 have hJ:
   Dh j≤
    2570*(((j+1:ℕ):ℝ)^2)*
     (dy j:ℝ)^(5/4:ℝ):=by
  unfold Dh
  calc
   (((2*A6 j+1:ℕ):ℝ))*
      (AD j:ℝ)^(2*A6 j)*
      (3:ℝ)^(2*A6 j)*
      (9*(dy j:ℝ)+
       (AD j:ℝ)^(2*A6 j))
     ≤
    (257*(((j+1:ℕ):ℝ)^2))*
      (AD j:ℝ)^(2*A6 j)*
      (3:ℝ)^(2*A6 j)*
      (9*(dy j:ℝ)+
       (AD j:ℝ)^(2*A6 j)):=by
       gcongr
   _≤
    (257*(((j+1:ℕ):ℝ)^2))*
      (dy j:ℝ)^(1/8:ℝ)*
      (dy j:ℝ)^(1/8:ℝ)*
      (10*(dy j:ℝ)):=by
       gcongr
   _=
    2570*(((j+1:ℕ):ℝ)^2)*
     (dy j:ℝ)^(5/4:ℝ):=by
      rw [←hL]
      ring
 apply (le_div_iff₀ (pow_pos hH 8)).2
 calc
  Dh j*
     (((j+1:ℕ):ℝ)^8)
    ≤
   (2570*(((j+1:ℕ):ℝ)^2)*
     (dy j:ℝ)^(5/4:ℝ))*
    (((j+1:ℕ):ℝ)^8):=
   mul_le_mul_of_nonneg_right hJ (by positivity)
  _=
   (2570*(((j+1:ℕ):ℝ)^10))*
    (dy j:ℝ)^(5/4:ℝ):=by ring
  _≤
   (dy j:ℝ)^(3/4:ℝ)*
    (dy j:ℝ)^(5/4:ℝ):=
   mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (by positivity) _)
  _=(dy j:ℝ)^2:=by
   rw [←Real.rpow_add hD]
   norm_num [Real.rpow_natCast]
lemma GU:
  ∀ᶠ j:ℕ in atTop,
   Dh j≤
    (dy j:ℝ)^2/
     (((j+1:ℕ):ℝ)^8):=by
 filter_upwards
  [En,
   N4]
   with j hA hB
 exact
  N5
   hA hB
end
end E3.A3

-- ProductEnvelopePowers
namespace E3.A3
open Real
section
def DL:ℝ:=
 exp (-(5/2:ℝ)*
   Mertens.Weight.prime.M+
  (5/2:ℝ)*((log 4+3)/log 2)+
  11/4+3/8)
def DM:ℝ:=
 exp (-(5/2:ℝ)*
   Mertens.Weight.prime.M+
  (5/2:ℝ)*((log 4+3)/log 2)+
  11/4)
lemma GV:
  0<DL:=by
 unfold DL
 positivity
lemma GW:
  0<DM:=by
 unfold DM
 positivity
private lemma Eo
  {n:ℕ} (hn:2≤ n):
  1/log (n:ℝ)≤ 1/log 2:=by
 have hA:0<log (2:ℝ):=log_pos (by norm_num)
 have hB:log (2:ℝ)≤ log (n:ℝ):=by
  exact Real.strictMonoOn_log.monotoneOn
   (by norm_num)
   (by
    simpa only [Set.mem_Ioi]
     using (show (0:ℝ)<(n:ℕ) by positivity))
   (by exact_mod_cast hn)
 exact one_div_le_one_div_of_le hA hB
lemma N6
  {L z:ℕ} (hL:2≤ L) (hz:2≤ z):
  exp (DG L z)≤
   DL*
    log (z:ℝ)^(-(7/4:ℝ))*
    log (L:ℝ)^(-(3/4:ℝ)):=by
 have hI:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hJ:0<log (z:ℝ):=
  log_pos (by exact_mod_cast (show 1<z by omega))
 have hF:=Eo hL
 have hG:=Eo hz
 have hA:(2:ℝ)≤ L:=by exact_mod_cast hL
 have hE:
   DG L z≤
    -(7/4:ℝ)*log (log (z:ℝ)) -
     (3/4:ℝ)*log (log (L:ℝ))+
     (-(5/2:ℝ)*
       Mertens.Weight.prime.M+
      (5/2:ℝ)*((log 4+3)/log 2)+
      11/4+3/8):=by
  unfold DG Cj
   Ck
  have hB:0≤ log (4:ℝ)+3:=by positivity
  have hD:
    (log 4+3)/log (z:ℝ)≤
     (log 4+3)/log 2:=by
   simpa [div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left hG hB
  have hC:
    (log 4+3)/log (L:ℝ)≤
     (log 4+3)/log 2:=by
   simpa [div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left hF hB
  have hH:3/(4*(L:ℝ))≤ 3/8:=by
   apply (div_le_div_iff₀ (by positivity:(0:ℝ)<4*L)
    (by norm_num:(0:ℝ)<8)).2
   nlinarith
  nlinarith
 refine (exp_le_exp.mpr hE).trans_eq ?_
 unfold DL
 rw [Real.rpow_def_of_pos hJ,Real.rpow_def_of_pos hI]
 rw [←exp_add,←exp_add]
 congr 1
 ring
lemma N7
  {z:ℕ} (hz:2≤ z):
  exp (DI z)≤
   DM*
    log (z:ℝ)^(-(5/2:ℝ)):=by
 have hE:0<log (z:ℝ):=
  log_pos (by exact_mod_cast (show 1<z by omega))
 have hD:=Eo hz
 have hC:
   DI z≤
    -(5/2:ℝ)*log (log (z:ℝ))+
     (-(5/2:ℝ)*
       Mertens.Weight.prime.M+
      (5/2:ℝ)*((log 4+3)/log 2)+
      11/4):=by
  unfold DI Cj
   Ck
  have hA:0≤ log (4:ℝ)+3:=by positivity
  have hB:
    (log 4+3)/log (z:ℝ)≤
     (log 4+3)/log 2:=by
   simpa [div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left hD hA
  nlinarith
 refine (exp_le_exp.mpr hC).trans_eq ?_
 unfold DM
 rw [Real.rpow_def_of_pos hE,←exp_add]
 congr 1
 ring
def DN (al bt s:ℝ):ℝ:=
 let a:=al+bt+s-3
 let b:=1-al-bt-s
 exp ((a+b)*Mertens.Weight.prime.M+
  (|a|+|b|)*((log 4+3)/log 2)+
  3+|b|/2)
def DO:ℝ:=
 exp (-2*Mertens.Weight.prime.M+
  2*((log 4+3)/log 2)+3)
lemma GX (al bt s:ℝ):
  0<DN al bt s:=by
 unfold DN
 positivity
lemma GY:
  0<DO:=by
 unfold DO
 positivity
lemma N8
  {L z:ℕ} {al bt s:ℝ}
  (hL:2≤ L) (hz:2≤ z):
  exp (DH L z al bt s)≤
   DN al bt s*
    log (z:ℝ)^(al+bt+s-3)*
    log (L:ℝ)^(1-al-bt-s):=by
 let a:=al+bt+s-3
 let b:=1-al-bt-s
 have hH:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hI:0<log (z:ℝ):=
  log_pos (by exact_mod_cast (show 1<z by omega))
 have hE:=Eo hL
 have hF:=Eo hz
 have hD:
   DH L z al bt s≤
    a*log (log (z:ℝ))+
     b*log (log (L:ℝ))+
     ((a+b)*Mertens.Weight.prime.M+
      (|a|+|b|)*((log 4+3)/log 2)+
      3+|b|/2):=by
  unfold DH Cj
   Ck
  dsimp [a,b]
  have hA:0≤ log (4:ℝ)+3:=by positivity
  have hC:
    (log 4+3)/log (z:ℝ)≤
     (log 4+3)/log 2:=by
   simpa [div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left hF hA
  have hB:
    (log 4+3)/log (L:ℝ)≤
     (log 4+3)/log 2:=by
   simpa [div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left hE hA
  have hG:
    |1-al-bt-s|/(L:ℝ)≤
     |1-al-bt-s|/2:=by
   exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num)
    (by exact_mod_cast hL)
  nlinarith [mul_le_mul_of_nonneg_left hC
   (abs_nonneg (al+bt+s-3)),
   mul_le_mul_of_nonneg_left hB
    (abs_nonneg (1-al-bt-s))]
 refine (exp_le_exp.mpr hD).trans_eq ?_
 unfold DN
 dsimp [a,b]
 rw [Real.rpow_def_of_pos hI,Real.rpow_def_of_pos hH]
 rw [←exp_add,←exp_add]
 congr 1
 ring
lemma N9
  {z:ℕ} (hz:2≤ z):
  exp (DJ z)≤
   DO*
    log (z:ℝ)^(-2:ℝ):=by
 have hE:0<log (z:ℝ):=
  log_pos (by exact_mod_cast (show 1<z by omega))
 have hD:=Eo hz
 have hC:
   DJ z≤
    -2*log (log (z:ℝ))+
     (-2*Mertens.Weight.prime.M+
      2*((log 4+3)/log 2)+3):=by
  unfold DJ Cj
   Ck
  have hA:0≤ log (4:ℝ)+3:=by positivity
  have hB:
    (log 4+3)/log (z:ℝ)≤
     (log 4+3)/log 2:=by
   simpa [div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left hD hA
  nlinarith
 refine (exp_le_exp.mpr hC).trans_eq ?_
 unfold DO
 rw [Real.rpow_def_of_pos hE,←exp_add]
 congr 1
 ring
end
end E3.A3

-- SieveScheduleLog
namespace E3.A3
open Real
section
lemma DP (j:ℕ):
  log (dy j:ℝ)=(j:ℝ)*log 2:=by
 simp [dy,Real.log_pow]
lemma II (j:ℕ):
  log (AD j:ℝ)=
   (Bv j:ℝ)*log 2:=by
 simp [AD,Real.log_pow]
lemma GZ
  {j:ℕ} (hA:32*A6 j≤ j):
  0<log (AD j:ℝ):=by
 have hk:=Fo hA
 rw [II]
 positivity [Real.log_pos (by norm_num:(1:ℝ)<2)]
lemma NA
  {j:ℕ} (hA:32*A6 j≤ j):
  log (dy j:ℝ)<
   (4096:ℝ)*(AV j:ℝ)^2*
    log (AD j:ℝ):=by
 have hC:=
  Ml hA
 have hE:
   (j:ℝ)<
    32*(A6 j:ℝ)*
     (Bv j:ℝ):=by
  exact_mod_cast hC
 have hB:0<log (2:ℝ):=
  Real.log_pos (by norm_num)
 rw [DP,II]
 have hD:
   (A6 j:ℝ)=
    128*(AV j:ℝ)^2:=by
  simp [A6]
 rw [hD] at hE
 nlinarith
lemma IJ
  {j:ℕ} (hA:32*A6 j≤ j):
  log (dy j:ℝ)/
    log (AD j:ℝ)≤
   (4096:ℝ)*(AV j:ℝ)^2:=by
 exact (div_le_iff₀ (GZ hA)).2
  (NA hA).le
lemma Cl
  {x z H r:ℝ}
  (hx:0<x) (hz:0<z) (hH:1≤ H) (hr:0≤ r)
  (hE:x/z≤ H):
  z^(-r)≤ H^r*x^(-r):=by
 have hA:0<H:=zero_lt_one.trans_le hH
 have hC:x≤ H*z:=
  (div_le_iff₀ hz).1 hE
 have hB:x/H≤ z:=by
  exact (div_le_iff₀ hA).2 (by simpa [mul_comm] using hC)
 have hD:=
  Real.rpow_le_rpow_of_nonpos (div_pos hx hA)
   hB (neg_nonpos.mpr hr)
 rw [Real.div_rpow hx.le hA.le,Real.rpow_neg hA.le] at hD
 simpa [div_inv_eq_mul,mul_comm] using hD
end
end E3.A3

-- ScheduledProductBounds
namespace E3.A3
open Real
section
def A4 (j:ℕ):ℝ:=
 4096*(AV j:ℝ)^2
lemma Br (j:ℕ):
  1≤ A4 j:=by
 unfold A4
 have hh:(1:ℝ)≤ AV j:=by
  exact_mod_cast El j
 nlinarith [sq_nonneg ((AV j:ℝ)-1)]
lemma NB
  {L X:ℕ} (hX:2≤ X) (hC:L≤ 8*X):
  log (L:ℝ)/log (X:ℝ)≤ 4:=by
 by_cases hB:L=0
 ·simp [hB]
 have hH:0<log (X:ℝ):=
  log_pos (by exact_mod_cast (show 1<X by omega))
 have hD:(0:ℝ)<L:=by exact_mod_cast Nat.pos_of_ne_zero hB
 have hA:(0:ℝ)<((8*X:ℕ):ℝ):=by positivity
 have hI:
   log (L:ℝ)≤ log ((8*X:ℕ):ℝ):=
  Real.strictMonoOn_log.monotoneOn
   (by simpa only [Set.mem_Ioi] using hD)
   (by simpa only [Set.mem_Ioi] using hA)
   (by exact_mod_cast hC)
 have hF:
   log (2:ℝ)≤ log (X:ℝ):=
  Real.strictMonoOn_log.monotoneOn
   (by norm_num)
   (by simpa only [Set.mem_Ioi] using (show (0:ℝ)<X by positivity))
   (by exact_mod_cast hX)
 have hG:
   log (8:ℝ)=3*log 2:=by
  rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
  norm_num
 have hE:
   log (L:ℝ)≤ 4*log (X:ℝ):=by
  norm_num at hI
  rw [Real.log_mul (by norm_num:(8:ℝ)≠0)
   (by positivity:(X:ℝ)≠0),hG] at hI
  nlinarith
 exact (div_le_iff₀ hH).2 (by nlinarith)
lemma NC
  {L X:ℕ} (hX:2≤ X) (hC:L≤ 16*X):
  log (L:ℝ)/log (X:ℝ)≤ 5:=by
 by_cases hB:L=0
 ·simp [hB]
 have hH:0<log (X:ℝ):=
  log_pos (by exact_mod_cast (show 1<X by omega))
 have hD:(0:ℝ)<L:=by exact_mod_cast Nat.pos_of_ne_zero hB
 have hA:(0:ℝ)<((16*X:ℕ):ℝ):=by positivity
 have hI:
   log (L:ℝ)≤ log ((16*X:ℕ):ℝ):=
  Real.strictMonoOn_log.monotoneOn
   (by simpa only [Set.mem_Ioi] using hD)
   (by simpa only [Set.mem_Ioi] using hA)
   (by exact_mod_cast hC)
 have hG:
   log (2:ℝ)≤ log (X:ℝ):=
  Real.strictMonoOn_log.monotoneOn
   (by norm_num)
   (by simpa only [Set.mem_Ioi] using (show (0:ℝ)<X by positivity))
   (by exact_mod_cast hX)
 have hF:
   log (16:ℝ)=4*log 2:=by
  rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]
  norm_num
 have hE:
   log (L:ℝ)≤ 5*log (X:ℝ):=by
  norm_num at hI
  rw [Real.log_mul (by norm_num:(16:ℝ)≠0)
   (by positivity:(X:ℝ)≠0),hF] at hI
  nlinarith
 exact (div_le_iff₀ hH).2 (by nlinarith)
def AX:ℝ:=
 DL+
  DM*(4:ℝ)^(3/4:ℝ)
lemma Di:
  0<AX:=by
 unfold AX
 positivity [GV,
  GW]
lemma ND
  {L j:ℕ} (hL:3≤ L)
  (hJ:32*A6 j≤ j)
  (hB:L≤ 8*dy j):
  exp (D3 L (AD j))≤
   AX*
    log (dy j:ℝ)^(-(7/4:ℝ))*
    log (L:ℝ)^(-(3/4:ℝ))*
    A4 j^(5/2:ℝ):=by
 have hz:2≤ AD j:=
  EM hJ
 have hX:2≤ dy j:=
  hz.trans (E1 j)
 have hM:0<log (dy j:ℝ):=
  log_pos (by exact_mod_cast (show 1<dy j by omega))
 have hN:0<log (AD j:ℝ):=
  GZ hJ
 have hK:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hH:=Br j
 have hP:
   log (dy j:ℝ)/log (AD j:ℝ)≤
    A4 j:=by
  simpa [A4] using
   IJ hJ
 by_cases hLz:L≤ AD j
 ·rw [D3,if_pos hLz]
  have hD:=
   N6
    (show 2≤ L by omega) hz
  have hG:=
   Cl hM hN hH
    (by norm_num:(0:ℝ)≤ 7/4) hP
  have hA:
    A4 j^(7/4:ℝ)≤
     A4 j^(5/2:ℝ):=
   Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
  have hI:
    log (AD j:ℝ)^(-(7/4:ℝ))≤
     A4 j^(5/2:ℝ)*
      log (dy j:ℝ)^(-(7/4:ℝ)):=
   hG.trans
    (mul_le_mul_of_nonneg_right hA
     (Real.rpow_nonneg hM.le _))
  calc
   exp (DG L (AD j))
     ≤ DL*
       log (AD j:ℝ)^(-(7/4:ℝ))*
       log (L:ℝ)^(-(3/4:ℝ)):=hD
   _≤ DL*
      (A4 j^(5/2:ℝ)*
       log (dy j:ℝ)^(-(7/4:ℝ)))*
      log (L:ℝ)^(-(3/4:ℝ)):=by
     exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hI
       GV.le)
      (Real.rpow_nonneg hK.le _)
   _≤ AX*
      log (dy j:ℝ)^(-(7/4:ℝ))*
      log (L:ℝ)^(-(3/4:ℝ))*
      A4 j^(5/2:ℝ):=by
     have hc:
       DL≤
        AX:=by
      unfold AX
      exact le_add_of_nonneg_right
       (mul_nonneg GW.le
        (Real.rpow_nonneg (by norm_num) _))
     have hO:
       0≤ log (dy j:ℝ)^(-(7/4:ℝ))*
        log (L:ℝ)^(-(3/4:ℝ))*
        A4 j^(5/2:ℝ):=by
      exact mul_nonneg
       (mul_nonneg (Real.rpow_nonneg hM.le _)
        (Real.rpow_nonneg hK.le _))
       (Real.rpow_nonneg (zero_le_one.trans hH) _)
     calc
      DL*
         (A4 j^(5/2:ℝ)*
          log (dy j:ℝ)^(-(7/4:ℝ)))*
         log (L:ℝ)^(-(3/4:ℝ))=
        DL*
         (log (dy j:ℝ)^(-(7/4:ℝ))*
          log (L:ℝ)^(-(3/4:ℝ))*
          A4 j^(5/2:ℝ)):=by ring
      _≤ AX*
         (log (dy j:ℝ)^(-(7/4:ℝ))*
          log (L:ℝ)^(-(3/4:ℝ))*
          A4 j^(5/2:ℝ)):=
       mul_le_mul_of_nonneg_right hc hO
      _=_:=by ring
 ·have hT:AD j<L:=Nat.lt_of_not_ge hLz
  rw [D3,if_neg hLz]
  have hD:=
   N7 hz
  have hG:=
   Cl hM hN hH
    (by norm_num:(0:ℝ)≤ 5/2) hP
  have hC:
    log (L:ℝ)/log (dy j:ℝ)≤ 4:=
   NB hX hB
  have hQ:=
   Cl hK hM
    (by norm_num:(1:ℝ)≤ 4)
    (by norm_num:(0:ℝ)≤ 3/4) hC
  have hR:
    log (dy j:ℝ)^(-(5/2:ℝ))=
     log (dy j:ℝ)^(-(7/4:ℝ))*
      log (dy j:ℝ)^(-(3/4:ℝ)):=by
   rw [←Real.rpow_add hM]
   congr 1
   ring
  have hS:
    log (AD j:ℝ)^(-(5/2:ℝ))≤
     A4 j^(5/2:ℝ)*
      ((4:ℝ)^(3/4:ℝ)*
       log (dy j:ℝ)^(-(7/4:ℝ))*
       log (L:ℝ)^(-(3/4:ℝ))):=by
   calc
    log (AD j:ℝ)^(-(5/2:ℝ))
      ≤ A4 j^(5/2:ℝ)*
        log (dy j:ℝ)^(-(5/2:ℝ)):=hG
    _=A4 j^(5/2:ℝ)*
       (log (dy j:ℝ)^(-(7/4:ℝ))*
        log (dy j:ℝ)^(-(3/4:ℝ))):=by
       rw [hR]
    _≤ A4 j^(5/2:ℝ)*
       (log (dy j:ℝ)^(-(7/4:ℝ))*
        ((4:ℝ)^(3/4:ℝ)*
         log (L:ℝ)^(-(3/4:ℝ)))):=by
       gcongr
    _=_:=by ring
  calc
   exp (DI (AD j))
     ≤ DM*
       log (AD j:ℝ)^(-(5/2:ℝ)):=hD
   _≤ DM*
      (A4 j^(5/2:ℝ)*
       ((4:ℝ)^(3/4:ℝ)*
        log (dy j:ℝ)^(-(7/4:ℝ))*
        log (L:ℝ)^(-(3/4:ℝ)))):=by
     exact mul_le_mul_of_nonneg_left hS
      GW.le
   _≤ AX*
      log (dy j:ℝ)^(-(7/4:ℝ))*
      log (L:ℝ)^(-(3/4:ℝ))*
      A4 j^(5/2:ℝ):=by
     let common:=
      log (dy j:ℝ)^(-(7/4:ℝ))*
       log (L:ℝ)^(-(3/4:ℝ))*
       A4 j^(5/2:ℝ)
     have hF:0≤ common:=by
      dsimp [common]
      exact mul_nonneg
       (mul_nonneg (Real.rpow_nonneg hM.le _)
        (Real.rpow_nonneg hK.le _))
       (Real.rpow_nonneg (zero_le_one.trans hH) _)
     have hE:
       DM*(4:ℝ)^(3/4:ℝ)≤
        AX:=by
      unfold AX
      exact le_add_of_nonneg_left GV.le
     calc
      DM*
         (A4 j^(5/2:ℝ)*
          ((4:ℝ)^(3/4:ℝ)*
           log (dy j:ℝ)^(-(7/4:ℝ))*
           log (L:ℝ)^(-(3/4:ℝ))))=
        (DM*(4:ℝ)^(3/4:ℝ))*
         common:=by dsimp [common];ring
      _≤ AX*common:=
       mul_le_mul_of_nonneg_right hE hF
      _=_:=by dsimp [common];ring
end
end E3.A3

-- WeightedMangoldtUniform
namespace E3.A3
open Finset Real
def DQ (p:ℕ):ℝ:=
 if p=2 then 1 else 5/2
lemma IK (p:ℕ):
  0≤ DQ p:=by
 unfold DQ
 split<;>norm_num
lemma NE (p:ℕ):
  DQ p≤ 5/2:=by
 unfold DQ
 split<;>norm_num
@[simp] lemma RU:
  DQ 2=1:=by
 simp [DQ]
lemma NF
  {w v:ℕ→ℝ} (hB:∀ p,0≤ w p)
  (hD:∀ p,w p≤ v p) (n:ℕ):
  AY w n≤ AY v n:=by
 by_cases hn:n=0
 ·subst n
  simp
 rw [DB hn,DB hn]
 induction n.primeFactorsList with
 | nil=>simp
 | cons p l ih=>
   simp only [List.map_cons,List.prod_cons]
   have hC:0≤ (l.map w).prod:=by
    apply List.prod_nonneg
    intro x hx
    rcases List.mem_map.mp hx with ⟨r,_hr,rfl⟩
    exact hB r
   have hA:0≤ v p:=(hB p).trans (hD p)
   exact mul_le_mul (hD p) ih hC hA
lemma NG
  {w v:ℕ→ℝ} (hB:∀ p,0≤ w p)
  (hC:∀ p,w p≤ v p) (n:ℕ):
  Bb w n≤
   Bb v n:=by
 unfold Bb
 split_ifs
 ·exact le_rfl
 ·have hD:0≤ ArithmeticFunction.vonMangoldt n:=
   ArithmeticFunction.vonMangoldt_nonneg
  have hA:0≤ (n:ℝ):=Nat.cast_nonneg n
  exact div_le_div_of_nonneg_right
   (mul_le_mul_of_nonneg_right
    (NF hB hC n) hD) hA
lemma NH
  {w:ℕ→ℝ} (hw:∀ p,w p≤ 5/2)
  (hA:w 2≤ 1) (p:ℕ):
  w p≤ DQ p:=by
 by_cases hp:p=2
 ·subst p
  simpa using hA
 ·simp [DQ,hp,hw p]
lemma NI
  {w:ℕ→ℝ} (hA:∀ p,0≤ w p)
  (hw:∀ p,w p≤ 5/2) (hB:w 2≤ 1):
  D1 w≤
   D1 DQ:=by
 unfold D1
 exact (GO hA hw hB).tsum_le_tsum
  (fun n↦NG hA
   (NH hw hB) n)
  (GO
   IK NE
   (by simp))
def Aw:ℝ:=
 Dd DQ
lemma DR:
  0≤ Aw:=by
 unfold Aw
 exact MA IK
lemma NJ
  {w:ℕ→ℝ} (hA:∀ p,0≤ w p)
  (hw:∀ p,w p≤ 5/2) (hB:w 2≤ 1):
  Dd w≤ Aw:=by
 unfold Aw
 unfold Dd
 linarith [NI hA hw hB]
lemma NK
  {w:ℕ→ℝ} (hA:∀ p,0≤ w p)
  (hw:∀ p,w p≤ 5/2) (hB:w 2≤ 1)
  (X:ℕ):
  (∑d∈Icc 1 X,
   AY w d*ArithmeticFunction.vonMangoldt d)≤
    Aw*X:=by
 calc
  (∑d∈Icc 1 X,
    AY w d*ArithmeticFunction.vonMangoldt d)≤
   Dd w*X:=
    MB hA hw hB X
  _≤ Aw*X:=by
   exact mul_le_mul_of_nonneg_right
    (NJ hA hw hB)
    (Nat.cast_nonneg X)
lemma IL
  {w:ℕ→ℝ} (hA:∀ p,0≤ w p)
  (hw:∀ p,w p≤ 5/2) (hB:w 2≤ 1)
  {Y:ℕ} (hY:2≤ Y):
  Bs (AY w) Y≤
   ((Aw+1)*Y/log Y)*
    Y.factorial.factorization.prod (fun p e↦
     ∑k∈range (e+1),((w p)/p)^k):=by
 have h:=Gx
  (g:=AY w) (C:=Aw)
  (G9 hA)
  (G8 w)
  (Gz w).2
  H0
  DR
  (NK hA hw hB)
  hY
 rw [H1] at h
 exact h
end E3.A3

-- CutoffMoment
namespace E3.A3
open Finset Real
lemma NL
  {L X Y:ℕ} {q:ℝ}
  (hL:3≤ L) (hA:L≤ X) (hB:L≤ Y)
  (hC:0≤ q) (hD:q≤ 5/2):
  D2 (Al L X q) Y≤
   2*exp (C1 L X q Y+38):=by
 have hE:
   ∀ p,0≤ Al L X q p:=
  fun p↦FR hC p
 have hw:
   ∀ p,Al L X q p≤ 5/2:=
  fun p↦FS hD (by norm_num) p
 have hF:
   Al L X q 2≤ 1:=by
  rw [GB (by omega:2<L)]
 calc
  D2 (Al L X q) Y
    ≤ 2*exp
      (Ce (Al L X q) Y+38):=
   GP hE hw hF Y
  _=2*exp (C1 L X q Y+38):=by
   rw [I9 hL hA hB]
lemma NM
  {L X Y:ℕ} {q:ℝ}
  (hL:3≤ L) (hA:L≤ X) (hB:L≤ Y)
  (hY:2≤ Y) (hG:0≤ q) (hH:q≤ 5/2):
  (∑n∈Icc 1 Y,
    if B6 L n then q^A2 L X n else 0)≤
   2*((Aw+1)*Y/log Y)*
    exp (C1 L X q Y+38):=by
 have hI:
   ∀ p,0≤ Al L X q p:=
  fun p↦FR hG p
 have hw:
   ∀ p,Al L X q p≤ 5/2:=
  fun p↦FS hH (by norm_num) p
 have hJ:
   Al L X q 2≤ 1:=by
  rw [GB (by omega:2<L)]
 have hC:=
  IL hI hw hJ hY
 have hF:=
  NL
   hL hA hB hG hH
 have hE:0<log (Y:ℝ):=
  log_pos (by exact_mod_cast (show 1<Y by omega))
 have hD:
   0≤ (Aw+1)*(Y:ℝ)/log Y:=by
  positivity [DR]
 rw [←IA]
 unfold D2 at hF
 calc
  Bs (AY (Al L X q)) Y
    ≤ ((Aw+1)*Y/log Y)*
      Y.factorial.factorization.prod (fun p e↦
       ∑k∈range (e+1),
        (Al L X q p/p)^k):=
   hC
  _≤ ((Aw+1)*Y/log Y)*
     (2*exp (C1 L X q Y+38)):=
   mul_le_mul_of_nonneg_left hF hD
  _=2*((Aw+1)*Y/log Y)*
     exp (C1 L X q Y+38):=by ring
lemma NN
  {L X Y:ℕ} {q:ℝ}
  (hL:3≤ L) (hA:L≤ X) (hB:L≤ Y)
  (hY:2≤ Y) (hH:0≤ q) (hI:q≤ 5/2):
  (∑n∈Icc 1 Y,
    if B6 L n then q^A2 L X n else 0)≤
   2*((Aw+1)*Y/log Y)*
    exp
     (q*Ah (L-1) (min X Y)+
      Ah (min X Y) Y+38):=by
 have hC:=
  NM hL hA hB hY hH hI
 have hF:
   C1 L X q Y+38≤
    q*Ah (L-1) (min X Y)+
     Ah (min X Y) Y+38:=by
  linarith [IB hL hA hB hH]
 have hE:=exp_le_exp.mpr hF
 have hG:0<log (Y:ℝ):=
  log_pos (by exact_mod_cast (show 1<Y by omega))
 have hD:
   0≤ 2*
    ((Aw+1)*(Y:ℝ)/log Y):=by
  positivity [DR]
 exact hC.trans (mul_le_mul_of_nonneg_left hE hD)
lemma NO
  {L n:ℕ} (hn:Rough L n):
  B6 L n:=by
 intro p hC hA hB
 exact hn p hC hB
lemma NP
  {L X Y:ℕ} {q:ℝ} (hA:0≤ q):
  (∑n∈Icc 1 Y,
    if Rough L n then q^A2 L X n else 0)≤
   ∑n∈Icc 1 Y,
    if B6 L n then q^A2 L X n else 0:=by
 apply sum_le_sum
 intro n hn
 by_cases hr:Rough L n
 ·rw [if_pos hr,if_pos (NO hr)]
 ·rw [if_neg hr]
  positivity
lemma NQ
  {L X Y:ℕ} {q:ℝ}
  (hL:3≤ L) (hA:L≤ X) (hB:L≤ Y)
  (hY:2≤ Y) (hC:0≤ q) (hD:q≤ 5/2):
  (∑n∈Icc 1 Y,
    if Rough L n then q^A2 L X n else 0)≤
   2*((Aw+1)*Y/log Y)*
    exp
     (q*Ah (L-1) (min X Y)+
      Ah (min X Y) Y+38):=
 (NP hC).trans
  (NN
   hL hA hB hY hC hD)
def FD (Y:ℕ):ℝ:=
 ∑p∈(Nat.primesLE Y).erase 2,1/(p:ℝ)
def DS
  (L X:ℕ) (q:ℝ) (Y:ℕ):ℝ:=
 FD Y+
  (q-1)*Dt (L-1) (min X Y)
lemma NR
  {L X Y:ℕ} {q:ℝ}
  (hL:3≤ L) (hC:L≤ X) (hD:L≤ Y):
  Ce (B3 L X q) Y=
   DS L X q Y:=by
 classical
 let T:=min X Y
 let s:=(Nat.primesLE Y).erase 2
 let A:=Nat.primesLE T \ Nat.primesLE (L-1)
 have hG:T≤ Y:=min_le_right _ _
 have hF:T≤ X:=min_le_left _ _
 have hB:L≤ T:=le_min hC hD
 have hE:2≤ L-1:=by omega
 have hA:A⊆s:=by
  intro p hp
  have hQ:p∈Nat.primesLE T:=(mem_sdiff.mp hp).1
  have hP:=Nat.prime_of_mem_primesLE hQ
  have hS:p∈Nat.primesLE Y:=
   Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_mem_primesLE hQ).trans hG,hP⟩
  have hJ:p≠2:=by
   intro hM
   subst p
   exact (mem_sdiff.mp hp).2
    (Nat.mem_primesLE.mpr ⟨hE,Nat.prime_two⟩)
  exact mem_erase.mpr ⟨hJ,hS⟩
 have hV:s.filter (fun p↦p∈A)=A:=by
  ext p
  simp only [mem_filter]
  constructor
  ·exact And.right
  ·intro hp
   exact ⟨hA hp,hp⟩
 have hU (p:ℕ) (hp:p∈s):
   B3 L X q p/p=
    1/(p:ℝ)+
     (if p∈A then (q-1)/p else 0):=by
  have hT:p∈Nat.primesLE Y:=mem_of_mem_erase hp
  have hS:p≤ Y:=Nat.le_of_mem_primesLE hT
  have hP:=Nat.prime_of_mem_primesLE hT
  have hK:p∈A↔L≤ p∧p≤ T:=by
   simp only [A,mem_sdiff,Nat.mem_primesLE,hP,and_true]
   omega
  simp only [hK]
  by_cases hN:L≤ p
  ·by_cases hQ:p≤ T
   ·have hR:p≤ X:=hQ.trans hF
    simp [B3,hN,hR,hQ]
    ring
   ·have hH:T<p:=Nat.lt_of_not_ge hQ
    have hI:X<p:=by
     by_contra h
     have hR:p≤ X:=Nat.le_of_not_gt h
     exact hQ (le_min hR hS)
    simp [B3,hN,hQ,Nat.not_le.mpr hI]
  ·have hO:p<L:=Nat.lt_of_not_ge hN
   have hQ:p≤ T:=(Nat.le_of_lt hO).trans hB
   simp [B3,hN,hQ]
 unfold Ce DS
 change
  (∑p∈s,B3 L X q p/p)=
   FD Y+
    (q-1)*(∑p∈A,1/(p:ℝ))
 unfold FD
 change
  (∑p∈s,B3 L X q p/p)=
   (∑p∈s,1/(p:ℝ))+
    (q-1)*(∑p∈A,1/(p:ℝ))
 calc
  (∑p∈s,B3 L X q p/p)=
    ∑p∈s,
     (1/(p:ℝ)+
      (if p∈A then (q-1)/p else 0)):=
   sum_congr rfl hU
  _=(∑p∈s,1/(p:ℝ))+
    ∑p∈A,(q-1)/p:=by
   rw [sum_add_distrib,Finset.sum_ite,sum_const_zero,
    add_zero,hV]
  _=(∑p∈s,1/(p:ℝ))+
    (q-1)*(∑p∈A,1/(p:ℝ)):=by
   rw [mul_sum]
   congr 1
   apply sum_congr rfl
   intro p _
   ring
lemma NS
  {L X Y:ℕ} {q:ℝ}
  (hL:3≤ L) (hA:L≤ X) (hB:L≤ Y)
  (hC:0≤ q) (hD:q≤ 5/2):
  D2 (B3 L X q) Y≤
   2*exp (DS L X q Y+38):=by
 have hE:∀ p,0≤ B3 L X q p:=by
  intro p
  simp only [B3]
  split_ifs<;>positivity
 have hw:∀ p,B3 L X q p≤ 5/2:=by
  intro p
  simp only [B3]
  split_ifs<;>linarith
 have hF:B3 L X q 2≤ 1:=by
  simp [B3,show ¬L≤ 2 by omega]
 calc
  D2 (B3 L X q) Y
    ≤ 2*exp
      (Ce (B3 L X q) Y+38):=
   GP hE hw hF Y
  _=2*exp (DS L X q Y+38):=by
   rw [NR hL hA hB]
lemma NT
  {L X Y:ℕ} {q:ℝ}:
  Bs (AY (B3 L X q)) Y=
   ∑n∈Icc 1 Y,q^A2 L X n:=by
 unfold Bs
 apply sum_congr rfl
 intro n hn
 exact Jq
  (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hn).1)
lemma NU
  {L X Y:ℕ} {q:ℝ}
  (hL:3≤ L) (hA:L≤ X) (hB:L≤ Y)
  (hY:2≤ Y) (hG:0≤ q) (hH:q≤ 5/2):
  (∑n∈Icc 1 Y,q^A2 L X n)≤
   2*((Aw+1)*Y/log Y)*
    exp (DS L X q Y+38):=by
 have hI:∀ p,0≤ B3 L X q p:=by
  intro p
  simp only [B3]
  split_ifs<;>positivity
 have hw:∀ p,B3 L X q p≤ 5/2:=by
  intro p
  simp only [B3]
  split_ifs<;>linarith
 have hJ:B3 L X q 2≤ 1:=by
  simp [B3,show ¬L≤ 2 by omega]
 have hC:=
  IL hI hw hJ hY
 have hF:=
  NS
   hL hA hB hG hH
 have hE:0<log (Y:ℝ):=
  log_pos (by exact_mod_cast (show 1<Y by omega))
 have hD:
   0≤ (Aw+1)*(Y:ℝ)/log Y:=by
  positivity [DR]
 rw [←NT]
 unfold D2 at hF
 calc
  Bs (AY (B3 L X q)) Y
    ≤ ((Aw+1)*Y/log Y)*
      Y.factorial.factorization.prod (fun p e↦
       ∑k∈range (e+1),
        (B3 L X q p/p)^k):=
   hC
  _≤ ((Aw+1)*Y/log Y)*
     (2*exp (DS L X q Y+38)):=
   mul_le_mul_of_nonneg_left hF hD
  _=2*((Aw+1)*Y/log Y)*
     exp (DS L X q Y+38):=by ring
def DT (Y:ℕ):ℝ:=
 log (log Y)+
  Mertens.Weight.prime.M+
  (log 4+3)/log Y
lemma NV
  {Y:ℕ} (hY:2≤ Y):
  pSum Y≤ DT Y:=
 FZ hY
lemma NW (Y:ℕ):
  FD Y≤ pSum Y:=by
 unfold FD pSum
 apply sum_le_sum_of_subset_of_nonneg (erase_subset 2 (Nat.primesLE Y))
 intro p hB hA
 positivity
lemma NX
  {L X Y:ℕ} {q:ℝ}
  (hL:3≤ L) (hB:L≤ X) (hC:L≤ Y)
  (hY:2≤ Y) (hE:1≤ q):
  DS L X q Y≤
   DT Y+
    (q-1)*Ah (L-1) (min X Y):=by
 have hD:2≤ L-1:=by omega
 have hA:L-1≤ min X Y:=by omega
 unfold DS
 exact add_le_add
  ((NW Y).trans
   (NV hY))
  (mul_le_mul_of_nonneg_left
   (GQ hD hA)
   (sub_nonneg.mpr hE))
lemma NY
  {L X Y:ℕ} {q:ℝ}
  (hL:3≤ L) (hA:L≤ X) (hB:L≤ Y)
  (hY:2≤ Y) (hI:1≤ q) (hJ:q≤ 5/2):
  (∑n∈Icc 1 Y,q^A2 L X n)≤
   2*((Aw+1)*Y/log Y)*
    exp
     (DT Y+
      (q-1)*Ah (L-1) (min X Y)+38):=by
 have hH:0≤ q:=le_trans (by norm_num) hI
 have hC:=
  NU
   hL hA hB hY hH hJ
 have hF:
   DS L X q Y+38≤
    DT Y+
     (q-1)*Ah (L-1) (min X Y)+38:=by
  linarith [NX
   hL hA hB hY hI]
 have hE:=exp_le_exp.mpr hF
 have hG:0<log (Y:ℝ):=
  log_pos (by exact_mod_cast (show 1<Y by omega))
 have hD:
   0≤ 2*
    ((Aw+1)*(Y:ℝ)/log Y):=by
  positivity [DR]
 exact hC.trans (mul_le_mul_of_nonneg_left hE hD)
lemma NZ
  {L X Y:ℕ} {z:ℝ}
  (hL:3≤ L) (hA:L≤ X) (hB:L≤ Y)
  (hY:2≤ Y) (hC:1≤ z) (hD:z≤ 5/2):
  (∑n∈Icc 1 Y,z^A2 L X n)≤
   2*((Aw+1)*Y/log Y)*
    exp
     (DT Y+
      (z-1)*Ah (L-1) (min X Y)+38):=
 NY
  hL hA hB hY hC hD
lemma Na
  {L X Y:ℕ} {z:ℝ}
  (hL:3≤ L) (hA:L≤ X) (hB:L≤ Y)
  (hY:2≤ Y) (hC:1≤ z) (hD:z≤ 5/2):
  (∑n∈Icc 1 Y,
    if Rough L n then z^A2 L X n else 0)≤
   2*((Aw+1)*Y/log Y)*
    exp
     (z*Ah (L-1) (min X Y)+
      Ah (min X Y) Y+38):=
 NQ
  hL hA hB hY (le_trans (by norm_num) hC) hD
end E3.A3

-- CenteredTail
namespace E3.A3
open Finset Real
lemma Nc
  {s:Finset ℕ} {f:ℕ→ℕ} {B z:ℝ}
  (hz:1≤ z):
  (((s.filter fun n↦B<(f n:ℝ)).card:ℕ):ℝ)*z^B≤
   ∑n∈s,z^f n:=by
 let t:=s.filter fun n↦B<(f n:ℝ)
 have hD (n:ℕ) (hn:n∈t):
   z^B≤ z^f n:=by
  have hA:B≤ (f n:ℝ):=
   (mem_filter.mp hn).2.le
  rw [←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hz hA
 calc
  (((t.card:ℕ):ℝ)*z^B)
    =∑n∈t,z^B:=by simp
  _≤ ∑n∈t,z^f n:=
   sum_le_sum fun n hn↦hD n hn
  _≤ ∑n∈s,z^f n:=by
   apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
   intro n hB hC
   positivity
lemma IM
  {s:Finset ℕ} {f:ℕ→ℕ} {B z:ℝ}
  (hz:1≤ z):
  (((s.filter fun n↦B<(f n:ℝ)).card:ℕ):ℝ)≤
   (∑n∈s,z^f n)/z^B:=by
 have hA:0<z:=zero_lt_one.trans_le hz
 exact (le_div_iff₀ (Real.rpow_pos_of_pos hA B)).2
  (Nc hz)
def AW (L X:ℕ):ℝ:=
 log (log X/log L)
lemma Nd
  {L X:ℕ} (hL:3≤ L) (hA:L≤ X):
  0≤ AW L X:=by
 have hB:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hC:log (L:ℝ)≤ log (X:ℝ):=by
  exact log_le_log (by positivity) (by exact_mod_cast hA)
 unfold AW
 exact log_nonneg ((le_div_iff₀ hB).2 (by simpa using hC))
lemma IN
  {L X X':ℕ} (hL:3≤ L)
  (hA:L≤ X) (hB:X≤ X'):
  AW L X≤ AW L X':=by
 have hC:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hE:0<log (X:ℝ):=
  log_pos (by exact_mod_cast (show 1<X by omega))
 have hD:log (X:ℝ)≤ log (X':ℝ):=
  log_le_log (by exact_mod_cast (show 0<X by omega))
   (by exact_mod_cast hB)
 have hF:
   log (X:ℝ)/log L≤ log (X':ℝ)/log L:=
  div_le_div_of_nonneg_right hD hC.le
 unfold AW
 exact log_le_log (div_pos hE hC) hF
private lemma NeX
  {α:Type*} (l:List α) (P Q:α→Prop)
  [DecidablePred P] [DecidablePred Q]
  (hA:∀ a∈l,(P a↔Q a)):
  l.filter P=l.filter Q:=by
 induction l with
 | nil=>simp
 | cons p l ih=>
   have ih':l.filter P=l.filter Q:=
    ih (fun a ha↦hA a (by simp [ha]))
   have hB:=hA p (by simp)
   by_cases hp:P p
   ·have hq:Q p:=hB.mp hp
    simp [hp,hq,ih']
   ·have hq:¬Q p:=fun h↦hp (hB.mpr h)
    simp [hp,hq,ih']
private lemma Nf
  (l:List ℕ) (n L X X':ℕ)
  (hl:∀ p∈l,p≤ n) (hA:n≤ X) (hB:n≤ X'):
  (l.filter fun p↦L≤ p∧p≤ X).length=
   (l.filter fun p↦L≤ p∧p≤ X').length:=by
 congr 1
 apply NeX
 intro p hp
 have hC:p≤ n:=hl p hp
 have hD:p≤ X:=hC.trans hA
 have hE:p≤ X':=hC.trans hB
 simp [hD,hE]
lemma Ng
  (L n:ℕ) {X X':ℕ} (hA:n≤ X) (hB:n≤ X'):
  A2 L X n=
   A2 L X' n:=by
 unfold A2
 exact Nf
  n.primeFactorsList n L X X'
  (fun p hp↦Nat.le_of_mem_primeFactorsList hp) hA hB
def Ep
  (L Y j:ℕ):Finset ℕ:=
 (Icc L Y).filter fun X↦AW L X≤ j
def BR
  (L Y j:ℕ):ℕ:=
 if h:(Ep L Y j).Nonempty then
  (Ep L Y j).max' h
 else L
lemma IOX
  {L Y j:ℕ} (hL:3≤ L) (hA:L≤ Y):
  (Ep L Y j).Nonempty:=by
 refine ⟨L,?_⟩
 have hB:log (L:ℝ)≠0:=
  ne_of_gt (log_pos (by exact_mod_cast (show 1<L by omega)))
 unfold Ep
 rw [mem_filter,mem_Icc]
 refine ⟨⟨le_rfl,hA⟩,?_⟩
 unfold AW
 rw [div_self hB,log_one]
 positivity
lemma IP
  {L Y j:ℕ} (hL:3≤ L) (hA:L≤ Y):
  BR L Y j∈Ep L Y j:=by
 unfold BR
 rw [dif_pos (IOX hL hA)]
 exact max'_mem _ _
lemma IQ
  {L Y j:ℕ} (hL:3≤ L) (hA:L≤ Y):
  L≤ BR L Y j∧BR L Y j≤ Y:=by
 have hB:=IP (j:=j) hL hA
 exact (mem_Icc.mp (mem_filter.mp hB).1)
lemma IR
  {L Y j:ℕ} (hL:3≤ L) (hA:L≤ Y):
  AW L (BR L Y j)≤ j:=by
 exact (mem_filter.mp (IP (j:=j) hL hA)).2
lemma Nh
  {L Y X j:ℕ} (hL:3≤ L) (hA:L≤ Y)
  (hX:X∈Icc L Y) (hC:AW L X≤ j):
  X≤ BR L Y j:=by
 have hB:X∈Ep L Y j:=
  mem_filter.mpr ⟨hX,hC⟩
 unfold BR
 rw [dif_pos (IOX hL hA)]
 exact le_max' _ _ hB
def Ga (L Y:ℕ):ℕ:=
 ⌈AW L Y⌉₊
def C2 (L Y:ℕ):Finset ℕ:=
 range (Ga L Y+1)
def CQ
  (A K:ℝ) (j:ℕ):ℝ:=
 A*(j-1:ℕ)+K
lemma Ni
  {L Y n:ℕ} {A K:ℝ}
  (hL:3≤ L) (hB:L≤ Y) (hn:n∈Icc 1 Y)
  (hA:0≤ A) (hG:¬Bg L A K n):
  ∃ X∈Icc L Y,
   A*AW L X+K<
    (A2 L X n:ℝ):=by
 rcases K2.mp hG with ⟨x,hC,hx⟩
 by_cases hJ:x≤ Y
 ·exact ⟨x,mem_Icc.mpr ⟨hC,hJ⟩,by
   simpa [AW] using hx⟩
 ·have hD:Y≤ x:=Nat.le_of_lt (Nat.lt_of_not_ge hJ)
  have hF:n≤ Y:=(mem_Icc.mp hn).2
  have hE:
    A2 L Y n=
     A2 L x n:=
   Ng L n hF (hF.trans hD)
  have hH:
    AW L Y≤ AW L x:=
   IN hL hB hD
  refine ⟨Y,mem_Icc.mpr ⟨hB,le_rfl⟩,?_⟩
  have hI:
    A*AW L Y+K≤
     A*AW L x+K:=by
   linarith [mul_le_mul_of_nonneg_left hH hA]
  rw [hE]
  exact hI.trans_lt (by
   simpa [AW] using hx)
lemma IS
  {L Y n:ℕ} {A K:ℝ}
  (hL:3≤ L) (hB:L≤ Y) (hn:n∈Icc 1 Y)
  (hA:0≤ A) (hK:¬Bg L A K n):
  ∃ j∈C2 L Y,
   CQ A K j<
    (A2 L (BR L Y j) n:ℝ):=by
 rcases Ni hL hB hn hA hK with
  ⟨x,hS,hR⟩
 let t:=AW L x
 let j:ℕ:=⌈t⌉₊
 have hM:0≤ t:=
  Nd hL (mem_Icc.mp hS).1
 have hN:t≤ AW L Y:=
  IN hL (mem_Icc.mp hS).1 (mem_Icc.mp hS).2
 have hH:j≤ Ga L Y:=by
  unfold j Ga
  exact Nat.ceil_mono hN
 have hJ:j∈C2 L Y:=by
  rw [C2,mem_range]
  omega
 have hP:t≤ (j:ℝ):=by
  unfold j
  exact Nat.le_ceil t
 have hQ:
   x≤ BR L Y j:=
  Nh hL hB hS hP
 have hD:
   A2 L x n≤
    A2 L (BR L Y j) n:=
  FQ L n hQ
 have hI:((j-1:ℕ):ℝ)≤ t:=by
  by_cases hF:j=0
  ·rw [hF]
   norm_num
   exact hM
  ·have hG:⌈t⌉₊=j:=by rfl
   have hC:=(Nat.ceil_eq_iff hF).mp hG
   exact hC.1.le
 refine ⟨j,hJ,?_⟩
 unfold CQ
 have hO:
   A*(j-1:ℕ)+K≤ A*t+K:=
  by linarith [mul_le_mul_of_nonneg_left hI hA]
 have hE:
   (A2 L x n:ℝ)≤
    A2 L (BR L Y j) n:=by
  exact_mod_cast hD
 exact (hO.trans_lt hR).trans_le hE
def E2
  (L Y:ℕ) (A K:ℝ) (j:ℕ):Finset ℕ:=
 (Icc 1 Y).filter fun n↦
  CQ A K j<
   (A2 L (BR L Y j) n:ℝ)
def Dj
  (L Y:ℕ) (A K:ℝ) (j:ℕ):Finset ℕ:=
 (Icc 1 Y).filter fun n↦
  Rough L n∧CQ A K j<
   (A2 L (BR L Y j) n:ℝ)
def E4
  (L Y:ℕ) (A K:ℝ):Finset ℕ:=
 (C2 L Y).biUnion
  (E2 L Y A K)
def E5
  (L Y:ℕ) (A K:ℝ):Finset ℕ:=
 (C2 L Y).biUnion
  (Dj L Y A K)
lemma Nj
  {L Y:ℕ} {A K:ℝ}
  (hL:3≤ L) (hB:L≤ Y) (hA:0≤ A):
  (Icc 1 Y).filter (fun n↦¬Bg L A K n)⊆
   E4 L Y A K:=by
 intro n hn
 have hD:=(mem_filter.mp hn).1
 have hE:=(mem_filter.mp hn).2
 rcases IS hL hB hD hA hE with
  ⟨j,hj,hC⟩
 unfold E4
 rw [mem_biUnion]
 exact ⟨j,hj,mem_filter.mpr ⟨hD,hC⟩⟩
lemma Nk
  {L Y:ℕ} {A K:ℝ}
  (hL:3≤ L) (hB:L≤ Y) (hA:0≤ A):
  (Icc 1 Y).filter
    (fun n↦Rough L n∧¬Bg L A K n)⊆
   E5 L Y A K:=by
 intro n hn
 have hD:=(mem_filter.mp hn).1
 have hF:=(mem_filter.mp hn).2.1
 have hE:=(mem_filter.mp hn).2.2
 rcases IS hL hB hD hA hE with
  ⟨j,hj,hC⟩
 unfold E5
 rw [mem_biUnion]
 exact ⟨j,hj,mem_filter.mpr ⟨hD,hF,hC⟩⟩
lemma Nl
  (L Y:ℕ) (A K:ℝ):
  (E4 L Y A K).card≤
   ∑j∈C2 L Y,
    (E2 L Y A K j).card:=by
 unfold E4
 exact card_biUnion_le
lemma Nn
  (L Y:ℕ) (A K:ℝ):
  (E5 L Y A K).card≤
   ∑j∈C2 L Y,
    (Dj L Y A K j).card:=by
 unfold E5
 exact card_biUnion_le
end E3.A3

-- CenteredTailBounds
namespace E3.A3
open Finset Real
def BE:ℝ:=
 (log 4+3)/log 2
def BJ:ℝ:=
 log 2+2*BE
lemma FE
  {N:ℕ} (hN:2≤ N):
  (log 4+3)/log N≤ BE:=by
 have hB:0<log (2:ℝ):=log_pos (by norm_num)
 have hC:log (2:ℝ)≤ log (N:ℝ):=
  log_le_log (by norm_num) (by exact_mod_cast hN)
 have hA:
   1/log (N:ℝ)≤ 1/log (2:ℝ):=
  one_div_le_one_div_of_le hB hC
 unfold BE
 simpa [div_eq_mul_inv] using
  mul_le_mul_of_nonneg_left hA (by positivity:0≤ log 4+3)
lemma Np
  {L:ℕ} (hL:3≤ L):
  log (log (L:ℝ)) -
   log (log ((L-1:ℕ):ℝ))≤ log 2:=by
 have hA:2≤ L-1:=by omega
 have hD:0<log ((L-1:ℕ):ℝ):=
  log_pos (by exact_mod_cast (show 1<L-1 by omega))
 have hC:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hI:L≤ 2*(L-1):=by omega
 have hE:
   log (L:ℝ)≤ log ((2*(L-1):ℕ):ℝ):=
  log_le_log (by positivity) (by exact_mod_cast hI)
 have hH:
   log ((2*(L-1):ℕ):ℝ)=
    log 2+log ((L-1:ℕ):ℝ):=by
  rw [Nat.cast_mul]
  exact log_mul (by norm_num:(2:ℝ)≠0)
   (by positivity:((L-1:ℕ):ℝ)≠0)
 have hB:
   log (2:ℝ)≤ log ((L-1:ℕ):ℝ):=
  log_le_log (by norm_num) (by exact_mod_cast hA)
 have hF:
   log (L:ℝ)/log ((L-1:ℕ):ℝ)≤ 2:=by
  rw [div_le_iff₀ hD]
  rw [hH] at hE
  linarith
 have hJ:
   0<log (L:ℝ)/log ((L-1:ℕ):ℝ):=
  div_pos hC hD
 have hG:
   log (log (L:ℝ)/log ((L-1:ℕ):ℝ))≤ log 2:=
  log_le_log hJ hF
 rw [log_div hC.ne' hD.ne'] at hG
 exact hG
lemma Fq
  {L T:ℕ} (hL:3≤ L) (hA:L≤ T):
  Ah (L-1) T≤
   AW L T+BJ:=by
 have hB:2≤ L-1:=by omega
 have hC:2≤ T:=by omega
 have hG:0<log (T:ℝ):=
  log_pos (by exact_mod_cast (show 1<T by omega))
 have hF:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hH:=Np hL
 have hE:=FE hC
 have hD:=FE hB
 unfold Ah AW BJ
 rw [log_div hG.ne' hF.ne']
 linarith
lemma Gb
  {P Q:ℕ} (hP:2≤ P) (hA:P≤ Q):
  Ah P Q≤
   log (log Q)-log (log P)+
    2*BE:=by
 have hQ:2≤ Q:=hP.trans hA
 have hB:=FE hP
 have hC:=FE hQ
 unfold Ah
 linarith
lemma Nq
  {Y:ℕ} (hY:2≤ Y):
  DT Y≤
   log (log Y)+
    Mertens.Weight.prime.M+
    BE:=by
 have hA:=FE hY
 unfold DT
 linarith
def CR (z:ℝ):ℝ:=
 2*(Aw+1)*
  exp
   (Mertens.Weight.prime.M+
    BE+
    (z-1)*BJ+38)
def C3 (z:ℝ):ℝ:=
 (2*(Aw+1)/
   B2)*
  exp
   (z*BJ+
    2*BE+38)
lemma Fr (z:ℝ):
  0≤ CR z:=by
 unfold CR
 positivity [DR]
lemma Gc (z:ℝ):
  0≤ C3 z:=by
 unfold C3
 positivity [DR,
  Ds]
lemma Nr
  {L X Y:ℕ} {z:ℝ}
  (hL:3≤ L) (hA:L≤ X) (hC:X≤ Y)
  (hY:2≤ Y) (hN:1≤ z) (hO:z≤ 5/2):
  (∑n∈Icc 1 Y,z^A2 L X n)≤
   CR z*Y*
    exp ((z-1)*AW L X):=by
 have hB:L≤ Y:=hA.trans hC
 have hD:=
  NZ
   hL hA hB hY hN hO
 have hJ:=Nq hY
 have hK:=
  Fq hL hA
 have hP:0≤ z-1:=sub_nonneg.mpr hN
 have hG:
   DT Y+
     (z-1)*Ah (L-1) X+38≤
    log (log Y)+
     (Mertens.Weight.prime.M+
      BE+
      (z-1)*BJ+38)+
     (z-1)*AW L X:=by
  have hM:=
   mul_le_mul_of_nonneg_left hK hP
  linarith
 have hF:=exp_le_exp.mpr hG
 have hI:0<log (Y:ℝ):=
  log_pos (by exact_mod_cast (show 1<Y by omega))
 have hH:
   0≤ 2*
    ((Aw+1)*(Y:ℝ)/log Y):=by
  positivity [DR]
 have hE:
   (∑n∈Icc 1 Y,z^A2 L X n)≤
    2*((Aw+1)*Y/log Y)*
     exp
      (DT Y+
       (z-1)*Ah (L-1) X+38):=by
  simpa [min_eq_left hC] using hD
 calc
  (∑n∈Icc 1 Y,z^A2 L X n)
    ≤ 2*((Aw+1)*Y/log Y)*
     exp
      (DT Y+
       (z-1)*Ah (L-1) X+38):=
   hE
  _≤ 2*((Aw+1)*Y/log Y)*
     exp
      (log (log Y)+
       (Mertens.Weight.prime.M+
        BE+
        (z-1)*BJ+38)+
       (z-1)*AW L X):=
   mul_le_mul_of_nonneg_left hF hH
  _=CR z*Y*
     exp ((z-1)*AW L X):=by
   unfold CR
   rw [show
     log (log (Y:ℝ))+
       (Mertens.Weight.prime.M+
        BE+
        (z-1)*BJ+38)+
       (z-1)*AW L X=
      log (log (Y:ℝ))+
       ((Mertens.Weight.prime.M+
        BE+
        (z-1)*BJ+38)+
       (z-1)*AW L X) by ring,
    exp_add,exp_log hI,
    exp_add]
   field_simp [hI.ne']
lemma Nu
  {L X Y:ℕ} {z:ℝ}
  (hL:3≤ L) (hA:L≤ X) (hC:X≤ Y)
  (hY:2≤ Y) (hU:1≤ z) (hV:z≤ 5/2):
  (∑n∈Icc 1 Y,
    if Rough L n then
     z^A2 L X n else 0)≤
   C3 z*Y*
    (((AL L).totient:ℕ):ℝ)/
     AL L*
    exp ((z-1)*AW L X):=by
 have hB:L≤ Y:=hA.trans hC
 have hE:=
  Na
   hL hA hB hY hU hV
 have hQ:=
  Fq hL hA
 have hS:=
  Gb
   (show 2≤ X by omega) hC
 have hT:0≤ z:=le_trans (by norm_num) hU
 have hW:0≤ z-1:=sub_nonneg.mpr hU
 have hM:0<log (X:ℝ):=
  log_pos (by exact_mod_cast (show 1<X by omega))
 have hK:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hH:
   z*Ah (L-1) X+
     Ah X Y+38≤
    log (log Y)-log (log L)+
     (z-1)*AW L X+
     (z*BJ+
      2*BE+38):=by
  have hR:=mul_le_mul_of_nonneg_left hQ hT
  unfold AW at*
  rw [log_div hM.ne' hK.ne'] at hR ⊢
  linarith
 have hG:=exp_le_exp.mpr hH
 have hN:0<log (Y:ℝ):=
  log_pos (by exact_mod_cast (show 1<Y by omega))
 have hI:
   0≤ 2*
    ((Aw+1)*(Y:ℝ)/log Y):=by
  positivity [DR]
 have hF:
   (∑n∈Icc 1 Y,
     if Rough L n then
      z^A2 L X n else 0)≤
    2*((Aw+1)*Y/log Y)*
     exp
      (z*Ah (L-1) X+
       Ah X Y+38):=by
  simpa [min_eq_left hC] using hE
 let rawC:ℝ:=
  2*(Aw+1)*
   exp
    (z*BJ+
     2*BE+38)
 have hP:0≤ rawC:=by
  dsimp [rawC]
  positivity [DR]
 have hO:
   (∑n∈Icc 1 Y,
     if Rough L n then
      z^A2 L X n else 0)≤
    rawC*((Y:ℝ)/log L)*
     exp ((z-1)*AW L X):=by
  calc
   _≤ 2*((Aw+1)*Y/log Y)*
      exp
       (z*Ah (L-1) X+
        Ah X Y+38):=
    hF
   _≤ 2*((Aw+1)*Y/log Y)*
      exp
       (log (log Y)-log (log L)+
        (z-1)*AW L X+
        (z*BJ+
         2*BE+38)):=
    mul_le_mul_of_nonneg_left hG hI
   _=rawC*((Y:ℝ)/log L)*
      exp ((z-1)*AW L X):=by
    dsimp [rawC]
    rw [show
      log (log (Y:ℝ))-log (log (L:ℝ))+
        (z-1)*AW L X+
        (z*BJ+
         2*BE+38)=
       log (log (Y:ℝ))-log (log (L:ℝ))+
        ((z*BJ+
         2*BE+38)+
        (z-1)*AW L X) by ring,
     ←log_div hN.ne' hK.ne',
     exp_add,exp_log (div_pos hN hK),
     exp_add]
    field_simp [hN.ne',hK.ne']
 let ρ:ℝ:=
  (((AL L).totient:ℕ):ℝ)/
   AL L
 have hρ:
   B2/log L≤ ρ:=by
  dsimp [ρ]
  exact EX hL
 have hc:0<B2:=
  Ds
 have hJ:
   1/log (L:ℝ)≤ ρ/B2:=by
  rw [le_div_iff₀ hc]
  simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hρ
 have hD:
   (Y:ℝ)/log L≤
    (Y:ℝ)*(ρ/B2):=by
  simpa [div_eq_mul_inv] using
   mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg Y)
 calc
  (∑n∈Icc 1 Y,
    if Rough L n then
     z^A2 L X n else 0)
    ≤ rawC*((Y:ℝ)/log L)*
      exp ((z-1)*AW L X):=
   hO
  _≤ rawC*((Y:ℝ)*(ρ/B2))*
     exp ((z-1)*AW L X):=by
   gcongr
  _=C3 z*Y*ρ*
     exp ((z-1)*AW L X):=by
   unfold C3
   dsimp [rawC]
   field_simp [hc.ne']
  _=C3 z*Y*
     (((AL L).totient:ℕ):ℝ)/
      AL L*
     exp ((z-1)*AW L X):=by
   dsimp [ρ]
   ring
lemma Nv
  {L Y j:ℕ} {A K z:ℝ}
  (hL:3≤ L) (hA:L≤ Y) (hY:2≤ Y)
  (hG:1≤ z) (hH:z≤ 5/2):
  ((E2 L Y A K j).card:ℝ)≤
   (CR z*Y*
     exp ((z-1)*j))/
    z^CQ A K j:=by
 have hB:=IQ (j:=j) hL hA
 have hF:=
  IR (j:=j) hL hA
 have hD:=
  Nr
   hL hB.1 hB.2 hY hG hH
 have hI:0≤ z-1:=sub_nonneg.mpr hG
 have hC:
   exp ((z-1)*
     AW L (BR L Y j))≤
    exp ((z-1)*j):=by
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hF hI)
 have hE:
   (∑n∈Icc 1 Y,
     z^A2 L (BR L Y j) n)≤
    CR z*Y*
     exp ((z-1)*j):=by
  exact hD.trans
   (mul_le_mul_of_nonneg_left hC
    (mul_nonneg
     (Fr z)
     (Nat.cast_nonneg Y)))
 unfold E2
 refine (IM
  (s:=Icc 1 Y)
  (f:=A2 L (BR L Y j))
  (B:=CQ A K j) hG).trans ?_
 exact div_le_div_of_nonneg_right hE
  (Real.rpow_nonneg (le_trans (by norm_num) hG) _)
lemma Nw
  {L Y j:ℕ} {A K z:ℝ}
  (hL:3≤ L) (hA:L≤ Y) (hY:2≤ Y)
  (hJ:1≤ z) (hK:z≤ 5/2):
  ((Dj L Y A K j).card:ℝ)≤
   (C3 z*Y*
     ((((AL L).totient:ℕ):ℝ)/
      AL L)*
     exp ((z-1)*j))/
    z^CQ A K j:=by
 have hB:=IQ (j:=j) hL hA
 have hH:=
  IR (j:=j) hL hA
 have hE:=
  Nu
   hL hB.1 hB.2 hY hJ hK
 have hM:0≤ z-1:=sub_nonneg.mpr hJ
 have hD:
   exp ((z-1)*
     AW L (BR L Y j))≤
    exp ((z-1)*j):=by
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hH hM)
 have hC:
   0≤ ((((AL L).totient:ℕ):ℝ)/
    AL L):=by positivity
 have hF:
   (∑n∈Icc 1 Y,
     if Rough L n then
      z^A2 L (BR L Y j) n
     else 0)≤
    C3 z*Y*
     ((((AL L).totient:ℕ):ℝ)/
      AL L)*
     exp ((z-1)*j):=by
  have hG:
    (∑n∈Icc 1 Y,
      if Rough L n then
       z^A2 L (BR L Y j) n
      else 0)≤
     (C3 z*Y*
      ((((AL L).totient:ℕ):ℝ)/
       AL L))*
      exp ((z-1)*
       AW L (BR L Y j)):=by
   simpa [div_eq_mul_inv,mul_assoc] using hE
  exact hG.trans
   (mul_le_mul_of_nonneg_left hD
    (mul_nonneg
     (mul_nonneg
      (Gc z)
      (Nat.cast_nonneg Y))
     hC))
 let s:=(Icc 1 Y).filter (Rough L)
 have hs:
   Dj L Y A K j=
    s.filter fun n↦
     CQ A K j<
      (A2 L (BR L Y j) n:ℝ):=by
  ext n
  simp [Dj,s,and_left_comm,and_assoc]
 rw [hs]
 refine (IM
  (s:=s)
  (f:=A2 L (BR L Y j))
  (B:=CQ A K j) hJ).trans ?_
 have hI:
   (∑n∈s,
     z^A2 L (BR L Y j) n)=
    ∑n∈Icc 1 Y,
     if Rough L n then
      z^A2 L (BR L Y j) n
     else 0:=by
  rw [sum_filter]
 rw [hI]
 exact div_le_div_of_nonneg_right hF
  (Real.rpow_nonneg (le_trans (by norm_num) hJ) _)
def CI (A z:ℝ):ℝ:=
 exp ((z-1)-A*log z)
lemma IT (A z:ℝ):
  0≤ CI A z:=by
 unfold CI
 positivity
lemma Gd
  {A z:ℝ} (hA:z-1<A*log z):
  CI A z<1:=by
 unfold CI
 rw [exp_lt_one_iff]
 linarith
lemma IU
  {A K z:ℝ} {j:ℕ}
  (hA:0≤ A) (hz:1<z):
  exp ((z-1)*j)/z^CQ A K j≤
   z^(-K)*exp (A*log z)*
    CI A z^j:=by
 have hF:0<z:=zero_lt_one.trans hz
 have hC:0≤ log z:=(log_pos hz).le
 have hE:
   (j:ℝ)-1≤ ((j-1:ℕ):ℝ):=by
  by_cases hj:j=0
  ·subst j
   norm_num
  ·have hB:1≤ j:=Nat.one_le_iff_ne_zero.mpr hj
   rw [Nat.cast_sub hB]
   norm_num
 rw [Real.rpow_def_of_pos hF,Real.rpow_def_of_pos hF]
 unfold CQ CI
 rw [←exp_sub,←Real.exp_nat_mul]
 rw [←exp_add,←exp_add]
 apply exp_le_exp.mpr
 have hD:
   A*((j:ℝ)-1)≤ A*((j-1:ℕ):ℝ):=
  mul_le_mul_of_nonneg_left hE hA
 nlinarith
def Cm (A z:ℝ):ℝ:=
 CR z*exp (A*log z)*
  (1-CI A z)⁻¹
def E6 (A z:ℝ):ℝ:=
 C3 z*exp (A*log z)*
  (1-CI A z)⁻¹
lemma Nx
  {A z:ℝ} (hA:z-1<A*log z):
  0≤ Cm A z:=by
 unfold Cm
 have hr:=Gd hA
 exact mul_nonneg
  (mul_nonneg (Fr z)
   (exp_pos _).le)
  (inv_nonneg.mpr (sub_nonneg.mpr hr.le))
lemma Ny
  {L Y j:ℕ} {A K z:ℝ}
  (hL:3≤ L) (hB:L≤ Y) (hY:2≤ Y)
  (hA:0≤ A) (hz:1<z) (hF:z≤ 5/2):
  ((E2 L Y A K j).card:ℝ)≤
   CR z*Y*z^(-K)*
    exp (A*log z)*CI A z^j:=by
 have hE:=
  Nv
   (j:=j) (A:=A) (K:=K) hL hB hY hz.le hF
 have hC:=
  IU (A:=A) (K:=K) (j:=j) hA hz
 have hD:
   0≤ CR z*(Y:ℝ):=
  mul_nonneg (Fr z)
   (Nat.cast_nonneg Y)
 calc
  ((E2 L Y A K j).card:ℝ)
    ≤ (CR z*Y*
      exp ((z-1)*j))/
     z^CQ A K j:=
   hE
  _=(CR z*Y)*
     (exp ((z-1)*j)/
      z^CQ A K j):=by ring
  _≤ (CR z*Y)*
     (z^(-K)*exp (A*log z)*
      CI A z^j):=
   mul_le_mul_of_nonneg_left hC hD
  _=CR z*Y*z^(-K)*
     exp (A*log z)*CI A z^j:=by ring
lemma Nz
  {L Y j:ℕ} {A K z:ℝ}
  (hL:3≤ L) (hB:L≤ Y) (hY:2≤ Y)
  (hA:0≤ A) (hz:1<z) (hG:z≤ 5/2):
  ((Dj L Y A K j).card:ℝ)≤
   C3 z*Y*
    ((((AL L).totient:ℕ):ℝ)/
     AL L)*
    z^(-K)*exp (A*log z)*
     CI A z^j:=by
 have hF:=
  Nw
   (j:=j) (A:=A) (K:=K) hL hB hY hz.le hG
 have hC:=
  IU (A:=A) (K:=K) (j:=j) hA hz
 have hD:
   0≤ ((((AL L).totient:ℕ):ℝ)/
    AL L):=by positivity
 have hE:
   0≤ C3 z*(Y:ℝ)*
    ((((AL L).totient:ℕ):ℝ)/
     AL L):=
  mul_nonneg
   (mul_nonneg (Gc z)
    (Nat.cast_nonneg Y))
   hD
 calc
  ((Dj L Y A K j).card:ℝ)
    ≤ (C3 z*Y*
      ((((AL L).totient:ℕ):ℝ)/
       AL L)*
      exp ((z-1)*j))/
     z^CQ A K j:=
   hF
  _=(C3 z*Y*
     ((((AL L).totient:ℕ):ℝ)/
      AL L))*
     (exp ((z-1)*j)/
      z^CQ A K j):=by ring
  _≤ (C3 z*Y*
     ((((AL L).totient:ℕ):ℝ)/
      AL L))*
     (z^(-K)*exp (A*log z)*
      CI A z^j):=
   mul_le_mul_of_nonneg_left hC hE
  _=C3 z*Y*
     ((((AL L).totient:ℕ):ℝ)/
      AL L)*
     z^(-K)*exp (A*log z)*
      CI A z^j:=by ring
lemma O0
  {L Y:ℕ} {A K z:ℝ}
  (hL:3≤ L) (hB:L≤ Y) (hY:2≤ Y)
  (hA:0≤ A) (hz:1<z) (hI:z≤ 5/2)
  (hF:z-1<A*log z):
  ((E4 L Y A K).card:ℝ)≤
   Cm A z*Y*z^(-K):=by
 let r:=CI A z
 let C:=CR z*(Y:ℝ)*
  z^(-K)*exp (A*log z)
 have hG:0≤ r:=IT A z
 have hH:r<1:=Gd hF
 have hC:0≤ C:=by
  dsimp [C]
  exact mul_nonneg
   (mul_nonneg
    (mul_nonneg
     (Fr z)
     (Nat.cast_nonneg Y))
    (Real.rpow_nonneg (zero_le_one.trans hz.le) _))
   (exp_pos _).le
 have hE:=
  Nl L Y A K
 have hD:
   ((E4 L Y A K).card:ℝ)≤
    ∑j∈C2 L Y,
     ((E2 L Y A K j).card:ℝ):=by
  exact_mod_cast hE
 calc
  ((E4 L Y A K).card:ℝ)
    ≤ ∑j∈C2 L Y,
      ((E2 L Y A K j).card:ℝ):=
   hD
  _≤ ∑j∈C2 L Y,C*r^j:=by
   gcongr with j hj
   dsimp [C,r]
   exact Ny
    hL hB hY hA hz hI
  _=C*∑j∈C2 L Y,r^j:=by
   rw [mul_sum]
  _≤ C*(1-r)⁻¹:=by
   apply mul_le_mul_of_nonneg_left _ hC
   unfold C2
   exact Fa hG hH _
  _=Cm A z*Y*z^(-K):=by
   dsimp [C,r]
   unfold Cm
   ring
lemma O1
  {L Y:ℕ} {A K z:ℝ}
  (hL:3≤ L) (hB:L≤ Y) (hY:2≤ Y)
  (hA:0≤ A) (hz:1<z) (hI:z≤ 5/2)
  (hF:z-1<A*log z):
  ((E5 L Y A K).card:ℝ)≤
   E6 A z*Y*
    ((((AL L).totient:ℕ):ℝ)/
     AL L)*
    z^(-K):=by
 let r:=CI A z
 let ρ:ℝ:=
  ((((AL L).totient:ℕ):ℝ)/
   AL L)
 let C:=C3 z*(Y:ℝ)*ρ*
  z^(-K)*exp (A*log z)
 have hG:0≤ r:=IT A z
 have hH:r<1:=Gd hF
 have hρ:0≤ ρ:=by
  dsimp [ρ]
  positivity
 have hC:0≤ C:=by
  dsimp [C]
  exact mul_nonneg
   (mul_nonneg
    (mul_nonneg
     (mul_nonneg
      (Gc z)
      (Nat.cast_nonneg Y))
     hρ)
    (Real.rpow_nonneg (zero_le_one.trans hz.le) _))
   (exp_pos _).le
 have hE:=
  Nn L Y A K
 have hD:
   ((E5 L Y A K).card:ℝ)≤
    ∑j∈C2 L Y,
     ((Dj L Y A K j).card:ℝ):=by
  exact_mod_cast hE
 calc
  ((E5 L Y A K).card:ℝ)
    ≤ ∑j∈C2 L Y,
      ((Dj L Y A K j).card:ℝ):=
   hD
  _≤ ∑j∈C2 L Y,C*r^j:=by
   gcongr with j hj
   dsimp [C,r,ρ]
   exact Nz
    hL hB hY hA hz hI
  _=C*∑j∈C2 L Y,r^j:=by
   rw [mul_sum]
  _≤ C*(1-r)⁻¹:=by
   apply mul_le_mul_of_nonneg_left _ hC
   unfold C2
   exact Fa hG hH _
  _=E6 A z*Y*
     ((((AL L).totient:ℕ):ℝ)/
      AL L)*
     z^(-K):=by
   dsimp [C,r,ρ]
   unfold E6
   ring
lemma O2
  {L N:ℕ} {A K z:ℝ}
  (hL:3≤ L) (hB:L≤ N) (hN:2≤ N)
  (hA:0≤ A) (hz:1<z) (hI:z≤ 5/2)
  (hD:z-1<A*log z):
  ((irregularRoughSource L A K N).card:ℝ)≤
   E6 A z*N*
    ((((AL L).totient:ℕ):ℝ)/
     AL L)*
    z^(-K):=by
 have hH:
   irregularRoughSource L A K N⊆
    (Icc 1 N).filter
     (fun n↦Rough L n∧¬Bg L A K n):=by
  intro n hn
  have hF:=mem_filter.mp hn
  have hG:=H4.mp hF.1
  exact mem_filter.mpr
   ⟨mem_Icc.mpr ⟨by omega,hG.2.1⟩,
    hG.2.2,hF.2⟩
 have hE:=
  Nk
   (A:=A) (K:=K) hL hB hA
 have hC:
   ((irregularRoughSource L A K N).card:ℝ)≤
    ((E5 L N A K).card:ℝ):=by
  exact_mod_cast card_le_card (hH.trans hE)
 exact hC.trans
  (O1
   hL hB hN hA hz hI hD)
lemma O3
  {L N:ℕ} {A K z:ℝ}
  (hL:3≤ L) (hC:L≤ 2*N) (hN:1≤ N)
  (hA:0≤ A) (hz:1<z) (hJ:z≤ 5/2)
  (hE:z-1<A*log z):
  ((irregularOddHost L A K N).card:ℝ)≤
   Cm A z*(2*N)*z^(-K):=by
 have hI:
   irregularOddHost L A K N⊆
    (Icc 1 (2*N)).filter
     (fun n↦¬Bg L A K n):=by
  intro n hn
  have hG:=mem_filter.mp hn
  have hH:=HA N hG.1
  exact mem_filter.mpr
   ⟨mem_Icc.mpr (E3.Da.mp hH),hG.2⟩
 have hF:=
  Nj
   (A:=A) (K:=K) hL hC hA
 have hD:
   ((irregularOddHost L A K N).card:ℝ)≤
    ((E4 L (2*N) A K).card:ℝ):=by
  exact_mod_cast card_le_card (hI.trans hF)
 have hB:2≤ 2*N:=by omega
 exact hD.trans (by
  simpa [Nat.cast_mul] using
   (O0
    (K:=K) hL hC hB hA hz hJ hE))
end E3.A3

-- ResidualMeanBridge
namespace E3.A3
open Finset
lemma Rough.oddRough {L n:ℕ} (h:Rough L n):
  B6 L n:=by
 intro p hp hA hB
 exact h p hp hB
lemma O4
  {L X a Y:ℕ} {q:ℝ} (ha:1≤ a) (hq:0≤ q):
  (∑n∈Icc a Y,
    if Rough L n then
     q^A2 L X n else 0)≤
   ∑n∈Icc 1 Y,
    if B6 L n then
     q^A2 L X n else 0:=by
 let f:ℕ→ℝ:=fun n↦
  if Rough L n then q^A2 L X n else 0
 let g:ℕ→ℝ:=fun n↦
  if B6 L n then q^A2 L X n else 0
 have hA (n:ℕ):f n≤ g n:=by
  dsimp [f,g]
  by_cases hr:Rough L n
  ·rw [if_pos hr,if_pos hr.oddRough]
  ·rw [if_neg hr]
   positivity
 have hB:Icc a Y⊆Icc 1 Y:=by
  intro n hn
  rw [mem_Icc] at hn ⊢
  exact ⟨ha.trans hn.1,hn.2⟩
 calc
  (∑n∈Icc a Y,
    if Rough L n then
     q^A2 L X n else 0)=
    ∑n∈Icc a Y,f n:=rfl
  _≤ ∑n∈Icc a Y,g n:=
   sum_le_sum fun n _↦hA n
  _≤ ∑n∈Icc 1 Y,g n:=by
   apply sum_le_sum_of_subset_of_nonneg hB
   intro n _ _
   dsimp [g]
   split_ifs<;>positivity
  _=_:=rfl
lemma O5
  {L X a Y:ℕ} {q:ℝ}
  (hL:3≤ L) (hA:L≤ X) (hB:L≤ Y)
  (hY:2≤ Y) (ha:1≤ a)
  (hC:0≤ q) (hD:q≤ 1):
  (∑n∈Icc a Y,
    if Rough L n then
     q^A2 L X n else 0)≤
   2*((Real.log 4+5)*Y/Real.log Y)*
    Real.exp
     (q*Ah (L-1) (min X Y)+
      Ah (min X Y) Y+38):=by
 exact (O4 ha hC).trans
  (IC
   hL hA hB hY hC hD)
end E3.A3

-- ResidualEnvelopePowers
namespace E3.A3
open Finset Real
section
def BO (q:ℝ):ℝ:=
 2*(log 4+5)*
  exp
   (q*BJ+
    2*BE+38)
lemma Ge (q:ℝ):
  0<BO q:=by
 unfold BO
 positivity
lemma O6
  {L X Y:ℕ} {q:ℝ}
  (hL:3≤ L) (hB:L≤ X) (hC:L≤ Y)
  (hY:2≤ Y) (hN:0≤ q) (hO:q≤ 1):
  (∑n∈Icc 1 Y,
    if B6 L n then
     q^A2 L X n else 0)≤
   BO q*((Y:ℝ)/log L)*
    exp
     ((q-1)*
      AW L (min X Y)):=by
 have hA:L≤ min X Y:=le_min hB hC
 have hE:min X Y≤ Y:=min_le_right _ _
 have hD:2≤ min X Y:=by omega
 have hF:=
  IC hL hB hC hY hN hO
 have hP:=
  Fq hL hA
 have hR:=
  Gb hD hE
 have hQ:=
  mul_le_mul_of_nonneg_left hP hN
 have hJ:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hK:0<log ((min X Y:ℕ):ℝ):=
  log_pos (by exact_mod_cast (show 1< min X Y by omega))
 have hM:0<log (Y:ℝ):=
  log_pos (by exact_mod_cast (show 1<Y by omega))
 have hH:
   q*Ah (L-1) (min X Y)+
     Ah (min X Y) Y+38≤
    log (log Y)-log (log L)+
     (q-1)*AW L (min X Y)+
     (q*BJ+
      2*BE+38):=by
  unfold AW at hQ ⊢
  rw [log_div hK.ne' hJ.ne'] at hQ ⊢
  nlinarith
 have hG:=exp_le_exp.mpr hH
 have hI:
   0≤ 2*((log 4+5)*(Y:ℝ)/log Y):=by
  positivity
 calc
  (∑n∈Icc 1 Y,
    if B6 L n then
     q^A2 L X n else 0)
    ≤ 2*((log 4+5)*Y/log Y)*
      exp
       (q*Ah (L-1) (min X Y)+
        Ah (min X Y) Y+38):=
   hF
  _≤ 2*((log 4+5)*Y/log Y)*
     exp
      (log (log Y)-log (log L)+
       (q-1)*AW L (min X Y)+
       (q*BJ+
        2*BE+38)):=
   mul_le_mul_of_nonneg_left hG hI
  _=BO q*((Y:ℝ)/log L)*
     exp
      ((q-1)*
       AW L (min X Y)):=by
   unfold BO
   rw [show
     log (log (Y:ℝ))-log (log (L:ℝ))+
        (q-1)*AW L (min X Y)+
        (q*BJ+
         2*BE+38)=
      log (log (Y:ℝ))-log (log (L:ℝ))+
       ((q*BJ+
        2*BE+38)+
       (q-1)*AW L (min X Y)) by ring,
    ←log_div hM.ne' hJ.ne',
    exp_add,exp_log (div_pos hM hJ),
    exp_add]
   field_simp [hM.ne',hJ.ne']
lemma O7
  {L T:ℕ} {r:ℝ}
  (hL:3≤ L) (hA:L≤ T):
  exp (r*AW L T)=
   (log (T:ℝ)/log (L:ℝ))^r:=by
 have hB:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hC:0<log (T:ℝ):=
  log_pos (by exact_mod_cast (show 1<T by omega))
 rw [Real.rpow_def_of_pos (div_pos hC hB)]
 unfold AW
 congr 1
 ring
lemma O8
  {L X Y:ℕ} {q:ℝ}
  (hL:3≤ L) (hA:L≤ X) (hB:L≤ Y)
  (hY:2≤ Y) (hC:0≤ q) (hD:q≤ 1):
  (∑n∈Icc 1 Y,
    if B6 L n then
     q^A2 L X n else 0)≤
   BO q*((Y:ℝ)/log L)*
    (log ((min X Y:ℕ):ℝ)/log (L:ℝ))^(q-1):=by
 simpa [O7 hL (le_min hA hB)] using
  (O6 hL hA hB hY hC hD)
end
end E3.A3

-- MixedIndicator
namespace E3.A3
open Finset Real
open scoped ArithmeticFunction.Omega
section
lemma Gf
  {L n:ℕ} (hn:2≤ n) (hE:Rough L n):
  L≤ n:=by
 obtain ⟨p,hD,hB⟩:=
  Nat.exists_prime_and_dvd (by omega:n≠1)
 have hC:L≤ p:=by
  by_contra hA
  exact hE p hD (Nat.lt_of_not_ge hA) hB
 exact hC.trans (Nat.le_of_dvd (by omega) hB)
lemma O9
  {L N:ℕ} {Ab Kb Ao Ko:ℝ} {q:B8}
  (hq:q∈BB L N Ab Kb Ao Ko):
  A2 L (AE q) (At q)+
     ArithmeticFunction.cardFactors (AP q)+
     ArithmeticFunction.cardFactors (AE q)=
   A2 L (AE q)
    (Cz q):=by
 have hB:=hq
 rw [BB,mem_filter] at hB
 rcases hB with
  ⟨hA,_hcop,_hw6u,_hx8u,_haHost,_hbLower,
   _hbUpper,hE,hK,hP,_htOdd,
   _huOdd,_hwOdd,_hxOdd,_hbRegular,_haRegular⟩
 rcases mem_product.mp hA with ⟨hF,hM⟩
 rcases mem_product.mp hF with ⟨hD,hH⟩
 have hC:0<At q:=(mem_Icc.mp hD).1
 have hG:0<AP q:=(mem_Icc.mp hH).1
 have hL:0<Ag q:=(mem_Icc.mp hM).1
 have hN:0<AE q:=by
  simp only [AE]
  omega
 have hJ:AP q≤ AE q:=by
  simp only [AE]
  omega
 have hI:
   A2 L (AE q) (AP q)=
    ArithmeticFunction.cardFactors (AP q):=
  F6
   hG hJ hK
 have hO:
   A2 L (AE q) (AE q)=
    ArithmeticFunction.cardFactors (AE q):=
  F6
   hN le_rfl hP
 rw [←hI,←hO]
 unfold Cz
 rw [EC
  (Nat.mul_ne_zero hC.ne' hG.ne') hN.ne',
  EC hC.ne' hG.ne']
lemma OA
  {L N:ℕ} {Ab Kb Ao Ko:ℝ} {q:B8}
  (hq:q∈BB L N Ab Kb Ao Ko):
  A2 L (AE q) (At q)+
     A2 L (AE q) (Ag q)+
     ArithmeticFunction.cardFactors (AE q)=
   A2 L (AE q)
    (Cy q):=by
 have hB:=hq
 rw [BB,mem_filter] at hB
 rcases hB with
  ⟨hA,_hcop,_hw6u,_hx8u,_haHost,_hbLower,
   _hbUpper,_htRough,_huRough,hK,_htOdd,
   _huOdd,_hwOdd,_hxOdd,_hbRegular,_haRegular⟩
 rcases mem_product.mp hA with ⟨hE,hH⟩
 rcases mem_product.mp hE with ⟨hD,_huBox⟩
 have hC:0<At q:=(mem_Icc.mp hD).1
 have hG:0<Ag q:=(mem_Icc.mp hH).1
 have hI:0<AE q:=by
  simp only [AE]
  have hF:0<AP q:=(mem_Icc.mp _huBox).1
  omega
 have hJ:
   A2 L (AE q) (AE q)=
    ArithmeticFunction.cardFactors (AE q):=
  F6
   hI le_rfl hK
 rw [←hJ]
 unfold Cy
 rw [EC
  (Nat.mul_ne_zero hC.ne' hG.ne') hI.ne',
  EC hC.ne' hG.ne']
lemma OB
  {L N:ℕ} {Ab Kb Ao Ko:ℝ} {q:B8}
  (hq:q∈BB L N Ab Kb Ao Ko):
  ((A2 L (AE q) (At q)+
    ArithmeticFunction.cardFactors (AP q)+
    ArithmeticFunction.cardFactors (AE q):ℕ):ℝ)≤
   Ab*log (log (AE q)/log L)+Kb:=by
 have hC:=hq
 rw [BB,mem_filter] at hC
 rcases hC.2 with
  ⟨_hcop,_hw6u,_hx8u,_haHost,_hbLower,_hbUpper,
   _htRough,_huRough,hJ,_htOdd,_huOdd,_hwOdd,
   _hxOdd,hB,_haRegular⟩
 have hF:0<AP q:=by
  rcases mem_product.mp hC.1 with ⟨hE,_hwBox⟩
  exact (mem_Icc.mp (mem_product.mp hE).2).1
 have hG:0<Ag q:=by
  rcases mem_product.mp hC.1 with ⟨_htuBox,hH⟩
  exact (mem_Icc.mp hH).1
 have hI:2≤ AE q:=by
  simp only [AE]
  omega
 have hA:L≤ AE q:=
  Gf hI hJ
 have hD:=
  hB (AE q) hA
 rw [O9 hq]
 exact hD
lemma OC
  {L N:ℕ} {Ab Kb Ao Ko:ℝ} {q:B8}
  (hq:q∈BB L N Ab Kb Ao Ko):
  ((A2 L (AE q) (At q)+
    A2 L (AE q) (Ag q)+
    ArithmeticFunction.cardFactors (AE q):ℕ):ℝ)≤
   Ao*log (log (AE q)/log L)+Ko:=by
 have hC:=hq
 rw [BB,mem_filter] at hC
 rcases hC.2 with
  ⟨_hcop,_hw6u,_hx8u,_haHost,_hbLower,_hbUpper,
   _htRough,_huRough,hJ,_htOdd,_huOdd,_hwOdd,
   _hxOdd,_hbRegular,hB⟩
 have hF:0<AP q:=by
  rcases mem_product.mp hC.1 with ⟨hE,_hwBox⟩
  exact (mem_Icc.mp (mem_product.mp hE).2).1
 have hG:0<Ag q:=by
  rcases mem_product.mp hC.1 with ⟨_htuBox,hH⟩
  exact (mem_Icc.mp hH).1
 have hI:2≤ AE q:=by
  simp only [AE]
  omega
 have hA:L≤ AE q:=
  Gf hI hJ
 have hD:=
  hB (AE q) hA
 rw [OA hq]
 exact hD
lemma OD
  {L N:ℕ} {Ab Kb Ao Ko qb qo:ℝ} {q:B8}
  (hA:1<qb) (hB:1<qo)
  (hq:q∈BB L N Ab Kb Ao Ko):
  (1:ℝ)≤
   exp (
    log qb*
     (Ab*log (log (AE q)/log L)+Kb -
      ((A2 L (AE q) (At q)+
       ArithmeticFunction.cardFactors (AP q)+
       ArithmeticFunction.cardFactors
        (AE q):ℕ):ℝ))+
    log qo*
     (Ao*log (log (AE q)/log L)+Ko -
      ((A2 L (AE q) (At q)+
       A2 L (AE q) (Ag q)+
       ArithmeticFunction.cardFactors
        (AE q):ℕ):ℝ))):=by
 apply one_le_exp
 exact add_nonneg
  (mul_nonneg (log_pos hA).le
   (sub_nonneg.mpr
    (OB hq)))
  (mul_nonneg (log_pos hB).le
   (sub_nonneg.mpr
    (OC hq)))
def E7
  (L:ℕ) (Ab Kb Ao Ko qb qo:ℝ) (q:B8):ℝ:=
 qb^Kb*qo^Ko*
  (log (AE q)/log L)^
   (Ab*log qb+Ao*log qo)*
  (1/qb)^ArithmeticFunction.cardFactors (AP q)*
  (1/qo)^
   A2 L (AE q) (Ag q)*
  (1/(qb*qo))^
   ArithmeticFunction.cardFactors (AE q)*
  (1/(qb*qo))^
   A2 L (AE q) (At q)
lemma OE
  {L N:ℕ} {Ab Kb Ao Ko qb qo:ℝ} {q:B8}
  (hL:3≤ L) (hG:1<qb) (hJ:1<qo)
  (hq:q∈BB L N Ab Kb Ao Ko):
  (1:ℝ)≤
   E7 L Ab Kb Ao Ko qb qo q:=by
 let x:=AE q
 let countT:=A2 L x (At q)
 let countU:=ArithmeticFunction.cardFactors (AP q)
 let countW:=A2 L x (Ag q)
 let countX:=ArithmeticFunction.cardFactors x
 let ratio:ℝ:=log x/log L
 have hF:=hq
 rw [BB,mem_filter] at hF
 have hO:0<AP q:=by
  rcases mem_product.mp hF.1 with ⟨hN,_hwBox⟩
  exact (mem_Icc.mp (mem_product.mp hN).2).1
 have hP:0<Ag q:=by
  rcases mem_product.mp hF.1 with ⟨_htuBox,hQ⟩
  exact (mem_Icc.mp hQ).1
 have hR:2≤ x:=by
  dsimp [x,AE]
  omega
 have hB:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hC:0<log (x:ℝ):=
  log_pos (by exact_mod_cast (show 1<x by omega))
 have hM:0<ratio:=div_pos hC hB
 have hH:0<qb:=zero_lt_one.trans hG
 have hK:0<qo:=zero_lt_one.trans hJ
 have hI:0<qb*qo:=mul_pos hH hK
 have hE (r:ℝ) (hr:0<r) (n:ℕ):
   (1/r)^n=exp (-(n:ℝ)*log r):=by
  have hA:exp (-log r)=(1/r:ℝ):=by
   rw [exp_neg,exp_log hr]
   exact (one_div r).symm
  calc
   (1/r)^n=exp (-log r)^n:=by rw [hA]
   _=exp ((n:ℝ)*(-log r)):=
    (exp_nat_mul (-log r) n).symm
   _=exp (-(n:ℝ)*log r):=by ring_nf
 have hD:
   E7 L Ab Kb Ao Ko qb qo q=
    exp (
     log qb*
      (Ab*log ratio+Kb -
       (((countT+countU+countX:ℕ):ℝ)))+
     log qo*
      (Ao*log ratio+Ko -
       (((countT+countW+countX:ℕ):ℝ)))):=by
  unfold E7
  dsimp [x,countT,countU,countW,countX,ratio]
  rw [Real.rpow_def_of_pos hH,
   Real.rpow_def_of_pos hK,
   Real.rpow_def_of_pos hM,
   hE qb hH,hE qo hK,
   hE (qb*qo) hI,
   hE (qb*qo) hI,
   log_mul hH.ne' hK.ne']
  repeat' rw [←exp_add]
  congr 1
  push_cast
  ring
 rw [hD]
 simpa [x,ratio,countT,countU,countW,countX] using
  (OD hG hJ hq)
end
end E3.A3

-- MixedOuterWeight
namespace E3.A3
open Finset
open scoped ArithmeticFunction.Omega
section
lemma OF
  {L N:ℕ} {Ab Kb Ao Ko qb qo:ℝ} {q:B8} {z:ℕ}
  (hL:3≤ L) (hI:1<qb) (hM:1<qo)
  (hb:z≤ AE q)
  (hq:q∈BB L N Ab Kb Ao Ko):
  (1/qb)^ArithmeticFunction.cardFactors (AP q)*
     (1/qo)^
      A2 L (AE q) (Ag q)*
     (1/(qb*qo))^
      ArithmeticFunction.cardFactors (AE q)≤
   Ba (A5 z)
    (Aa L (1/qb)) (Ac L (1/qo))
    (Ad L (1/(qb*qo)))
    (AP q) (Ag q):=by
 have hH:=hq
 rw [BB,mem_filter] at hH
 rcases hH with
  ⟨hG,_hcop,_hw6u,_hx8u,_haHost,_hbLower,
   _hbUpper,_htRough,hT,ha,_htOdd,
   _huOdd,_hwOdd,_hxOdd,_hbRegular,_haRegular⟩
 rcases mem_product.mp hG with ⟨hQ,hY⟩
 rcases mem_product.mp hQ with ⟨_htBox,hS⟩
 have hR:AP q≠0:=
  Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hS).1
 have hV:Ag q≠0:=
  Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hY).1
 have hZ:AE q≠0:=by
  simp only [AE]
  omega
 have hJ:0<qb:=zero_lt_one.trans hI
 have hN:0<qo:=zero_lt_one.trans hM
 have hK:0<qb*qo:=mul_pos hJ hN
 have hA:0≤ (1/qb:ℝ):=by positivity
 have hB:(1/qb:ℝ)≤ 1:=
  (div_le_one₀ hJ).mpr hI.le
 have hC:0≤ (1/qo:ℝ):=by positivity
 have hD:(1/qo:ℝ)≤ 1:=
  (div_le_one₀ hN).mpr hM.le
 have hO:0≤ (1/(qb*qo):ℝ):=by positivity
 have hF:1≤ qb*qo:=by
  nlinarith [mul_pos (sub_pos.mpr hI) (sub_pos.mpr hM)]
 have hP:(1/(qb*qo):ℝ)≤ 1:=
  (div_le_one₀ hK).mpr hF
 have hU:
   (1/qb)^ArithmeticFunction.cardFactors (AP q)≤
    (1/qb)^
     A2 L z (AP q):=
  F7
   hA hB L z (AP q)
 have hW:
   (1/qo)^
     A2 L (AE q) (Ag q)≤
    (1/qo)^
     A2 L z (Ag q):=
  pow_le_pow_of_le_one hC hD
   (FQ L (Ag q) hb)
 have hX:
   (1/(qb*qo))^
     ArithmeticFunction.cardFactors (AE q)≤
    (1/(qb*qo))^
     A2 L z (AE q):=
  F7
   hO hP L z (AE q)
 have hE:=
  Lx
   hL hR hV hZ hT ha
   hA hB hC hD hO hP
   (z:=z)
 calc
  (1/qb)^ArithmeticFunction.cardFactors (AP q)*
     (1/qo)^
      A2 L (AE q) (Ag q)*
     (1/(qb*qo))^
      ArithmeticFunction.cardFactors (AE q)
    ≤ (1/qb)^
       A2 L z (AP q)*
      (1/qo)^
       A2 L z (Ag q)*
      (1/(qb*qo))^
       A2 L z (AE q):=by
   exact mul_le_mul
    (mul_le_mul hU hW (by positivity) (by positivity))
    hX (by positivity) (by positivity)
  _≤ Ba (A5 z)
     (Aa L (1/qb)) (Ac L (1/qo))
     (Ad L (1/(qb*qo)))
     (AP q) (Ag q):=
   hE
end
end E3.A3

-- MixedBoxAssembly
namespace E3.A3
open Finset Real
open scoped ArithmeticFunction.Omega BigOperators
section
def BW
  (L N:ℕ) (Ab Kb Ao Ko:ℝ) (X:ℕ):Finset B8:=
 (BB L N Ab Kb Ao Ko).filter fun q↦
  AP q∈Ico X (2*X)∧Ag q∈Icc 1 (8*X)
@[simp] lemma EN
  {L N X:ℕ} {Ab Kb Ao Ko:ℝ} {q:B8}:
  q∈BW L N Ab Kb Ao Ko X↔
   q∈BB L N Ab Kb Ao Ko∧
    AP q∈Ico X (2*X)∧
    Ag q∈Icc 1 (8*X):=by
 simp [BW]
lemma Gg
  {L N X:ℕ} {Ab Kb Ao Ko:ℝ} {q:B8}
  (hq:q∈BW L N Ab Kb Ao Ko X):
  X≤ AE q∧AE q≤ 16*X:=by
 have hA:=EN.mp hq
 have hC:=mem_Ico.mp hA.2.1
 have hB:=hA.1
 rw [BB,mem_filter] at hB
 have hD:=hB.2.2.2.1
 constructor
 ·dsimp [AE]
  omega
 ·omega
lemma OG
  {L N X:ℕ} {Ab Kb Ao Ko:ℝ} {q:B8}
  (hq:q∈BW L N Ab Kb Ao Ko X):
  At q≤ N/(X*X):=by
 have hC:=EN.mp hq
 have hE:=mem_Ico.mp hC.2.1
 have hA:0<X:=by omega
 have hF:=(Gg hq).1
 have hD:=hC.1
 rw [BB,mem_filter] at hD
 rcases hD.2 with
  ⟨_hcop,_hw6u,_hx8u,_haHost,_hbLower,hB,
   _htRough,_huRough,_hxRough,_htOdd,_huOdd,_hwOdd,
   _hxOdd,_hbRegular,_haRegular⟩
 change At q*AP q*AE q≤ N at hB
 apply (Nat.le_div_iff_mul_le (Nat.mul_pos hA hA)).2
 calc
  At q*(X*X)≤
    At q*(AP q*AE q):=by
   exact Nat.mul_le_mul_left _
    (Nat.mul_le_mul hE.1 hF)
  _=At q*AP q*AE q:=by ring
  _≤ N:=hB
def Aj
  (L X:ℕ) (Ab Kb Ao Ko qb qo:ℝ):ℝ:=
 qb^Kb*qo^Ko*
  (log (16*X)/log L)^(Ab*log qb+Ao*log qo)
def D4
  (L z X:ℕ) (qb qo:ℝ) (q:B8):ℝ:=
 (if Rough L (At q) then
   (1/(qb*qo))^
    A2 L X (At q)
  else 0)*
  Ba (A5 z)
   (Aa L (1/qb)) (Ac L (1/qo))
   (Ad L (1/(qb*qo)))
   (AP q) (Ag q)
lemma Gh
  {L z u w:ℕ} {qb qo:ℝ}
  (hB:1<qb) (hD:1<qo):
  0≤ Ba (A5 z)
   (Aa L (1/qb)) (Ac L (1/qo))
   (Ad L (1/(qb*qo))) u w:=by
 have hC:0<qb:=zero_lt_one.trans hB
 have hE:0<qo:=zero_lt_one.trans hD
 unfold Ba
 apply prod_nonneg
 intro p hp
 by_cases hA:p<L
 ·simp only [Aa,Ac,Ad,if_pos hA]
  split_ifs<;>norm_num
 ·simp only [Aa,Ac,Ad,if_neg hA]
  split_ifs<;>positivity
lemma OH
  {L z X:ℕ} {qb qo:ℝ} (hA:1<qb) (hB:1<qo)
  (q:B8):
  0≤ D4 L z X qb qo q:=by
 unfold D4
 split_ifs
 ·exact mul_nonneg (by positivity)
   (Gh hA hB)
 ·simp
lemma OI
  {L N z X:ℕ} {Ab Kb Ao Ko qb qo:ℝ} {q:B8}
  (hL:3≤ L) (hX:1≤ X) (hi:z≤ X)
  (hQ:1<qb) (hS:1<qo)
  (hM:0≤ Ab*log qb+Ao*log qo)
  (hq:q∈BW L N Ab Kb Ao Ko X):
  E7 L Ab Kb Ao Ko qb qo q≤
   Aj L X Ab Kb Ao Ko qb qo*
    D4 L z X qb qo q:=by
 have hH:=EN.mp hq
 have hO:=hH.1
 have hh:=Gg hq
 have hP:=hO
 rw [BB,mem_filter] at hP
 rcases hP.2 with
  ⟨_hcop,_hw6u,_hx8u,_haHost,_hbLower,_hbUpper,
   hc,_huRough,_hxRough,_htOdd,_huOdd,_hwOdd,
   _hxOdd,_hbRegular,_haRegular⟩
 have hR:0<qb:=zero_lt_one.trans hQ
 have hT:0<qo:=zero_lt_one.trans hS
 have hK:0<qb*qo:=mul_pos hR hT
 have ha:0≤ (1/(qb*qo):ℝ):=by positivity
 have hN:1≤ qb*qo:=by
  nlinarith [mul_pos (sub_pos.mpr hQ) (sub_pos.mpr hS)]
 have hb:(1/(qb*qo):ℝ)≤ 1:=
  (div_le_one₀ hK).mpr hN
 have hF:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hg:0<AE q:=by omega
 have hA:0<16*X:=by omega
 have he:1≤ AP q:=
  hX.trans (mem_Ico.mp hH.2.1).1
 have hf:1≤ Ag q:=
  (mem_Icc.mp hH.2.2).1
 have hG:
   log (AE q:ℝ)≤ log (16*X:ℕ):=
  Real.strictMonoOn_log.monotoneOn
   (by simpa only [Set.mem_Ioi] using
    (show (0:ℝ)<AE q by exact_mod_cast hg))
   (by simpa only [Set.mem_Ioi] using
    (show (0:ℝ)<(16*X:ℕ) by exact_mod_cast hA))
   (by exact_mod_cast hh.2)
 have hU:
   0≤ log (AE q)/log L:=by
  have:0<log (AE q:ℝ):=
   log_pos (by
    exact_mod_cast (show 1<AE q by
     dsimp [AE]
     omega))
  positivity
 have hV:
   log (AE q)/log L≤
    log (16*X)/log L:=
  (div_le_div_iff_of_pos_right hF).2
   (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hG)
 have hW:
   (log (AE q)/log L)^
     (Ab*log qb+Ao*log qo)≤
    (log (16*X)/log L)^
     (Ab*log qb+Ao*log qo):=
  Real.rpow_le_rpow hU hV hM
 have hI:=
  OF
   hL hQ hS (hi.trans hh.1) hO
 have hY:
   (1/(qb*qo))^
     A2 L (AE q) (At q)≤
    (1/(qb*qo))^
     A2 L X (At q):=
  pow_le_pow_of_le_one ha hb
   (FQ L (At q) hh.1)
 have hB:
   0≤ qb^Kb*qo^Ko:=by
  exact mul_nonneg
   (Real.rpow_nonneg hR.le Kb)
   (Real.rpow_nonneg hT.le Ko)
 have hD:
   0≤ (log (16*X)/log L)^
    (Ab*log qb+Ao*log qo):=
  Real.rpow_nonneg (hU.trans hV) _
 have hJ:
   0≤
    (1/qb)^ArithmeticFunction.cardFactors (AP q)*
     (1/qo)^
      A2 L (AE q) (Ag q)*
     (1/(qb*qo))^
      ArithmeticFunction.cardFactors (AE q):=by
  positivity
 have hE:
   0≤ Ba (A5 z)
    (Aa L (1/qb)) (Ac L (1/qo))
    (Ad L (1/(qb*qo)))
    (AP q) (Ag q):=
  Gh hQ hS
 have hZ:
   0≤ (1/(qb*qo))^
    A2 L (AE q) (At q):=by
  positivity
 have hd:
   0≤
    (qb^Kb*qo^Ko*
      (log (16*X)/log L)^
       (Ab*log qb+Ao*log qo))*
     Ba (A5 z)
      (Aa L (1/qb)) (Ac L (1/qo))
      (Ad L (1/(qb*qo)))
      (AP q) (Ag q):=by
  positivity
 have hC:
   (qb^Kb*qo^Ko*
     (log (AE q)/log L)^
      (Ab*log qb+Ao*log qo))*
    ((1/qb)^ArithmeticFunction.cardFactors (AP q)*
     (1/qo)^
      A2 L (AE q) (Ag q)*
     (1/(qb*qo))^
      ArithmeticFunction.cardFactors (AE q))≤
   (qb^Kb*qo^Ko*
     (log (16*X)/log L)^
      (Ab*log qb+Ao*log qo))*
    Ba (A5 z)
     (Aa L (1/qb)) (Ac L (1/qo))
     (Ad L (1/(qb*qo)))
     (AP q) (Ag q):=
  mul_le_mul
   (mul_le_mul_of_nonneg_left hW hB)
   hI hJ
   (mul_nonneg hB hD)
 unfold E7 Aj
 unfold D4
 rw [if_pos hc]
 calc
  qb^Kb*qo^Ko*
      (log (AE q)/log L)^
       (Ab*log qb+Ao*log qo)*
     (1/qb)^
      ArithmeticFunction.cardFactors (AP q)*
     (1/qo)^
      A2 L (AE q) (Ag q)*
     (1/(qb*qo))^
      ArithmeticFunction.cardFactors (AE q)*
     (1/(qb*qo))^
      A2 L (AE q) (At q)
    =
     ((qb^Kb*qo^Ko*
       (log (AE q)/log L)^
        (Ab*log qb+Ao*log qo))*
      ((1/qb)^
        ArithmeticFunction.cardFactors (AP q)*
       (1/qo)^
        A2 L
         (AE q) (Ag q)*
       (1/(qb*qo))^
        ArithmeticFunction.cardFactors (AE q)))*
      (1/(qb*qo))^
       A2 L
        (AE q) (At q):=by ring
  _≤
     (qb^Kb*qo^Ko*
       (log (16*X)/log L)^
        (Ab*log qb+Ao*log qo)*
      Ba (A5 z)
       (Aa L (1/qb)) (Ac L (1/qo))
       (Ad L (1/(qb*qo)))
       (AP q) (Ag q))*
      (1/(qb*qo))^
       A2 L X (At q):=by
     exact mul_le_mul hC hY
      hZ hd
  _=qb^Kb*qo^Ko*
     (log (16*X)/log L)^
      (Ab*log qb+Ao*log qo)*
     ((1/(qb*qo))^
       A2 L X (At q)*
      Ba (A5 z)
       (Aa L (1/qb)) (Ac L (1/qo))
       (Ad L (1/(qb*qo)))
       (AP q) (Ag q)):=by ring
def EO (N X:ℕ):Finset B8:=
 ((Icc 1 (N/(X*X)))×ˢ Ico X (2*X))×ˢ
  Icc 1 (8*X)
lemma OJ
  {L N X:ℕ} {Ab Kb Ao Ko:ℝ}:
  BW L N Ab Kb Ao Ko X⊆
   EO N X:=by
 intro q hq
 have hA:=EN.mp hq
 rw [EO,mem_product]
 refine ⟨?_,hA.2.2⟩
 rw [mem_product]
 have hB:=hA.1
 rw [BB,mem_filter] at hB
 rcases mem_product.mp hB.1 with ⟨hD,_hwBox⟩
 have hC:=(mem_Icc.mp (mem_product.mp hD).1).1
 exact ⟨mem_Icc.mpr
  ⟨hC,OG hq⟩,hA.2.1⟩
lemma OK
  (L N z X:ℕ) (qb qo:ℝ):
  (∑q∈EO N X,
    D4 L z X qb qo q)=
   (∑t∈Icc 1 (N/(X*X)),
     if Rough L t then
      (1/(qb*qo))^
       A2 L X t
     else 0)*
    B9
     (BH (P:=A5 z)
      (Aa L (1/qb)) (Ac L (1/qo))
      (Ad L (1/(qb*qo)))) X:=by
 rw [I3]
 unfold EO D4
 simp only [sum_product]
 rw [sum_mul]
 apply Finset.sum_congr rfl
 intro t ht
 rw [mul_sum]
 apply Finset.sum_congr rfl
 intro u hu
 rw [mul_sum]
 apply Finset.sum_congr rfl
 intro w hw
 rfl
lemma IV
  {L N z X:ℕ} {Ab Kb Ao Ko qb qo:ℝ}
  (hL:3≤ L) (hX:1≤ X) (hN:z≤ X)
  (hF:1<qb) (hH:1<qo)
  (hM:0≤ Ab*log qb+Ao*log qo):
  ((BW
    L N Ab Kb Ao Ko X).card:ℝ)≤
   Aj L X Ab Kb Ao Ko qb qo*
    B9
     (BH (P:=A5 z)
      (Aa L (1/qb)) (Ac L (1/qo))
      (Ad L (1/(qb*qo)))) X*
    (∑t∈Icc 1 (N/(X*X)),
     if Rough L t then
      (1/(qb*qo))^
       A2 L X t
     else 0):=by
 let B:=BW L N Ab Kb Ao Ko X
 let C:=Aj L X Ab Kb Ao Ko qb qo
 have hC:
   (B.card:ℝ)≤
    ∑q∈B,
     E7 L Ab Kb Ao Ko qb qo q:=by
  calc
   (B.card:ℝ)=∑q∈B,(1:ℝ):=by simp
   _≤ _:=by
    apply sum_le_sum
    intro q hq
    exact OE hL hF hH
     (EN.mp (by simpa [B] using hq)).1
 have hE:
   (∑q∈B,
     E7 L Ab Kb Ao Ko qb qo q)≤
    C*∑q∈B,D4 L z X qb qo q:=by
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  exact OI
   hL hX hN hF hH hM hq
 have hK:
   B⊆EO N X:=
  OJ
 have hJ:
   (∑q∈B,D4 L z X qb qo q)≤
    ∑q∈EO N X,
     D4 L z X qb qo q:=
  sum_le_sum_of_subset_of_nonneg hK
   (fun q _ _↦OH hF hH q)
 have hB:0≤ C:=by
  dsimp [C,Aj]
  have hG:0<qb:=zero_lt_one.trans hF
  have hI:0<qo:=zero_lt_one.trans hH
  have hD:0<log (L:ℝ):=
   log_pos (by exact_mod_cast (show 1<L by omega))
  have hA:1<16*X:=by omega
  exact mul_nonneg
   (mul_nonneg (Real.rpow_nonneg hG.le _)
    (Real.rpow_nonneg hI.le _))
   (Real.rpow_nonneg
    (div_nonneg
     (log_nonneg (by exact_mod_cast hA.le)) hD.le) _)
 calc
  ((BW
    L N Ab Kb Ao Ko X).card:ℝ)=
    (B.card:ℝ):=rfl
  _≤ ∑q∈B,
     E7 L Ab Kb Ao Ko qb qo q:=
   hC
  _≤ C*∑q∈B,D4 L z X qb qo q:=
   hE
  _≤ C*∑q∈EO N X,
     D4 L z X qb qo q:=
   mul_le_mul_of_nonneg_left hJ hB
  _=_:=by
   rw [OK]
   dsimp [C]
   ring
def BA
  (L N X:ℕ) (qb qo:ℝ):ℝ:=
 let Y:=N/(X*X)
 2*((log 4+5)*Y/log Y)*
  exp
   ((1/(qb*qo))*
     Ah (L-1) (min X Y)+
    Ah (min X Y) Y+38)
lemma DU
  {L X:ℕ} {Ab Kb Ao Ko qb qo:ℝ}
  (hL:3≤ L) (hX:1≤ X)
  (hC:1<qb) (hE:1<qo):
  0≤ Aj L X Ab Kb Ao Ko qb qo:=by
 unfold Aj
 have hD:0<qb:=zero_lt_one.trans hC
 have hF:0<qo:=zero_lt_one.trans hE
 have hB:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hA:1<16*X:=by omega
 exact mul_nonneg
  (mul_nonneg (Real.rpow_nonneg hD.le _)
   (Real.rpow_nonneg hF.le _))
  (Real.rpow_nonneg
   (div_nonneg
    (log_nonneg (by exact_mod_cast hA.le)) hB.le) _)
end
end E3.A3

-- MixedMainReduction
namespace E3.A3
open Finset
open scoped ArithmeticFunction.Omega
section
def EP (O B:Finset ℕ):Finset (ℕ×ℕ):=
 (E3.mixedEdges O B).filter fun e↦e.1≤ 4*e.2
def FF
  (O B:Finset ℕ):Finset (ℕ×ℕ):=
 (E3.mixedEdges O B).filter fun e↦¬e.1≤ 4*e.2
@[simp] lemma OL
  {O B:Finset ℕ} {a b:ℕ}:
  (a,b)∈EP O B↔
   (a,b)∈E3.mixedEdges O B∧a≤ 4*b:=by
 simp [EP]
@[simp] lemma IW
  {O B:Finset ℕ} {a b:ℕ}:
  (a,b)∈FF O B↔
   (a,b)∈E3.mixedEdges O B∧4*b<a:=by
 simp [FF]
lemma OM
  (O B:Finset ℕ):
  (EP O B).card+
    (FF O B).card=
   (E3.mixedEdges O B).card:=by
 classical
 exact Finset.card_filter_add_card_filter_not
  (s:=E3.mixedEdges O B) (fun e↦e.1≤ 4*e.2)
lemma ON
  {L N:ℕ} {Ab Kb Ao Ko:ℝ}:
  (FF
   (regularOddHost L Ao Ko N)
   (E3.rankFilteredSource (E3.upto N)
    (regularSource L Ab Kb N)
    ArithmeticFunction.cardFactors)).card≤ 1:=by
 classical
 apply Finset.card_le_one.mpr
 intro e he f hf
 rcases e with ⟨a,b⟩
 rcases f with ⟨c,d⟩
 have hG:=IW.mp he
 have hI:=IW.mp hf
 have hH:=E3.EG.mp hG.1
 have hJ:=E3.EG.mp hI.1
 have hA:=(F5.mp hH.1).1
 have hD:=(F5.mp hJ.1).1
 rcases FX.mp hA with ⟨ka,hL,hK⟩
 rcases FX.mp hD with ⟨kc,hN,hM⟩
 have hC:
   b∈regularSource L Ab Kb N:=
  (E3.EH.mp hH.2.1).1
 have hF:
   d∈regularSource L Ab Kb N:=
  (E3.EH.mp hJ.2.1).1
 have hB:=(EE.mp hC).1
 have hE:=(EE.mp hF).1
 apply Prod.ext
 ·omega
 ·omega
def CJ
  (L N:ℕ) (Ab Kb Ao Ko:ℝ):Finset B8:=
 (BB L N Ab Kb Ao Ko).filter fun q↦
  Ag q≤ 4*AP q
@[simp] lemma Fs
  {L N:ℕ} {Ab Kb Ao Ko:ℝ} {q:B8}:
  q∈CJ L N Ab Kb Ao Ko↔
   q∈BB L N Ab Kb Ao Ko∧
    Ag q≤ 4*AP q:=by
 simp [CJ]
lemma IX
  {L N a b:ℕ} {Ab Kb Ao Ko:ℝ}
  (hL:3≤ L) (hN:2≤ N)
  (hA:
   (a,b)∈EP
    (regularOddHost L Ao Ko N)
    (E3.rankFilteredSource (E3.upto N)
     (regularSource L Ab Kb N)
     ArithmeticFunction.cardFactors)):
  ∃ q∈CJ L N Ab Kb Ao Ko,
   Cy q=a∧Cz q=b:=by
 have hB:=OL.mp hA
 rcases Kc hL hN hB.1 with
  ⟨q,hq,hD,hE⟩
 have hC:=hq
 rw [BB,mem_filter] at hC
 rcases mem_product.mp hC.1 with ⟨hJ,hQ⟩
 rcases mem_product.mp hJ with ⟨hI,hM⟩
 have hH:0<At q:=(mem_Icc.mp hI).1
 have hK:0<AP q:=(mem_Icc.mp hM).1
 have hO:0<Ag q:=(mem_Icc.mp hQ).1
 have hR:0<AE q:=by
  simp only [AE]
  omega
 have hF:0<At q*AE q:=
  Nat.mul_pos hH hR
 have hG:
   (At q*AE q)*Ag q≤
    (At q*AE q)*(4*AP q):=by
  calc
   (At q*AE q)*Ag q=
     Cy q:=by
    unfold Cy
    ring
   _=a:=hD
   _≤ 4*b:=hB.2
   _=(At q*AE q)*(4*AP q):=by
    rw [←hE]
    unfold Cz
    ring
 have hP:
   Ag q≤ 4*AP q:=
  Nat.le_of_mul_le_mul_left hG hF
 exact ⟨q,Fs.mpr ⟨hq,hP⟩,
  hD,hE⟩
lemma OO
  {L N:ℕ} {Ab Kb Ao Ko:ℝ}
  (hL:3≤ L) (hN:2≤ N):
  (EP
   (regularOddHost L Ao Ko N)
   (E3.rankFilteredSource (E3.upto N)
    (regularSource L Ab Kb N)
    ArithmeticFunction.cardFactors)).card≤
   (CJ L N Ab Kb Ao Ko).card:=by
 classical
 let edges:=
  EP
   (regularOddHost L Ao Ko N)
   (E3.rankFilteredSource (E3.upto N)
    (regularSource L Ab Kb N)
    ArithmeticFunction.cardFactors)
 let f:(ℕ×ℕ)→B8:=fun e↦
  if he:e∈edges then
   Classical.choose (IX hL hN he)
  else ((0,0),0)
 have hD {e:ℕ×ℕ} (he:e∈edges):
   f e∈CJ L N Ab Kb Ao Ko∧
    Cy (f e)=e.1∧
    Cz (f e)=e.2:=by
  dsimp [f]
  rw [dif_pos he]
  exact Classical.choose_spec
   (IX hL hN he)
 apply card_le_card_of_injOn f
 ·intro e he
  exact (hD he).1
 ·intro e₁ hB e₂ hC hA
  have h₁:=(hD hB).2
  have h₂:=(hD hC).2
  apply Prod.ext
  ·rw [←h₁.1,←h₂.1,hA]
  ·rw [←h₁.2,←h₂.2,hA]
lemma OP
  {L N:ℕ} {Ab Kb Ao Ko:ℝ}
  (hL:3≤ L) (hN:2≤ N):
  (E3.mixedEdges
   (regularOddHost L Ao Ko N)
   (E3.rankFilteredSource (E3.upto N)
    (regularSource L Ab Kb N)
    ArithmeticFunction.cardFactors)).card≤
   (CJ L N Ab Kb Ao Ko).card+1:=by
 let O:=regularOddHost L Ao Ko N
 let B:=
  E3.rankFilteredSource (E3.upto N)
   (regularSource L Ab Kb N)
   ArithmeticFunction.cardFactors
 have hC:=OM O B
 have hB:=
  OO
   (Ab:=Ab) (Kb:=Kb) (Ao:=Ao) (Ko:=Ko) hL hN
 have hA:=
  ON
   (L:=L) (N:=N) (Ab:=Ab) (Kb:=Kb)
   (Ao:=Ao) (Ko:=Ko)
 dsimp [O,B] at hC
 calc
  (E3.mixedEdges
    (regularOddHost L Ao Ko N)
    (E3.rankFilteredSource (E3.upto N)
     (regularSource L Ab Kb N)
     ArithmeticFunction.cardFactors)).card=
    (EP
     (regularOddHost L Ao Ko N)
     (E3.rankFilteredSource (E3.upto N)
      (regularSource L Ab Kb N)
      ArithmeticFunction.cardFactors)).card+
    (FF
     (regularOddHost L Ao Ko N)
     (E3.rankFilteredSource (E3.upto N)
      (regularSource L Ab Kb N)
      ArithmeticFunction.cardFactors)).card:=hC.symm
  _≤ (CJ L N Ab Kb Ao Ko).card+1:=
   Nat.add_le_add hB hA
def Gi
  (L N:ℕ) (Ab Kb Ao Ko:ℝ) (X:ℕ):Finset B8:=
 (CJ L N Ab Kb Ao Ko).filter fun q↦
  AP q∈Ico X (2*X)
@[simp] lemma IY
  {L N X:ℕ} {Ab Kb Ao Ko:ℝ} {q:B8}:
  q∈Gi L N Ab Kb Ao Ko X↔
   q∈CJ L N Ab Kb Ao Ko∧
    AP q∈Ico X (2*X):=by
 simp [Gi]
lemma OQ
  {L N X:ℕ} {Ab Kb Ao Ko:ℝ}:
  Gi L N Ab Kb Ao Ko X⊆
   BW L N Ab Kb Ao Ko X:=by
 intro q hq
 have hB:=IY.mp hq
 have hA:=Fs.mp hB.1
 have hD:=mem_Ico.mp hB.2
 have hC:=hA.1
 rw [BB,mem_filter] at hC
 rcases mem_product.mp hC.1 with ⟨_htuBox,hE⟩
 have hF:=(mem_Icc.mp hE).1
 apply EN.mpr
 refine ⟨hA.1,hB.2,mem_Icc.mpr ⟨hF,?_⟩⟩
 omega
end
end E3.A3

-- MixedBoxAllCutoffs
namespace E3.A3
open Finset Real
section
def C4
  (L z X R:ℕ) (qb qo:ℝ):ℝ:=
 8*(X:ℝ)^2*
   exp (Df L z
    (1/qb) (1/qo) (1/(qb*qo)))+
  8*(X:ℝ)^2*
   ((3*pSum z)^(2*R+1)/
    ((2*R+1).factorial:ℝ))+
  ((2*R+1:ℕ):ℝ)*
   (z:ℝ)^(2*R)*(3:ℝ)^(2*R)*
   (9*(X:ℝ)+(z:ℝ)^(2*R))
lemma OR
  {L N z X R:ℕ} {Ab Kb Ao Ko qb qo:ℝ}
  (hL:3≤ L) (hA:L≤ X) (hz:2≤ z) (hZ:z≤ X)
  (hY:L≤ N/(X*X))
  (hO:1<qb) (hQ:1<qo)
  (hM:0≤ Ab*log qb+Ao*log qo):
  ((BW
    L N Ab Kb Ao Ko X).card:ℝ)≤
   Aj L X Ab Kb Ao Ko qb qo*
    C4 L z X R qb qo*
    BA L N X qb qo:=by
 let al:ℝ:=1/qb
 let bt:ℝ:=1/qo
 let s:ℝ:=1/(qb*qo)
 let Y:ℕ:=N/(X*X)
 have hP:0<qb:=zero_lt_one.trans hO
 have hR:0<qo:=zero_lt_one.trans hQ
 have hK:0<qb*qo:=mul_pos hP hR
 have hN:1≤ qb*qo:=by
  nlinarith [mul_pos (sub_pos.mpr hO) (sub_pos.mpr hQ)]
 have hC:0≤ al:=by
  dsimp [al]
  positivity
 have hD:al≤ 1:=by
  dsimp [al]
  exact (div_le_one₀ hP).mpr hO.le
 have hE:0≤ bt:=by
  dsimp [bt]
  positivity
 have hF:bt≤ 1:=by
  dsimp [bt]
  exact (div_le_one₀ hR).mpr hQ.le
 have hU:0≤ s:=by
  dsimp [s]
  positivity
 have hV:s≤ 1:=by
  dsimp [s]
  exact (div_le_one₀ hK).mpr hN
 have hB:2≤ Y:=by
  dsimp [Y]
  omega
 have hG:=
  IV
   (N:=N) (Ab:=Ab) (Kb:=Kb) (Ao:=Ao) (Ko:=Ko)
   hL (by omega) hZ hO hQ hM
 have hH:
   B9
     (BH (P:=A5 z)
      (Aa L al) (Ac L bt)
      (Ad L s)) X≤
    C4 L z X R qb qo:=by
  dsimp [C4,al,bt,s]
  exact IF
   hC hD hE hF hU hV (by omega) hz
 have hS:
   (∑t∈Icc 1 Y,
     if Rough L t then
      s^A2 L X t
     else 0)≤
    BA L N X qb qo:=by
  dsimp [BA,Y,s]
  exact O5
   hL hA hY hB (by norm_num) hU hV
 have hI:
   0≤ B9
    (BH (P:=A5 z)
     (Aa L al) (Ac L bt)
     (Ad L s)) X:=by
  rw [I3]
  apply sum_nonneg
  intro p hp
  dsimp [al,bt,s]
  exact Gh hO hQ
 have hT:
   0≤ ∑t∈Icc 1 Y,
    if Rough L t then
     s^A2 L X t
    else 0:=by
  apply sum_nonneg
  intro t ht
  split_ifs<;>positivity
 have hJ:=
  DU
   (Ab:=Ab) (Kb:=Kb) (Ao:=Ao) (Ko:=Ko)
   hL ((show 1≤ L by omega).trans hA) hO hQ
 have hW:
   Aj L X Ab Kb Ao Ko qb qo*
     B9
      (BH (P:=A5 z)
       (Aa L al) (Ac L bt)
       (Ad L s)) X≤
    Aj L X Ab Kb Ao Ko qb qo*
     C4 L z X R qb qo:=
  mul_le_mul_of_nonneg_left hH hJ
 have hX:
   0≤ Aj L X Ab Kb Ao Ko qb qo*
    C4 L z X R qb qo:=
  mul_nonneg hJ (hI.trans hH)
 dsimp [al,bt,s,Y] at hG hT hS
 exact hG.trans<|
  (mul_le_mul_of_nonneg_right hW hT).trans
   (mul_le_mul_of_nonneg_left hS hX)
end
end E3.A3

-- MixedGlobalAssembly
namespace E3.A3
open Finset Real
section
def EQ (j:ℕ):ℕ:=
 max 2 (AD j)
lemma OS (j:ℕ):
  2≤ EQ j:=by
 simp [EQ]
lemma OT
  {j:ℕ} (hj:2≤ AD j):
  EQ j=AD j:=by
 exact max_eq_right hj
def D5
  (L N X:ℕ) (qb qo:ℝ):ℝ:=
 ∑t∈Icc 1 (N/(X*X)),
  if Rough L t then
   (1/(qb*qo))^A2 L X t
  else 0
lemma OU
  (L N X:ℕ) {qb qo:ℝ}
  (hA:0≤ qb) (hB:0≤ qo):
  0≤ D5 L N X qb qo:=by
 unfold D5
 apply sum_nonneg
 intro t ht
 split_ifs<;>positivity
lemma OV
  {L N z X R:ℕ} {Ab Kb Ao Ko qb qo:ℝ}
  (hL:3≤ L) (hX:1≤ X)
  (hz:2≤ z) (hT:z≤ X)
  (hJ:1<qb) (hN:1<qo)
  (hM:0≤ Ab*log qb+Ao*log qo):
  ((BW
    L N Ab Kb Ao Ko X).card:ℝ)≤
   Aj L X Ab Kb Ao Ko qb qo*
    C4 L z X R qb qo*
    D5 L N X qb qo:=by
 let al:ℝ:=1/qb
 let bt:ℝ:=1/qo
 let s:ℝ:=1/(qb*qo)
 have hK:0<qb:=zero_lt_one.trans hJ
 have hO:0<qo:=zero_lt_one.trans hN
 have hH:0<qb*qo:=mul_pos hK hO
 have hI:1≤ qb*qo:=by
  nlinarith [mul_pos (sub_pos.mpr hJ) (sub_pos.mpr hN)]
 have hA:0≤ al:=by
  dsimp [al]
  positivity
 have hB:al≤ 1:=by
  dsimp [al]
  exact (div_le_one₀ hK).mpr hJ.le
 have hC:0≤ bt:=by
  dsimp [bt]
  positivity
 have hD:bt≤ 1:=by
  dsimp [bt]
  exact (div_le_one₀ hO).mpr hN.le
 have hQ:0≤ s:=by
  dsimp [s]
  positivity
 have hR:s≤ 1:=by
  dsimp [s]
  exact (div_le_one₀ hH).mpr hI
 have hE:=
  IV
   (N:=N) (z:=z) (X:=X)
   (Ab:=Ab) (Kb:=Kb) (Ao:=Ao) (Ko:=Ko)
   hL hX hT hJ hN hM
 have hF:
   B9
     (BH (P:=A5 z)
      (Aa L al) (Ac L bt)
      (Ad L s)) X≤
    C4 L z X R qb qo:=by
  dsimp [C4,al,bt,s]
  exact IF
   hA hB hC hD hQ hR (by omega) hz
 have hG:=
  DU
   (Ab:=Ab) (Kb:=Kb) (Ao:=Ao) (Ko:=Ko)
   hL hX hJ hN
 have hP:
   0≤ ∑t∈Icc 1 (N/(X*X)),
    if Rough L t then
     (1/(qb*qo))^A2 L X t
    else 0:=by
  apply sum_nonneg
  intro t ht
  split_ifs<;>positivity
 have hS:
   Aj L X Ab Kb Ao Ko qb qo*
     B9
      (BH (P:=A5 z)
       (Aa L al) (Ac L bt)
       (Ad L s)) X≤
    Aj L X Ab Kb Ao Ko qb qo*
     C4 L z X R qb qo:=
  mul_le_mul_of_nonneg_left hF hG
 dsimp [al,bt,s] at hE hS
 exact hE.trans<|
  mul_le_mul_of_nonneg_right hS hP
def Bn (L N j:ℕ):Prop:=
 2≤ AD j∧
  L≤ dy j∧
  AD j≤ dy j∧
  L≤ N/(dy j*dy j)
instance mixedScheduledGoodIndexDecidable (L N j:ℕ):
  Decidable (Bn L N j):=
 Classical.propDecidable _
def D6 (L j:ℕ):Prop:=
 EQ j≤ dy j
instance mixedScheduledResidualAvailableDecidable (L j:ℕ):
  Decidable (D6 L j):=
 Classical.propDecidable _
def Ft
  (L N:ℕ) (Ab Kb Ao Ko qb qo:ℝ) (j:ℕ):ℝ:=
 Aj L (dy j) Ab Kb Ao Ko qb qo*
  C4
   L (AD j) (dy j) (A6 j) qb qo*
  BA L N (dy j) qb qo
def Fu
  (L N:ℕ) (Ab Kb Ao Ko qb qo:ℝ) (j:ℕ):ℝ:=
 Aj L (dy j) Ab Kb Ao Ko qb qo*
  C4
   L (EQ j)
    (dy j) (A6 j) qb qo*
  D5 L N (dy j) qb qo
def IZ
  (L N:ℕ) (Ab Kb Ao Ko:ℝ) (j:ℕ):ℝ:=
 ((BW L N Ab Kb Ao Ko
  (dy j)).card:ℝ)
def Er
  (L N:ℕ) (Ab Kb Ao Ko qb qo:ℝ) (j:ℕ):ℝ:=
 if D6 L j then
  Fu
   L N Ab Kb Ao Ko qb qo j
 else
  IZ L N Ab Kb Ao Ko j
def Dk
  (L N:ℕ) (Ab Kb Ao Ko qb qo:ℝ) (j:ℕ):ℝ:=
 if Bn L N j then
  Ft L N Ab Kb Ao Ko qb qo j
 else
  Er L N Ab Kb Ao Ko qb qo j
lemma OW
  {L N j:ℕ} {Ab Kb Ao Ko qb qo:ℝ}
  (hL:3≤ L) (hB:1<qb) (hC:1<qo)
  (hM:0≤ Ab*log qb+Ao*log qo)
  (hj:Bn L N j):
  ((BW L N Ab Kb Ao Ko
   (dy j)).card:ℝ)≤
   Ft
    L N Ab Kb Ao Ko qb qo j:=by
 rcases hj with ⟨hz,hA,hD,hY⟩
 exact OR
  (L:=L) (N:=N) (z:=AD j)
  (X:=dy j) (R:=A6 j)
  (Ab:=Ab) (Kb:=Kb) (Ao:=Ao) (Ko:=Ko)
  (qb:=qb) (qo:=qo)
  hL hA hz hD hY hB hC hM
lemma OX
  {L N j:ℕ} {Ab Kb Ao Ko qb qo:ℝ}
  (hL:3≤ L) (hA:1<qb) (hB:1<qo)
  (hM:0≤ Ab*log qb+Ao*log qo)
  (hj:D6 L j):
  ((BW L N Ab Kb Ao Ko
   (dy j)).card:ℝ)≤
   Fu
    L N Ab Kb Ao Ko qb qo j:=by
 exact OV
  (L:=L) (N:=N) (z:=EQ j)
  (X:=dy j) (R:=A6 j)
  (Ab:=Ab) (Kb:=Kb) (Ao:=Ao) (Ko:=Ko)
  (qb:=qb) (qo:=qo)
  hL (by
   unfold dy
   exact Nat.one_le_pow j 2 (by omega))
  (OS j) hj
  hA hB hM
lemma OY
  {L N j:ℕ} {Ab Kb Ao Ko qb qo:ℝ}
  (hL:3≤ L) (hA:1<qb) (hB:1<qo)
  (hM:0≤ Ab*log qb+Ao*log qo):
  ((BW L N Ab Kb Ao Ko
   (dy j)).card:ℝ)≤
   Er
    L N Ab Kb Ao Ko qb qo j:=by
 by_cases hj:D6 L j
 ·rw [Er,if_pos hj]
  exact OX
   hL hA hB hM hj
 ·rw [Er,if_neg hj]
  exact le_rfl
lemma OZ
  {L N j:ℕ} {Ab Kb Ao Ko qb qo:ℝ}
  (hL:3≤ L) (hA:1<qb) (hB:1<qo)
  (hM:0≤ Ab*log qb+Ao*log qo):
  ((BW L N Ab Kb Ao Ko
   (dy j)).card:ℝ)≤
   Dk L N Ab Kb Ao Ko qb qo j:=by
 by_cases hj:Bn L N j
 ·rw [Dk,if_pos hj]
  exact OW
   hL hA hB hM hj
 ·rw [Dk,if_neg hj]
  exact OY
   hL hA hB hM
lemma Oa
  (L N:ℕ) (Ab Kb Ao Ko:ℝ):
  ((CJ L N Ab Kb Ao Ko).card:ℝ)≤
   ∑j∈range (Nat.log 2 N+1),
    ((BW L N Ab Kb Ao Ko
     (dy j)).card:ℝ):=by
 have hC:
   ∀ q∈CJ L N Ab Kb Ao Ko,
    1≤ AP q:=by
  intro q hq
  have hA:=(Fs.mp hq).1
  rw [BB,mem_filter] at hA
  exact
   (mem_Icc.mp (mem_product.mp (mem_product.mp hA.1).1).2).1
 have hE:
   ∀ q∈CJ L N Ab Kb Ao Ko,
    AP q≤ N:=by
  intro q hq
  have hA:=(Fs.mp hq).1
  rw [BB,mem_filter] at hA
  exact
   (mem_Icc.mp (mem_product.mp (mem_product.mp hA.1).1).2).2
 have hB:=
  ID
   (S:=CJ L N Ab Kb Ao Ko)
   (coord:=AP) hC hE
 refine hB.trans ?_
 apply sum_le_sum
 intro j hj
 have hD:
   De
     (CJ L N Ab Kb Ao Ko) AP j⊆
    BW L N Ab Kb Ao Ko
     (dy j):=by
  intro q hq
  apply OQ
  rw [IY]
  simpa [De,dy] using hq
 exact_mod_cast card_le_card hD
end
end E3.A3

-- MixedSmallBlocks
namespace E3.A3
open Finset
section
lemma Ia
  {L N X:ℕ} {Ab Kb Ao Ko:ℝ} (hB:16*X<L):
  BW L N Ab Kb Ao Ko X=∅:=by
 ext q
 constructor
 ·intro hq
  have hC:=EN.mp hq
  have hE:=(Gg hq).2
  have hD:=hC.1
  rw [BB,mem_filter] at hD
  have hF:0<AP q:=
   (mem_Icc.mp
    (mem_product.mp (mem_product.mp hD.1).1).2).1
  rcases hD.2 with
   ⟨_hcop,_hw6u,_hx8u,_haHost,_hbLower,_hbUpper,
    _htRough,_huRough,hI,_htOdd,_huOdd,_hwOdd,
    _hxOdd,_hbRegular,_haRegular⟩
  have hG:0<Ag q:=
   (mem_Icc.mp hC.2.2).1
  have hH:2≤ AE q:=by
   simp only [AE]
   omega
  have hA:L≤ AE q:=
   Gf hH hI
  omega
 ·simp
lemma Ib
  {L j:ℕ} (hj:1≤ j):
  D6 L j:=by
 unfold D6 EQ
 apply max_le
 ·unfold dy
  calc
   2=2^1:=by norm_num
   _≤ 2^j:=Nat.pow_le_pow_right (by omega) hj
 ·exact E1 j
lemma Ob
  {L j:ℕ} (hj:¬D6 L j):
  j=0:=by
 by_contra hA
 exact hj
  (Ib
   (Nat.one_le_iff_ne_zero.mpr hA))
lemma Oc
  {L N j:ℕ} {Ab Kb Ao Ko:ℝ}
  (hL:17≤ L)
  (hj:¬D6 L j):
  BW L N Ab Kb Ao Ko (dy j)=∅:=by
 have hA:=Ob hj
 subst j
 apply Ia
 simp [dy]
 omega
def BP
  (L N:ℕ) (Ab Kb Ao Ko qb qo:ℝ) (j:ℕ):ℝ:=
 if 16*dy j<L then 0
 else Dk L N Ab Kb Ao Ko qb qo j
lemma Ic
  {L N j:ℕ} {Ab Kb Ao Ko qb qo:ℝ}
  (hL:3≤ L) (hB:1<qb) (hC:1<qo)
  (hM:0≤ Ab*Real.log qb+Ao*Real.log qo):
  ((BW L N Ab Kb Ao Ko
   (dy j)).card:ℝ)≤
   BP
    L N Ab Kb Ao Ko qb qo j:=by
 by_cases hA:16*dy j<L
 ·rw [BP,if_pos hA,
   Ia hA]
  simp
 ·rw [BP,if_neg hA]
  exact OZ
   hL hB hC hM
lemma Od
  {L N:ℕ} {Ab Kb Ao Ko qb qo:ℝ}
  (hL:3≤ L) (hA:1<qb) (hB:1<qo)
  (hM:0≤ Ab*Real.log qb+Ao*Real.log qo):
  ((CJ L N Ab Kb Ao Ko).card:ℝ)≤
   ∑j∈range (Nat.log 2 N+1),
    BP
     L N Ab Kb Ao Ko qb qo j:=by
 refine
  (Oa
   L N Ab Kb Ao Ko).trans ?_
 apply sum_le_sum
 intro j hj
 exact Ic
  hL hA hB hM
lemma card_mixedEdges_le_refinedScheduled_sum_add_one
  {L N:ℕ} {Ab Kb Ao Ko qb qo:ℝ}
  (hL:3≤ L) (hN:2≤ N)
  (hA:1<qb) (hB:1<qo)
  (hM:0≤ Ab*Real.log qb+Ao*Real.log qo):
  ((E3.mixedEdges
   (regularOddHost L Ao Ko N)
   (E3.rankFilteredSource (E3.upto N)
    (regularSource L Ab Kb N)
    ArithmeticFunction.cardFactors)).card:ℝ)≤
   (∑j∈range (Nat.log 2 N+1),
    BP
     L N Ab Kb Ao Ko qb qo j)+1:=by
 have hD:=
  OP
   (L:=L) (N:=N) (Ab:=Ab) (Kb:=Kb)
   (Ao:=Ao) (Ko:=Ko) hL hN
 have hC:
   ((E3.mixedEdges
    (regularOddHost L Ao Ko N)
    (E3.rankFilteredSource (E3.upto N)
     (regularSource L Ab Kb N)
     ArithmeticFunction.cardFactors)).card:ℝ)≤
    ((CJ L N Ab Kb Ao Ko).card:ℝ)+1:=by
  exact_mod_cast hD
 exact hC.trans
  (add_le_add
   (Od
    hL hA hB hM)
   (le_refl 1))
end
end E3.A3

-- ScheduledInitialVanishing
namespace E3.A3
open Filter Finset
section
lemma Dl {i j:ℕ} (hA:i≤ j):
  dy i≤ dy j:=by
 unfold dy
 exact Nat.pow_le_pow_right (by norm_num) hA
end
end E3.A3

-- CanonicalReduction
namespace E3
open Finset Real
def rho (L:ℕ):ℝ:=
 ((A3.AL L).totient:ℝ)/
  A3.AL L
lemma roughDensity_pos {L:ℕ} (hL:3≤ L):
  0<rho L:=by
 have hB:=
  A3.EX hL
 have hA:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hc:0<A3.B2/log L:=
  div_pos A3.Ds hA
 unfold rho
 exact hc.trans_le hB
lemma erdos327Conclusion_of_canonical_estimates
  {L:ℕ} {Ab Kb Ao Ko:ℝ} (hL:3≤ L)
  {N₀:ℕ}
  (hQ:
   ∀ N≥ N₀,4*A3.AL L≤ N)
  (hJ:
   ∀ N≥ N₀,
    ((A3.irregularRoughSource L Ab Kb N).card:ℝ)≤
      (N:ℝ)*rho L/8∧
    ((rankBad (upto N)
     (A3.regularSource L Ab Kb N)
     ArithmeticFunction.cardFactors).card:ℝ)≤
      (N:ℝ)*rho L/16∧
    ((A3.irregularOddHost L Ao Ko N).card:ℝ)≤
      (N:ℝ)*rho L/64∧
    ((mixedEdges
     (A3.regularOddHost L Ao Ko N)
     (rankFilteredSource (upto N)
      (A3.regularSource L Ab Kb N)
      ArithmeticFunction.cardFactors)).card:ℝ)≤
       (N:ℝ)*rho L/64):
  Erdos327Conclusion:=by
 have hρ:0<rho L/2:=by
  positivity [roughDensity_pos hL]
 apply erdos327Conclusion_of_analytic_sets hρ
 intro N hN
 let S:=A3.regularSource L Ab Kb N
 let O:=A3.regularOddHost L Ao Ko N
 have hO:=hQ N hN
 have hF:2≤ N:=by
  have hP:=A3.GC L
  omega
 rcases hJ N hN with
  ⟨hB,hI,hA,hE⟩
 have hR:=
  A3.H5 hO
 have hT:=
  A3.HD L Ab Kb N
 have hU:
   ((S.card:ℕ):ℝ)+
     ((A3.irregularRoughSource L Ab Kb N).card:ℝ)=
    ((A3.roughSourceInterval L N).card:ℝ):=by
  dsimp [S]
  exact_mod_cast hT
 have hS:
   (N:ℝ)/4*rho L≤
    ((A3.roughSourceInterval L N).card:ℝ):=by
  convert hR using 1<;>unfold rho<;>ring
 have hH:
   (N:ℝ)*(rho L/2)/4≤ (S.card:ℝ):=by
  nlinarith
 have hK:=
  A3.K6 L Ao Ko N
 have hM:
   ((O.card:ℕ):ℝ)+
     ((A3.irregularOddHost L Ao Ko N).card:ℝ)=
    (N:ℝ):=by
  dsimp [O]
  exact_mod_cast hK
 have hG:
   (N:ℝ)-(N:ℝ)*(rho L/2)/32≤
    (O.card:ℝ):=by
  nlinarith
 have hC:=
  KP O
   (rankFilteredSource (upto N) S
    ArithmeticFunction.cardFactors)
 have hD:
   ((Bt O
    (rankFilteredSource (upto N) S
     ArithmeticFunction.cardFactors)).card:ℝ)≤
    ((mixedEdges O
     (rankFilteredSource (upto N) S
      ArithmeticFunction.cardFactors)).card:ℝ):=by
  exact_mod_cast hC
 refine ⟨S,O,
  A3.HB L Ab Kb N hF,
  A3.HF L Ao Ko N,
  ?_,hH,?_,hG,?_⟩
 ·intro a ha
  exact A3.HG ha
 ·dsimp [S]
  nlinarith
 ·dsimp [S,O] at hE hD ⊢
  nlinarith
lemma Oh
  {L:ℕ} {Ab Kb:ℝ} (hL:3≤ L)
  {N₀:ℕ}
  (hH:
   ∀ N≥ N₀,4*A3.AL L≤ N)
  (hE:
   ∀ N≥ N₀,
    ((A3.irregularRoughSource L Ab Kb N).card:ℝ)≤
      (N:ℝ)*rho L/8∧
    ((rankBad (upto N)
     (A3.regularSource L Ab Kb N)
     ArithmeticFunction.cardFactors).card:ℝ)≤
      (N:ℝ)*rho L/16):
  Erdos327SecondConclusion:=by
 have hρ:0<rho L/2:=by
  positivity [roughDensity_pos hL]
 apply KU hρ
 intro N hN
 let S:=A3.regularSource L Ab Kb N
 have hF:=hH N hN
 have hB:2≤ N:=by
  have hG:=A3.GC L
  omega
 rcases hE N hN with ⟨hA,hD⟩
 have hI:=
  A3.H5 hF
 have hK:=
  A3.HD L Ab Kb N
 have hM:
   ((S.card:ℕ):ℝ)+
     ((A3.irregularRoughSource L Ab Kb N).card:ℝ)=
    ((A3.roughSourceInterval L N).card:ℝ):=by
  dsimp [S]
  exact_mod_cast hK
 have hJ:
   (N:ℝ)/4*rho L≤
    ((A3.roughSourceInterval L N).card:ℝ):=by
  convert hI using 1<;>unfold rho<;>ring
 have hC:
   (N:ℝ)*(rho L/2)/4≤ (S.card:ℝ):=by
  nlinarith
 refine ⟨S,
  A3.HB L Ab Kb N hB,
  hC,?_⟩
 dsimp [S]
 convert hD using 1<;>ring
lemma erdos327FullConclusion_of_canonical_estimates
  {L:ℕ} {Ab Kb Ao Ko:ℝ} (hL:3≤ L)
  {N₀:ℕ}
  (hD:
   ∀ N≥ N₀,4*A3.AL L≤ N)
  (hC:
   ∀ N≥ N₀,
    ((A3.irregularRoughSource L Ab Kb N).card:ℝ)≤
      (N:ℝ)*rho L/8∧
    ((rankBad (upto N)
     (A3.regularSource L Ab Kb N)
     ArithmeticFunction.cardFactors).card:ℝ)≤
      (N:ℝ)*rho L/16∧
    ((A3.irregularOddHost L Ao Ko N).card:ℝ)≤
      (N:ℝ)*rho L/64∧
    ((mixedEdges
     (A3.regularOddHost L Ao Ko N)
     (rankFilteredSource (upto N)
      (A3.regularSource L Ab Kb N)
      ArithmeticFunction.cardFactors)).card:ℝ)≤
       (N:ℝ)*rho L/64):
  Erdos327FullConclusion:=by
 refine ⟨erdos327Conclusion_of_canonical_estimates
  hL hD hC,?_⟩
 apply Oh
  (Ab:=Ab) (Kb:=Kb) hL hD
 intro N hN
 rcases hC N hN with
  ⟨hA,hB,_hIrregularHost,_hMixed⟩
 exact ⟨hA,hB⟩
end E3

-- Parameters
namespace E3
lemma IdX:
  (0.29494314:ℝ)<Real.log (1.34305:ℝ):=by
 have h:=Real.sum_range_le_log_div
  (x:=(34305/234305:ℝ)) (by norm_num) (by norm_num) 5
 norm_num [Finset.sum_range_succ] at h ⊢
 nlinarith
lemma Fv:
  Real.log (1.34288:ℝ)<(0.29481657:ℝ):=by
 have h:=Real.log_div_le_sum_range_add
  (x:=(34288/234288:ℝ)) (by norm_num) (by norm_num) 5
 norm_num [Finset.sum_range_succ] at h ⊢
 nlinarith
lemma Ie:
  Real.log (2.48933:ℝ)<(0.912014:ℝ):=by
 have h:=Real.log_div_le_sum_range_add
  (x:=(148933/348933:ℝ)) (by norm_num) (by norm_num) 10
 norm_num [Finset.sum_range_succ] at h ⊢
 nlinarith
lemma If:
  (1.000001:ℝ)*Real.log 4<3/2:=by
 rw [Real.log_four_eq]
 nlinarith [Real.log_two_lt_d9]
lemma Oj:
  (1.34305:ℝ)-1<
   (1.16312:ℝ)*Real.log (1.34305:ℝ):=by
 nlinarith [IdX]
lemma Ok:
  1<(3.3912:ℝ)*Real.log (1.34305:ℝ):=by
 nlinarith [IdX]
lemma Ol:
  (1.000001:ℝ)*Real.log (2.48933:ℝ)
   +(1.16312:ℝ)*Real.log (1.34288:ℝ)
   +(2.48933:ℝ)⁻¹
   +(1.34288:ℝ)⁻¹
   +2*((2.48933:ℝ)*(1.34288:ℝ))⁻¹
   - 4< -1:=by
 norm_num at ⊢
 nlinarith [Ie,Fv]
end E3

-- TailInstantiation
namespace E3.A3
open Real Filter
section
def A8:ℝ:=1.000001
def CK:ℝ:=1.000001
def AU:ℝ:=1.16312
def BS:ℝ:=1.34305
lemma E8:
  0≤ A8:=by norm_num [A8]
lemma Ig:
  0≤ AU:=by norm_num [AU]
lemma Ih:
  1<CK:=by norm_num [CK]
lemma Om:
  CK≤ 5/2:=by
 norm_num [CK]
lemma Ii:
  1<BS:=by norm_num [BS]
lemma On:
  BS≤ 5/2:=by
 norm_num [BS]
lemma Oo:
  CK-1<
   A8*log CK:=by
 have hA:=
  Real.lt_log_one_add_of_pos
   (x:=(1/1000000:ℝ)) (by norm_num)
 norm_num [CK,A8] at hA ⊢
 nlinarith
lemma Ij:
  BS-1<
   AU*log BS:=by
 simpa [BS,AU] using
  E3.Oj
lemma Op
  {z C ε:ℝ} (hz:1<z) (hε:0<ε):
  ∃ K:ℝ,C*z^(-K)≤ ε:=by
 have hB:0<z⁻¹:=inv_pos.mpr (by linarith)
 have hA:-1<z⁻¹:=by linarith
 have hC:z⁻¹<1:=
  inv_lt_one_of_one_lt₀ hz
 have ht:
   Tendsto (fun K:ℝ↦C*z⁻¹^K) atTop (nhds 0):=
  by
   simpa using
    ((tendsto_const_nhds:
      Tendsto (fun _:ℝ↦C) atTop (nhds C)).mul
     (tendsto_rpow_atTop_of_base_lt_one
      z⁻¹ hA hC))
 obtain ⟨K,hK⟩:=
  ((tendsto_order.1 ht).2 ε hε).exists
 refine ⟨K,?_⟩
 rw [Real.rpow_neg_eq_inv_rpow]
 exact hK.le
lemma Oq:
  ∃ Kb:ℝ,
   E6 A8 CK*
     CK^(-Kb)≤ 1/8:=by
 exact Op Ih (by norm_num)
lemma Os
  {L N:ℕ} {Kb:ℝ}
  (hL:3≤ L) (hB:L≤ N) (hN:2≤ N)
  (hA:
   E6 A8 CK*
     CK^(-Kb)≤ 1/8):
  ((irregularRoughSource L A8 Kb N).card:ℝ)≤
   (N:ℝ)*E3.rho L/8:=by
 have hC:=
  O2
   (A:=A8) (K:=Kb) (z:=CK)
   hL hB hN E8
   Ih Om Oo
 have hρ:0≤ E3.rho L:=
  (E3.roughDensity_pos hL).le
 unfold E3.rho at hC hρ ⊢
 calc
  ((irregularRoughSource L A8 Kb N).card:ℝ)
    ≤ E6 A8 CK*
      N*
      (((AL L).totient:ℝ)/
       AL L)*
      CK^(-Kb):=
   hC
  _=((N:ℝ)*
     (((AL L).totient:ℝ)/
      AL L))*
    (E6 A8 CK*
     CK^(-Kb)):=by ring
  _≤ ((N:ℝ)*
     (((AL L).totient:ℝ)/
      AL L))*(1/8):=by
   gcongr
  _=(N:ℝ)*
     (((AL L).totient:ℝ)/
      AL L)/8:=by ring
lemma irregularOddHost_le_one_sixty_fourth
  {L N:ℕ} {Ko:ℝ}
  (hL:3≤ L) (hB:L≤ 2*N) (hN:1≤ N)
  (hA:
   2*Cm
     AU BS*
     BS^(-Ko)≤
    E3.rho L/64):
  ((irregularOddHost L AU Ko N).card:ℝ)≤
   (N:ℝ)*E3.rho L/64:=by
 have hC:=
  O3
   (A:=AU) (K:=Ko) (z:=BS)
   hL hB hN Ig
   Ii On Ij
 calc
  ((irregularOddHost L AU Ko N).card:ℝ)
    ≤ Cm AU BS*
      (2*N)*BS^(-Ko):=
   hC
  _=(N:ℝ)*
    (2*Cm
     AU BS*
     BS^(-Ko)):=by
   push_cast
   ring
  _≤ (N:ℝ)*(E3.rho L/64):=by
   gcongr
  _=(N:ℝ)*E3.rho L/64:=by ring
end
end E3.A3

-- SourceScheduledSummation
namespace E3.A3
open Finset Filter Real
section
def Bo
  (L N:ℕ) (A K:ℝ) (j:ℕ):ℝ:=
 if 8*dy j<L then 0
 else GR L N A K j
lemma Ou
  {L N i j:ℕ} {A K:ℝ}
  (hB:i≤ j) (hA:8*dy j<L):
  Bo L N A K i=0:=by
 rw [Bo,if_pos]
 exact
  (Nat.mul_le_mul_left 8 (Dl hB)).trans_lt hA
lemma Ov
  {L N J:ℕ} {A K:ℝ}
  (hA:8*dy J<L):
  (∑j∈range J,
   Bo L N A K j)=0:=by
 apply sum_eq_zero
 intro j hj
 exact Ou
  (Nat.le_of_lt (mem_range.mp hj)) hA
lemma Ow
  {L N j:ℕ} {A K:ℝ}
  (hL:3≤ L) (hA:0≤ A):
  ((Bi
   L N A K (dy j)).card:ℝ)≤
   Bo L N A K j:=by
 by_cases hB:8*dy j<L
 ·rw [Bo,if_pos hB,
   Mr hB]
  simp
 ·rw [Bo,if_neg hB]
  exact Mq hL hA
lemma Ox
  {L N:ℕ} {A K:ℝ}
  (hL:3≤ L) (hA:0≤ A):
  ((BG L N A K).card:ℝ)≤
   ∑j∈range (Nat.log 2 N+1),
    Bo L N A K j:=by
 refine (MY L N A K).trans ?_
 apply sum_le_sum
 intro j hj
 simpa [dy] using
  (Ow
   (L:=L) (N:=N) (j:=j) (A:=A) (K:=K) hL hA)
lemma card_rankBad_le_exactRefinedScheduled_sum
  {L N:ℕ} {A K:ℝ}
  (hL:3≤ L) (hN:2≤ N) (hA:0≤ A):
  ((E3.rankBad (E3.upto N)
   (regularSource L A K N)
   ArithmeticFunction.cardFactors).card:ℝ)≤
   ∑j∈range (Nat.log 2 N+1),
    Bo L N A K j:=by
 have hB:
   ((E3.rankBad (E3.upto N)
    (regularSource L A K N)
    ArithmeticFunction.cardFactors).card:ℝ)≤
    ((BG L N A K).card:ℝ):=by
  exact_mod_cast card_rankBad_le_sourceCoordinateSet hL hN
 exact hB.trans
  (Ox hL hA)
lemma Gj
  (L X Y:ℕ):
  BD L X Y≤ (Y:ℝ):=by
 unfold BD
 calc
  (∑d∈Icc 1 Y,
    if B6 L d then
     (1/4:ℝ)^A2 L X d
    else 0)≤
   ∑_d∈Icc 1 Y,(1:ℝ):=by
    apply sum_le_sum
    intro d hd
    split_ifs
    ·exact pow_le_one₀ (by norm_num) (by norm_num)
    ·norm_num
  _=(Y:ℝ):=by
   simp [Nat.card_Icc]
lemma FG
  (N j:ℕ):
  dy j^2*
    (2*N/dy j^2)≤
   2*N:=by
 have hA:0<dy j^2:=by
  positivity [CP j]
 simpa [Nat.mul_comm] using
  Nat.div_mul_le_self (2*N) (dy j^2)
def Dm (L j:ℕ):ℝ:=
 8*(dy j:ℝ)^2*
  exp (D3 L (AD j))
def Af
  (L N:ℕ) (A K:ℝ) (j:ℕ):ℝ:=
 BC L (dy j) A K*
  Dm L j*
  BD
   L (dy j) (2*N/dy j^2)
lemma Oz:
  ∀ᶠ j:ℕ in atTop,
   ∀ L:ℕ,
   FC
     L (AD j) (dy j) (A6 j)≤
    Dm L j+
     9*(dy j:ℝ)^2/
      (((j+1:ℕ):ℝ)^8):=by
 filter_upwards
  [GTX,
   GU] with j hC hA
 intro L
 have hD:
   8*(dy j:ℝ)^2*
     DK j≤
    8*(dy j:ℝ)^2/
     (((j+1:ℕ):ℝ)^8):=by
  calc
   8*(dy j:ℝ)^2*
      DK j≤
     8*(dy j:ℝ)^2*
      (1/(((j+1:ℕ):ℝ)^8)):=
    mul_le_mul_of_nonneg_left hC (by positivity)
   _=_:=by ring
 have hE:
   8*(dy j:ℝ)^2*
     ((3*pSum (AD j))^
       (2*A6 j+1)/
      ((2*A6 j+1).factorial:ℝ))≤
    8*(dy j:ℝ)^2/
     (((j+1:ℕ):ℝ)^8):=by
  change
   8*(dy j:ℝ)^2*
     ((3*pSum (AD j))^
       (2*A6 j+1)/
      ((2*A6 j+1).factorial:ℝ))≤
    8*(dy j:ℝ)^2/
     (((j+1:ℕ):ℝ)^8) at hD
  exact hD
 have hB:
   ((2*A6 j+1:ℕ):ℝ)*
     (AD j:ℝ)^(2*A6 j)*
     (3:ℝ)^(2*A6 j)*
     (9*(dy j:ℝ)+
      (AD j:ℝ)^(2*A6 j))≤
    (dy j:ℝ)^2/
     (((j+1:ℕ):ℝ)^8):=by
  change
   ((2*A6 j+1:ℕ):ℝ)*
     (AD j:ℝ)^(2*A6 j)*
     (3:ℝ)^(2*A6 j)*
     (9*(dy j:ℝ)+
      (AD j:ℝ)^(2*A6 j))≤
    (dy j:ℝ)^2/
     (((j+1:ℕ):ℝ)^8) at hA
  exact hA
 unfold FC
  Dm
 calc
  8*(dy j:ℝ)^2*
     exp (D3 L (AD j))+
    8*(dy j:ℝ)^2*
     ((3*pSum (AD j))^
       (2*A6 j+1)/
      ((2*A6 j+1).factorial:ℝ))+
    ((2*A6 j+1:ℕ):ℝ)*
     (AD j:ℝ)^(2*A6 j)*
     (3:ℝ)^(2*A6 j)*
     (9*(dy j:ℝ)+
      (AD j:ℝ)^(2*A6 j))
    ≤
   8*(dy j:ℝ)^2*
     exp (D3 L (AD j))+
    (8*(dy j:ℝ)^2/
     (((j+1:ℕ):ℝ)^8))+
    (dy j:ℝ)^2/
     (((j+1:ℕ):ℝ)^8):=
   add_le_add (add_le_add le_rfl hE) hB
  _=8*(dy j:ℝ)^2*
     exp (D3 L (AD j))+
    9*(dy j:ℝ)^2/
     (((j+1:ℕ):ℝ)^8):=by ring
def AN (K:ℝ):ℝ:=
 exp (log 4*(K+2))
def A7:ℝ:=
 A8*log 4
lemma Fw:
  A7<3/2:=by
 simpa [A7,A8] using
  E3.If
lemma P0
  {L j:ℕ} {K:ℝ}
  (hL:3≤ L) (hH:L≤ 8*dy j):
  BC L (dy j)
    A8 K≤
   AN K*
    (((j+3:ℕ):ℝ)^A7):=by
 have hD:
   0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hK:
   8*dy j=2^(j+3):=by
  simp [dy,pow_add]
  ring
 have hF:
   log (8*(dy j:ℝ))=
    (((j+3:ℕ):ℝ))*log 2:=by
  have hM:
    (8:ℝ)*(dy j:ℝ)=
     ((2^(j+3):ℕ):ℝ):=by
   exact_mod_cast hK
  rw [hM]
  simp [Real.log_pow]
 have hI:
   0<log (8*(dy j:ℝ))/log L:=by
  apply div_pos _ hD
  rw [hF]
  positivity
 have hJ:
   log (8*(dy j:ℝ))/log L≤
    ((j+3:ℕ):ℝ):=by
  rw [hF]
  apply (div_le_iff₀ hD).2
  have hG:
    log (2:ℝ)≤ log (L:ℝ):=
   Real.strictMonoOn_log.monotoneOn
    (by norm_num)
    (by
     simpa only [Set.mem_Ioi] using
      (show (0:ℝ)<L by positivity))
    (by exact_mod_cast (show 2≤ L by omega))
  exact mul_le_mul_of_nonneg_left hG (by positivity)
 have hC:(0:ℝ)<(j+3:ℕ):=by positivity
 have hE:
   log (log (8*(dy j:ℝ))/log L)≤
    log (((j+3:ℕ):ℝ)):=
  Real.strictMonoOn_log.monotoneOn hI hC hJ
 have hA:
   0≤ A7:=by
  unfold A7
  positivity [E8]
 unfold BC AN
 have hB:
   log 4*
     (A8*
       log
        (log (8*(dy j:ℝ))/log L)+
      K+2)≤
    log 4*(K+2)+
     A7*
      log (((j+3:ℕ):ℝ)):=by
  unfold A7 at hA ⊢
  nlinarith [log_pos (show (1:ℝ)<4 by norm_num)]
 calc
  exp (log 4*
     (A8*
       log
        (log (8*(dy j:ℝ))/log L)+
      K+2))≤
    exp (log 4*(K+2)+
     A7*
      log (((j+3:ℕ):ℝ))):=
   exp_le_exp.mpr hB
  _=exp (log 4*(K+2))*
     (((j+3:ℕ):ℝ)^
      A7):=by
   rw [exp_add,Real.rpow_def_of_pos hC]
   ring_nf
lemma P1
  {L j:ℕ} {K:ℝ}
  (hL:3≤ L) (hK:L≤ 8*dy j):
  BC L (dy j)
    A8 K≤
   AN K*(((j+3:ℕ):ℝ)^2):=by
 have hE:
   0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hI:
   0<log (2:ℝ):=
  log_pos (by norm_num)
 have hQ:
   8*dy j=2^(j+3):=by
  simp [dy,pow_add]
  ring
 have hH:
   log (8*(dy j:ℝ))=
    (((j+3:ℕ):ℝ))*log 2:=by
  have hS:
    (8:ℝ)*(dy j:ℝ)=
     ((2^(j+3):ℕ):ℝ):=by
   exact_mod_cast hQ
  rw [hS]
  simp [Real.log_pow]
 have hJ:
   log (2:ℝ)≤ log (L:ℝ):=
  Real.strictMonoOn_log.monotoneOn
   (by norm_num)
   (by
    simpa only [Set.mem_Ioi] using
     (show (0:ℝ)<L by positivity))
   (by exact_mod_cast (show 2≤ L by omega))
 have hO:
   0<log (8*(dy j:ℝ))/log L:=by
  apply div_pos _ hE
  rw [hH]
  positivity
 have hN:
   1≤ log (8*(dy j:ℝ))/log L:=by
  apply (le_div_iff₀ hE).2
  have hM:
    (L:ℝ)≤ 8*(dy j:ℝ):=by
   exact_mod_cast hK
  simpa using
   (Real.strictMonoOn_log.monotoneOn
    (by
     simpa only [Set.mem_Ioi] using
      (show (0:ℝ)<L by positivity))
    (by
     have hR:
       (0:ℝ)<(dy j:ℝ):=by
      exact_mod_cast CP j
     simpa only [Set.mem_Ioi] using
      (mul_pos (by norm_num:(0:ℝ)<8) hR))
    hM)
 have hP:
   log (8*(dy j:ℝ))/log L≤
    ((j+3:ℕ):ℝ):=by
  rw [hH]
  apply (div_le_iff₀ hE).2
  exact mul_le_mul_of_nonneg_left hJ (by positivity)
 have hD:(0:ℝ)<(j+3:ℕ):=by positivity
 have hF:
   0≤ log
    (log (8*(dy j:ℝ))/log L):=
  log_nonneg hN
 have hG:
   log (log (8*(dy j:ℝ))/log L)≤
    log (((j+3:ℕ):ℝ)):=
  Real.strictMonoOn_log.monotoneOn hO hD hP
 have hA:
   0≤ A8*log 4:=
  mul_nonneg E8
   (log_pos (by norm_num)).le
 have hB:
   A8*log 4≤ 2:=by
  unfold A8
  linarith [E3.If]
 unfold BC AN
 have hC:
   log 4*
     (A8*
       log
        (log (8*(dy j:ℝ))/log L)+
      K+2)≤
    log 4*(K+2)+
     2*log (((j+3:ℕ):ℝ)):=by
  nlinarith
 calc
  exp (log 4*
     (A8*
       log
        (log (8*(dy j:ℝ))/log L)+
      K+2))≤
    exp (log 4*(K+2)+
     2*log (((j+3:ℕ):ℝ))):=
   exp_le_exp.mpr hC
  _=exp (log 4*(K+2))*
     (((j+3:ℕ):ℝ)^2):=by
   rw [exp_add]
   congr 1
   rw [show
    2*log (((j+3:ℕ):ℝ))=
     log ((((j+3:ℕ):ℝ)^2)) by
      rw [Real.log_pow]
      norm_num,
    exp_log (by positivity)]
lemma P2
  {L j:ℕ} (hL:3≤ L)
  (hA:32*A6 j≤ j)
  (hB:L≤ 8*dy j):
  Dm L j≤
   8*(dy j:ℝ)^2*
    (AX*
     log (dy j:ℝ)^(-(7/4:ℝ))*
     log (L:ℝ)^(-(3/4:ℝ))*
     A4 j^(5/2:ℝ)):=by
 unfold Dm
 exact mul_le_mul_of_nonneg_left
  (ND
   hL hA hB) (by positivity)
lemma Gk
  {L N j:ℕ} {K:ℝ}
  (hL:3≤ L)
  (hC:32*A6 j≤ j)
  (hD:L≤ 8*dy j):
  Af
    L N A8 K j≤
   (AN K*
    (((j+3:ℕ):ℝ)^A7))*
   (8*(dy j:ℝ)^2*
    (AX*
     log (dy j:ℝ)^(-(7/4:ℝ))*
     log (L:ℝ)^(-(3/4:ℝ))*
     A4 j^(5/2:ℝ)))*
   BD
    L (dy j) (2*N/dy j^2):=by
 have hA:=
  P0 (K:=K) hL hD
 have hF:=
  P2 hL hC hD
 have hE:
   0≤ BD
    L (dy j) (2*N/dy j^2):=by
  unfold BD
  positivity
 have hG:
   0≤ Dm L j:=by
  unfold Dm
  positivity
 have hB:
   0≤ AN K*
    (((j+3:ℕ):ℝ)^A7):=by
  unfold AN
  positivity
 unfold Af
 exact
  (mul_le_mul_of_nonneg_right
   (mul_le_mul hA hF
    hG
    hB)
   hE)
lemma P3
  {L X Y:ℕ}
  (hL:3≤ L) (hA:L≤ X) (hB:L≤ Y)
  (hY:2≤ Y):
  BD L X Y≤
   BO (1/4:ℝ)*
    ((Y:ℝ)/log L)*
    (log ((min X Y:ℕ):ℝ)/log (L:ℝ))^
     (-(3/4:ℝ)):=by
 have h:=
  O8
   hL hA hB hY
   (q:=(1/4:ℝ)) (by norm_num) (by norm_num)
 unfold BD
 convert h using 1<;>norm_num
def Cs
  (L N:ℕ) (K:ℝ) (j:ℕ):ℝ:=
 let X:ℕ:=dy j
 let Y:ℕ:=2*N/X^2
 (AN K*
   (((j+3:ℕ):ℝ)^A7))*
  (8*(X:ℝ)^2*
   (AX*
    log (X:ℝ)^(-(7/4:ℝ))*
    log (L:ℝ)^(-(3/4:ℝ))*
    A4 j^(5/2:ℝ)))*
  (BO (1/4:ℝ)*
   ((Y:ℝ)/log L)*
   (log ((min X Y:ℕ):ℝ)/log (L:ℝ))^
    (-(3/4:ℝ)))
lemma Ik
  {L N j:ℕ} {K:ℝ}
  (hL:3≤ L)
  (hF:32*A6 j≤ j)
  (hA:L≤ dy j)
  (hB:L≤ 2*N/dy j^2)
  (hY:2≤ 2*N/dy j^2):
  Af
    L N A8 K j≤
   Cs L N K j:=by
 have hI:L≤ 8*dy j:=by
  have hC:=CP j
  omega
 have hD:=
  Gk
   (N:=N) (K:=K) hL hF hI
 have hM:=
  P3
   hL hA hB hY
 have hJ:
   0≤
    (AN K*
     (((j+3:ℕ):ℝ)^A7))*
    (8*(dy j:ℝ)^2*
     (AX*
      log (dy j:ℝ)^(-(7/4:ℝ))*
      log (L:ℝ)^(-(3/4:ℝ))*
      A4 j^(5/2:ℝ))):=by
  have hH:
    0<log (dy j:ℝ):=
   log_pos (by
    exact_mod_cast
     (show 1<dy j by
      exact lt_of_lt_of_le (by omega:1<L) hA))
  have hG:
    0<log (L:ℝ):=
   log_pos (by exact_mod_cast (show 1<L by omega))
  have hE:
    0≤ AN K*
     (((j+3:ℕ):ℝ)^A7):=by
   unfold AN
   exact mul_nonneg (exp_pos _).le
    (Real.rpow_nonneg (by positivity) _)
  have hK:
    0≤
     8*(dy j:ℝ)^2*
      (AX*
       log (dy j:ℝ)^(-(7/4:ℝ))*
       log (L:ℝ)^(-(3/4:ℝ))*
       A4 j^(5/2:ℝ)):=by
   exact mul_nonneg (by positivity)
    (mul_nonneg
     (mul_nonneg
      (mul_nonneg Di.le
       (Real.rpow_nonneg hH.le _))
      (Real.rpow_nonneg hG.le _))
     (Real.rpow_nonneg
      (zero_le_one.trans (Br j)) _))
  exact mul_nonneg hE hK
 exact hD.trans
  (by
   unfold Cs
   dsimp only
   exact mul_le_mul_of_nonneg_left hM hJ)
def Bw
  (N:ℕ) (K:ℝ) (j:ℕ):ℝ:=
 18*(N:ℝ)*AN K*
  (((j+3:ℕ):ℝ)^2)/
  (((j+1:ℕ):ℝ)^8)
lemma P4:
  ∀ᶠ j:ℕ in atTop,
   ∀ L:ℕ,∀ K:ℝ,3≤ L→∀ N:ℕ,
    Bo
      L N A8 K j≤
     Af
      L N A8 K j+
     Bw N K j:=by
 filter_upwards
  [Oz,
   En] with j hP hF
 intro L K hL N
 specialize hP L
 have hz:2≤ AD j:=
  EM hF
 have hC:
   Em j=AD j:=
  Mo hz
 by_cases hI:8*dy j<L
 ·rw [Bo,if_pos hI]
  have hJ:
    0≤ Af
     L N A8 K j:=by
   unfold Af
    Dm BC
    BD
   positivity
  have hH:
    0≤ Bw N K j:=by
   unfold Bw AN
   positivity
  linarith
 ·have hK:L≤ 8*dy j:=
   Nat.le_of_not_gt hI
  have hA:=
   P1
    (K:=K) hL hK
  have hM:=
   Gj
    L (dy j) (2*N/dy j^2)
  have hN:
    0≤ BD
     L (dy j) (2*N/dy j^2):=by
   unfold BD
   positivity
  have hR:=
   FG N j
  have hQ:
    (dy j:ℝ)^2*
      BD
       L (dy j)
        (2*N/dy j^2)≤
     2*(N:ℝ):=by
   calc
    (dy j:ℝ)^2*
       BD
        L (dy j)
         (2*N/dy j^2)≤
      (dy j:ℝ)^2*
       (2*N/dy j^2:ℕ):=
     mul_le_mul_of_nonneg_left hM (by positivity)
    _≤ 2*(N:ℝ):=by
     exact_mod_cast hR
  have hE:
    0≤ 9/(((j+1:ℕ):ℝ)^8):=by positivity
  have hD:
    BC L (dy j)
       A8 K*
      ((dy j:ℝ)^2*
       BD
        L (dy j)
         (2*N/dy j^2))≤
     (AN K*
       (((j+3:ℕ):ℝ)^2))*
      (2*(N:ℝ)):=by
   exact mul_le_mul hA hQ
    (mul_nonneg (by positivity) hN)
    (by
     unfold AN
     positivity)
  have hG:
    BC L (dy j)
       A8 K*
      (9*(dy j:ℝ)^2/
       (((j+1:ℕ):ℝ)^8))*
      BD
       L (dy j)
        (2*N/dy j^2)≤
     Bw N K j:=by
   calc
    BC L (dy j)
       A8 K*
      (9*(dy j:ℝ)^2/
       (((j+1:ℕ):ℝ)^8))*
      BD
       L (dy j)
        (2*N/dy j^2)=
     (9/(((j+1:ℕ):ℝ)^8))*
      (BC L (dy j)
        A8 K*
       ((dy j:ℝ)^2*
        BD
         L (dy j)
          (2*N/dy j^2))):=by ring
    _≤ (9/(((j+1:ℕ):ℝ)^8))*
      ((AN K*
        (((j+3:ℕ):ℝ)^2))*
       (2*(N:ℝ))):=
     mul_le_mul_of_nonneg_left hD hE
    _=Bw N K j:=by
     unfold Bw
     ring
  rw [Bo,if_neg hI,
   GR,hC]
  have hB:
    0≤ BC L (dy j)
     A8 K:=by
   unfold BC
   positivity
  have hO:=
   mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hP hB) hN
  refine hO.trans ?_
  unfold Af
  linarith
end
end E3.A3

-- LogPowerAsymptotics
namespace E3.A3
open Filter Real Topology Asymptotics
section
lemma Il
  {η:ℝ} (hη:0<η) (m:ℝ):
  Tendsto (fun x:ℝ↦x^(-η)*log x^m)
   atTop (𝓝 0):=by
 have h:=
  (isLittleO_log_rpow_rpow_atTop m hη).tendsto_div_nhds_zero
 apply h.congr'
 filter_upwards [eventually_gt_atTop 0] with x hx
 rw [Real.rpow_neg hx.le]
 ring
lemma P5
  {η:ℝ} (hη:0<η) (m:ℝ):
  Tendsto
   (fun x:ℝ↦
    log x^(-η)*log (log x)^m)
   atTop (𝓝 0):=by
 exact
  (Il hη m).comp
   Real.tendsto_log_atTop
lemma FH
  {b c x:ℝ} (hb:0<b) (hx:1<x):
  b^(c*log (log x))=
   log x^(c*log b):=by
 have hA:0<log x:=log_pos hx
 rw [Real.rpow_def_of_pos hb,Real.rpow_def_of_pos hA]
 congr 1
 ring
lemma P6
  {b c x:ℝ} (hb:0<b) (hx:1<x):
  b^(-(c*log (log x)))=
   log x^(-(c*log b)):=by
 simpa only [neg_mul] using
  (FH (b:=b) (c:=-c) hb hx)
end
end E3.A3

-- PowerLogSummability
namespace E3.A3
open Filter Finset Real Asymptotics
section
lemma P7
  {p m:ℝ} (hp:p< -1) (hm:0≤ m):
  Summable (fun n:ℕ↦
   (((n+1:ℕ):ℝ)^p)*
    log (((n+1:ℕ):ℝ))^m):=by
 let δ:ℝ:=(-1-p)/2
 have hδ:0<δ:=by
  dsimp [δ]
  linarith
 have hH:p+δ< -1:=by
  dsimp [δ]
  linarith
 have hB:
   Summable (fun n:ℕ↦((n:ℝ)^(p+δ))):=
  Real.summable_nat_rpow.2 hH
 have hg:
   Summable (fun n:ℕ↦
    (((n+1:ℕ):ℝ)^(p+δ))):=by
  simpa [Nat.cast_add,Nat.cast_one,add_comm] using
   ((summable_nat_add_iff 1).2 hB)
 have hD:=
  (isLittleO_log_rpow_rpow_atTop m hδ).bound
   (show (0:ℝ)<1 by norm_num)
 have hA:
   Tendsto (fun n:ℕ↦(((n+1:ℕ):ℝ)))
    atTop atTop:=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
 have hE:
   ∀ᶠ n:ℕ in atTop,
    ‖log (((n+1:ℕ):ℝ))^m‖≤
     ‖(((n+1:ℕ):ℝ)^δ)‖:=
  by simpa using hA.eventually hD
 apply hg.of_norm_bounded_eventually_nat
 filter_upwards [hE] with n hn
 have hx:(0:ℝ)<((n+1:ℕ):ℝ):=by positivity
 have hF:
   0≤ log (((n+1:ℕ):ℝ)):=by
  exact log_nonneg
   (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n)))
 have hC:
   0≤ (((n+1:ℕ):ℝ)^p):=Real.rpow_nonneg hx.le _
 have hG:
   0≤ log (((n+1:ℕ):ℝ))^m:=
  Real.rpow_nonneg hF _
 have hI:
   0≤ (((n+1:ℕ):ℝ)^δ):=
  Real.rpow_nonneg hx.le _
 simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg hC,
  abs_of_nonneg hG,abs_of_nonneg hI] at hn ⊢
 calc
  ((n+1:ℕ):ℝ)^p*
     log (((n+1:ℕ):ℝ))^m
    ≤ ((n+1:ℕ):ℝ)^p*
      ((n+1:ℕ):ℝ)^δ:=
   mul_le_mul_of_nonneg_left hn hC
  _=((n+1:ℕ):ℝ)^(p+δ):=by
   rw [←Real.rpow_add hx]
lemma FI
  (m:ℝ) {δ:ℝ} (hδ:0<δ):
  ∀ᶠ n:ℕ in atTop,
   log (((n+1:ℕ):ℝ))^m≤
    (((n+1:ℕ):ℝ)^δ):=by
 have hC:=
  (isLittleO_log_rpow_rpow_atTop m hδ).bound
   (show (0:ℝ)<1 by norm_num)
 have hB:
   Tendsto (fun n:ℕ↦(((n+1:ℕ):ℝ)))
    atTop atTop:=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
 have hA:=hB.eventually hC
 filter_upwards [hA] with n hn
 have hx:(0:ℝ)<((n+1:ℕ):ℝ):=by positivity
 have hD:
   0≤ log (((n+1:ℕ):ℝ)):=
  log_nonneg
   (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n)))
 simpa only [one_mul,Real.norm_eq_abs,
  abs_of_nonneg (Real.rpow_nonneg hD _),
  abs_of_nonneg (Real.rpow_nonneg hx.le _)] using hn
lemma Io
  {p m ε:ℝ} (hp:p< -1) (hm:0≤ m) (hε:0<ε):
  ∃ J:ℕ,∀ J'≥ J,∀ M:ℕ,
   (∑j∈Ico J' M,
    (((j+1:ℕ):ℝ)^p)*
     log (((j+1:ℕ):ℝ))^m)<ε:=by
 let f:ℕ→ℝ:=fun j↦
  (((j+1:ℕ):ℝ)^p)*
   log (((j+1:ℕ):ℝ))^m
 have hf:Summable f:=
  P7 hp hm
 have hD:
   ∀ᶠ J:ℕ in atTop,(∑' k:ℕ,f (k+J))<ε:=
  (tendsto_order.1 (tendsto_sum_nat_add f)).2 ε hε
 rcases (eventually_atTop.1 hD) with ⟨J,hJ⟩
 refine ⟨J,fun J' hA M↦?_⟩
 have hC:Summable (fun k:ℕ↦f (k+J')):=
  (summable_nat_add_iff J').2 hf
 have hB:
   (∑k∈range (M-J'),f (k+J'))≤
    ∑' k:ℕ,f (k+J'):=by
  exact hC.sum_le_tsum (range (M-J'))
   (fun k hk↦by
    dsimp [f]
    positivity)
 calc
  (∑j∈Ico J' M,
    (((j+1:ℕ):ℝ)^p)*
     log (((j+1:ℕ):ℝ))^m)=
    ∑k∈range (M-J'),f (k+J'):=by
   rw [Finset.sum_Ico_eq_sum_range]
   apply sum_congr rfl
   intro k hk
   dsimp [f]
   rw [show J'+k+1=k+J'+1 by omega]
  _≤ ∑' k:ℕ,f (k+J'):=hB
  _<ε:=hJ J' hA
end
end E3.A3

-- ScheduledLogLossPowers
namespace E3.A3
open Real
section
def Bp:ℝ:=
 16384/log 2^2
lemma Fx:
  0<Bp:=by
 unfold Bp
 positivity [log_pos (by norm_num:(1:ℝ)<2)]
lemma P8
  {j:ℕ} (hj:1≤ j):
  A4 j≤
   Bp*
    log (((j+1:ℕ):ℝ))^2:=by
 have hh:=GS hj
 unfold A4 Bp
 calc
  4096*(AV j:ℝ)^2
    ≤ 4096*
      (4*log (((j+1:ℕ):ℝ))^2/
       log 2^2):=
   mul_le_mul_of_nonneg_left hh (by norm_num)
  _=16384/log 2^2*
     log (((j+1:ℕ):ℝ))^2:=by ring
lemma Gl
  {j:ℕ} {r:ℝ} (hj:1≤ j) (hr:0≤ r):
  A4 j^r≤
   Bp^r*
    log (((j+1:ℕ):ℝ))^(2*r):=by
 have hA:0≤ A4 j:=
  (zero_le_one.trans (Br j))
 have hC:
   0≤ log (((j+1:ℕ):ℝ)):=
  log_nonneg
   (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le j)))
 have hB:0≤ Bp:=
  Fx.le
 calc
  A4 j^r≤
    (Bp*
     log (((j+1:ℕ):ℝ))^2)^r:=
   Real.rpow_le_rpow hA (P8 hj) hr
  _=Bp^r*
     (log (((j+1:ℕ):ℝ))^2)^r:=by
   rw [Real.mul_rpow hB (sq_nonneg _)]
  _=Bp^r*
     log (((j+1:ℕ):ℝ))^(2*r):=by
   rw [←Real.rpow_natCast]
   rw [←Real.rpow_mul hC]
   norm_num
end
end E3.A3

-- PowerConvolution
namespace E3.A3
open Filter Finset Real Set Topology
open scoped BigOperators
section
def CS (r:ℝ):ℝ:=(r+1)⁻¹
lemma P9
  {r:ℝ} (hr:-1<r):
  0<CS r:=by
 unfold CS
 exact inv_pos.mpr (by linarith)
lemma PA
  {r:ℝ} (hF:-1<r) (hI:r≤ 0) (n:ℕ):
  (∑j∈range (n+1),((j+1:ℕ):ℝ)^r)≤
   CS r*(((n+1:ℕ):ℝ)^(r+1)):=by
 have hG:0<r+1:=by linarith
 have hH:r+1≤ 1:=by linarith
 have hA:
   AntitoneOn (fun x:ℝ↦x^r)
    (Icc 1 (1+(n:ℝ))):=by
  exact
   (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos hI).mono
    (by
     intro x hx
     exact lt_of_lt_of_le zero_lt_one hx.1)
 have hD:=
  AntitoneOn.sum_le_integral
   (x₀:=(1:ℝ)) (a:=n) (f:=fun x:ℝ↦x^r) hA
 have hE:
   (∑j∈range n,(((j+2:ℕ):ℝ)^r))≤
    ((((n+1:ℕ):ℝ)^(r+1)-1)/(r+1)):=by
  rw [integral_rpow (Or.inl hF)] at hD
  convert hD using 1<;>
   norm_num [Nat.cast_add,Nat.cast_one,add_assoc,add_comm,add_left_comm]
 have hB:1≤ (((n+1:ℕ):ℝ)^(r+1)):=by
  have h:=
   Real.rpow_le_rpow (x:=(1:ℝ)) (y:=((n+1:ℕ):ℝ))
    (z:=r+1) (by norm_num)
    (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)) hG.le
  simpa only [Real.one_rpow] using h
 rw [sum_range_succ']
 change
  (∑j∈range n,(((j+2:ℕ):ℝ)^r))+
    (((1:ℕ):ℝ)^r)≤ _
 simp only [Nat.cast_one,Real.one_rpow]
 unfold CS
 rw [inv_mul_eq_div]
 calc
  ∑j∈range n,((j+2:ℕ):ℝ)^r+1
    ≤ 1+((((n+1:ℕ):ℝ)^(r+1)-1)/(r+1)):=
     by linarith
  _≤ (((n+1:ℕ):ℝ)^(r+1))/(r+1):=by
   have hC:
     ((((n+1:ℕ):ℝ)^(r+1)-1)/(r+1))≤
      ((((n+1:ℕ):ℝ)^(r+1)-(r+1))/(r+1)):=by
    exact (div_le_div_iff_of_pos_right hG).2 (by linarith)
   calc
    1+((((n+1:ℕ):ℝ)^(r+1)-1)/(r+1))
      ≤ 1+((((n+1:ℕ):ℝ)^(r+1)-(r+1))/(r+1)):=
       by linarith
    _=(((n+1:ℕ):ℝ)^(r+1))/(r+1):=by
     field_simp
     ring
end
end E3.A3

-- DyadicTerminalArithmetic
namespace E3.A3
open Finset Real
section
def Ai (Q j:ℕ):ℕ:=
 Nat.log 2 Q-2*j
lemma Ip (j:ℕ):
  dy j^2=2^(2*j):=by
 unfold dy
 rw [←pow_mul]
 congr 1
 omega
lemma Fy
  {Q j:ℕ}
  (hY:2≤ Q/dy j^2):
  2*j<Nat.log 2 Q:=by
 have hA:0<dy j^2:=by
  exact pow_pos (Nat.pow_pos (by norm_num)) _
 have hC:
   2*dy j^2≤ Q:=
  (Nat.le_div_iff_mul_le hA).mp hY
 have hB:
   2^(2*j+1)≤ Q:=by
  calc
   2^(2*j+1)=2*2^(2*j):=by
    rw [pow_add]
    norm_num
    ring
   _=2*dy j^2:=by
    rw [Ip]
   _≤ Q:=hC
 exact lt_of_lt_of_le
  (show 2*j<2*j+1 by omega)
  (Nat.le_log_of_pow_le (by norm_num) hB)
lemma Gm
  {Q j:ℕ}
  (hY:2≤ Q/dy j^2):
  0<Ai Q j:=by
 have ht:=
  Fy hY
 unfold Ai
 omega
lemma PB
  {Q j:ℕ}
  (hY:2≤ Q/dy j^2):
  2^Ai Q j≤
   Q/dy j^2:=by
 let n:=Nat.log 2 Q
 have hD:2*j≤ n:=by
  dsimp [n]
  exact (Fy hY).le
 have hA:Q≠0:=by
  have hB:0<dy j^2:=by
   exact pow_pos (Nat.pow_pos (by norm_num)) _
  have:=(Nat.le_div_iff_mul_le hB).mp hY
  omega
 have hE:2^n≤ Q:=by
  dsimp [n]
  exact Nat.pow_log_le_self 2 hA
 have hC:0<dy j^2:=by
  exact pow_pos (Nat.pow_pos (by norm_num)) _
 apply (Nat.le_div_iff_mul_le hC).2
 rw [Ai,Ip,
  Nat.pow_sub_mul_pow 2 hD]
 exact hE
lemma Iq
  {Q j:ℕ}
  (hY:2≤ Q/dy j^2):
  (Ai Q j:ℝ)*log 2≤
   log (Q/dy j^2:ℕ):=by
 have hA:=Gm hY
 have hD:=
  PB hY
 have hB:(0:ℝ)<(2^Ai Q j:ℕ):=by
  positivity
 have hE:
   0<Q/dy j^2:=by omega
 have hC:=
  Real.strictMonoOn_log.monotoneOn
   (by
    simpa only [Set.mem_Ioi] using hB)
   (by
    simpa only [Set.mem_Ioi] using
     (show (0:ℝ)<
       (Q/dy j^2:ℕ) by
        exact_mod_cast hE))
   (by exact_mod_cast hD)
 simpa [Real.log_pow] using hC
lemma Ir
  {Q j:ℕ}
  (hC:1≤ Q/dy j^2)
  (hI:Q/dy j^2<dy j):
  Nat.log 2 Q<3*j:=by
 let X:=dy j
 let Y:=Q/X^2
 have hB:0<X^2:=by
  dsimp [X]
  exact pow_pos (Nat.pow_pos (by norm_num)) _
 have hE:
   Q<X^2*(Y+1):=by
  dsimp [Y]
  exact Nat.lt_mul_div_succ Q hB
 have hH:Y+1≤ X:=by
  dsimp [Y,X] at hI ⊢
  omega
 have hD:Q<X^3:=by
  calc
   Q<X^2*(Y+1):=hE
   _≤ X^2*X:=
    Nat.mul_le_mul_left _ hH
   _=X^3:=by ring
 have hF:Q<2^(3*j):=by
  have hG:Q<2^(j*3):=by
   simpa [X,dy,←pow_mul] using hD
  simpa [mul_comm] using hG
 have hA:Q≠0:=by
  intro hQ
  subst Q
  simp at hC
 exact Nat.log_lt_of_lt_pow hA hF
lemma PC
  {Q:ℕ} {s:Finset ℕ}
  (hs:∀ j∈s,2*j≤ Nat.log 2 Q):
  Set.InjOn (Ai Q) s:=by
 intro i hi j hj hB
 unfold Ai at hB
 have hA:=hs i hi
 have hC:=hs j hj
 omega
lemma PD
  {Q j:ℕ} (hj:2*j≤ Nat.log 2 Q):
  Ai Q j∈range (Nat.log 2 Q+1):=by
 rw [mem_range]
 unfold Ai
 omega
lemma Is
  {Q:ℕ} {s:Finset ℕ} {q:ℝ}
  (hs:∀ j∈s,2*j≤ Nat.log 2 Q)
  (hD:-1<q) (hE:q≤ 0):
  (∑j∈s,
   (((Ai Q j+1:ℕ):ℝ)^q))≤
   CS q*
    (((Nat.log 2 Q+1:ℕ):ℝ)^(q+1)):=by
 let g:ℕ→ℕ:=Ai Q
 let f:ℕ→ℝ:=fun k↦(((k+1:ℕ):ℝ)^q)
 have hB:Set.InjOn g s:=
  PC hs
 have hF:image g s⊆range (Nat.log 2 Q+1):=by
  intro k hk
  rw [mem_image] at hk
  rcases hk with ⟨j,hj,rfl⟩
  exact PD (hs j hj)
 have hA:
   (∑k∈image g s,f k)=
    ∑j∈s,f (g j):=
  sum_image hB
 calc
  (∑j∈s,
    (((Ai Q j+1:ℕ):ℝ)^q))=
    ∑k∈image g s,f k:=by
   rw [hA]
  _≤ ∑k∈range (Nat.log 2 Q+1),f k:=by
   refine sum_le_sum_of_subset_of_nonneg hF ?_
   intro k hk hC
   dsimp [f]
   exact Real.rpow_nonneg (by positivity) _
  _≤ CS q*
     (((Nat.log 2 Q+1:ℕ):ℝ)^(q+1)):=by
   simpa [f] using
    (PA
     hD hE (Nat.log 2 Q))
end
end E3.A3

-- SourceMainSummation
namespace E3.A3
open Filter Finset Real
section
def Bj (K:ℝ):ℝ:=
 16*AN K*
  AX*
  BO (1/4:ℝ)
lemma Fz (K:ℝ):
  0<Bj K:=by
 unfold Bj AN
 exact mul_pos
  (mul_pos
   (mul_pos (by positivity) (exp_pos _))
   Di)
  (Ge _)
lemma PE
  {L N j:ℕ} {K:ℝ}
  (hL:3≤ L)
  (hA:L≤ dy j)
  (hC:dy j≤ 2*N/dy j^2):
  Cs L N K j≤
   Bj K*((N:ℝ)/log L)*
    (((j+3:ℕ):ℝ)^A7)*
    log (dy j:ℝ)^(-(5/2:ℝ))*
    A4 j^(5/2:ℝ):=by
 let X:ℕ:=dy j
 let Y:ℕ:=2*N/X^2
 have hB:2≤ X:=by
  dsimp [X]
  omega
 have hD:2≤ Y:=by
  dsimp [Y,X]
  omega
 have hH:0<log (X:ℝ):=
  log_pos (by exact_mod_cast (show 1<X by omega))
 have hF:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hG:
   0<log (L:ℝ)^(-(3/4:ℝ)):=
  Real.rpow_pos_of_pos hF _
 have hM:
   X^2*Y≤ 2*N:=by
  dsimp [X,Y]
  exact FG N j
 have hK:
   (X:ℝ)^2*(Y:ℝ)≤ 2*(N:ℝ):=by
  exact_mod_cast hM
 have hI:
   0≤
    AN K*
     (((j+3:ℕ):ℝ)^A7)*
    AX*
    BO (1/4:ℝ)*
    log (X:ℝ)^(-(5/2:ℝ))*
    A4 j^(5/2:ℝ)/
    log (L:ℝ):=by
  apply div_nonneg _ hF.le
  have ha:0≤ AN K:=by
   unfold AN
   positivity
  have hb:
    0≤ (((j+3:ℕ):ℝ)^
     A7):=
   Real.rpow_nonneg (by positivity) _
  have hc:0≤ AX:=
   Di.le
  have hd:0≤ BO (1/4:ℝ):=
   (Ge _).le
  have he:0≤ log (X:ℝ)^(-(5/2:ℝ)):=
   Real.rpow_nonneg hH.le _
  have hf:0≤ A4 j^(5/2:ℝ):=
   Real.rpow_nonneg
    (zero_le_one.trans (Br j)) _
  exact mul_nonneg
   (mul_nonneg
    (mul_nonneg
     (mul_nonneg
      (mul_nonneg ha hb) hc)
     hd)
    he)
   hf
 unfold Cs
 dsimp only
 rw [min_eq_left hC]
 change
  (AN K*
     (((j+3:ℕ):ℝ)^A7))*
    (8*(X:ℝ)^2*
     (AX*
      log (X:ℝ)^(-(7/4:ℝ))*
      log (L:ℝ)^(-(3/4:ℝ))*
      A4 j^(5/2:ℝ)))*
    (BO (1/4:ℝ)*
     ((Y:ℝ)/log L)*
     (log (X:ℝ)/log (L:ℝ))^
      (-(3/4:ℝ)))≤ _
 rw [Real.div_rpow hH.le hF.le,
  show -(3/4:ℝ)=-(3/4:ℝ) by rfl]
 have hN:
   log (X:ℝ)^(-(7/4:ℝ))*
     log (X:ℝ)^(-(3/4:ℝ))=
    log (X:ℝ)^(-(5/2:ℝ)):=by
  rw [←Real.rpow_add hH]
  norm_num
 have hE:
   (AN K*
      (((j+3:ℕ):ℝ)^A7))*
     (8*(X:ℝ)^2*
      (AX*
       log (X:ℝ)^(-(7/4:ℝ))*
       log (L:ℝ)^(-(3/4:ℝ))*
       A4 j^(5/2:ℝ)))*
     (BO (1/4:ℝ)*
      ((Y:ℝ)/log L)*
      (log (X:ℝ)^(-(3/4:ℝ))/
       log (L:ℝ)^(-(3/4:ℝ))))=
    8*
     (AN K*
      (((j+3:ℕ):ℝ)^A7)*
      AX*
      BO (1/4:ℝ)*
      (log (X:ℝ)^(-(7/4:ℝ))*
       log (X:ℝ)^(-(3/4:ℝ)))*
      A4 j^(5/2:ℝ)/
      log (L:ℝ))*
     ((X:ℝ)^2*(Y:ℝ)):=by
  field_simp [hF.ne',hG.ne']
 rw [hE]
 calc
  8*
     (AN K*
      (((j+3:ℕ):ℝ)^A7)*
      AX*
      BO (1/4:ℝ)*
      (log (X:ℝ)^(-(7/4:ℝ))*
       log (X:ℝ)^(-(3/4:ℝ)))*
      A4 j^(5/2:ℝ)/
      log (L:ℝ))*
     ((X:ℝ)^2*(Y:ℝ))
    =
   8*
     (AN K*
      (((j+3:ℕ):ℝ)^A7)*
      AX*
      BO (1/4:ℝ)*
      log (X:ℝ)^(-(5/2:ℝ))*
      A4 j^(5/2:ℝ)/
      log (L:ℝ))*
     ((X:ℝ)^2*(Y:ℝ)):=by rw [hN]
  _
    ≤ 8*
     (AN K*
      (((j+3:ℕ):ℝ)^A7)*
      AX*
      BO (1/4:ℝ)*
      log (X:ℝ)^(-(5/2:ℝ))*
      A4 j^(5/2:ℝ)/
      log (L:ℝ))*
     (2*(N:ℝ)):=by
   have hJ:
     0≤
      AN K*
       (((j+3:ℕ):ℝ)^A7)*
       AX*
       BO (1/4:ℝ)*
       log (X:ℝ)^(-(5/2:ℝ))*
       A4 j^(5/2:ℝ)/
       log (L:ℝ):=hI
   exact mul_le_mul_of_nonneg_left hK
    (mul_nonneg (by norm_num) hJ)
  _=Bj K*((N:ℝ)/log L)*
     (((j+3:ℕ):ℝ)^A7)*
     log (dy j:ℝ)^(-(5/2:ℝ))*
     A4 j^(5/2:ℝ):=by
   unfold Bj
   dsimp [X]
   ring
def Cf (K:ℝ):ℝ:=
 Bj K*
  (3:ℝ)^A7*
  (2:ℝ)^(5/2:ℝ)*
  log (2:ℝ)^(-(5/2:ℝ))*
  Bp^(5/2:ℝ)
lemma It (K:ℝ):
  0<Cf K:=by
 unfold Cf
 exact mul_pos
  (mul_pos
   (mul_pos
    (mul_pos (Fz K)
     (Real.rpow_pos_of_pos (by norm_num) _))
    (Real.rpow_pos_of_pos (by norm_num) _))
   (Real.rpow_pos_of_pos
    (log_pos (by norm_num:(1:ℝ)<2)) _))
  (Real.rpow_pos_of_pos Fx _)
lemma PF
  {L N j:ℕ} {K:ℝ}
  (hL:3≤ L) (hj:1≤ j)
  (hC:L≤ dy j)
  (hD:dy j≤ 2*N/dy j^2):
  Cs L N K j≤
   Cf K*((N:ℝ)/log L)*
    (((j+1:ℕ):ℝ)^
     (A7-5/2))*
    log (((j+1:ℕ):ℝ))^(5:ℝ):=by
 have hU:=
  PE
   (K:=K) hL hC hD
 have hK:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hJ:(0:ℝ)<(j:ℝ):=by exact_mod_cast hj
 have hH:(0:ℝ)<((j+1:ℕ):ℝ):=by positivity
 have hN:0<log (2:ℝ):=
  log_pos (by norm_num)
 have hE:0≤ A7:=by
  unfold A7
  positivity [E8]
 have hG:j+3≤ 3*(j+1):=by omega
 have hF:
   (((j+3:ℕ):ℝ)^A7)≤
    (3:ℝ)^A7*
     (((j+1:ℕ):ℝ)^A7):=by
  have hR:=
   Real.rpow_le_rpow
    (x:=((j+3:ℕ):ℝ))
    (y:=(3:ℝ)*((j+1:ℕ):ℝ))
    (z:=A7)
    (by positivity)
    (by exact_mod_cast hG)
    hE
  rw [Real.mul_rpow (by norm_num) hH.le] at hR
  exact hR
 have hT:
   (((j+1:ℕ):ℝ)/(j:ℝ))≤ 2:=by
  apply (div_le_iff₀ hJ).2
  exact_mod_cast (show j+1≤ 2*j by omega)
 have hI:
   (j:ℝ)^(-(5/2:ℝ))≤
    (2:ℝ)^(5/2:ℝ)*
     (((j+1:ℕ):ℝ)^(-(5/2:ℝ))):=
  Cl hH hJ
   (by norm_num) (by norm_num) hT
 have hM:
   log (dy j:ℝ)^(-(5/2:ℝ))≤
    ((2:ℝ)^(5/2:ℝ)*
     (((j+1:ℕ):ℝ)^(-(5/2:ℝ))))*
    log (2:ℝ)^(-(5/2:ℝ)):=by
  rw [DP,
   Real.mul_rpow hJ.le hN.le]
  exact mul_le_mul_of_nonneg_right hI
   (Real.rpow_nonneg hN.le _)
 have hO:=
  Gl
   (j:=j) (r:=(5/2:ℝ)) hj (by norm_num)
 have hP:
   A4 j^(5/2:ℝ)≤
    Bp^(5/2:ℝ)*
     log (((j+1:ℕ):ℝ))^(5:ℝ):=by
  convert hO using 1<;>norm_num
 have hS:
   0≤ Bj K*((N:ℝ)/log L):=by
  exact mul_nonneg (Fz K).le
   (div_nonneg (Nat.cast_nonneg N) hK.le)
 have hQ:
   0≤ A4 j^(5/2:ℝ):=
  Real.rpow_nonneg
   (zero_le_one.trans (Br j)) _
 calc
  Cs L N K j
    ≤ Bj K*((N:ℝ)/log L)*
      (((j+3:ℕ):ℝ)^A7)*
      log (dy j:ℝ)^(-(5/2:ℝ))*
      A4 j^(5/2:ℝ):=hU
  _≤ Bj K*((N:ℝ)/log L)*
     ((3:ℝ)^A7*
      (((j+1:ℕ):ℝ)^A7))*
     (((2:ℝ)^(5/2:ℝ)*
       (((j+1:ℕ):ℝ)^(-(5/2:ℝ))))*
      log (2:ℝ)^(-(5/2:ℝ)))*
     (Bp^(5/2:ℝ)*
      log (((j+1:ℕ):ℝ))^(5:ℝ)):=by
   let A:ℝ:=Bj K*((N:ℝ)/log L)
   let B:ℝ:=
    (3:ℝ)^A7*
     (((j+1:ℕ):ℝ)^A7)
   let C:ℝ:=
    ((2:ℝ)^(5/2:ℝ)*
      (((j+1:ℕ):ℝ)^(-(5/2:ℝ))))*
     log (2:ℝ)^(-(5/2:ℝ))
   let D:ℝ:=
    Bp^(5/2:ℝ)*
     log (((j+1:ℕ):ℝ))^(5:ℝ)
   have hA:0≤ B:=by
    dsimp [B]
    exact mul_nonneg
     (Real.rpow_nonneg (by norm_num) _)
     (Real.rpow_nonneg hH.le _)
   have hB:0≤ C:=by
    dsimp [C]
    exact mul_nonneg
     (mul_nonneg
      (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg hH.le _))
     (Real.rpow_nonneg hN.le _)
   change
    A*
      (((j+3:ℕ):ℝ)^A7)*
      log (dy j:ℝ)^(-(5/2:ℝ))*
      A4 j^(5/2:ℝ)≤
     A*B*C*D
   calc
    A*(((j+3:ℕ):ℝ)^A7)*
       log (dy j:ℝ)^(-(5/2:ℝ))*
       A4 j^(5/2:ℝ)
      ≤ A*B*
       log (dy j:ℝ)^(-(5/2:ℝ))*
       A4 j^(5/2:ℝ):=
     mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
       (mul_le_mul_of_nonneg_left hF hS)
       (Real.rpow_nonneg (by positivity) _))
      hQ
    _≤ A*B*C*
       A4 j^(5/2:ℝ):=
     mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM
       (mul_nonneg hS hA))
      hQ
    _≤ A*B*C*D:=
     mul_le_mul_of_nonneg_left hP
      (mul_nonneg (mul_nonneg hS hA) hB)
  _=Cf K*((N:ℝ)/log L)*
     (((j+1:ℕ):ℝ)^
      (A7-5/2))*
     log (((j+1:ℕ):ℝ))^(5:ℝ):=by
   unfold Cf
   rw [show
     A7-5/2=
      A7+(-(5/2:ℝ)) by ring,
    Real.rpow_add hH]
   ring
def Bx:ℝ:=
 A7-5/2
lemma G0:
  Bx< -1:=by
 unfold Bx
 linarith [Fw]
lemma PG
  {ε:ℝ} (hε:0<ε):
  ∃ J:ℕ,∀ J'≥ J,∀ M:ℕ,
   (∑j∈Ico J' M,
    (((j+1:ℕ):ℝ)^Bx)*
     log (((j+1:ℕ):ℝ))^(5:ℝ))<ε:=
 Io
  G0 (by norm_num) hε
def Cn (L N J M:ℕ):Finset ℕ:=
 (Ico J M).filter fun j↦
  32*A6 j≤ j∧
   L≤ dy j∧
   dy j≤ 2*N/dy j^2
lemma PH
  {L N J M:ℕ} {K:ℝ}
  (hL:3≤ L) (hJ:1≤ J):
  (∑j∈Cn L N J M,
   Af
    L N A8 K j)≤
   Cf K*((N:ℝ)/log L)*
    (∑j∈Ico J M,
     (((j+1:ℕ):ℝ)^Bx)*
      log (((j+1:ℕ):ℝ))^(5:ℝ)):=by
 let C:ℝ:=Cf K*((N:ℝ)/log L)
 have hK:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hA:0≤ C:=by
  dsimp [C]
  exact mul_nonneg (It K).le
   (div_nonneg (Nat.cast_nonneg N) hK.le)
 calc
  (∑j∈Cn L N J M,
    Af
     L N A8 K j)
    ≤
   ∑j∈Cn L N J M,
    C*
     ((((j+1:ℕ):ℝ)^Bx)*
      log (((j+1:ℕ):ℝ))^(5:ℝ)):=by
   apply sum_le_sum
   intro j hj
   rw [Cn,mem_filter] at hj
   rcases hj.2 with ⟨hF,hB,hD⟩
   have hG:1≤ j:=hJ.trans (mem_Ico.mp hj.1).1
   have hC:L≤ 2*N/dy j^2:=
    hB.trans hD
   have hE:2≤ 2*N/dy j^2:=by omega
   exact
    (Ik
     (K:=K) hL hF hB hC hE).trans
    (by
     simpa [C,Bx,mul_assoc] using
      (PF
       (K:=K) hL hG hB hD))
  _≤
   ∑j∈Ico J M,
    C*
     ((((j+1:ℕ):ℝ)^Bx)*
      log (((j+1:ℕ):ℝ))^(5:ℝ)):=by
   rw [Cn]
   refine sum_le_sum_of_subset_of_nonneg ?_ ?_
   ·intro j hj
    exact (mem_filter.mp hj).1
   intro j hH hI
   exact mul_nonneg hA
    (mul_nonneg
     (Real.rpow_nonneg (by positivity) _)
     (Real.rpow_nonneg (Real.log_natCast_nonneg _) _))
  _=Cf K*((N:ℝ)/log L)*
    (∑j∈Ico J M,
     (((j+1:ℕ):ℝ)^Bx)*
      log (((j+1:ℕ):ℝ))^(5:ℝ)):=by
   rw [mul_sum]
lemma PI
  (K:ℝ):
  ∃ J:ℕ,1≤ J∧
   ∀ L N M:ℕ,3≤ L→
    (∑j∈Cn L N J M,
     Af
      L N A8 K j)≤
     (N:ℝ)*E3.rho L/64:=by
 have hC:=It K
 have hε:
   0<
    B2/
     (64*Cf K):=by
  positivity [Ds]
 obtain ⟨J₀,hA⟩:=
  PG hε
 let J:=max J₀ 1
 refine ⟨J,le_max_right _ _,?_⟩
 intro L N M hL
 have hG:
   (∑j∈Ico J M,
    (((j+1:ℕ):ℝ)^Bx)*
     log (((j+1:ℕ):ℝ))^(5:ℝ))≤
    B2/
     (64*Cf K):=
  (hA J (le_max_left _ _) M).le
 have hD:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hE:=
  PH
   (L:=L) (N:=N) (J:=J) (M:=M)
   (K:=K) hL (le_max_right J₀ 1)
 have hB:
   0≤ Cf K*
    ((N:ℝ)/log L):=by
  exact mul_nonneg hC.le
   (div_nonneg (Nat.cast_nonneg N) hD.le)
 have hF:=
  EX hL
 calc
  (∑j∈Cn L N J M,
    Af
     L N A8 K j)
    ≤ Cf K*
      ((N:ℝ)/log L)*
     (∑j∈Ico J M,
      (((j+1:ℕ):ℝ)^Bx)*
       log (((j+1:ℕ):ℝ))^(5:ℝ)):=
   hE
  _≤ Cf K*
     ((N:ℝ)/log L)*
     (B2/
      (64*Cf K)):=
   mul_le_mul_of_nonneg_left hG hB
  _=(N:ℝ)*
     (B2/log L)/64:=by
   field_simp [hC.ne',hD.ne']
  _≤ (N:ℝ)*E3.rho L/64:=by
   exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hF
     (Nat.cast_nonneg N))
    (by norm_num)
def Ct:ℝ:=
 A7-7/4
def AI:ℝ:=-(3/4:ℝ)
lemma PJ:
  Ct<0:=by
 unfold Ct
 linarith [Fw]
lemma FJ:
  -1<AI∧
   AI<0:=by
 norm_num [AI]
lemma Iu:
  Ct+
    AI+1<0:=by
 unfold Ct
  AI
 linarith [Fw]
lemma PK
  {L N j:ℕ} {K:ℝ}
  (hL:3≤ L)
  (hA:L≤ dy j)
  (hB:L≤ 2*N/dy j^2)
  (hC:2*N/dy j^2≤ dy j):
  Cs L N K j≤
   Bj K*((N:ℝ)/log L)*
    (((j+3:ℕ):ℝ)^A7)*
    log (dy j:ℝ)^(-(7/4:ℝ))*
    log (2*N/dy j^2:ℕ)^
     AI*
    A4 j^(5/2:ℝ):=by
 let X:ℕ:=dy j
 let Y:ℕ:=2*N/X^2
 have hG:0<log (X:ℝ):=
  log_pos (by
   exact_mod_cast (show 1<X by
    dsimp [X]
    omega))
 have hH:0<log (Y:ℝ):=
  log_pos (by
   exact_mod_cast (show 1<Y by
    dsimp [Y,X]
    omega))
 have hE:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hF:
   0<log (L:ℝ)^(-(3/4:ℝ)):=
  Real.rpow_pos_of_pos hE _
 have hK:
   X^2*Y≤ 2*N:=by
  dsimp [X,Y]
  exact FG N j
 have hJ:
   (X:ℝ)^2*(Y:ℝ)≤ 2*(N:ℝ):=by
  exact_mod_cast hK
 have hI:
   0≤ AN K*
     (((j+3:ℕ):ℝ)^A7)*
     AX*
     BO (1/4:ℝ)*
     log (X:ℝ)^(-(7/4:ℝ))*
     log (Y:ℝ)^AI*
     A4 j^(5/2:ℝ)/
     log (L:ℝ):=by
  apply div_nonneg _ hE.le
  have ha:0≤ AN K:=by
   unfold AN
   positivity
  have hb:
    0≤ (((j+3:ℕ):ℝ)^
     A7):=
   Real.rpow_nonneg (by positivity) _
  have hc:0≤ AX:=
   Di.le
  have hd:0≤ BO (1/4:ℝ):=
   (Ge _).le
  have he:0≤ log (X:ℝ)^(-(7/4:ℝ)):=
   Real.rpow_nonneg hG.le _
  have hf:
    0≤ log (Y:ℝ)^AI:=
   Real.rpow_nonneg hH.le _
  have hg:0≤ A4 j^(5/2:ℝ):=
   Real.rpow_nonneg
    (zero_le_one.trans (Br j)) _
  exact mul_nonneg
   (mul_nonneg
    (mul_nonneg
     (mul_nonneg
      (mul_nonneg
       (mul_nonneg ha hb) hc)
      hd)
     he)
    hf)
   hg
 unfold Cs
 dsimp only
 rw [min_eq_right hC]
 change
  (AN K*
     (((j+3:ℕ):ℝ)^A7))*
    (8*(X:ℝ)^2*
     (AX*
      log (X:ℝ)^(-(7/4:ℝ))*
      log (L:ℝ)^(-(3/4:ℝ))*
      A4 j^(5/2:ℝ)))*
    (BO (1/4:ℝ)*
     ((Y:ℝ)/log L)*
     (log (Y:ℝ)/log (L:ℝ))^
      (-(3/4:ℝ)))≤ _
 rw [Real.div_rpow hH.le hE.le]
 have hD:
   (AN K*
      (((j+3:ℕ):ℝ)^A7))*
     (8*(X:ℝ)^2*
      (AX*
       log (X:ℝ)^(-(7/4:ℝ))*
       log (L:ℝ)^(-(3/4:ℝ))*
       A4 j^(5/2:ℝ)))*
     (BO (1/4:ℝ)*
      ((Y:ℝ)/log L)*
      (log (Y:ℝ)^(-(3/4:ℝ))/
       log (L:ℝ)^(-(3/4:ℝ))))=
    8*
     (AN K*
      (((j+3:ℕ):ℝ)^A7)*
      AX*
      BO (1/4:ℝ)*
      log (X:ℝ)^(-(7/4:ℝ))*
      log (Y:ℝ)^AI*
      A4 j^(5/2:ℝ)/
      log (L:ℝ))*
     ((X:ℝ)^2*(Y:ℝ)):=by
  unfold AI
  field_simp [hE.ne',hF.ne']
 rw [hD]
 calc
  8*
     (AN K*
      (((j+3:ℕ):ℝ)^A7)*
      AX*
      BO (1/4:ℝ)*
      log (X:ℝ)^(-(7/4:ℝ))*
      log (Y:ℝ)^AI*
      A4 j^(5/2:ℝ)/
      log (L:ℝ))*
     ((X:ℝ)^2*(Y:ℝ))
    ≤
   8*
     (AN K*
      (((j+3:ℕ):ℝ)^A7)*
      AX*
      BO (1/4:ℝ)*
      log (X:ℝ)^(-(7/4:ℝ))*
      log (Y:ℝ)^AI*
      A4 j^(5/2:ℝ)/
      log (L:ℝ))*
     (2*(N:ℝ)):=by
   exact mul_le_mul_of_nonneg_left hJ
    (mul_nonneg (by norm_num) hI)
  _=Bj K*((N:ℝ)/log L)*
     (((j+3:ℕ):ℝ)^A7)*
     log (dy j:ℝ)^(-(7/4:ℝ))*
     log (2*N/dy j^2:ℕ)^
      AI*
     A4 j^(5/2:ℝ):=by
   unfold Bj
   dsimp [X,Y]
   ring
end
end E3.A3

-- SourceTerminalSummation
namespace E3.A3
open Filter Finset Real
section
def CT (K:ℝ):ℝ:=
 Bj K*
  (3:ℝ)^A7*
  (2:ℝ)^(7/4:ℝ)*
  log (2:ℝ)^(-(7/4:ℝ))*
  (2:ℝ)^(-AI)*
  log (2:ℝ)^AI*
  Bp^(5/2:ℝ)
lemma Gn (K:ℝ):
  0<CT K:=by
 unfold CT
 positivity [Fz K,Fx,
  log_pos (by norm_num:(1:ℝ)<2)]
lemma PL
  {j:ℕ}:
  (((j+3:ℕ):ℝ)^A7)≤
   (3:ℝ)^A7*
    (((j+1:ℕ):ℝ)^A7):=by
 have hA:0≤ A7:=by
  unfold A7
  positivity [E8]
 have hB:j+3≤ 3*(j+1):=by omega
 have hC:=
  Real.rpow_le_rpow
   (x:=((j+3:ℕ):ℝ))
   (y:=(3:ℝ)*((j+1:ℕ):ℝ))
   (z:=A7)
   (by positivity)
   (by exact_mod_cast hB)
   hA
 rw [Real.mul_rpow (by norm_num) (by positivity)] at hC
 exact hC
lemma PM
  {j:ℕ} (hj:1≤ j):
  log (dy j:ℝ)^(-(7/4:ℝ))≤
   (2:ℝ)^(7/4:ℝ)*
    (((j+1:ℕ):ℝ)^(-(7/4:ℝ)))*
    log (2:ℝ)^(-(7/4:ℝ)):=by
 have hC:(0:ℝ)<(j:ℝ):=by exact_mod_cast hj
 have hA:(0:ℝ)<((j+1:ℕ):ℝ):=by positivity
 have hD:0<log (2:ℝ):=log_pos (by norm_num)
 have hE:
   (((j+1:ℕ):ℝ)/(j:ℝ))≤ 2:=by
  apply (div_le_iff₀ hC).2
  exact_mod_cast (show j+1≤ 2*j by omega)
 have hB:
   (j:ℝ)^(-(7/4:ℝ))≤
    (2:ℝ)^(7/4:ℝ)*
     (((j+1:ℕ):ℝ)^(-(7/4:ℝ))):=
  Cl hA hC
   (by norm_num) (by norm_num) hE
 rw [DP,
  Real.mul_rpow hC.le hD.le]
 exact mul_le_mul_of_nonneg_right hB
  (Real.rpow_nonneg hD.le _)
lemma PN
  {Q j:ℕ}
  (hY:2≤ Q/dy j^2):
  log (Q/dy j^2:ℕ)^
    AI≤
   (2:ℝ)^(-AI)*
    (((Ai Q j+1:ℕ):ℝ)^
     AI)*
    log (2:ℝ)^AI:=by
 let k:=Ai Q j
 have hC:0<k:=by
  dsimp [k]
  exact Gm hY
 have hB:(0:ℝ)<(k:ℝ):=by exact_mod_cast hC
 have hA:(0:ℝ)<((k+1:ℕ):ℝ):=by positivity
 have hE:0<log (2:ℝ):=log_pos (by norm_num)
 have hH:=
  Iq hY
 have hq:AI≤ 0:=
  FJ.2.le
 have hF:
   log (Q/dy j^2:ℕ)^
     AI≤
    ((k:ℝ)*log 2)^AI:=by
  apply Real.rpow_le_rpow_of_nonpos
   (mul_pos hB hE)
   ?_ hq
  simpa [k] using hH
 have hG:
   (((k+1:ℕ):ℝ)/(k:ℝ))≤ 2:=by
  apply (div_le_iff₀ hB).2
  exact_mod_cast (show k+1≤ 2*k by omega)
 have hD:
   (k:ℝ)^AI≤
    (2:ℝ)^(-AI)*
     (((k+1:ℕ):ℝ)^
      AI):=by
  have h:=
   Cl hA hB
    (by norm_num) (neg_nonneg.mpr hq) hG
  simpa only [neg_neg] using h
 calc
  log (Q/dy j^2:ℕ)^
     AI
    ≤ ((k:ℝ)*log 2)^
      AI:=hF
  _=(k:ℝ)^AI*
     log 2^AI:=by
   rw [Real.mul_rpow hB.le hE.le]
  _≤
    ((2:ℝ)^(-AI)*
     (((k+1:ℕ):ℝ)^
      AI))*
     log 2^AI:=
   mul_le_mul_of_nonneg_right hD
    (Real.rpow_nonneg hE.le _)
  _=(2:ℝ)^(-AI)*
     (((Ai Q j+1:ℕ):ℝ)^
      AI)*
     log 2^AI:=by
   simp only [k]
lemma PO
  {L N j:ℕ} {K:ℝ}
  (hL:3≤ L) (hj:1≤ j)
  (hB:L≤ dy j)
  (hC:L≤ 2*N/dy j^2)
  (hE:2*N/dy j^2≤ dy j):
  Cs L N K j≤
   CT K*((N:ℝ)/log L)*
    (((j+1:ℕ):ℝ)^Ct)*
    (((Ai (2*N) j+1:ℕ):ℝ)^
     AI)*
    log (((j+1:ℕ):ℝ))^(5:ℝ):=by
 have hO:=
  PK
   (K:=K) hL hB hC hE
 have hF:=PL (j:=j)
 have hH:=PM hj
 have hD:2≤ 2*N/dy j^2:=by omega
 have hP:=
  PN
   (Q:=2*N) (j:=j) hD
 have hK:=
  Gl
   (j:=j) (r:=(5/2:ℝ)) hj (by norm_num)
 have hM:
   A4 j^(5/2:ℝ)≤
    Bp^(5/2:ℝ)*
     log (((j+1:ℕ):ℝ))^(5:ℝ):=by
  convert hK using 1<;>norm_num
 have hJ:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hA:
   0≤ Bj K*((N:ℝ)/log L):=by
  exact mul_nonneg (Fz K).le
   (div_nonneg (Nat.cast_nonneg N) hJ.le)
 have hG:
   0≤ (((j+3:ℕ):ℝ)^
    A7):=
  Real.rpow_nonneg (by positivity) _
 have hI:
   0≤ log (dy j:ℝ)^(-(7/4:ℝ)):=
  Real.rpow_nonneg (by positivity) _
 have hQ:
   0≤ log (2*N/dy j^2:ℕ)^
    AI:=
  Real.rpow_nonneg (by positivity) _
 have hN:
   0≤ A4 j^(5/2:ℝ):=
  Real.rpow_nonneg
   (zero_le_one.trans (Br j)) _
 calc
  Cs L N K j
    ≤ Bj K*((N:ℝ)/log L)*
      (((j+3:ℕ):ℝ)^A7)*
      log (dy j:ℝ)^(-(7/4:ℝ))*
      log (2*N/dy j^2:ℕ)^
       AI*
      A4 j^(5/2:ℝ):=hO
  _≤ Bj K*((N:ℝ)/log L)*
     ((3:ℝ)^A7*
      (((j+1:ℕ):ℝ)^
       A7))*
     ((2:ℝ)^(7/4:ℝ)*
      (((j+1:ℕ):ℝ)^(-(7/4:ℝ)))*
      log (2:ℝ)^(-(7/4:ℝ)))*
     ((2:ℝ)^(-AI)*
      (((Ai (2*N) j+1:ℕ):ℝ)^
       AI)*
      log (2:ℝ)^AI)*
     (Bp^(5/2:ℝ)*
      log (((j+1:ℕ):ℝ))^(5:ℝ)):=by
   calc
    _≤ Bj K*((N:ℝ)/log L)*
       ((3:ℝ)^A7*
        (((j+1:ℕ):ℝ)^
         A7))*
       log (dy j:ℝ)^(-(7/4:ℝ))*
       log (2*N/dy j^2:ℕ)^
        AI*
       A4 j^(5/2:ℝ):=by
     gcongr
    _≤ Bj K*((N:ℝ)/log L)*
       ((3:ℝ)^A7*
        (((j+1:ℕ):ℝ)^
         A7))*
       ((2:ℝ)^(7/4:ℝ)*
        (((j+1:ℕ):ℝ)^(-(7/4:ℝ)))*
        log (2:ℝ)^(-(7/4:ℝ)))*
       log (2*N/dy j^2:ℕ)^
        AI*
       A4 j^(5/2:ℝ):=by
     gcongr
    _≤ Bj K*((N:ℝ)/log L)*
       ((3:ℝ)^A7*
        (((j+1:ℕ):ℝ)^
         A7))*
       ((2:ℝ)^(7/4:ℝ)*
        (((j+1:ℕ):ℝ)^(-(7/4:ℝ)))*
        log (2:ℝ)^(-(7/4:ℝ)))*
       ((2:ℝ)^(-AI)*
        (((Ai (2*N) j+1:ℕ):ℝ)^
         AI)*
        log (2:ℝ)^AI)*
       A4 j^(5/2:ℝ):=by
     gcongr
    _≤ Bj K*((N:ℝ)/log L)*
       ((3:ℝ)^A7*
        (((j+1:ℕ):ℝ)^
         A7))*
       ((2:ℝ)^(7/4:ℝ)*
        (((j+1:ℕ):ℝ)^(-(7/4:ℝ)))*
        log (2:ℝ)^(-(7/4:ℝ)))*
       ((2:ℝ)^(-AI)*
        (((Ai (2*N) j+1:ℕ):ℝ)^
         AI)*
        log (2:ℝ)^AI)*
       (Bp^(5/2:ℝ)*
        log (((j+1:ℕ):ℝ))^(5:ℝ)):=by
     gcongr
  _=CT K*((N:ℝ)/log L)*
     (((j+1:ℕ):ℝ)^Ct)*
     (((Ai (2*N) j+1:ℕ):ℝ)^
      AI)*
     log (((j+1:ℕ):ℝ))^(5:ℝ):=by
   unfold CT
    Ct
   rw [show
     A7-7/4=
      A7+(-(7/4:ℝ)) by ring,
    Real.rpow_add (by positivity:
     (0:ℝ)<((j+1:ℕ):ℝ))]
   ring
def Dn:ℝ:=
 -(Ct+
   AI+1)/2
lemma PP:
  0<Dn:=by
 unfold Dn
 linarith [Iu]
def B5:ℝ:=
 Ct+Dn
lemma PQ:
  B5<0:=by
 unfold B5
  Dn
 linarith [PJ,
  FJ.1]
lemma PR:
  B5+
    AI+1<0:=by
 unfold B5
  Dn
 linarith [Iu]
lemma PS:
  ∃ J:ℕ,1≤ J∧∀ j≥ J,
   log (((j+1:ℕ):ℝ))^(5:ℝ)≤
    (((j+1:ℕ):ℝ)^Dn):=by
 have hB:=
  FI
   (5:ℝ) PP
 rcases (eventually_atTop.1 hB) with ⟨J₀,hA⟩
 let J:=max J₀ 1
 refine ⟨J,le_max_right _ _,?_⟩
 intro j hj
 exact hA j ((le_max_left J₀ 1).trans hj)
lemma PT
  {L N j:ℕ} {K:ℝ}
  (hL:3≤ L) (hj:1≤ j)
  (hA:L≤ dy j)
  (hB:L≤ 2*N/dy j^2)
  (hC:2*N/dy j^2≤ dy j)
  (hD:
   log (((j+1:ℕ):ℝ))^(5:ℝ)≤
    (((j+1:ℕ):ℝ)^Dn)):
  Cs L N K j≤
   CT K*((N:ℝ)/log L)*
    (((j+1:ℕ):ℝ)^
     B5)*
    (((Ai (2*N) j+1:ℕ):ℝ)^
     AI):=by
 have hG:=
  PO
   (K:=K) hL hj hA hB hC
 have hE:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hF:
   0≤ CT K*((N:ℝ)/log L)*
    (((j+1:ℕ):ℝ)^Ct)*
    (((Ai (2*N) j+1:ℕ):ℝ)^
     AI):=by
  positivity [Gn K]
 calc
  Cs L N K j
    ≤ CT K*((N:ℝ)/log L)*
      (((j+1:ℕ):ℝ)^Ct)*
      (((Ai (2*N) j+1:ℕ):ℝ)^
       AI)*
      log (((j+1:ℕ):ℝ))^(5:ℝ):=hG
  _≤ CT K*((N:ℝ)/log L)*
     (((j+1:ℕ):ℝ)^Ct)*
     (((Ai (2*N) j+1:ℕ):ℝ)^
      AI)*
     (((j+1:ℕ):ℝ)^
      Dn):=
   mul_le_mul_of_nonneg_left hD hF
  _=CT K*((N:ℝ)/log L)*
     (((j+1:ℕ):ℝ)^
      B5)*
     (((Ai (2*N) j+1:ℕ):ℝ)^
      AI):=by
   unfold B5
   rw [Real.rpow_add (by positivity:
    (0:ℝ)<((j+1:ℕ):ℝ))]
   ring
lemma PU
  {Q j:ℕ}
  (hA:1≤ Q/dy j^2)
  (hE:Q/dy j^2<dy j):
  (((j+1:ℕ):ℝ)^
    B5)≤
   (3:ℝ)^(-B5)*
    (((Nat.log 2 Q+1:ℕ):ℝ)^
     B5):=by
 have hn:=
  Ir
   hA hE
 have hB:(0:ℝ)<((j+1:ℕ):ℝ):=by positivity
 have hC:
   (0:ℝ)<((Nat.log 2 Q+1:ℕ):ℝ):=by positivity
 have hD:
   (((Nat.log 2 Q+1:ℕ):ℝ)/
     ((j+1:ℕ):ℝ))≤ 3:=by
  apply (div_le_iff₀ hB).2
  exact_mod_cast
   (show Nat.log 2 Q+1≤ 3*(j+1) by omega)
 have h:=
  Cl hC hB
   (by norm_num)
   (neg_nonneg.mpr
    PQ.le)
   hD
 simpa only [neg_neg] using h
def CL (L N J M:ℕ):Finset ℕ:=
 (Ico J M).filter fun j↦
  32*A6 j≤ j∧
   L≤ dy j∧
   L≤ 2*N/dy j^2∧
   2*N/dy j^2<dy j
def D7 (K:ℝ):ℝ:=
 CT K*
  (3:ℝ)^(-B5)*
  CS AI
lemma PV (K:ℝ):
  0<D7 K:=by
 unfold D7
 positivity [Gn K,
  P9 FJ.1]
lemma PW
  {L N J M:ℕ} {K:ℝ}
  (hL:3≤ L) (hJ:1≤ J)
  (hF:∀ j≥ J,
   log (((j+1:ℕ):ℝ))^(5:ℝ)≤
    (((j+1:ℕ):ℝ)^Dn)):
  (∑j∈CL L N J M,
   Af
    L N A8 K j)≤
   D7 K*((N:ℝ)/log L)*
    (((Nat.log 2 (2*N)+1:ℕ):ℝ)^
     (B5+
      AI+1)):=by
 let s:=CL L N J M
 let A:=CT K*((N:ℝ)/log L)
 let B:=
  (3:ℝ)^(-B5)*
   (((Nat.log 2 (2*N)+1:ℕ):ℝ)^
    B5)
 let f:ℕ→ℝ:=fun j↦
  (((Ai (2*N) j+1:ℕ):ℝ)^
   AI)
 have hM:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hA:0≤ A:=by
  dsimp [A]
  positivity [Gn K]
 have hB:0≤ B:=by
  dsimp [B]
  positivity
 have hs:
   ∀ j∈s,2*j≤ Nat.log 2 (2*N):=by
  intro j hj
  simp only [s,CL,mem_filter] at hj
  have hE:2≤ 2*N/dy j^2:=by
   omega
  exact (Fy hE).le
 have hO:
   (∑j∈s,f j)≤
    CS AI*
     (((Nat.log 2 (2*N)+1:ℕ):ℝ)^
      (AI+1)):=by
  simpa [f] using
   (Is
    (s:=s) hs FJ.1
    FJ.2.le)
 calc
  (∑j∈CL L N J M,
    Af
     L N A8 K j)
    ≤ ∑j∈s,
      A*
       (((j+1:ℕ):ℝ)^
        B5)*
       f j:=by
   apply sum_le_sum
   intro j hj
   simp only [s,CL,mem_filter] at hj
   rcases hj.2 with ⟨hG,hC,hD,hP⟩
   have hI:1≤ j:=hJ.trans (mem_Ico.mp hj.1).1
   have hE:2≤ 2*N/dy j^2:=by omega
   exact
    (Ik
     (K:=K) hL hG hC hD hE).trans
    (by
     simpa [A,f,mul_assoc] using
      (PT
       (K:=K) hL hI hC hD hP.le
       (hF j (mem_Ico.mp hj.1).1)))
  _≤ ∑j∈s,A*B*f j:=by
   apply sum_le_sum
   intro j hj
   have hK:=hj
   simp only [s,CL,mem_filter] at hK
   rcases hK.2 with ⟨_,_,hD,hP⟩
   have hH:=
    PU
     (Q:=2*N) (j:=j)
     (by omega) hP
   exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hH hA)
    (by
     dsimp [f]
     positivity)
  _=A*B*(∑j∈s,f j):=by
   rw [mul_sum]
  _≤ A*B*
     (CS AI*
      (((Nat.log 2 (2*N)+1:ℕ):ℝ)^
       (AI+1))):=
   mul_le_mul_of_nonneg_left hO (mul_nonneg hA hB)
  _=D7 K*((N:ℝ)/log L)*
     (((Nat.log 2 (2*N)+1:ℕ):ℝ)^
      (B5+
       AI+1)):=by
   unfold D7
   dsimp [A,B]
   let T:ℝ:=((Nat.log 2 (2*N)+1:ℕ):ℝ)
   have hT:0<T:=by dsimp [T];positivity
   have hN:
     T^B5*
       T^(AI+1)=
      T^(B5+
       AI+1):=by
    rw [←Real.rpow_add hT]
    congr 1
    ring
   change
    CT K*((N:ℝ)/log L)*
       ((3:ℝ)^(-B5)*
        T^B5)*
      (CS AI*
       T^(AI+1))=
     CT K*
        (3:ℝ)^(-B5)*
        CS AI*
       ((N:ℝ)/log L)*
      T^(B5+
       AI+1)
   calc
    _=CT K*
       (3:ℝ)^(-B5)*
       CS AI*
       ((N:ℝ)/log L)*
       (T^B5*
        T^(AI+1)):=by ring
    _=_:=by rw [hN]
lemma PX:
  Tendsto (fun N:ℕ↦Nat.log 2 (2*N)+1) atTop atTop:=by
 refine tendsto_atTop.2 ?_
 intro b
 filter_upwards [eventually_ge_atTop (2^b)] with N hN
 have hB:2^b≤ 2*N:=by omega
 have hA:b≤ Nat.log 2 (2*N):=
  Nat.le_log_of_pow_le (by norm_num) hB
 omega
lemma PY:
  Tendsto
   (fun N:ℕ↦
    (((Nat.log 2 (2*N)+1:ℕ):ℝ)^
     (B5+
      AI+1)))
   atTop (nhds 0):=by
 have hA:
   Tendsto
    (fun N:ℕ↦
     (((Nat.log 2 (2*N)+1:ℕ):ℝ)))
    atTop atTop:=
  tendsto_natCast_atTop_atTop.comp
   PX
 have h:=
  (tendsto_rpow_neg_atTop
   (y:=-(B5+
    AI+1))
   (neg_pos.mpr PR)).comp
   hA
 convert h using 1
 funext N
 congr 1
 ring
lemma PZ
  (K:ℝ) {ε:ℝ} (hε:0<ε):
  ∃ J N₀:ℕ,1≤ J∧
   ∀ L N M:ℕ,3≤ L→N₀≤ N→
    (∑j∈CL L N J M,
     Af
      L N A8 K j)≤
     ε*((N:ℝ)/log L):=by
 obtain ⟨J,hJ,hB⟩:=
  PS
 have hC:0<D7 K:=
  PV K
 have hK:
   0<ε/D7 K:=
  div_pos hε hC
 have hD:
   ∀ᶠ N:ℕ in atTop,
    (((Nat.log 2 (2*N)+1:ℕ):ℝ)^
     (B5+
      AI+1))<
     ε/D7 K:=
  (tendsto_order.1 PY).2
   _ hK
 rcases (eventually_atTop.1 hD) with ⟨N₀,hA⟩
 refine ⟨J,N₀,hJ,?_⟩
 intro L N M hL hN
 have hG:=
  PW
   (L:=L) (N:=N) (J:=J) (M:=M)
   (K:=K) hL hJ hB
 have hH:=
  (lt_div_iff₀ hC).mp (hA N hN)
 have hI:
   D7 K*
     (((Nat.log 2 (2*N)+1:ℕ):ℝ)^
      (B5+
       AI+1))≤ ε:=by
  simpa [mul_comm] using hH.le
 have hF:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hE:0≤ (N:ℝ)/log L:=
  div_nonneg (Nat.cast_nonneg N) hF.le
 calc
  (∑j∈CL L N J M,
    Af
     L N A8 K j)
    ≤ D7 K*((N:ℝ)/log L)*
      (((Nat.log 2 (2*N)+1:ℕ):ℝ)^
       (B5+
        AI+1)):=hG
  _=
    (D7 K*
     (((Nat.log 2 (2*N)+1:ℕ):ℝ)^
      (B5+
       AI+1)))*
     ((N:ℝ)/log L):=by ring
  _≤ ε*((N:ℝ)/log L):=
   mul_le_mul_of_nonneg_right hI hE
lemma Pa
  (K:ℝ):
  ∃ J N₀:ℕ,1≤ J∧
   ∀ L N M:ℕ,3≤ L→N₀≤ N→
    (∑j∈CL L N J M,
     Af
      L N A8 K j)≤
     (N:ℝ)*E3.rho L/64:=by
 have hε:0<B2/64:=by
  positivity [Ds]
 obtain ⟨J,N₀,hJ,hC⟩:=
  PZ K hε
 refine ⟨J,N₀,hJ,?_⟩
 intro L N M hL hN
 have hA:=hC L N M hL hN
 have hB:=
  EX hL
 calc
  (∑j∈CL L N J M,
    Af
     L N A8 K j)
    ≤ (B2/64)*
      ((N:ℝ)/log L):=hA
  _=(N:ℝ)*
     (B2/log L)/64:=by ring
  _≤ (N:ℝ)*E3.rho L/64:=by
   exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hB
     (Nat.cast_nonneg N))
    (by norm_num)
end
end E3.A3

-- ScheduledReduction
namespace E3.A3
open Finset Real
section
def AC:ℝ:=2.48933
def A1:ℝ:=1.34288
lemma By:
  1<AC:=by
 norm_num [AC]
lemma BT:
  1<A1:=by
 norm_num [A1]
lemma Go:
  0≤ A8*log AC+
   AU*log A1:=by
 have hA:0<log AC:=
  log_pos By
 have hB:0<log A1:=
  log_pos BT
 exact add_nonneg
  (mul_nonneg E8 hA.le)
  (mul_nonneg Ig hB.le)
end
end E3.A3

-- AsymptoticParameterSelection
namespace E3.A3
open Filter Real Topology
section
def Bk:ℝ:=3.3912
def A9 (L:ℕ):ℝ:=
 Bk*log (log L)
lemma Es
  {C D η m:ℝ} (hC:0≤ C) (hD:0<D) (hη:1<η):
  ∀ᶠ L:ℕ in atTop,
   C*log (L:ℝ)^(-η)*log (log (L:ℝ))^m≤
    E3.rho L/D:=by
 have hE:0<η-1:=sub_pos.mpr hη
 have hN:=
  (P5 hE m).const_mul
   (D*C)
 have hA:
   Tendsto (fun L:ℕ↦(L:ℝ)) atTop atTop:=
  tendsto_natCast_atTop_atTop
 have hM:=hN.comp hA
 have hJ:
   ∀ᶠ L:ℕ in atTop,
    ((fun x:ℝ↦
     (D*C)*(log x^(-(η-1))*
      log (log x)^m)) ∘
     (fun L:ℕ↦(L:ℝ))) L<
      B2:=
  (tendsto_order.1 hM).2 _
   (by simpa using Ds)
 have hI:
   ∀ᶠ L:ℕ in atTop,
    (D*C)*(log (L:ℝ)^(1-η)*
     log (log (L:ℝ))^m)<
      B2:=by
  simpa only [Function.comp_apply,neg_sub] using hJ
 filter_upwards [hI,eventually_ge_atTop 3] with L hK hL
 have hF:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hG:=
  EX hL
 have hH:
   log (L:ℝ)^(-η)*log (L:ℝ)=
    log (L:ℝ)^(1-η):=by
  rw [←Real.rpow_add_one hF.ne' (-η)]
  congr 1
  ring
 have hB:
   C*log (L:ℝ)^(-η)*
     log (log (L:ℝ))^m≤
    (B2/log (L:ℝ))/D:=by
  rw [div_div]
  apply (le_div_iff₀ (mul_pos hF hD)).2
  calc
   C*log (L:ℝ)^(-η)*
      log (log (L:ℝ))^m*
      (log (L:ℝ)*D)=
     (D*C)*
      (log (L:ℝ)^(1-η)*
       log (log (L:ℝ))^m):=by
    rw [←hH]
    ring
   _≤ B2:=hK.le
 exact hB.trans
  (div_le_div_of_nonneg_right hG hD.le)
lemma Pb:
  1<Bk*log BS:=by
 simpa [Bk,BS] using
  E3.Ok
lemma Pc:
  ∀ᶠ L:ℕ in atTop,
   2*Cm
     AU BS*
     BS^(-A9 L)≤
    E3.rho L/64:=by
 have hB:=
  Es
   (C:=2*Cm
    AU BS)
   (D:=64)
   (η:=Bk*log BS)
   (m:=0)
   (by
    have:=Nx Ij
    positivity)
   (by norm_num)
   Pb
 filter_upwards [hB,eventually_ge_atTop 3] with L hC hL
 have hA:(1:ℝ)<L:=by exact_mod_cast (show 1<L by omega)
 rw [A9,P6
  (by linarith [Ii]) hA]
 simpa using hC
end
end E3.A3

-- SourceBoundarySummation
namespace E3.A3
open Filter Finset Real Topology
section
def DW (K:ℝ):ℝ:=
 16*AN K*AX
lemma Iv (K:ℝ):
  0<DW K:=by
 unfold DW AN
 positivity [Di]
lemma Pd
  {L N j:ℕ} {K:ℝ}
  (hL:3≤ L)
  (hJ:32*A6 j≤ j)
  (hB:dy j<L)
  (hT:L≤ 8*dy j):
  Af
    L N A8 K j≤
   DW K*(N:ℝ)*
    (((j+3:ℕ):ℝ)^A7)*
    log (dy j:ℝ)^(-(5/2:ℝ))*
    A4 j^(5/2:ℝ):=by
 let X:ℕ:=dy j
 let Y:ℕ:=2*N/X^2
 have hA:2≤ X:=by
  dsimp [X]
  exact
   (EM hJ).trans
    (E1 j)
 have hQ:0<log (X:ℝ):=
  log_pos (by exact_mod_cast (show 1<X by omega))
 have hO:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hR:log (X:ℝ)≤ log (L:ℝ):=by
  exact Real.strictMonoOn_log.monotoneOn
   (by simpa only [Set.mem_Ioi] using (show (0:ℝ)<X by positivity))
   (by simpa only [Set.mem_Ioi] using (show (0:ℝ)<L by positivity))
   (by exact_mod_cast hB.le)
 have hI:
   log (L:ℝ)^(-(3/4:ℝ))≤
    log (X:ℝ)^(-(3/4:ℝ)):=
  Real.rpow_le_rpow_of_nonpos hQ hR (by norm_num)
 have hY:=
  Gj L X Y
 have hC:=
  Gk
   (N:=N) (K:=K) hL hJ hT
 have hE:0≤ AN K:=by
  unfold AN
  exact (exp_pos _).le
 have hK:
   0≤ (((j+3:ℕ):ℝ)^
    A7):=
  Real.rpow_nonneg (by positivity) _
 have hD:
   0≤ AN K*
    (((j+3:ℕ):ℝ)^A7):=by
  exact mul_nonneg hE hK
 have hX:
   0≤ AX*
    log (X:ℝ)^(-(7/4:ℝ)):=by
  exact mul_nonneg Di.le
   (Real.rpow_nonneg hQ.le _)
 have hP:
   0≤ log (L:ℝ)^(-(3/4:ℝ)):=
  Real.rpow_nonneg hO.le _
 have hS:
   0≤ A4 j^(5/2:ℝ):=
  Real.rpow_nonneg
   (zero_le_one.trans (Br j)) _
 have hW:
   0≤
    (AN K*
     (((j+3:ℕ):ℝ)^A7))*
    (8*(X:ℝ)^2*
     (AX*
      log (X:ℝ)^(-(7/4:ℝ))*
      log (L:ℝ)^(-(3/4:ℝ))*
      A4 j^(5/2:ℝ))):=by
  exact mul_nonneg hD
   (mul_nonneg (by positivity)
    (mul_nonneg
     (mul_nonneg hX hP)
     hS))
 have hN:
   Af
     L N A8 K j≤
    (AN K*
     (((j+3:ℕ):ℝ)^A7))*
    (8*(X:ℝ)^2*
     (AX*
      log (X:ℝ)^(-(7/4:ℝ))*
      log (L:ℝ)^(-(3/4:ℝ))*
      A4 j^(5/2:ℝ)))*
    (Y:ℝ):=by
  exact hC.trans
   (mul_le_mul_of_nonneg_left hY hW)
 have hb:X^2*Y≤ 2*N:=by
  dsimp [X,Y]
  exact FG N j
 have ha:
   (X:ℝ)^2*(Y:ℝ)≤ 2*(N:ℝ):=by
  exact_mod_cast hb
 have hG:
   log (X:ℝ)^(-(7/4:ℝ))*
     log (X:ℝ)^(-(3/4:ℝ))=
    log (X:ℝ)^(-(5/2:ℝ)):=by
  rw [←Real.rpow_add hQ]
  norm_num
 have hH:
   0≤
    AN K*
     (((j+3:ℕ):ℝ)^A7)*
     AX*
     log (X:ℝ)^(-(7/4:ℝ))*
     A4 j^(5/2:ℝ):=by
  exact mul_nonneg
   (mul_nonneg
    (mul_nonneg hD
     Di.le)
    (Real.rpow_nonneg hQ.le _))
   hS
 calc
  Af
    L N A8 K j≤
   (AN K*
    (((j+3:ℕ):ℝ)^A7))*
   (8*(X:ℝ)^2*
    (AX*
     log (X:ℝ)^(-(7/4:ℝ))*
     log (L:ℝ)^(-(3/4:ℝ))*
     A4 j^(5/2:ℝ)))*
   (Y:ℝ):=hN
  _≤
   (AN K*
    (((j+3:ℕ):ℝ)^A7))*
   (8*(X:ℝ)^2*
    (AX*
     log (X:ℝ)^(-(7/4:ℝ))*
     log (X:ℝ)^(-(3/4:ℝ))*
     A4 j^(5/2:ℝ)))*
   (Y:ℝ):=by
    have hM:=
     mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hI hX) hS
    have hZ:=
     mul_le_mul_of_nonneg_left hM
      (by positivity:0≤ 8*(X:ℝ)^2)
    have hF:=
     mul_le_mul_of_nonneg_left hZ hD
    exact mul_le_mul_of_nonneg_right hF
     (Nat.cast_nonneg Y)
  _=
   (8*
    AN K*
    (((j+3:ℕ):ℝ)^A7)*
    AX*
    (log (X:ℝ)^(-(7/4:ℝ))*
     log (X:ℝ)^(-(3/4:ℝ)))*
    A4 j^(5/2:ℝ))*
    ((X:ℝ)^2*(Y:ℝ)):=by ring
  _≤
   (8*
    AN K*
    (((j+3:ℕ):ℝ)^A7)*
    AX*
    (log (X:ℝ)^(-(7/4:ℝ))*
     log (X:ℝ)^(-(3/4:ℝ)))*
    A4 j^(5/2:ℝ))*
    (2*(N:ℝ)):=by
   apply mul_le_mul_of_nonneg_left ha
   have hV:
     0≤ log (X:ℝ)^(-(3/4:ℝ)):=
    Real.rpow_nonneg hQ.le _
   have hU:
     0≤ 8*
      (AN K*
       (((j+3:ℕ):ℝ)^
        A7)*
       AX*
       log (X:ℝ)^(-(7/4:ℝ))*
       A4 j^(5/2:ℝ))*
      log (X:ℝ)^(-(3/4:ℝ)):=
    mul_nonneg
     (mul_nonneg (by norm_num) hH) hV
   simpa only [mul_assoc,mul_left_comm,mul_comm] using hU
  _=
   DW K*(N:ℝ)*
    (((j+3:ℕ):ℝ)^A7)*
    log (dy j:ℝ)^(-(5/2:ℝ))*
    A4 j^(5/2:ℝ):=by
   rw [hG]
   unfold DW
   dsimp [X]
   ring
def CU (L J M:ℕ):Finset ℕ:=
 (Ico J M).filter fun j↦
  32*A6 j≤ j∧
   dy j<L∧L≤ 8*dy j
lemma Pe
  {L i j:ℕ}
  (hi:dy i<L)
  (hA:L≤ 8*dy j):
  i<j+3:=by
 have hB:
   2^i<2^(j+3):=by
  calc
   2^i=dy i:=by rfl
   _<L:=hi
   _≤ 8*dy j:=hA
   _=2^(j+3):=by
    simp [dy,pow_add]
    ring
 exact (Nat.pow_lt_pow_iff_right (by norm_num:1<2)).mp hB
lemma Pf
  (L J M:ℕ):
  (CU L J M).card≤ 3:=by
 let s:=CU L J M
 by_cases hs:s.Nonempty
 ·let i:=s.min' hs
  have hE:s⊆Ico i (i+3):=by
   intro j hj
   have hB:i∈s:=Finset.min'_mem s hs
   have hC:i≤ j:=Finset.min'_le s j hj
   dsimp [s] at hB hj
   rw [CU,mem_filter] at hB hj
   exact mem_Ico.mpr
    ⟨hC,
     Pe
      hj.2.2.1 hB.2.2.2⟩
  have hA:=Finset.card_le_card hE
  simpa [s] using hA
 ·have hD:s=∅:=not_nonempty_iff_eq_empty.mp hs
  simp [s,hD]
def BU (r:ℝ):ℝ:=
 (3:ℝ)^A7*
  (2:ℝ)^r*log (2:ℝ)^(-r)*
  Bp^(5/2:ℝ)
lemma Et (r:ℝ):
  0<BU r:=by
 unfold BU
 positivity [Fx,
  Real.log_pos (by norm_num:(1:ℝ)<2)]
lemma Iw
  {j:ℕ} {r:ℝ} (hj:1≤ j) (hr:0≤ r):
  (((j+3:ℕ):ℝ)^A7)*
    log (dy j:ℝ)^(-r)*
    A4 j^(5/2:ℝ)≤
   BU r*
    (((j+1:ℕ):ℝ)^
     (A7-r))*
    log (((j+1:ℕ):ℝ))^(5:ℝ):=by
 have hG:(0:ℝ)<(j:ℝ):=by exact_mod_cast hj
 have hE:(0:ℝ)<((j+1:ℕ):ℝ):=by positivity
 have hI:0<log (2:ℝ):=log_pos (by norm_num)
 have hA:0≤ A7:=by
  unfold A7
  positivity [E8]
 have hD:j+3≤ 3*(j+1):=by omega
 have hB:
   (((j+3:ℕ):ℝ)^A7)≤
    (3:ℝ)^A7*
     (((j+1:ℕ):ℝ)^
      A7):=by
  have hM:=
   Real.rpow_le_rpow
    (x:=((j+3:ℕ):ℝ))
    (y:=(3:ℝ)*((j+1:ℕ):ℝ))
    (z:=A7)
    (by positivity)
    (by exact_mod_cast hD)
    hA
  rw [Real.mul_rpow (by norm_num) hE.le] at hM
  exact hM
 have hN:
   (((j+1:ℕ):ℝ)/(j:ℝ))≤ 2:=by
  apply (div_le_iff₀ hG).2
  exact_mod_cast (show j+1≤ 2*j by omega)
 have hF:
   (j:ℝ)^(-r)≤
    (2:ℝ)^r*
     (((j+1:ℕ):ℝ)^(-r)):=
  Cl hE hG
   (by norm_num) hr hN
 have hH:
   log (dy j:ℝ)^(-r)≤
    ((2:ℝ)^r*
     (((j+1:ℕ):ℝ)^(-r)))*
    log (2:ℝ)^(-r):=by
  rw [DP,
   Real.mul_rpow hG.le hI.le]
  exact mul_le_mul_of_nonneg_right hF
   (Real.rpow_nonneg hI.le _)
 have hJ:=
  Gl
   (j:=j) (r:=(5/2:ℝ)) hj (by norm_num)
 have hK:
   A4 j^(5/2:ℝ)≤
    Bp^(5/2:ℝ)*
     log (((j+1:ℕ):ℝ))^(5:ℝ):=by
  convert hJ using 1<;>norm_num
 have hC:
   0≤ (3:ℝ)^A7*
    (((j+1:ℕ):ℝ)^
     A7):=
  mul_nonneg (Real.rpow_nonneg (by norm_num) _)
   (Real.rpow_nonneg hE.le _)
 have hO:
   0≤ ((2:ℝ)^r*
     (((j+1:ℕ):ℝ)^(-r)))*
    log (2:ℝ)^(-r):=
  mul_nonneg
   (mul_nonneg
    (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_nonneg hE.le _))
   (Real.rpow_nonneg hI.le _)
 have hL:
   0≤ A4 j^(5/2:ℝ):=
  Real.rpow_nonneg
   (zero_le_one.trans (Br j)) _
 calc
  (((j+3:ℕ):ℝ)^A7)*
     log (dy j:ℝ)^(-r)*
     A4 j^(5/2:ℝ)
    ≤
   ((3:ℝ)^A7*
     (((j+1:ℕ):ℝ)^
      A7))*
    (((2:ℝ)^r*
      (((j+1:ℕ):ℝ)^(-r)))*
     log (2:ℝ)^(-r))*
    (Bp^(5/2:ℝ)*
     log (((j+1:ℕ):ℝ))^(5:ℝ)):=by
   calc
    (((j+3:ℕ):ℝ)^
       A7)*
      log (dy j:ℝ)^(-r)*
      A4 j^(5/2:ℝ)
      ≤
     ((3:ℝ)^A7*
       (((j+1:ℕ):ℝ)^
        A7))*
      log (dy j:ℝ)^(-r)*
      A4 j^(5/2:ℝ):=
     mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB
       (Real.rpow_nonneg (by positivity) _))
      hL
    _≤
     ((3:ℝ)^A7*
       (((j+1:ℕ):ℝ)^
        A7))*
      (((2:ℝ)^r*
        (((j+1:ℕ):ℝ)^(-r)))*
       log (2:ℝ)^(-r))*
      A4 j^(5/2:ℝ):=
     mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hH hC)
      hL
    _≤ _:=
     mul_le_mul_of_nonneg_left hK
      (mul_nonneg hC hO)
  _=
   BU r*
    (((j+1:ℕ):ℝ)^
     (A7-r))*
    log (((j+1:ℕ):ℝ))^(5:ℝ):=by
   unfold BU
   rw [show
     A7-r=
      A7+(-r) by ring,
    Real.rpow_add hE]
   ring
def BX:ℝ:=
 (Bx-1)/2
def Eu:ℝ:=
 BX-Bx
lemma Ix:
  0<Eu:=by
 unfold Eu
  BX
 linarith [G0]
lemma Iy:
  BX< -1:=by
 unfold BX
 linarith [G0]
lemma Pg
  {L j:ℕ}
  (hL:3≤ L) (hj:1≤ j)
  (hK:L≤ 8*dy j)
  (hJ:
   log (((j+1:ℕ):ℝ))^(5:ℝ)≤
    (((j+1:ℕ):ℝ)^
     Eu)):
  (((j+3:ℕ):ℝ)^A7)*
    log (dy j:ℝ)^(-(5/2:ℝ))*
    A4 j^(5/2:ℝ)≤
   BU (5/2:ℝ)*
    (3*log (2:ℝ))^
     (-BX)*
    log (L:ℝ)^BX:=by
 have hO:=
  Iw
   (j:=j) (r:=(5/2:ℝ)) hj (by norm_num)
 have hE:0<(((j+1:ℕ):ℝ)):=by positivity
 have hM:Bx<0:=
  G0.trans (by norm_num)
 have hT:=Ix
 have hD:
   (((j+1:ℕ):ℝ)^Bx)*
     (((j+1:ℕ):ℝ)^
      Eu)=
    (((j+1:ℕ):ℝ)^
     BX):=by
  rw [←Real.rpow_add hE]
  unfold Eu
  ring_nf
 have hI:0<log (2:ℝ):=log_pos (by norm_num)
 have hF:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hP:
   8*dy j=2^(j+3):=by
  simp [dy,pow_add]
  ring
 have hH:
   log (8*(dy j:ℝ))=
    (((j+3:ℕ):ℝ))*log 2:=by
  have hQ:
    (8:ℝ)*(dy j:ℝ)=
     ((2^(j+3):ℕ):ℝ):=by
   exact_mod_cast hP
  rw [hQ]
  simp [Real.log_pow]
 have hG:
   log (L:ℝ)≤
    (((j+3:ℕ):ℝ))*log 2:=by
  rw [←hH]
  exact Real.strictMonoOn_log.monotoneOn
   (by simpa only [Set.mem_Ioi] using (show (0:ℝ)<L by positivity))
   (by
    simpa only [Set.mem_Ioi] using
     (mul_pos (by norm_num:(0:ℝ)<8)
      (by exact_mod_cast CP j)))
   (by exact_mod_cast hK)
 have hS:
   (((j+3:ℕ):ℝ))≤
    3*(((j+1:ℕ):ℝ)):=by
  exact_mod_cast (show j+3≤ 3*(j+1) by omega)
 have hB:
   log (L:ℝ)/(3*log (2:ℝ))≤
    (((j+1:ℕ):ℝ)):=by
  apply (div_le_iff₀ (mul_pos (by norm_num) hI)).2
  calc
   log (L:ℝ)≤
     (((j+3:ℕ):ℝ))*log 2:=hG
   _≤
     (3*(((j+1:ℕ):ℝ)))*log 2:=
    mul_le_mul_of_nonneg_right hS hI.le
   _=(((j+1:ℕ):ℝ))*
     (3*log (2:ℝ)):=by ring
 have hC:
   0<log (L:ℝ)/(3*log (2:ℝ)):=by positivity
 have hN:
   (((j+1:ℕ):ℝ)^
     BX)≤
    (log (L:ℝ)/(3*log (2:ℝ)))^
     BX:=
  Real.rpow_le_rpow_of_nonpos hC hB
   (by
    linarith [Iy])
 have hR:
   (log (L:ℝ)/(3*log (2:ℝ)))^
     BX=
    (3*log (2:ℝ))^
      (-BX)*
     log (L:ℝ)^
      BX:=by
  rw [Real.div_rpow hF.le
   (mul_pos (by norm_num) hI).le,
   Real.rpow_neg (mul_pos (by norm_num) hI).le]
  ring
 have hA:
   0≤ BU (5/2:ℝ):=
  (Et _).le
 calc
  (((j+3:ℕ):ℝ)^A7)*
     log (dy j:ℝ)^(-(5/2:ℝ))*
     A4 j^(5/2:ℝ)
    ≤
   BU (5/2:ℝ)*
    (((j+1:ℕ):ℝ)^Bx)*
    log (((j+1:ℕ):ℝ))^(5:ℝ):=by
   simpa [Bx] using hO
  _≤
   BU (5/2:ℝ)*
    ((((j+1:ℕ):ℝ)^Bx)*
     (((j+1:ℕ):ℝ)^
      Eu)):=by
   simpa only [mul_assoc] using
    (mul_le_mul_of_nonneg_left
     (mul_le_mul_of_nonneg_left hJ
      (Real.rpow_nonneg hE.le
       Bx)) hA)
  _=
   BU (5/2:ℝ)*
    (((j+1:ℕ):ℝ)^
     BX):=by rw [hD]
  _≤
   BU (5/2:ℝ)*
    (log (L:ℝ)/(3*log (2:ℝ)))^
     BX:=
   mul_le_mul_of_nonneg_left hN hA
  _=
   BU (5/2:ℝ)*
    (3*log (2:ℝ))^
     (-BX)*
    log (L:ℝ)^BX:=by
   rw [hR]
   ring
lemma Ph
  {L N J M:ℕ} {K:ℝ} (hL:3≤ L):
  (∑j∈CU L J M,
   Af
    L N A8 K j)≤
   DW K*(N:ℝ)*
    (∑j∈CU L J M,
     (((j+3:ℕ):ℝ)^
       A7)*
      log (dy j:ℝ)^(-(5/2:ℝ))*
      A4 j^(5/2:ℝ)):=by
 rw [mul_sum]
 apply sum_le_sum
 intro j hj
 rw [CU,mem_filter] at hj
 simpa [mul_assoc] using
  (Pd
   (N:=N) (K:=K) hL hj.2.1 hj.2.2.1 hj.2.2.2)
def Ev (K:ℝ):ℝ:=
 3*DW K*
  BU (5/2:ℝ)*
  (3*log (2:ℝ))^
   (-BX)
lemma Pj (K:ℝ):
  0<Ev K:=by
 unfold Ev
 exact mul_pos
  (mul_pos
   (mul_pos (by norm_num)
    (Iv K))
   (Et _))
  (Real.rpow_pos_of_pos
   (mul_pos (by norm_num)
    (Real.log_pos (by norm_num:(1:ℝ)<2))) _)
lemma Pk
  (K:ℝ):
  ∀ᶠ L:ℕ in atTop,
   ∀ N J M:ℕ,
    (∑j∈CU L J M,
     Af
      L N A8 K j)≤
     (N:ℝ)*E3.rho L/64:=by
 have hE:=
  FI
   (5:ℝ) Ix
 rcases (eventually_atTop.1 hE) with ⟨J₀,hC⟩
 let JT:ℕ:=max J₀ 1
 have hη:
   1< -BX:=by
  linarith [Iy]
 have hG:=
  Es
   (C:=Ev K)
   (D:=64)
   (η:=-BX)
   (m:=0)
   (Pj K).le
   (by norm_num)
   hη
 have hH:
   ∀ᶠ L:ℕ in atTop,
    Ev K*
      log (L:ℝ)^
       BX≤
     E3.rho L/64:=by
  filter_upwards [hG,eventually_ge_atTop 3] with L hL hD
  have hR:
    log (log (L:ℝ))^(0:ℝ)=1:=by
   rw [Real.rpow_zero]
  simpa [hR] using hL
 have hJ:
   ∀ᶠ L:ℕ in atTop,8*dy JT<L:=
  eventually_gt_atTop (8*dy JT)
 filter_upwards
  [hH,hJ,eventually_ge_atTop 3] with
   L hF hM hL
 intro N J M
 let s:=CU L J M
 let B:ℝ:=
  BU (5/2:ℝ)*
   (3*log (2:ℝ))^
    (-BX)*
   log (L:ℝ)^BX
 have hA:0≤ B:=by
  dsimp [B]
  exact mul_nonneg
   (mul_nonneg
    (Et _).le
    (Real.rpow_nonneg
     (mul_nonneg (by norm_num)
      (Real.log_pos (by norm_num:(1:ℝ)<2)).le) _))
   (Real.rpow_nonneg
    (Real.log_pos
     (by exact_mod_cast (show 1<L by omega))).le _)
 have hU:
   ∀ j∈s,
    (((j+3:ℕ):ℝ)^
      A7)*
     log (dy j:ℝ)^(-(5/2:ℝ))*
     A4 j^(5/2:ℝ)≤ B:=by
  intro j hj
  have hN:=hj
  dsimp [s] at hN
  rw [CU,mem_filter] at hN
  have hB:JT<j:=by
   by_contra hT
   have hP:j≤ JT:=Nat.le_of_not_gt hT
   have hS:=Dl hP
   have:L≤ 8*dy JT:=
    hN.2.2.2.trans (Nat.mul_le_mul_left 8 hS)
   omega
  have hO:1≤ j:=by
   have:1≤ JT:=le_max_right J₀ 1
   omega
  have hQ:J₀≤ j:=by
   have:J₀≤ JT:=le_max_left J₀ 1
   omega
  exact Pg
   hL hO hN.2.2.2 (hC j hQ)
 have hX:
   (∑j∈s,
    (((j+3:ℕ):ℝ)^
      A7)*
     log (dy j:ℝ)^(-(5/2:ℝ))*
     A4 j^(5/2:ℝ))≤
    s.card • B:=
  Finset.sum_le_card_nsmul s _ B hU
 have hI:s.card≤ 3:=by
  dsimp [s]
  exact Pf L J M
 have hW:
   (∑j∈s,
    (((j+3:ℕ):ℝ)^
      A7)*
     log (dy j:ℝ)^(-(5/2:ℝ))*
     A4 j^(5/2:ℝ))≤
    3*B:=by
  calc
   _≤ s.card • B:=hX
   _=(s.card:ℝ)*B:=by simp
   _≤ 3*B:=
    mul_le_mul_of_nonneg_right
     (by exact_mod_cast hI) hA
 have hV:=
  Ph
   (L:=L) (N:=N) (J:=J) (M:=M)
   (K:=K) hL
 have hK:
   0≤ DW K*(N:ℝ):=
  mul_nonneg (Iv K).le
   (Nat.cast_nonneg N)
 calc
  (∑j∈CU L J M,
    Af
     L N A8 K j)
    ≤ DW K*(N:ℝ)*
     (∑j∈CU L J M,
      (((j+3:ℕ):ℝ)^
        A7)*
       log (dy j:ℝ)^(-(5/2:ℝ))*
       A4 j^(5/2:ℝ)):=hV
  _≤ DW K*(N:ℝ)*
     (3*B):=
   mul_le_mul_of_nonneg_left hW hK
  _=(N:ℝ)*
     (Ev K*
      log (L:ℝ)^
       BX):=by
   unfold Ev
   dsimp [B]
   ring
  _≤ (N:ℝ)*
     (E3.rho L/64):=
   mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg N)
  _=(N:ℝ)*E3.rho L/64:=by ring
def Cu (K:ℝ):ℝ:=
 16*AN K*AX
lemma Iz (K:ℝ):
  0<Cu K:=by
 unfold Cu AN
 positivity [Di]
lemma Pl
  {L N j:ℕ} {K:ℝ}
  (hL:3≤ L)
  (hE:32*A6 j≤ j)
  (hI:L≤ 8*dy j):
  Af
    L N A8 K j≤
   Cu K*(N:ℝ)*
    (((j+3:ℕ):ℝ)^A7)*
    log (dy j:ℝ)^(-(7/4:ℝ))*
    log (L:ℝ)^(-(3/4:ℝ))*
    A4 j^(5/2:ℝ):=by
 let X:ℕ:=dy j
 let Y:ℕ:=2*N/X^2
 have hB:=
  Gk
   (N:=N) (K:=K) hL hE hI
 have hK:=Gj L X Y
 have hA:2≤ X:=by
  dsimp [X]
  exact
   (EM hE).trans
    (E1 j)
 have hH:0<log (X:ℝ):=by
  apply log_pos
  exact_mod_cast (show 1<X by omega)
 have hG:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hC:
   0≤ AN K*
    (((j+3:ℕ):ℝ)^A7):=by
  exact mul_nonneg
   (by unfold AN;exact (exp_pos _).le)
   (Real.rpow_nonneg (by positivity) _)
 have hM:
   0≤ AX*
     log (X:ℝ)^(-(7/4:ℝ))*
     log (L:ℝ)^(-(3/4:ℝ))*
     A4 j^(5/2:ℝ):=by
  exact mul_nonneg
   (mul_nonneg
    (mul_nonneg Di.le
     (Real.rpow_nonneg hH.le _))
    (Real.rpow_nonneg hG.le _))
   (Real.rpow_nonneg
    (zero_le_one.trans (Br j)) _)
 have hJ:
   0≤
    (AN K*
     (((j+3:ℕ):ℝ)^A7))*
    (8*(X:ℝ)^2*
     (AX*
      log (X:ℝ)^(-(7/4:ℝ))*
      log (L:ℝ)^(-(3/4:ℝ))*
      A4 j^(5/2:ℝ))):=
  mul_nonneg hC
   (mul_nonneg (by positivity) hM)
 have hF:
   Af
     L N A8 K j≤
    (AN K*
     (((j+3:ℕ):ℝ)^A7))*
    (8*(X:ℝ)^2*
     (AX*
      log (X:ℝ)^(-(7/4:ℝ))*
      log (L:ℝ)^(-(3/4:ℝ))*
      A4 j^(5/2:ℝ)))*
    (Y:ℝ):=
  hB.trans (mul_le_mul_of_nonneg_left hK hJ)
 have hO:X^2*Y≤ 2*N:=by
  dsimp [X,Y]
  exact FG N j
 have hN:
   (X:ℝ)^2*(Y:ℝ)≤ 2*(N:ℝ):=by
  exact_mod_cast hO
 calc
  Af
    L N A8 K j≤
   (AN K*
    (((j+3:ℕ):ℝ)^A7))*
   (8*(X:ℝ)^2*
    (AX*
     log (X:ℝ)^(-(7/4:ℝ))*
     log (L:ℝ)^(-(3/4:ℝ))*
     A4 j^(5/2:ℝ)))*
   (Y:ℝ):=hF
  _=
   (8*AN K*
    (((j+3:ℕ):ℝ)^A7)*
    AX*
    log (X:ℝ)^(-(7/4:ℝ))*
    log (L:ℝ)^(-(3/4:ℝ))*
    A4 j^(5/2:ℝ))*
    ((X:ℝ)^2*(Y:ℝ)):=by ring
  _≤
   (8*AN K*
    (((j+3:ℕ):ℝ)^A7)*
    AX*
    log (X:ℝ)^(-(7/4:ℝ))*
    log (L:ℝ)^(-(3/4:ℝ))*
    A4 j^(5/2:ℝ))*
    (2*(N:ℝ)):=by
   apply mul_le_mul_of_nonneg_left hN
   have hD:
     0≤ 8*
      (AN K*
       (((j+3:ℕ):ℝ)^
        A7))*
      (AX*
       log (X:ℝ)^(-(7/4:ℝ))*
       log (L:ℝ)^(-(3/4:ℝ))*
       A4 j^(5/2:ℝ)):=
    mul_nonneg (mul_nonneg (by norm_num) hC)
     hM
   simpa only [mul_assoc,mul_left_comm,mul_comm] using hD
  _=
   Cu K*(N:ℝ)*
    (((j+3:ℕ):ℝ)^A7)*
    log (dy j:ℝ)^(-(7/4:ℝ))*
    log (L:ℝ)^(-(3/4:ℝ))*
    A4 j^(5/2:ℝ):=by
   unfold Cu
   dsimp [X]
   ring
def C5
  (L N J M:ℕ):Finset ℕ:=
 (Ico J M).filter fun j↦
  32*A6 j≤ j∧
   L≤ dy j∧
   0<2*N/dy j^2∧
   2*N/dy j^2<L
lemma Pm
  {L N J M:ℕ} {K:ℝ} (hL:3≤ L):
  (∑j∈C5 L N J M,
   Af
    L N A8 K j)≤
   Cu K*(N:ℝ)*
    log (L:ℝ)^(-(3/4:ℝ))*
    (∑j∈C5 L N J M,
     (((j+3:ℕ):ℝ)^
       A7)*
      log (dy j:ℝ)^(-(7/4:ℝ))*
      A4 j^(5/2:ℝ)):=by
 rw [mul_sum]
 apply sum_le_sum
 intro j hj
 rw [C5,mem_filter] at hj
 have hA:L≤ 8*dy j:=
  hj.2.2.1.trans (by omega)
 have hB:=
  Pl
   (N:=N) (K:=K) hL hj.2.1 hA
 calc
  Af
    L N A8 K j≤
   Cu K*(N:ℝ)*
    (((j+3:ℕ):ℝ)^A7)*
    log (dy j:ℝ)^(-(7/4:ℝ))*
    log (L:ℝ)^(-(3/4:ℝ))*
    A4 j^(5/2:ℝ):=hB
  _=
   Cu K*(N:ℝ)*
    log (L:ℝ)^(-(3/4:ℝ))*
    ((((j+3:ℕ):ℝ)^
      A7)*
     log (dy j:ℝ)^(-(7/4:ℝ))*
     A4 j^(5/2:ℝ)):=by ring
lemma Pn
  {L N i J:ℕ}
  (hA:i≤ J)
  (hN:L*dy J^2≤ N):
  L≤ 2*N/dy i^2:=by
 have hC:dy i≤ dy J:=
  Dl hA
 have hD:dy i^2≤ dy J^2:=
  Nat.pow_le_pow_left hC 2
 have hB:
   L*dy i^2≤ 2*N:=by
  calc
   L*dy i^2≤
     L*dy J^2:=
    Nat.mul_le_mul_left L hD
   _≤ N:=hN
   _≤ 2*N:=by omega
 exact
  (Nat.le_div_iff_mul_le
   (Nat.pow_pos (CP i))).2 hB
lemma J0
  {L N i J:ℕ}
  (hC:2*N/dy i^2<L)
  (hN:L*dy J^2≤ N):
  J< i:=by
 by_contra hB
 have hA:i≤ J:=Nat.le_of_not_gt hB
 exact (Nat.not_le_of_gt hC)
  (Pn hA hN)
lemma J1
  {N i j:ℕ}
  (hE:i<j)
  (hi:0<2*N/dy i^2):
  2*N/dy j^2<
   2*N/dy i^2:=by
 have hH:i+1≤ j:=by omega
 have hG:
   2*dy i≤ dy j:=by
  have hF:=Dl hH
  simpa [dy,pow_succ,mul_comm,mul_left_comm,
   mul_assoc] using hF
 have hA:
   4*dy i^2≤ dy j^2:=by
  calc
   4*dy i^2=
     (2*dy i)^2:=by ring
   _≤ dy j^2:=Nat.pow_le_pow_left hG 2
 have hB:0<4*dy i^2:=
  Nat.mul_pos (by norm_num) (Nat.pow_pos (CP i))
 have hD:
   2*N/dy j^2≤
    2*N/(4*dy i^2):=
  Nat.div_le_div_left hA hB
 have hC:
   2*N/(4*dy i^2)=
    (2*N/dy i^2)/4:=by
  rw [Nat.div_div_eq_div_mul]
  congr 1
  ring
 calc
  2*N/dy j^2≤
    2*N/(4*dy i^2):=hD
  _=(2*N/dy i^2)/4:=hC
  _<2*N/dy i^2:=
   Nat.div_lt_self hi (by norm_num)
lemma Po
  (L N J M:ℕ):
  (C5 L N J M).card≤ L:=by
 let s:=C5 L N J M
 let f:ℕ→ℕ:=fun j↦2*N/dy j^2
 have hF:Set.InjOn f s:=by
  intro i hi j hj hA
  by_contra hD
  rcases lt_or_gt_of_ne hD with hE | hI
  ·have hB:0<f i:=by
    have hC:i∈s:=hi
    dsimp [s] at hC
    rw [C5,mem_filter] at hC
    exact hC.2.2.2.1
   have hJ:=
    J1 hE hB
   exact (Nat.ne_of_lt hJ) hA.symm
  ·have hG:0<f j:=by
    have hH:j∈s:=hj
    dsimp [s] at hH
    rw [C5,mem_filter] at hH
    exact hH.2.2.2.1
   have hJ:=
    J1 hI hG
   exact (Nat.ne_of_lt hJ) hA
 have hK:s.image f⊆Ico 1 L:=by
  intro y hy
  rw [mem_image] at hy
  rcases hy with ⟨j,hj,rfl⟩
  dsimp [s] at hj
  rw [C5,mem_filter] at hj
  exact mem_Ico.mpr ⟨hj.2.2.2.1,hj.2.2.2.2⟩
 calc
  s.card=(s.image f).card:=
   (Finset.card_image_of_injOn hF).symm
  _≤ (Ico 1 L).card:=Finset.card_le_card hK
  _≤ L:=by simp
def ER:ℝ:=
 A7-7/4
lemma Pp:
  ER<0:=by
 unfold ER
 linarith [Fw]
lemma Pq:
  Tendsto
   (fun j:ℕ↦
    (((j+1:ℕ):ℝ)^
     ER)*
    log (((j+1:ℕ):ℝ))^(5:ℝ))
   atTop (𝓝 0):=by
 have hη:0< -ER:=by
  linarith [Pp]
 have ht:=
  Il hη (5:ℝ)
 have hA:
   Tendsto (fun j:ℕ↦(((j+1:ℕ):ℝ)))
    atTop atTop:=
  tendsto_natCast_atTop_atTop.comp
   (tendsto_add_atTop_nat 1)
 refine (ht.comp hA).congr' ?_
 filter_upwards with j
 norm_num
lemma Pr
  (L:ℕ) (K:ℝ) (hL:3≤ L)
  {ε:ℝ} (hε:0<ε):
  ∀ᶠ N:ℕ in atTop,
   ∀ J M:ℕ,
    (∑j∈C5 L N J M,
     Af
      L N A8 K j)≤
     ε*(N:ℝ):=by
 let C:ℝ:=
  Cu K*
   log (L:ℝ)^(-(3/4:ℝ))*
   (L:ℝ)*
   BU (7/4:ℝ)
 have hI:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hC:0<C:=by
  dsimp [C]
  exact mul_pos
   (mul_pos
    (mul_pos (Iz K)
     (Real.rpow_pos_of_pos hI _))
    (by exact_mod_cast (show 0<L by omega)))
   (Et _)
 have hO:
   ∀ᶠ j:ℕ in atTop,
    (((j+1:ℕ):ℝ)^
      ER)*
     log (((j+1:ℕ):ℝ))^(5:ℝ)<
      ε/C:=
  (tendsto_order.1 Pq).2
   (ε/C) (div_pos hε hC)
 rcases (eventually_atTop.1 hO) with ⟨J₀,hA⟩
 filter_upwards
  [eventually_ge_atTop (L*dy J₀^2)] with N hN
 intro J M
 let s:=C5 L N J M
 let g:ℕ→ℝ:=fun j↦
  (((j+1:ℕ):ℝ)^
   ER)*
   log (((j+1:ℕ):ℝ))^(5:ℝ)
 have hE:
   ∀ j∈s,
    (((j+3:ℕ):ℝ)^
      A7)*
     log (dy j:ℝ)^(-(7/4:ℝ))*
     A4 j^(5/2:ℝ)≤
    BU (7/4:ℝ)*
     g j:=by
  intro j hj
  have hF:=hj
  dsimp [s] at hF
  rw [C5,mem_filter] at hF
  have hH:
    J₀<j:=
   J0
    hF.2.2.2.2 hN
  have hG:1≤ j:=by omega
  simpa only [g,ER,mul_assoc] using
   (Iw
    (j:=j) (r:=(7/4:ℝ)) hG (by norm_num))
 have hD:
   ∀ j∈s,g j≤ ε/C:=by
  intro j hj
  have hF:=hj
  dsimp [s] at hF
  rw [C5,mem_filter] at hF
  have hH:
    J₀<j:=
   J0
    hF.2.2.2.2 hN
  exact (hA j hH.le).le
 have hK:
   ∀ j∈s,
    (((j+3:ℕ):ℝ)^
      A7)*
     log (dy j:ℝ)^(-(7/4:ℝ))*
     A4 j^(5/2:ℝ)≤
    BU (7/4:ℝ)*
     (ε/C):=by
  intro j hj
  exact (hE j hj).trans
   (mul_le_mul_of_nonneg_left (hD j hj)
    (Et _).le)
 have hQ:=
  Finset.sum_le_card_nsmul s _
   (BU (7/4:ℝ)*
    (ε/C)) hK
 have hB:s.card≤ L:=by
  dsimp [s]
  exact Po L N J M
 have hR:
   0≤ BU (7/4:ℝ)*
    (ε/C):=
  mul_nonneg
   (Et _).le
   (div_nonneg hε.le hC.le)
 have hP:
   (∑j∈s,
    (((j+3:ℕ):ℝ)^
      A7)*
     log (dy j:ℝ)^(-(7/4:ℝ))*
     A4 j^(5/2:ℝ))≤
    (L:ℝ)*
     (BU (7/4:ℝ)*
      (ε/C)):=by
  calc
   _≤ s.card •
     (BU (7/4:ℝ)*
      (ε/C)):=hQ
   _=(s.card:ℝ)*
     (BU (7/4:ℝ)*
      (ε/C)):=by simp
   _≤ (L:ℝ)*
     (BU (7/4:ℝ)*
      (ε/C)):=
    mul_le_mul_of_nonneg_right
     (by exact_mod_cast hB) hR
 have hM:=
  Pm
   (L:=L) (N:=N) (J:=J) (M:=M)
   (K:=K) hL
 have hJ:
   0≤ Cu K*(N:ℝ)*
    log (L:ℝ)^(-(3/4:ℝ)):=by
  exact mul_nonneg
   (mul_nonneg (Iz K).le
    (Nat.cast_nonneg N))
   (Real.rpow_nonneg hI.le _)
 calc
  (∑j∈C5 L N J M,
    Af
     L N A8 K j)
    ≤ Cu K*(N:ℝ)*
     log (L:ℝ)^(-(3/4:ℝ))*
     (∑j∈C5 L N J M,
      (((j+3:ℕ):ℝ)^
        A7)*
       log (dy j:ℝ)^(-(7/4:ℝ))*
       A4 j^(5/2:ℝ)):=hM
  _≤ Cu K*(N:ℝ)*
     log (L:ℝ)^(-(3/4:ℝ))*
     ((L:ℝ)*
      (BU (7/4:ℝ)*
       (ε/C))):=
   mul_le_mul_of_nonneg_left hP hJ
  _=(N:ℝ)*C*(ε/C):=by
   dsimp [C]
   ring
  _=ε*(N:ℝ):=by
   field_simp [hC.ne']
end
end E3.A3

-- SourceSupportedReduction
namespace E3.A3
open Filter Finset
section
def D8
  (L N:ℕ) (K:ℝ) (j:ℕ):ℝ:=
 if L≤ 8*dy j then
  Af
   L N A8 K j
 else 0
lemma Ps:
  ∀ᶠ j:ℕ in atTop,
   ∀ L:ℕ,∀ K:ℝ,3≤ L→∀ N:ℕ,
    Bo
      L N A8 K j≤
     D8 L N K j+
      Bw N K j:=by
 filter_upwards
  [P4]
   with j hj
 intro L K hL N
 by_cases hB:L≤ 8*dy j
 ·simpa [D8,hB] using
   hj L K hL N
 ·have hA:8*dy j<L:=by omega
  rw [Bo,if_pos hA,
   D8,if_neg hB]
  unfold Bw AN
  positivity
end
end E3.A3

-- PowerTail
namespace E3.A3
open Finset Real Set
section
def CV (r:ℝ):ℝ:=(-(r+1))⁻¹
lemma Gp
  {r:ℝ} (hr:r< -1):
  0<CV r:=by
 unfold CV
 exact inv_pos.mpr (by linarith)
lemma J2
  {r:ℝ} (hr:r< -1)
  {J M:ℕ} (hJ:1≤ J):
  (∑j∈Ico J M,(((j+1:ℕ):ℝ)^r))≤
   CV r*(J:ℝ)^(r+1):=by
 let f:ℝ→ℝ:=fun x↦x^r
 have hE:r≤ 0:=by linarith
 have hA:(0:ℝ)<J:=by exact_mod_cast (show 0<J by omega)
 have hB:
   AntitoneOn f (Icc (J:ℝ) (M:ℝ)):=by
  exact
   (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos hE).mono
    (by
     intro x hx
     exact hA.trans_le hx.1)
 have hC:=
  hB.sum_Ico_le_integral
   (integrableOn_Ioi_rpow_of_lt hr hA)
   (by
    intro x hx
    exact Real.rpow_nonneg
     (hA.le.trans (mem_Ioi.mp hx).le) _)
 rw [integral_Ioi_rpow_of_lt hr hA] at hC
 calc
  (∑j∈Ico J M,(((j+1:ℕ):ℝ)^r))
    ≤ -(J:ℝ)^(r+1)/(r+1):=by
     simpa [f] using hC
  _=CV r*(J:ℝ)^(r+1):=by
   unfold CV
   have hD:r+1≠0:=by linarith
   field_simp
end
end E3.A3

-- SourceErrorCoupling
namespace E3.A3
open Filter Finset Real Topology
section
def Ak (J:ℕ):ℕ:=
 8*dy J+1
lemma Pt (J:ℕ):
  8*dy J<Ak J:=by
 unfold Ak
 omega
lemma FK (J:ℕ):
  3≤ Ak J:=by
 have hA:=CP J
 unfold Ak
 omega
lemma Pu (J:ℕ):
  J≤ dy J:=by
 induction J with
 | zero=>
   simp [dy]
 | succ J ih=>
   rw [dy,pow_succ]
   have hA:1≤ 2^J:=
    Nat.one_le_pow J 2 (by norm_num)
   have ih':J≤ 2^J:=by
    simpa [dy] using ih
   omega
lemma Gq:
  Tendsto Ak atTop atTop:=by
 refine tendsto_atTop.2 ?_
 intro b
 filter_upwards [eventually_ge_atTop b] with J hJ
 have hB:=CP J
 have hA:=Pu J
 unfold Ak
 omega
lemma Pv
  (j:ℕ):
  (((j+3:ℕ):ℝ)^2)/
    (((j+1:ℕ):ℝ)^8)≤
   9*(((j+1:ℕ):ℝ)^(-6:ℝ)):=by
 have hx:(0:ℝ)<((j+1:ℕ):ℝ):=by positivity
 have hB:
   (((j+3:ℕ):ℝ)^2)≤
    9*(((j+1:ℕ):ℝ)^2):=by
  have hA:
    ((j+3:ℕ):ℝ)≤
     3*((j+1:ℕ):ℝ):=by
   push_cast
   nlinarith
  nlinarith [sq_nonneg
   (((j+3:ℕ):ℝ) -
    3*((j+1:ℕ):ℝ))]
 calc
  (((j+3:ℕ):ℝ)^2)/
     (((j+1:ℕ):ℝ)^8)
    ≤
   (9*(((j+1:ℕ):ℝ)^2))/
    (((j+1:ℕ):ℝ)^8):=
   div_le_div_of_nonneg_right hB (by positivity)
  _=9*(((j+1:ℕ):ℝ)^(-6:ℝ)):=by
   rw [Real.rpow_neg hx.le]
   norm_num
   field_simp [hx.ne']
def Bc (K:ℝ):ℝ:=
 162*AN K*CV (-6)
lemma J3 (K:ℝ):
  0<Bc K:=by
 unfold Bc AN
 positivity [Gp (by norm_num:(-6:ℝ)< -1)]
lemma Pw
  {J M N:ℕ} {K:ℝ} (hJ:1≤ J):
  (∑j∈Ico J M,
   Bw N K j)≤
    Bc K*(N:ℝ)*
     (J:ℝ)^(-5:ℝ):=by
 have hB:
   (∑j∈Ico J M,
    (((j+3:ℕ):ℝ)^2)/
     (((j+1:ℕ):ℝ)^8))≤
    9*CV (-6)*
     (J:ℝ)^(-5:ℝ):=by
  calc
   (∑j∈Ico J M,
     (((j+3:ℕ):ℝ)^2)/
      (((j+1:ℕ):ℝ)^8))
     ≤
    ∑j∈Ico J M,
     9*(((j+1:ℕ):ℝ)^(-6:ℝ)):=by
      apply sum_le_sum
      intro j hj
      exact Pv j
   _=
    9*(∑j∈Ico J M,
     (((j+1:ℕ):ℝ)^(-6:ℝ))):=by
      rw [mul_sum]
   _≤
    9*(CV (-6)*
     (J:ℝ)^((-6:ℝ)+1)):=
    mul_le_mul_of_nonneg_left
     (J2
      (by norm_num:(-6:ℝ)< -1) hJ)
     (by norm_num)
   _=
    9*CV (-6)*
     (J:ℝ)^(-5:ℝ):=by
    norm_num
    ring
 have hA:
   0≤ 18*(N:ℝ)*AN K:=by
  unfold AN
  positivity
 calc
  (∑j∈Ico J M,
    Bw N K j)=
   (18*(N:ℝ)*AN K)*
    (∑j∈Ico J M,
     (((j+3:ℕ):ℝ)^2)/
      (((j+1:ℕ):ℝ)^8)):=by
   rw [mul_sum]
   apply sum_congr rfl
   intro j hj
   unfold Bw
   ring
  _≤
   (18*(N:ℝ)*AN K)*
    (9*CV (-6)*
     (J:ℝ)^(-5:ℝ)):=
   mul_le_mul_of_nonneg_left hB hA
  _=
   Bc K*(N:ℝ)*
    (J:ℝ)^(-5:ℝ):=by
   unfold Bc
   ring
lemma Px
  (J:ℕ):
  log (Ak J:ℝ)≤
   ((J+4:ℕ):ℝ)*log 2:=by
 have hE:
   Ak J≤ 16*dy J:=by
  unfold Ak
  have hC:=CP J
  omega
 have hA:
   (0:ℝ)<Ak J:=by
  exact_mod_cast
   (show 0<Ak J by
    have:=FK J
    omega)
 have hD:
   (0:ℝ)<16*dy J:=by
  exact_mod_cast
   (show 0<16*dy J by
    have:=CP J
    positivity)
 have hB:=
  Real.strictMonoOn_log.monotoneOn
   (by simpa only [Set.mem_Ioi] using hA)
   (by simpa only [Set.mem_Ioi] using hD)
   (by exact_mod_cast hE)
 calc
  log (Ak J:ℝ)
    ≤ log (16*(dy J:ℝ)):=by
     simpa only [Nat.cast_mul,Nat.cast_ofNat] using hB
  _=((J+4:ℕ):ℝ)*log 2:=by
   rw [show (16:ℝ)*(dy J:ℝ)=
     (2:ℝ)^(J+4) by
    simp [dy,pow_add,mul_comm]
    norm_num]
   simp [Real.log_pow]
lemma Py (K:ℝ):
  Tendsto
   (fun J:ℕ↦
    Bc K*
     (J:ℝ)^(-5:ℝ)*
     log (Ak J:ℝ))
   atTop (𝓝 0):=by
 have hC:
   Tendsto (fun J:ℕ↦(J:ℝ)) atTop atTop:=
  tendsto_natCast_atTop_atTop
 have hI:
   Tendsto (fun J:ℕ↦(J:ℝ)^(-4:ℝ))
    atTop (𝓝 0):=by
  have h:=
   (tendsto_rpow_neg_atTop (y:=(4:ℝ)) (by norm_num)).comp hC
  convert h using 1
  funext J
  congr 1
 have hG:
   ∀ᶠ J:ℕ in atTop,
    Bc K*
      (J:ℝ)^(-5:ℝ)*
      log (Ak J:ℝ)≤
     (5*log 2*Bc K)*
      (J:ℝ)^(-4:ℝ):=by
  filter_upwards [eventually_ge_atTop 1] with J hJ
  have hB:(0:ℝ)<J:=by exact_mod_cast hJ
  have hE:=Px J
  have hA:
    ((J+4:ℕ):ℝ)≤ 5*(J:ℝ):=by
   exact_mod_cast (show J+4≤ 5*J by omega)
  have hF:
    log (Ak J:ℝ)≤
     5*(J:ℝ)*log 2:=by
   exact hE.trans
    (mul_le_mul_of_nonneg_right hA
     (log_pos (by norm_num:(1:ℝ)<2)).le)
  have hD:
    0≤ Bc K*(J:ℝ)^(-5:ℝ):=
   mul_nonneg (J3 K).le
    (Real.rpow_nonneg hB.le _)
  have hH:
    (J:ℝ)^(-5:ℝ)*(J:ℝ)=
     (J:ℝ)^(-4:ℝ):=by
   calc
    (J:ℝ)^(-5:ℝ)*(J:ℝ)=
      (J:ℝ)^(-5:ℝ)*
       (J:ℝ)^(1:ℝ):=by
        rw [Real.rpow_one]
    _=(J:ℝ)^((-5:ℝ)+1):=by
     rw [Real.rpow_add hB]
    _=(J:ℝ)^(-4:ℝ):=by norm_num
  calc
   Bc K*
      (J:ℝ)^(-5:ℝ)*
      log (Ak J:ℝ)
     ≤
    Bc K*
      (J:ℝ)^(-5:ℝ)*
      (5*(J:ℝ)*log 2):=
    mul_le_mul_of_nonneg_left hF hD
   _=
    (5*log 2*Bc K)*
     (J:ℝ)^(-4:ℝ):=by
    rw [show
     Bc K*
        (J:ℝ)^(-5:ℝ)*
        (5*(J:ℝ)*log 2)=
       (5*log 2*Bc K)*
        ((J:ℝ)^(-5:ℝ)*(J:ℝ)) by ring,
     hH]
 apply squeeze_zero'
 ·filter_upwards [eventually_ge_atTop 1] with J hJ
  exact mul_nonneg
   (mul_nonneg (J3 K).le
    (Real.rpow_nonneg (by positivity) _))
   (log_nonneg
    (by
     exact_mod_cast
      (show 1≤ Ak J by
       unfold Ak
       omega)))
 ·exact hG
 ·simpa using
   (hI.const_mul
    (5*log 2*Bc K))
lemma Pz
  (K:ℝ):
  ∀ᶠ J:ℕ in atTop,∀ N M:ℕ,
   (∑j∈Ico J M,
    Bw N K j)≤
    (N:ℝ)*E3.rho
     (Ak J)/128:=by
 have hH:
   0<B2/128:=by
  positivity [Ds]
 have hG:
   ∀ᶠ J:ℕ in atTop,
    Bc K*
      (J:ℝ)^(-5:ℝ)*
      log (Ak J:ℝ)<
     B2/128:=
  (tendsto_order.1 (Py K)).2
   _ hH
 have hE:
   ∀ᶠ J:ℕ in atTop,
    Bc K*
      (J:ℝ)^(-5:ℝ)*
      log (Ak J:ℝ)≤
     B2/128:=by
  filter_upwards [hG] with J hJ
  exact hJ.le
 filter_upwards [hE,eventually_ge_atTop 1] with J hF hJ
 intro N M
 have hB:3≤ Ak J:=
  FK J
 have hC:
   0<log (Ak J:ℝ):=
  log_pos (by
   exact_mod_cast
    (show 1<Ak J by
     have:=FK J
     omega))
 have hA:
   Bc K*(J:ℝ)^(-5:ℝ)≤
    (B2/
     log (Ak J:ℝ))/128:=by
  apply (le_div_iff₀ (by norm_num:(0:ℝ)<128)).2
  apply (le_div_iff₀ hC).2
  calc
   Bc K*(J:ℝ)^(-5:ℝ)*
      128*log (Ak J:ℝ)=
     128*
      (Bc K*(J:ℝ)^(-5:ℝ)*
       log (Ak J:ℝ)):=by ring
   _≤ 128*(B2/128):=
    mul_le_mul_of_nonneg_left hF (by norm_num)
   _=B2:=by ring
 have hD:=
  EX hB
 calc
  (∑j∈Ico J M,
    Bw N K j)
    ≤
   Bc K*(N:ℝ)*
    (J:ℝ)^(-5:ℝ):=
   Pw hJ
  _=
   (N:ℝ)*
    (Bc K*
     (J:ℝ)^(-5:ℝ)):=by ring
  _≤
   (N:ℝ)*
    ((B2/
     log (Ak J:ℝ))/128):=
   mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg N)
  _≤
   (N:ℝ)*
    (E3.rho (Ak J)/128):=by
   exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hD (by norm_num))
    (Nat.cast_nonneg N)
  _=
   (N:ℝ)*
    E3.rho (Ak J)/128:=by
   ring
end
end E3.A3

-- FinalThresholds
namespace E3.A3
open Real
section
lemma Q0
  {ρ C:ℝ} (hρ:0<ρ) (hC:0≤ C):
  ∃ N₀:ℕ,∀ N≥ N₀,C≤ (N:ℝ)*ρ:=by
 obtain ⟨N₀,hA⟩:=exists_nat_ge (C/ρ)
 refine ⟨N₀,fun N hN↦?_⟩
 have hB:(N₀:ℝ)≤ (N:ℝ):=by exact_mod_cast hN
 have hD:C/ρ≤ (N:ℝ):=hA.trans hB
 exact (div_le_iff₀ hρ).mp hD
lemma Q1
  {L:ℕ} (hL:3≤ L) {D:ℝ} (hD:0<D):
  ∃ N₀:ℕ,∀ N≥ N₀,
   (1:ℝ)≤ (N:ℝ)*E3.rho L/D:=by
 have hB:0<E3.rho L/D:=
  div_pos (E3.roughDensity_pos hL) hD
 obtain ⟨N₀,hA⟩:=
  Q0 hB
   (by norm_num:(0:ℝ)≤ 1)
 refine ⟨N₀,fun N hN↦?_⟩
 simpa [div_eq_mul_inv,mul_assoc] using hA N hN
end
end E3.A3

-- SourceFinalSummation
namespace E3.A3
open Filter Finset Real
section
lemma J4
  (L N:ℕ) (K:ℝ) (j:ℕ):
  0≤ Af
   L N A8 K j:=by
 unfold Af BC
  Dm BD
 positivity
lemma Q2
  {L N j:ℕ} {K:ℝ}
  (hA:2*N/dy j^2=0):
  Af
   L N A8 K j=0:=by
 unfold Af BD
 rw [hA]
 simp
lemma Q3
  {L N J M:ℕ} {K:ℝ}
  (hL:3≤ L)
  (hI:∀ j≥ J,32*A6 j≤ j):
  (∑j∈Ico J M,
   D8 L N K j)=
   (∑j∈Cn L N J M,
    Af
     L N A8 K j)+
   (∑j∈CL L N J M,
    Af
     L N A8 K j)+
   (∑j∈CU L J M,
    Af
     L N A8 K j)+
   ∑j∈C5 L N J M,
    Af
     L N A8 K j:=by
 rw [Cn,CL,
  CU,C5]
 simp_rw [sum_filter]
 rw [←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
 apply sum_congr rfl
 intro j hj
 have hK:J≤ j:=(mem_Ico.mp hj).1
 have hM:32*A6 j≤ j:=hI j hK
 let X:ℕ:=dy j
 let Y:ℕ:=2*N/X^2
 by_cases hS:L≤ 8*X
 ·rw [D8,if_pos (by simpa [X] using hS)]
  by_cases hC:X<L
  ·have hN:¬L≤ X:=by omega
   simp [hM,X,Y,hC,hN,hS]
  ·have hA:L≤ X:=Nat.le_of_not_gt hC
   have hT:¬X<L:=by omega
   by_cases hE:Y=0
   ·have hO:¬L≤ Y:=by
     dsimp [Y] at hE ⊢
     omega
    have hR:¬0<Y:=by omega
    rw [Q2
     (K:=K) (by simpa [X,Y] using hE)]
    simp [hM,X,Y,hA,hT,hO,hR]
   ·have hH:0<Y:=Nat.pos_of_ne_zero hE
    by_cases hF:Y<L
    ·have hO:¬L≤ Y:=by omega
     have hP:¬X≤ Y:=by omega
     have hG:Y<X:=by omega
     simp [hM,X,Y,hA,hT,hH,hF,hO,
      hP,hG]
    ·have hB:L≤ Y:=Nat.le_of_not_gt hF
     by_cases hD:X≤ Y
     ·have hQ:¬Y<X:=by omega
      simp [hM,X,Y,hA,hB,hD,hQ,
       hT,hH,hF]
     ·have hG:Y<X:=Nat.lt_of_not_ge hD
      simp [hM,X,Y,hA,hB,hD,hG,
       hT,hH,hF]
 ·have hJ:8*X<L:=Nat.lt_of_not_ge hS
  have hN:¬L≤ X:=by
   omega
  have hU:¬(X<L∧L≤ 8*X):=by
   intro h
   exact hS h.2
  rw [D8,if_neg (by simpa [X] using hS)]
  simp [hM,X,Y,hN,hU]
lemma Q4
  {L N J₀ J M:ℕ} {K:ℝ}
  (hA:J₀≤ J):
  (∑j∈Cn L N J M,
   Af
    L N A8 K j)≤
   ∑j∈Cn L N J₀ M,
    Af
     L N A8 K j:=by
 apply sum_le_sum_of_subset_of_nonneg
 ·intro j hj
  rw [Cn,mem_filter] at hj ⊢
  exact ⟨mem_Ico.mpr
   ⟨hA.trans (mem_Ico.mp hj.1).1,(mem_Ico.mp hj.1).2⟩,
   hj.2⟩
 ·intro j hB hC
  exact J4 L N K j
lemma Q5
  {L N J₀ J M:ℕ} {K:ℝ}
  (hA:J₀≤ J):
  (∑j∈CL L N J M,
   Af
    L N A8 K j)≤
   ∑j∈CL L N J₀ M,
    Af
     L N A8 K j:=by
 apply sum_le_sum_of_subset_of_nonneg
 ·intro j hj
  rw [CL,mem_filter] at hj ⊢
  exact ⟨mem_Ico.mpr
   ⟨hA.trans (mem_Ico.mp hj.1).1,(mem_Ico.mp hj.1).2⟩,
   hj.2⟩
 ·intro j hB hC
  exact J4 L N K j
lemma eventually_exists_forall_card_rankBad_le_roughDensity
  (K:ℝ):
  ∀ᶠ J:ℕ in atTop,
   ∃ N₀:ℕ,∀ N≥ N₀,
    ((E3.rankBad (E3.upto N)
     (regularSource (Ak J)
      A8 K N)
     ArithmeticFunction.cardFactors).card:ℝ)≤
     (N:ℝ)*
      E3.rho (Ak J)/16:=by
 rcases (eventually_atTop.1
  Ps)
   with ⟨Js,hX⟩
 rcases (eventually_atTop.1 En) with
  ⟨Jd,hQ⟩
 obtain ⟨Jb,hE,hO⟩:=
  PI K
 obtain ⟨Jt,Nt,hI,hf⟩:=
  Pa K
 have hl:=
  Pk K
 have hi:
   ∀ᶠ J:ℕ in atTop,
    ∀ N J' M:ℕ,
     (∑j∈CU
       (Ak J) J' M,
      Af
       (Ak J) N A8 K j)≤
      (N:ℝ)*
       E3.rho (Ak J)/64:=
  Gq.eventually hl
 filter_upwards
  [eventually_ge_atTop (max (max (max Js Jd) Jb) Jt),
   hi,
   Pz K]
   with J hC hh hS
 let L:ℕ:=Ak J
 have hG:Js≤ J:=
  le_trans (le_max_left Js Jd)
   (le_trans (le_max_left (max Js Jd) Jb)
    (le_trans (le_max_left (max (max Js Jd) Jb) Jt) hC))
 have hF:Jd≤ J:=
  le_trans (le_max_right Js Jd)
   (le_trans (le_max_left (max Js Jd) Jb)
    (le_trans (le_max_left (max (max Js Jd) Jb) Jt) hC))
 have hD:Jb≤ J:=
  le_trans (le_max_right (max Js Jd) Jb)
   (le_trans (le_max_left (max (max Js Jd) Jb) Jt) hC)
 have hH:Jt≤ J:=
  (le_max_right (max (max Js Jd) Jb) Jt).trans hC
 have hA:1≤ J:=hE.trans hD
 have hL:3≤ L:=FK J
 have hR:∀ j≥ J,32*A6 j≤ j:=by
  intro j hj
  exact hQ j (hF.trans hj)
 have hY:
   ∀ j≥ J,∀ N:ℕ,
    Bo
      L N A8 K j≤
     D8 L N K j+
      Bw N K j:=by
  intro j hj N
  exact hX j (hG.trans hj) L K hL N
 have hc:
   0<E3.rho L/128:=
  div_pos (E3.roughDensity_pos hL) (by norm_num)
 have hd:=
  Pr
   L K hL hc
 rcases (eventually_atTop.1 hd) with
  ⟨Ns,hb⟩
 let N₀:ℕ:=max Nt (max Ns (max 2 (2^J)))
 refine ⟨N₀,?_⟩
 intro N hN
 have hM:Nt≤ N:=
  (le_max_left Nt (max Ns (max 2 (2^J)))).trans hN
 have hK:Ns≤ N:=
  (le_trans (le_max_left Ns (max 2 (2^J)))
   (le_max_right Nt (max Ns (max 2 (2^J))))).trans hN
 have hJ:2≤ N:=
  (le_trans (le_max_left 2 (2^J))
   (le_trans (le_max_right Ns (max 2 (2^J)))
    (le_max_right Nt (max Ns (max 2 (2^J)))))).trans hN
 have hZ:2^J≤ N:=
  (le_trans (le_max_right 2 (2^J))
   (le_trans (le_max_right Ns (max 2 (2^J)))
    (le_max_right Nt (max Ns (max 2 (2^J)))))).trans hN
 have hB:J≤ Nat.log 2 N+1:=
  (Nat.le_log_of_pow_le (by norm_num) hZ).trans
   (Nat.le_add_right _ _)
 let M:ℕ:=Nat.log 2 N+1
 have ha:
   (∑j∈range J,
    Bo
     L N A8 K j)=0:=by
  exact Ov
   (by
    dsimp [L]
    exact Pt J)
 have hV:
   (∑j∈Ico J M,
    Bo
     L N A8 K j)≤
    (∑j∈Ico J M,
     D8 L N K j)+
    ∑j∈Ico J M,
     Bw N K j:=by
  calc
   _≤
    ∑j∈Ico J M,
     (D8 L N K j+
      Bw N K j):=by
       apply sum_le_sum
       intro j hj
       exact hY j (mem_Ico.mp hj).1 N
   _=_:=by rw [sum_add_distrib]
 have hP:
   (∑j∈Cn L N J M,
    Af
     L N A8 K j)≤
    (N:ℝ)*E3.rho L/64:=
  (Q4
   (L:=L) (N:=N) (J₀:=Jb) (J:=J)
   (M:=M) (K:=K) hD).trans
   (hO L N M hL)
 have hg:
   (∑j∈CL L N J M,
    Af
     L N A8 K j)≤
    (N:ℝ)*E3.rho L/64:=
  (Q5
   (L:=L) (N:=N) (J₀:=Jt) (J:=J)
   (M:=M) (K:=K) hH).trans
   (hf L N M hL hM)
 have hk:
   (∑j∈CU L J M,
    Af
     L N A8 K j)≤
    (N:ℝ)*E3.rho L/64:=by
  simpa [L] using hh N J M
 have he:
   (∑j∈C5 L N J M,
    Af
     L N A8 K j)≤
    (E3.rho L/128)*(N:ℝ):=
  hb N hK J M
 have hT:
   (∑j∈Ico J M,
    Bw N K j)≤
    (N:ℝ)*E3.rho L/128:=by
  simpa [L] using hS N M
 have hW:
   (∑j∈Ico J M,
    D8 L N K j)≤
    7*((N:ℝ)*E3.rho L)/128:=by
  rw [Q3 hL hR]
  linarith
 have hU:=
  card_rankBad_le_exactRefinedScheduled_sum
   (L:=L) (N:=N)
   (A:=A8) (K:=K)
   hL hJ E8
 calc
  ((E3.rankBad (E3.upto N)
    (regularSource L A8 K N)
    ArithmeticFunction.cardFactors).card:ℝ)
    ≤
   ∑j∈range M,
    Bo
     L N A8 K j:=by
      simpa [M] using hU
  _=
   (∑j∈range J,
    Bo
     L N A8 K j)+
   ∑j∈Ico J M,
    Bo
     L N A8 K j:=
   (sum_range_add_sum_Ico _ hB).symm
  _=
   ∑j∈Ico J M,
    Bo
     L N A8 K j:=by rw [ha,zero_add]
  _≤
   (∑j∈Ico J M,
    D8 L N K j)+
   ∑j∈Ico J M,
    Bw N K j:=hV
  _≤
   7*((N:ℝ)*E3.rho L)/128+
    ((N:ℝ)*E3.rho L/128):=
   add_le_add hW hT
  _=(N:ℝ)*E3.rho L/16:=by ring
end
end E3.A3

-- MixedScheduledSummation
namespace E3.A3
open Filter Finset Real
open scoped BigOperators
section
def AS:ℝ:=
 A8*log AC+
  AU*log A1+
  AC⁻¹+
  A1⁻¹+
  2*(AC*A1)⁻¹-4
def Bd:ℝ:=AC⁻¹
def Be:ℝ:=A1⁻¹
def AT:ℝ:=
 (AC*A1)⁻¹
def Ae:ℝ:=
 Bd+Be+AT-3
def AO:ℝ:=
 1-Bd-Be-AT
def AB:ℝ:=
 A8*log AC+
  AU*log A1
def AG:ℝ:=
 AT-1
def AM:ℝ:=
 AB+
  Ae
lemma FL:
  AS< -1:=by
 simpa [AS,A8,
  AU,AC,A1] using
  E3.Ol
lemma J5:0<AT:=by
 norm_num [AT,AC,
  A1]
lemma Q7:AT<1:=by
 norm_num [AT,AC,
  A1]
lemma Q8:
  Ae<0:=by
 norm_num [Ae,Bd,
  Be,AT,AC,
  A1]
lemma Q9:
  -2<Ae:=by
 norm_num [Ae,Bd,
  Be,AT,AC,
  A1]
lemma QA:
  AO<0:=by
 norm_num [AO,Bd,
  Be,AT,AC,
  A1]
lemma J6:
  0≤ AB:=by
 simpa [AB] using
  Go
lemma QB:
  1<Bd+Be+
   2*AT:=by
 norm_num [Bd,Be,
  AT,AC,A1]
lemma J7:
  Ae+
    AO=-2:=by
 unfold Ae AO
 ring
lemma G1:
  AG<0:=by
 unfold AG
 linarith [Q7]
lemma G2:
  -1<AG:=by
 unfold AG
 linarith [J5]
lemma Ew:
  AM+
    AG=
   AS:=by
 unfold AM AG
  AB Ae
  Bd
  Be AT AS
 ring
lemma J8:
  AM<0:=by
 have hB:=FL
 have hA:=G2
 rw [←Ew] at hB
 linarith
lemma QC:
  AB<2:=by
 have hA:=FL
 have hC:=QB
 have hB:
   AS=
    AB+
     Bd+Be+
     2*AT-4:=by
  unfold AS
   AB Bd
   Be AT
  ring
 rw [hB] at hA
 linarith
def BF:ℝ:=
 -AB+
  AO-AT
def CW:ℝ:=
 -AB-1
lemma QD:
  BF+
    (AM+
     AG+1)=
   -2:=by
 unfold BF AM
  AG Ae
  AO
 ring
lemma QE
  {L N X:ℕ} {qb qo:ℝ}
  (hC:1<qb) (hE:1<qo):
  D5 L N X qb qo≤
   (N/(X*X):ℕ):=by
 have hD:0<qb:=zero_lt_one.trans hC
 have hF:0<qo:=zero_lt_one.trans hE
 have hA:0<qb*qo:=mul_pos hD hF
 have hB:1≤ qb*qo:=by
  nlinarith [mul_pos (sub_pos.mpr hC) (sub_pos.mpr hE)]
 have hG:0≤ (1/(qb*qo):ℝ):=by positivity
 have hH:(1/(qb*qo):ℝ)≤ 1:=
  (div_le_one₀ hA).mpr hB
 unfold D5
 calc
  (∑t∈Icc 1 (N/(X*X)),
    if Rough L t then
     (1/(qb*qo))^A2 L X t
    else 0)
    ≤ ∑_t∈Icc 1 (N/(X*X)),(1:ℝ):=by
     apply sum_le_sum
     intro t ht
     split_ifs
     ·exact pow_le_one₀ hG hH
     ·norm_num
  _=(N/(X*X):ℕ):=by simp
def BK:ℝ:=
 DN
   Bd Be AT+
  DO*
   (5:ℝ)^(-AO)
lemma Ey:
  0<BK:=by
 unfold BK
 exact add_pos_of_pos_of_nonneg
  (GX _ _ _)
  (mul_nonneg GY.le
   (Real.rpow_nonneg (by norm_num) _))
lemma QF
  {L j:ℕ} (hL:3≤ L)
  (hJ:32*A6 j≤ j)
  (hP:L≤ 16*dy j):
  exp (Df L (AD j)
   Bd Be AT)≤
   BK*
    log (dy j:ℝ)^Ae*
    log (L:ℝ)^AO*
    A4 j^(2:ℝ):=by
 have hz:2≤ AD j:=
  EM hJ
 have hX:2≤ dy j:=
  hz.trans (E1 j)
 have hN:0<log (dy j:ℝ):=
  log_pos (by exact_mod_cast (show 1<dy j by omega))
 have hO:0<log (AD j:ℝ):=
  GZ hJ
 have hM:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hH:1≤ A4 j:=
  Br j
 have hQ:
   log (dy j:ℝ)/
     log (AD j:ℝ)≤
    A4 j:=by
  simpa [A4] using
   IJ hJ
 by_cases hLz:L≤ AD j
 ·rw [Df,if_pos hLz]
  have hC:=
   N8
    (al:=Bd)
    (bt:=Be) (s:=AT)
    (show 2≤ L by omega) hz
  have hI:=
   Cl hN hO hH
    (by linarith [Q8]:
     0≤ -Ae)
    hQ
  have hF:
    log (AD j:ℝ)^Ae≤
     A4 j^(-Ae)*
      log (dy j:ℝ)^
       Ae:=by
   simpa using hI
  have hA:
    A4 j^(-Ae)≤
     A4 j^(2:ℝ):=
   Real.rpow_le_rpow_of_exponent_le hH
    (by linarith [Q9])
  have hG:
    log (AD j:ℝ)^Ae≤
     A4 j^(2:ℝ)*
      log (dy j:ℝ)^
       Ae:=
   hF.trans
    (mul_le_mul_of_nonneg_right hA
     (Real.rpow_nonneg hN.le _))
  have hK:
    DN
      Bd Be AT≤
     BK:=by
   unfold BK
   exact le_add_of_nonneg_right
    (mul_nonneg GY.le
     (Real.rpow_nonneg (by norm_num) _))
  calc
   exp (DH L (AD j)
     Bd Be AT)
     ≤
    DN
      Bd Be AT*
     log (AD j:ℝ)^
      Ae*
     log (L:ℝ)^AO:=by
      simpa [Ae,
       AO] using hC
   _≤
    DN
      Bd Be AT*
     (A4 j^(2:ℝ)*
      log (dy j:ℝ)^
       Ae)*
     log (L:ℝ)^AO:=by
      exact mul_le_mul_of_nonneg_right
       (mul_le_mul_of_nonneg_left hG
        (GX _ _ _).le)
       (Real.rpow_nonneg hM.le _)
   _≤
    BK*
     log (dy j:ℝ)^
      Ae*
     log (L:ℝ)^AO*
     A4 j^(2:ℝ):=by
      have hE:
        0≤ log (dy j:ℝ)^
          Ae*
         log (L:ℝ)^AO*
         A4 j^(2:ℝ):=by positivity
      calc
       DN
          Bd Be
           AT*
         (A4 j^(2:ℝ)*
          log (dy j:ℝ)^
           Ae)*
         log (L:ℝ)^
          AO=
        DN
          Bd Be
           AT*
         (log (dy j:ℝ)^
           Ae*
          log (L:ℝ)^
           AO*
          A4 j^(2:ℝ)):=by ring
       _≤ BK*
         (log (dy j:ℝ)^
           Ae*
          log (L:ℝ)^
           AO*
          A4 j^(2:ℝ)):=
        mul_le_mul_of_nonneg_right hK hE
       _=_:=by ring
 ·rw [Df,if_neg hLz]
  have hC:=
   N9 hz
  have hF:=
   Cl hN hO hH
    (by norm_num:(0:ℝ)≤ 2) hQ
  have hB:
    log (L:ℝ)/log (dy j:ℝ)≤ 5:=
   NC hX hP
  have hS:=
   Cl hM hN
    (by norm_num:(1:ℝ)≤ 5)
    (by
     linarith [QA]:
     0≤ -AO)
    hB
  have hR:
    log (dy j:ℝ)^
      AO≤
     (5:ℝ)^(-AO)*
      log (L:ℝ)^AO:=by
   simpa using hS
  have hT:
    log (dy j:ℝ)^(-2:ℝ)=
     log (dy j:ℝ)^
       Ae*
      log (dy j:ℝ)^
       AO:=by
   rw [←Real.rpow_add hN]
   congr 1
   exact J7.symm
  have hU:
    log (AD j:ℝ)^(-2:ℝ)≤
     A4 j^(2:ℝ)*
      ((5:ℝ)^(-AO)*
       log (dy j:ℝ)^
        Ae*
       log (L:ℝ)^
        AO):=by
   calc
    log (AD j:ℝ)^(-2:ℝ)
      ≤ A4 j^(2:ℝ)*
        log (dy j:ℝ)^(-2:ℝ):=hF
    _=A4 j^(2:ℝ)*
       (log (dy j:ℝ)^
         Ae*
        log (dy j:ℝ)^
         AO):=by rw [hT]
    _≤ A4 j^(2:ℝ)*
       (log (dy j:ℝ)^
         Ae*
        ((5:ℝ)^(-AO)*
         log (L:ℝ)^
          AO)):=by
       gcongr
    _=_:=by ring
  calc
   exp (DJ (AD j))
     ≤ DO*
       log (AD j:ℝ)^(-2:ℝ):=hC
   _≤ DO*
     (A4 j^(2:ℝ)*
      ((5:ℝ)^(-AO)*
       log (dy j:ℝ)^
        Ae*
       log (L:ℝ)^
        AO)):=
    mul_le_mul_of_nonneg_left hU
     GY.le
   _≤ BK*
     log (dy j:ℝ)^
      Ae*
     log (L:ℝ)^AO*
     A4 j^(2:ℝ):=by
    have hD:
      DO*
        (5:ℝ)^(-AO)≤
       BK:=by
     unfold BK
     exact le_add_of_nonneg_left
      (GX _ _ _).le
    have hE:
      0≤ log (dy j:ℝ)^
        Ae*
       log (L:ℝ)^AO*
       A4 j^(2:ℝ):=by positivity
    calc
     DO*
       (A4 j^(2:ℝ)*
        ((5:ℝ)^(-AO)*
         log (dy j:ℝ)^
          Ae*
         log (L:ℝ)^
          AO))=
      (DO*
        (5:ℝ)^(-AO))*
       (log (dy j:ℝ)^
         Ae*
        log (L:ℝ)^
         AO*
        A4 j^(2:ℝ)):=by ring
     _≤ BK*
       (log (dy j:ℝ)^
         Ae*
        log (L:ℝ)^
         AO*
        A4 j^(2:ℝ)):=
      mul_le_mul_of_nonneg_right hD hE
     _=_:=by ring
def B0 (Kb Ko:ℝ):ℝ:=
 AC^Kb*A1^Ko*
  (5:ℝ)^AB
lemma E9 (Kb Ko:ℝ):
  0<B0 Kb Ko:=by
 unfold B0
 positivity [By,
  BT]
lemma Gr
  {L X:ℕ} {Kb Ko:ℝ} (hL:3≤ L) (hX:2≤ X):
  Aj L X
    A8 Kb AU Ko
    AC A1≤
   B0 Kb Ko*
    log (X:ℝ)^AB*
    log (L:ℝ)^(-AB):=by
 have hE:0<log (X:ℝ):=
  log_pos (by exact_mod_cast (show 1<X by omega))
 have hC:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hD:
   log (2:ℝ)≤ log (X:ℝ):=
  Real.strictMonoOn_log.monotoneOn
   (by norm_num)
   (by
    simpa only [Set.mem_Ioi] using
     (show (0:ℝ)<(X:ℕ) by positivity))
   (by exact_mod_cast hX)
 have hA:
   log (16:ℝ)=4*log 2:=by
  rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]
  norm_num
 have hB:
   log (16*(X:ℝ))≤ 5*log (X:ℝ):=by
  rw [log_mul (by norm_num:(16:ℝ)≠0)
   (by positivity:(X:ℝ)≠0),hA]
  linarith
 have hH:
   log (16*(X:ℝ))/log (L:ℝ)≤
    (5*log (X:ℝ))/log (L:ℝ):=
  div_le_div_of_nonneg_right hB hC.le
 have hI:
   0≤ log (16*(X:ℝ))/log (L:ℝ):=by
  positivity [Real.log_pos (by
   have:(1:ℝ)<16*X:=by
    exact_mod_cast (show 1<16*X by omega)
   exact this)]
 have hG:
   (log (16*(X:ℝ))/log (L:ℝ))^
     AB≤
    ((5*log (X:ℝ))/log (L:ℝ))^
     AB:=
  Real.rpow_le_rpow hI hH
   J6
 have hF:
   ((5*log (X:ℝ))/log (L:ℝ))^
     AB=
    (5:ℝ)^AB*
     log (X:ℝ)^AB*
     log (L:ℝ)^(-AB):=by
  rw [Real.div_rpow (mul_nonneg (by norm_num) hE.le)
    hC.le,
   Real.mul_rpow (by norm_num) hE.le,
   Real.rpow_neg hC.le]
  ring
 unfold Aj
 change
  AC^Kb*A1^Ko*
    (log (16*(X:ℝ))/log (L:ℝ))^
     AB≤ _
 calc
  AC^Kb*A1^Ko*
     (log (16*(X:ℝ))/log (L:ℝ))^
      AB
    ≤
   AC^Kb*A1^Ko*
     (((5*log (X:ℝ))/log (L:ℝ))^
      AB):=
   mul_le_mul_of_nonneg_left hG
    (mul_nonneg
     (Real.rpow_nonneg
      (by linarith [By]) _)
     (Real.rpow_nonneg
      (by linarith [BT]) _))
  _=B0 Kb Ko*
     log (X:ℝ)^AB*
     log (L:ℝ)^(-AB):=by
   rw [hF]
   unfold B0
   ring
def Ar
  (L:ℕ) (qb qo:ℝ) (j:ℕ):ℝ:=
 8*(dy j:ℝ)^2*
  exp (Df L (AD j)
   (1/qb) (1/qo) (1/(qb*qo)))
lemma J9
  {L j:ℕ} (hL:3≤ L)
  (hA:32*A6 j≤ j)
  (hB:L≤ 16*dy j):
  Ar L
    AC A1 j≤
   8*BK*
    (dy j:ℝ)^2*
    log (dy j:ℝ)^
     Ae*
    log (L:ℝ)^AO*
    A4 j^(2:ℝ):=by
 have hC:=
  QF
   hL hA hB
 unfold Ar
 rw [show (1/AC:ℝ)=
   Bd by simp [Bd,one_div],
  show (1/A1:ℝ)=
   Be by simp [Be,one_div],
  show (1/(AC*A1):ℝ)=
   AT by simp [AT,one_div]]
 calc
  8*(dy j:ℝ)^2*
     exp (Df L (AD j)
      Bd Be AT)
    ≤
   8*(dy j:ℝ)^2*
    (BK*
     log (dy j:ℝ)^
      Ae*
     log (L:ℝ)^AO*
     A4 j^(2:ℝ)):=
   mul_le_mul_of_nonneg_left hC (by positivity)
  _=_:=by ring
def Ax (j:ℕ):ℝ:=
 9*(dy j:ℝ)^2/
  (((j+1:ℕ):ℝ)^8)
lemma JA
  {L j:ℕ} {qb qo:ℝ}
  (hB:
   DK j≤
    1/(((j+1:ℕ):ℝ)^8))
  (hA:
   Dh j≤
    (dy j:ℝ)^2/
     (((j+1:ℕ):ℝ)^8)):
  C4
    L (AD j) (dy j) (A6 j) qb qo≤
   Ar L qb qo j+
    Ax j:=by
 have hC:
   8*(dy j:ℝ)^2*DK j≤
    8*(dy j:ℝ)^2*
     (1/(((j+1:ℕ):ℝ)^8)):=
  mul_le_mul_of_nonneg_left hB (by positivity)
 change
  Ar L qb qo j+
    8*(dy j:ℝ)^2*DK j+
    Dh j≤
   Ar L qb qo j+
    Ax j
 calc
  Ar L qb qo j+
     8*(dy j:ℝ)^2*DK j+
     Dh j
    ≤
   Ar L qb qo j+
     (8*(dy j:ℝ)^2*
      (1/(((j+1:ℕ):ℝ)^8)))+
     ((dy j:ℝ)^2/
      (((j+1:ℕ):ℝ)^8)):=
   add_le_add (add_le_add le_rfl hC) hA
  _=
   Ar L qb qo j+
    Ax j:=by
     unfold Ax
     ring
def Co:ℝ:=
 2*(log 4+5)*
  exp (AT*BJ+
   2*BE+38)
lemma G3:
  0<Co:=by
 unfold Co
 positivity [Real.log_pos (by norm_num:(1:ℝ)<4)]
lemma JB
  {L N X:ℕ} (hL:3≤ L) (hB:L≤ X)
  (hC:L≤ N/(X*X)):
  BA L N X
    AC A1≤
   Co*
    (N/(X*X):ℕ)*
    log ((min X (N/(X*X)):ℕ):ℝ)^
     AG*
    log (L:ℝ)^(-AT):=by
 let Y:ℕ:=N/(X*X)
 let T:ℕ:=min X Y
 have hA:L≤ T:=by
  dsimp [T,Y]
  exact le_min hB hC
 have hE:T≤ Y:=by
  dsimp [T]
  exact min_le_right _ _
 have hD:2≤ T:=by omega
 have hF:2≤ Y:=hD.trans hE
 have hK:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hM:0<log (T:ℝ):=
  log_pos (by exact_mod_cast (show 1<T by omega))
 have hN:0<log (Y:ℝ):=
  log_pos (by exact_mod_cast (show 1<Y by omega))
 have hP:=
  Fq hL hA
 have hQ:
   Ah (L-1) T≤
    log (log (T:ℝ))-log (log (L:ℝ))+
     BJ:=by
  unfold AW at hP
  rw [log_div hM.ne' hK.ne'] at hP
  exact hP
 have hS:=
  Gb hD hE
 have hO:0≤ AT:=J5.le
 have hR:=
  mul_le_mul_of_nonneg_left hQ hO
 have hI:
   AT*Ah (L-1) T+
     Ah T Y+38≤
    log (log (Y:ℝ))+
     AG*log (log (T:ℝ))+
     (-AT)*log (log (L:ℝ))+
     (AT*BJ+
      2*BE+38):=by
  unfold AG
  linarith
 have hG:=exp_le_exp.mpr hI
 have hJ:
   0≤ 2*((log 4+5)*(Y:ℝ)/log Y):=by
  positivity [Real.log_pos (by norm_num:(1:ℝ)<4)]
 have hH:
   exp
     (log (log (Y:ℝ))+
      AG*log (log (T:ℝ))+
      (-AT)*log (log (L:ℝ))+
      (AT*BJ+
       2*BE+38))=
    log (Y:ℝ)*
     exp (AT*BJ+
      2*BE+38)*
     exp (AG*
      log (log (T:ℝ)))*
     exp ((-AT)*
      log (log (L:ℝ))):=by
  rw [show
   log (log (Y:ℝ))+
     AG*log (log (T:ℝ))+
     (-AT)*log (log (L:ℝ))+
     (AT*BJ+
      2*BE+38)=
    log (log (Y:ℝ))+
     (AT*BJ+
      2*BE+38)+
     AG*log (log (T:ℝ))+
     (-AT)*log (log (L:ℝ)) by ring,
   exp_add,exp_add,exp_add,exp_log hN]
 unfold BA
 dsimp only
 rw [show
  (1/(AC*A1):ℝ)=
   AT by
    simp [AT,one_div]]
 change
  2*((log 4+5)*(Y:ℝ)/log Y)*
    exp
     (AT*Ah (L-1) T+
      Ah T Y+38)≤ _
 calc
  2*((log 4+5)*(Y:ℝ)/log Y)*
     exp
      (AT*Ah (L-1) T+
       Ah T Y+38)
    ≤
   2*((log 4+5)*(Y:ℝ)/log Y)*
    exp
     (log (log (Y:ℝ))+
      AG*log (log (T:ℝ))+
      (-AT)*log (log (L:ℝ))+
      (AT*BJ+
       2*BE+38)):=
   mul_le_mul_of_nonneg_left hG hJ
  _=Co*(Y:ℝ)*
     log (T:ℝ)^AG*
     log (L:ℝ)^(-AT):=by
   rw [hH]
   unfold Co
   rw [Real.rpow_def_of_pos hM,
    Real.rpow_def_of_pos hK]
   field_simp [hN.ne']
lemma Gs
  (N j:ℕ):
  (dy j*dy j)*
    (N/(dy j*dy j))≤ N:=by
 simpa [Nat.mul_comm] using
  Nat.div_mul_le_self N (dy j*dy j)
def B1 (Kb:ℝ):ℝ:=
 8*
  (AC^Kb*
   (5:ℝ)^AB)*
  BK*
  Co
lemma ES (Kb:ℝ):
  0<B1 Kb:=by
 unfold B1
 positivity [By,
  Ey,
  G3]
lemma JC
  {L N j:ℕ} {Kb Ko:ℝ}
  (hL:3≤ L) (hH:32*A6 j≤ j)
  (hQ:L≤ 16*dy j)
  (hI:Bn L N j):
  Aj L (dy j)
     A8 Kb AU Ko
     AC A1*
    Ar L
     AC A1 j*
    BA L N (dy j)
     AC A1≤
   B1 Kb*
    A1^Ko*(N:ℝ)*
    log (dy j:ℝ)^AM*
    log ((min (dy j)
     (N/(dy j*dy j)):ℕ):ℝ)^
      AG*
    log (L:ℝ)^BF*
    A4 j^(2:ℝ):=by
 have hC:2≤ dy j:=by
  exact hI.1.trans hI.2.2.1
 have hA:L≤ dy j:=hI.2.1
 have hB:
   L≤ N/(dy j*dy j):=
  hI.2.2.2
 have hK:0<log (dy j:ℝ):=
  log_pos (by exact_mod_cast (show 1<dy j by omega))
 have hJ:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hT:=
  Gr
   (Kb:=Kb) (Ko:=Ko) hL hC
 have hN:=
  J9
   hL hH hQ
 have hW:=
  JB
   hL hA hB
 have hU:
   0≤ Aj L (dy j)
    A8 Kb AU Ko
    AC A1:=
  DU hL
   (by omega) By
   BT
 have hV:
   0≤ B0 Kb Ko*
    log (dy j:ℝ)^
     AB*
    log (L:ℝ)^(-AB):=by
  exact mul_nonneg
   (mul_nonneg (E9 Kb Ko).le
    (Real.rpow_nonneg hK.le _))
   (Real.rpow_nonneg hJ.le _)
 have hO:
   0≤ Ar L
    AC A1 j:=by
  unfold Ar
  positivity
 have hP:
   0≤ 8*BK*
    (dy j:ℝ)^2*
    log (dy j:ℝ)^
     Ae*
    log (L:ℝ)^AO*
    A4 j^(2:ℝ):=by
  exact mul_nonneg
   (mul_nonneg
    (mul_nonneg
     (mul_nonneg
      (mul_nonneg (by norm_num)
       Ey.le)
      (sq_nonneg (dy j:ℝ)))
     (Real.rpow_nonneg hK.le _))
    (Real.rpow_nonneg hJ.le _))
   (Real.rpow_nonneg
    (by linarith [Br j]) _)
 have hX:
   0≤ BA L N (dy j)
    AC A1:=by
  have hF:
    3≤ N/(dy j*dy j):=
   hL.trans hB
  have hM:
    0<log (N/(dy j*dy j):ℕ):=
   log_pos (by exact_mod_cast (show
    1<N/(dy j*dy j) by omega))
  unfold BA
  dsimp only
  positivity
 have hY:
   0≤ Co*
    (N/(dy j*dy j):ℕ)*
    log ((min (dy j)
     (N/(dy j*dy j)):ℕ):ℝ)^
      AG*
    log (L:ℝ)^(-AT):=by
  positivity [G3]
 have hZ:
   Aj L (dy j)
      A8 Kb AU Ko
      AC A1*
     Ar L
      AC A1 j*
     BA L N (dy j)
      AC A1≤
    (B0 Kb Ko*
      log (dy j:ℝ)^
       AB*
      log (L:ℝ)^
       (-AB))*
     (8*BK*
      (dy j:ℝ)^2*
      log (dy j:ℝ)^
       Ae*
      log (L:ℝ)^AO*
      A4 j^(2:ℝ))*
     (Co*
      (N/(dy j*dy j):ℕ)*
      log ((min (dy j)
       (N/(dy j*dy j)):ℕ):ℝ)^
        AG*
      log (L:ℝ)^(-AT)):=by
  calc
   _≤
    (B0 Kb Ko*
      log (dy j:ℝ)^
       AB*
      log (L:ℝ)^
       (-AB))*
     Ar L
      AC A1 j*
     BA L N (dy j)
      AC A1:=
    mul_le_mul_of_nonneg_right
     (mul_le_mul_of_nonneg_right hT hO) hX
   _≤
    (B0 Kb Ko*
      log (dy j:ℝ)^
       AB*
      log (L:ℝ)^
       (-AB))*
     (8*BK*
      (dy j:ℝ)^2*
      log (dy j:ℝ)^
       Ae*
      log (L:ℝ)^AO*
      A4 j^(2:ℝ))*
     BA L N (dy j)
      AC A1:=
    mul_le_mul_of_nonneg_right
     (mul_le_mul_of_nonneg_left hN hV) hX
   _≤ _:=
    mul_le_mul_of_nonneg_left hW
     (mul_nonneg hV hP)
 have hE:=Gs N j
 have hD:
   (dy j:ℝ)^2*
     (N/(dy j*dy j):ℕ)≤
    (N:ℝ):=by
  have hG:
    (((dy j*dy j)*
     (N/(dy j*dy j)):ℕ):ℝ)≤
      (N:ℝ):=by
   exact_mod_cast hE
  simpa [pow_two] using hG
 have hS:
   log (dy j:ℝ)^AM=
    log (dy j:ℝ)^
      AB*
     log (dy j:ℝ)^
      Ae:=by
  unfold AM
  exact Real.rpow_add hK _ _
 have hR:
   log (L:ℝ)^BF=
    log (L:ℝ)^(-AB)*
     log (L:ℝ)^AO*
     log (L:ℝ)^(-AT):=by
  rw [show BF=
    (-AB+
     AO)+(-AT) by
   unfold BF
   ring,
   Real.rpow_add hJ,Real.rpow_add hJ]
 calc
  _≤
   (B0 Kb Ko*
     log (dy j:ℝ)^
      AB*
     log (L:ℝ)^
      (-AB))*
    (8*BK*
     (dy j:ℝ)^2*
     log (dy j:ℝ)^
      Ae*
     log (L:ℝ)^AO*
     A4 j^(2:ℝ))*
    (Co*
     (N/(dy j*dy j):ℕ)*
     log ((min (dy j)
      (N/(dy j*dy j)):ℕ):ℝ)^
       AG*
     log (L:ℝ)^(-AT)):=hZ
  _=
   B1 Kb*
    A1^Ko*
    ((dy j:ℝ)^2*
     (N/(dy j*dy j):ℕ))*
    log (dy j:ℝ)^AM*
    log ((min (dy j)
     (N/(dy j*dy j)):ℕ):ℝ)^
      AG*
    log (L:ℝ)^BF*
    A4 j^(2:ℝ):=by
   rw [hS,hR]
   unfold B0 B1
   ring
  _≤
   B1 Kb*
    A1^Ko*(N:ℝ)*
    log (dy j:ℝ)^AM*
    log ((min (dy j)
     (N/(dy j*dy j)):ℕ):ℝ)^
      AG*
    log (L:ℝ)^BF*
    A4 j^(2:ℝ):=by
   gcongr
   ·exact Real.rpow_nonneg
     (by linarith [Br j]) _
   ·exact mul_nonneg
     (ES Kb).le
     (Real.rpow_nonneg
      (by linarith [BT]) _)
def Cp:ℝ:=
 (4096:ℝ)^2*(4/log (2:ℝ)^2)^2
lemma G4:
  0<Cp:=by
 unfold Cp
 positivity [Real.log_pos (by norm_num:(1:ℝ)<2)]
lemma Gt
  {j:ℕ} (hj:1≤ j):
  A4 j^(2:ℝ)≤
   Cp*
    log (((j+1:ℕ):ℝ))^(4:ℝ):=by
 have hB:=GS hj
 have hD:
   0≤ log (((j+1:ℕ):ℝ)):=
  Real.log_natCast_nonneg _
 have hE:0<log (2:ℝ):=
  Real.log_pos (by norm_num)
 have hA:0≤ 4/log (2:ℝ)^2:=by positivity
 have hC:
   (AV j:ℝ)^2≤
    (4/log (2:ℝ)^2)*
     log (((j+1:ℕ):ℝ))^2:=by
  calc
   (AV j:ℝ)^2
     ≤ 4*log (((j+1:ℕ):ℝ))^2/
       log (2:ℝ)^2:=hB
   _=(4/log (2:ℝ)^2)*
      log (((j+1:ℕ):ℝ))^2:=by ring
 have hF:=
  (sq_le_sq₀ (sq_nonneg (AV j:ℝ))
   (mul_nonneg hA (sq_nonneg
    (log (((j+1:ℕ):ℝ)))))).2 hC
 rw [show A4 j^(2:ℝ)=
   A4 j^(2:ℕ) by
    norm_num [Real.rpow_natCast],
  show log (((j+1:ℕ):ℝ))^(4:ℝ)=
   log (((j+1:ℕ):ℝ))^(4:ℕ) by
    norm_num [Real.rpow_natCast]]
 unfold A4 Cp
 calc
  (4096*(AV j:ℝ)^2)^2
    =(4096:ℝ)^2*
      ((AV j:ℝ)^2)^2:=by ring
  _≤ (4096:ℝ)^2*
     ((4/log (2:ℝ)^2)*
      log (((j+1:ℕ):ℝ))^2)^2:=
   mul_le_mul_of_nonneg_left hF (sq_nonneg (4096:ℝ))
  _=(4096:ℝ)^2*
     (4/log (2:ℝ)^2)^2*
     log (((j+1:ℕ):ℝ))^4:=by
   push_cast
   ring
def Ez:ℝ:=
 (2/log (2:ℝ))^(-AS)
lemma JD:
  0<Ez:=by
 unfold Ez
 positivity [Real.log_pos (by norm_num:(1:ℝ)<2)]
lemma QG
  {j:ℕ} (hj:1≤ j):
  log (dy j:ℝ)^AS≤
   Ez*
    (((j+1:ℕ):ℝ)^AS):=by
 have hB:0<log (2:ℝ):=
  Real.log_pos (by norm_num)
 have hC:0<log (dy j:ℝ):=by
  rw [DP]
  positivity
 have hH:
   (1:ℝ)≤ 2/log (2:ℝ):=by
  apply (le_div_iff₀ hB).2
  linarith [Real.log_two_lt_d9]
 have hD:
   (((j+1:ℕ):ℝ))/
     log (dy j:ℝ)≤
    2/log (2:ℝ):=by
  rw [div_le_div_iff₀ hC hB,DP]
  push_cast
  have hA:(1:ℝ)≤ j:=by exact_mod_cast hj
  nlinarith
 have hE:=
  Cl
   (by positivity:(0:ℝ)<((j+1:ℕ):ℝ))
   hC hH
   (by linarith [FL]:
    0≤ -AS)
   hD
 unfold Ez
 simpa using hE
def CX:ℝ:=
 Ez*Cp
lemma FM:
  0<CX:=by
 unfold CX
 exact mul_pos JD G4
lemma QH
  {L N j:ℕ} {Kb Ko:ℝ}
  (hL:3≤ L) (hD:32*A6 j≤ j)
  (hK:L≤ 16*dy j)
  (hE:Bn L N j)
  (hB:
   dy j≤
    N/(dy j*dy j)):
  Aj L (dy j)
     A8 Kb AU Ko
     AC A1*
    Ar L
     AC A1 j*
    BA L N (dy j)
     AC A1≤
   B1 Kb*
    A1^Ko*(N:ℝ)*
    log (L:ℝ)^BF*
    CX*
    ((((j+1:ℕ):ℝ)^AS)*
     log (((j+1:ℕ):ℝ))^(4:ℝ)):=by
 have hA:=
  JC
   (Kb:=Kb) (Ko:=Ko) hL hD hK hE
 have hj:1≤ j:=by
  have hz:=hE.1
  by_contra hG
  have:j=0:=Nat.eq_zero_of_not_pos hG
  subst j
  simp [AD,Bv,A6,
   AV] at hz
 have hF:=QG hj
 have hI:=Gt hj
 have hH:
   0<log (dy j:ℝ):=
  log_pos (by
   exact_mod_cast (show 1<dy j by
    exact hE.1.trans hE.2.2.1))
 have hJ:
   log (dy j:ℝ)^AM*
     log ((min (dy j)
      (N/(dy j*dy j)):ℕ):ℝ)^
       AG=
    log (dy j:ℝ)^
     AS:=by
  rw [min_eq_left hB,←Real.rpow_add hH,
   Ew]
 have hM:
   log (dy j:ℝ)^AS*
     A4 j^(2:ℝ)≤
    CX*
     ((((j+1:ℕ):ℝ)^AS)*
      log (((j+1:ℕ):ℝ))^(4:ℝ)):=by
  calc
   log (dy j:ℝ)^AS*
      A4 j^(2:ℝ)
     ≤
    (Ez*
      (((j+1:ℕ):ℝ)^AS))*
     (Cp*
      log (((j+1:ℕ):ℝ))^(4:ℝ)):=
    mul_le_mul hF hI
     (Real.rpow_nonneg
      (by linarith [Br j]) _)
     (mul_nonneg JD.le
      (Real.rpow_nonneg (by positivity) _))
   _=_:=by
    unfold CX
    ring
 have hC:
   0≤ B1 Kb*
     A1^Ko*(N:ℝ)*
     log (L:ℝ)^BF:=by
  exact mul_nonneg
   (mul_nonneg
    (mul_nonneg (ES Kb).le
     (Real.rpow_nonneg
      (by linarith [BT]) _))
    (Nat.cast_nonneg N))
   (Real.rpow_nonneg
    (log_pos (by exact_mod_cast (show 1<L by omega))).le _)
 exact hA.trans
  (by
   calc
    B1 Kb*
       A1^Ko*(N:ℝ)*
       log (dy j:ℝ)^
        AM*
       log ((min (dy j)
        (N/(dy j*dy j)):ℕ):ℝ)^
         AG*
       log (L:ℝ)^BF*
       A4 j^(2:ℝ)
      =
     (B1 Kb*
       A1^Ko*(N:ℝ)*
       log (L:ℝ)^BF)*
      ((log (dy j:ℝ)^
        AM*
       log ((min (dy j)
        (N/(dy j*dy j)):ℕ):ℝ)^
         AG)*
       A4 j^(2:ℝ)):=by ring
    _=
     (B1 Kb*
       A1^Ko*(N:ℝ)*
       log (L:ℝ)^BF)*
      (log (dy j:ℝ)^
        AS*
       A4 j^(2:ℝ)):=by rw [hJ]
    _≤
     (B1 Kb*
       A1^Ko*(N:ℝ)*
       log (L:ℝ)^BF)*
      (CX*
       ((((j+1:ℕ):ℝ)^
         AS)*
        log (((j+1:ℕ):ℝ))^(4:ℝ))):=
     mul_le_mul_of_nonneg_left hM hC
    _=_:=by ring)
def CY
  (L N:ℕ) (Kb Ko:ℝ) (j:ℕ):ℝ:=
 if 32*A6 j≤ j∧
   L≤ 16*dy j∧
   Bn L N j∧
   dy j≤ N/(dy j*dy j) then
  Aj L (dy j)
    A8 Kb AU Ko
    AC A1*
   Ar L
    AC A1 j*
   BA L N (dy j)
    AC A1
 else 0
def C6 (Kb:ℝ):ℝ:=
 9*
  (AC^Kb*
   (5:ℝ)^AB)*
  Co
lemma JE (Kb:ℝ):
  0<C6 Kb:=by
 unfold C6
 positivity [By,
  G3]
lemma JF
  {j:ℕ} (hj:1≤ j):
  log (dy j:ℝ)^
    AB≤
   (((j+1:ℕ):ℝ)^2):=by
 have hD:0<log (dy j:ℝ):=by
  rw [DP]
  positivity
 have hE:
   log (dy j:ℝ)≤ ((j+1:ℕ):ℝ):=by
  rw [DP]
  push_cast
  have hC:(1:ℝ)≤ j:=by exact_mod_cast hj
  nlinarith [Real.log_two_lt_d9,
   Real.log_pos (by norm_num:(1:ℝ)<2)]
 have hA:=
  Real.rpow_le_rpow hD.le hE
   J6
 have hF:(1:ℝ)≤ ((j+1:ℕ):ℝ):=by
  exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
 have hB:
   (((j+1:ℕ):ℝ)^
     AB)≤
    (((j+1:ℕ):ℝ)^(2:ℝ)):=
  Real.rpow_le_rpow_of_exponent_le hF
   QC.le
 exact hA.trans
  (by simpa [Real.rpow_natCast] using hB)
lemma QI
  {L N j:ℕ} {Kb Ko:ℝ}
  (hL:3≤ L) (hO:Bn L N j):
  Aj L (dy j)
     A8 Kb AU Ko
     AC A1*
    Ax j*
    BA L N (dy j)
     AC A1≤
   C6 Kb*
    A1^Ko*(N:ℝ)*
    log (L:ℝ)^CW*
    ((((j+1:ℕ):ℝ)^2)/
     (((j+1:ℕ):ℝ)^8)):=by
 have hG:2≤ dy j:=
  hO.1.trans hO.2.2.1
 have hD:=hO.2.1
 have hE:=hO.2.2.2
 have hj:1≤ j:=by
  by_contra hQ
  have:j=0:=Nat.eq_zero_of_not_pos hQ
  subst j
  have hz:=hO.1
  norm_num [AD,Bv,A6,
   AV] at hz
 have hZ:=
  Gr
   (Kb:=Kb) (Ko:=Ko) hL hG
 have hb:=
  JB hL hD hE
 have hP:=
  JF hj
 have hR:
   0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hT:
   L≤ min (dy j)
    (N/(dy j*dy j)):=
  le_min hD hE
 have hU:
   0<log ((min (dy j)
    (N/(dy j*dy j)):ℕ):ℝ):=
  log_pos (by exact_mod_cast (show
   1< min (dy j)
    (N/(dy j*dy j)) by omega))
 have hS:
   log (L:ℝ)≤
    log ((min (dy j)
     (N/(dy j*dy j)):ℕ):ℝ):=
  Real.strictMonoOn_log.monotoneOn
   (by simpa only [Set.mem_Ioi] using (show (0:ℝ)<L by positivity))
   (by simpa only [Set.mem_Ioi] using
    (show (0:ℝ)< min (dy j)
     (N/(dy j*dy j)) by
      exact_mod_cast (show 0< min (dy j)
       (N/(dy j*dy j)) by omega)))
   (by exact_mod_cast hT)
 have he:
   log ((min (dy j)
     (N/(dy j*dy j)):ℕ):ℝ)^
      AG≤
    log (L:ℝ)^AG:=
  Real.rpow_le_rpow_of_nonpos hR hS
   G1.le
 have ha:
   0≤ B0 Kb Ko*
    log (dy j:ℝ)^
     AB*
    log (L:ℝ)^(-AB):=by
  exact mul_nonneg
   (mul_nonneg (E9 Kb Ko).le
    (Real.rpow_nonneg
     (log_pos (by exact_mod_cast (show
      1<dy j by omega))).le _))
   (Real.rpow_nonneg hR.le _)
 have hN:0≤ Ax j:=by
  unfold Ax
  positivity
 have hc:
   0≤ BA L N (dy j)
    AC A1:=by
  have hJ:
    3≤ N/(dy j*dy j):=
   hL.trans hE
  have hX:
    0<log (N/(dy j*dy j):ℕ):=
   log_pos (by exact_mod_cast (show
    1<N/(dy j*dy j) by omega))
  unfold BA
  dsimp only
  positivity
 have hd:
   Aj L (dy j)
      A8 Kb AU Ko
      AC A1*
     Ax j*
     BA L N (dy j)
      AC A1≤
    (B0 Kb Ko*
      log (dy j:ℝ)^
       AB*
      log (L:ℝ)^
       (-AB))*
     Ax j*
     (Co*
      (N/(dy j*dy j):ℕ)*
      log ((min (dy j)
       (N/(dy j*dy j)):ℕ):ℝ)^
        AG*
      log (L:ℝ)^(-AT)):=by
  calc
   _≤
    (B0 Kb Ko*
      log (dy j:ℝ)^
       AB*
      log (L:ℝ)^
       (-AB))*
     Ax j*
     BA L N (dy j)
      AC A1:=
    mul_le_mul_of_nonneg_right
     (mul_le_mul_of_nonneg_right hZ hN) hc
   _≤ _:=
    mul_le_mul_of_nonneg_left hb
     (mul_nonneg ha hN)
 have hI:=Gs N j
 have hH:
   (dy j:ℝ)^2*
     (N/(dy j*dy j):ℕ)≤
    (N:ℝ):=by
  have hK:
    (((dy j*dy j)*
     (N/(dy j*dy j)):ℕ):ℝ)≤
      (N:ℝ):=by exact_mod_cast hI
  simpa [pow_two] using hK
 have hY:
   log (L:ℝ)^CW=
    log (L:ℝ)^(-AB)*
     log (L:ℝ)^(-AT)*
     log (L:ℝ)^AG:=by
  rw [show CW=
    ((-AB)+(-AT))+
     AG by
   unfold CW
    AG
   ring,
   Real.rpow_add hR,Real.rpow_add hR]
 calc
  _≤
   (B0 Kb Ko*
     log (dy j:ℝ)^
      AB*
     log (L:ℝ)^
      (-AB))*
    Ax j*
    (Co*
     (N/(dy j*dy j):ℕ)*
     log ((min (dy j)
      (N/(dy j*dy j)):ℕ):ℝ)^
       AG*
     log (L:ℝ)^(-AT)):=hd
  _≤
   C6 Kb*
    A1^Ko*(N:ℝ)*
    log (L:ℝ)^CW*
    ((((j+1:ℕ):ℝ)^2)/
     (((j+1:ℕ):ℝ)^8)):=by
   unfold Ax
   rw [hY]
   unfold B0
    C6
   let A:ℝ:=
    AC^Kb*
     (5:ℝ)^AB
   let B:ℝ:=A1^Ko
   let C:ℝ:=Co
   let Q:ℝ:=
    log (L:ℝ)^(-AB)*
     log (L:ℝ)^(-AT)
   have hA:0≤ A:=by
    dsimp [A]
    exact mul_nonneg
     (Real.rpow_nonneg
      (by linarith [By]) _)
     (Real.rpow_nonneg (by norm_num) _)
   have hB:0≤ B:=by
    dsimp [B]
    exact Real.rpow_nonneg
     (by linarith [BT]) _
   have hC:0≤ C:=by
    exact G3.le
   have hF:0≤ Q:=by
    dsimp [Q]
    exact mul_nonneg
     (Real.rpow_nonneg hR.le _)
     (Real.rpow_nonneg hR.le _)
   have hM:
     0≤ (((j+1:ℕ):ℝ)^8):=by positivity
   have hW:
     0≤ log (dy j:ℝ)^
      AB:=
    Real.rpow_nonneg
     (log_pos (by exact_mod_cast (show
      1<dy j by omega))).le _
   have hV:
     0≤ log ((min (dy j)
      (N/(dy j*dy j)):ℕ):ℝ)^
       AG:=
    Real.rpow_nonneg hU.le _
   calc
    _=
     (9*A*B*C)*
      ((dy j:ℝ)^2*
       (N/(dy j*dy j):ℕ))*
      log (dy j:ℝ)^
       AB*
      log ((min (dy j)
       (N/(dy j*dy j)):ℕ):ℝ)^
        AG*
      Q/
      (((j+1:ℕ):ℝ)^8):=by
       dsimp [Q]
       ring
    _≤
     (9*A*B*C)*(N:ℝ)*
      log (dy j:ℝ)^
       AB*
      log ((min (dy j)
       (N/(dy j*dy j)):ℕ):ℝ)^
        AG*
      Q/
      (((j+1:ℕ):ℝ)^8):=by
       gcongr
    _≤
     (9*A*B*C)*(N:ℝ)*
      (((j+1:ℕ):ℝ)^2)*
      log ((min (dy j)
       (N/(dy j*dy j)):ℕ):ℝ)^
        AG*
      Q/
      (((j+1:ℕ):ℝ)^8):=by
       gcongr
    _≤
     (9*A*B*C)*(N:ℝ)*
      (((j+1:ℕ):ℝ)^2)*
      log (L:ℝ)^AG*
      Q/
      (((j+1:ℕ):ℝ)^8):=by
       gcongr
    _=
     (9*A*C)*B*(N:ℝ)*
      (log (L:ℝ)^(-AB)*
       log (L:ℝ)^(-AT)*
       log (L:ℝ)^AG)*
      (((j+1:ℕ):ℝ)^2/
       (((j+1:ℕ):ℝ)^8)):=by
       dsimp [Q]
       ring
lemma Gu (j:ℕ):
  (((j+1:ℕ):ℝ)^(-6:ℝ))*
    log (((j+1:ℕ):ℝ))^(0:ℝ)=
   (((j+1:ℕ):ℝ)^2)/
    (((j+1:ℕ):ℝ)^8):=by
 have hx:(0:ℝ)<((j+1:ℕ):ℝ):=by positivity
 rw [Real.rpow_zero,mul_one,Real.rpow_neg hx.le]
 field_simp
 simp
lemma QJ
  {ε:ℝ} (hε:0<ε):
  ∃ J:ℕ,∀ J'≥ J,∀ M:ℕ,
   (∑j∈Ico J' M,
    (((j+1:ℕ):ℝ)^2)/
     (((j+1:ℕ):ℝ)^8))<ε:=by
 obtain ⟨J,hJ⟩:=
  Io
   (p:=-6) (m:=0) (by norm_num) (by norm_num) hε
 refine ⟨J,?_⟩
 intro J' hA M
 simpa only [Gu] using hJ J' hA M
def Bl
  (L N:ℕ) (Kb Ko:ℝ) (j:ℕ):ℝ:=
 if Bn L N j then
  Aj L (dy j)
    A8 Kb AU Ko
    AC A1*
   Ax j*
   BA L N (dy j)
    AC A1
 else 0
lemma QK
  (Kb:ℝ) {ε:ℝ} (hε:0<ε):
  ∃ J:ℕ,∀ J'≥ J,∀ L N M:ℕ,3≤ L→
   (∑j∈Ico J' M,
    Bl
     L N Kb (A9 L) j)≤
    ε*
     (C6 Kb*
      A1^A9 L*(N:ℝ)*
      log (L:ℝ)^CW):=by
 obtain ⟨J,hJ⟩:=
  QJ hε
 refine ⟨J,?_⟩
 intro J' hB L N M hL
 let C:ℝ:=
  C6 Kb*
   A1^A9 L*(N:ℝ)*
   log (L:ℝ)^CW
 have hD:
   0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hA:0≤ C:=by
  dsimp [C]
  exact mul_nonneg
   (mul_nonneg
    (mul_nonneg (JE Kb).le
     (Real.rpow_nonneg
      (by linarith [BT]) _))
    (Nat.cast_nonneg N))
   (Real.rpow_nonneg hD.le _)
 have hE:
   ∀ j:ℕ,
    Bl
      L N Kb (A9 L) j≤
     C*((((j+1:ℕ):ℝ)^2)/
      (((j+1:ℕ):ℝ)^8)):=by
  intro j
  unfold Bl
  split_ifs with hC
  ·simpa [C,mul_assoc] using
    (QI
     (Kb:=Kb) (Ko:=A9 L) hL hC)
  ·exact mul_nonneg hA (div_nonneg (by positivity) (by positivity))
 have hF:
   (∑j∈Ico J' M,
    (((j+1:ℕ):ℝ)^2)/
     (((j+1:ℕ):ℝ)^8))≤ ε:=
  (hJ J' hB M).le
 calc
  (∑j∈Ico J' M,
    Bl
     L N Kb (A9 L) j)
    ≤
   ∑j∈Ico J' M,
    C*((((j+1:ℕ):ℝ)^2)/
     (((j+1:ℕ):ℝ)^8)):=by
      apply sum_le_sum
      intro j hj
      exact hE j
  _=
   C*(∑j∈Ico J' M,
    (((j+1:ℕ):ℝ)^2)/
     (((j+1:ℕ):ℝ)^8)):=by
      rw [mul_sum]
  _≤ C*ε:=mul_le_mul_of_nonneg_left hF hA
  _=ε*
     (C6 Kb*
      A1^A9 L*(N:ℝ)*
      log (L:ℝ)^CW):=by
   dsimp [C]
   ring
def EA
  (L N:ℕ) (qb qo:ℝ) (j:ℕ):ℝ:=
 if Bn L N j then
  BA L N (dy j) qb qo
 else
  (N/(dy j*dy j):ℕ)
lemma JG
  (L j:ℕ) (qb qo:ℝ):
  0≤ Ar L qb qo j+
   Ax j:=by
 unfold Ar Ax
 positivity
lemma F0
  {L N j:ℕ} {qb qo:ℝ}
  (hL:3≤ L) (hj:Bn L N j):
  0≤ BA L N (dy j) qb qo:=by
 have hA:
   3≤ N/(dy j*dy j):=
  hL.trans hj.2.2.2
 have hB:
   0<log (N/(dy j*dy j):ℕ):=
  log_pos (by exact_mod_cast (show
   1<N/(dy j*dy j) by omega))
 unfold BA
 dsimp only
 positivity
lemma QL
  {L N j:ℕ} {qb qo:ℝ} (hL:3≤ L):
  0≤ EA L N qb qo j:=by
 unfold EA
 split_ifs with hj
 ·exact F0 hL hj
 ·positivity
lemma QM
  {L N j:ℕ} {Ab Kb Ao Ko qb qo:ℝ}
  (hL:3≤ L) (hH:1<qb) (hI:1<qo)
  (hC:2≤ AD j)
  (hA:D6 L j)
  (hB:
   C4
     L (AD j) (dy j) (A6 j) qb qo≤
    Ar L qb qo j+
     Ax j):
  Dk L N Ab Kb Ao Ko qb qo j≤
   Aj L (dy j)
     Ab Kb Ao Ko qb qo*
    (Ar L qb qo j+
     Ax j)*
    EA L N qb qo j:=by
 have hG:
   0≤ Aj L (dy j)
    Ab Kb Ao Ko qb qo:=
  DU hL
   (by simpa [dy] using Nat.one_le_pow j 2 (by norm_num))
   hH hI
 have hF:
   0≤ Ar L qb qo j+
    Ax j:=
  JG L j qb qo
 by_cases hE:Bn L N j
 ·rw [Dk,if_pos hE,
   EA,if_pos hE]
  unfold Ft
  exact mul_le_mul_of_nonneg_right
   (mul_le_mul_of_nonneg_left hB hG)
   (F0 hL hE)
 ·rw [Dk,if_neg hE,
   Er,if_pos hA,
   EA,if_neg hE,
   Fu,
   OT hC]
  have hD:
    0≤ D5 L N (dy j) qb qo:=
   OU _ _ _
    (le_trans (by norm_num) hH.le)
    (le_trans (by norm_num) hI.le)
  calc
   Aj L (dy j) Ab Kb Ao Ko qb qo*
      C4 L (AD j)
       (dy j) (A6 j) qb qo*
      D5 L N (dy j) qb qo
     ≤
    Aj L (dy j) Ab Kb Ao Ko qb qo*
      (Ar L qb qo j+
       Ax j)*
      D5 L N (dy j) qb qo:=
    mul_le_mul_of_nonneg_right
     (mul_le_mul_of_nonneg_left hB hG) hD
   _≤
    Aj L (dy j) Ab Kb Ao Ko qb qo*
      (Ar L qb qo j+
       Ax j)*
      (N/(dy j*dy j):ℕ):=
    mul_le_mul_of_nonneg_left
     (QE hH hI)
     (mul_nonneg hG hF)
lemma QN
  {L N j:ℕ} {Ab Kb Ao Ko qb qo:ℝ}
  (hL:3≤ L) (hE:1<qb) (hF:1<qo)
  (hC:2≤ AD j)
  (hA:D6 L j)
  (hB:
   C4
     L (AD j) (dy j) (A6 j) qb qo≤
    Ar L qb qo j+
     Ax j):
  BP L N Ab Kb Ao Ko qb qo j≤
   Aj L (dy j)
     Ab Kb Ao Ko qb qo*
    (Ar L qb qo j+
     Ax j)*
    EA L N qb qo j:=by
 by_cases hD:16*dy j<L
 ·rw [BP,if_pos hD]
  exact mul_nonneg
   (mul_nonneg
    (DU hL
     (by simpa [dy] using
      Nat.one_le_pow j 2 (by norm_num))
     hE hF)
    (JG L j qb qo))
   (QL hL)
 ·rw [BP,if_neg hD]
  exact QM
   hL hE hF hC hA hB
def Do (j:ℕ):Prop:=
 DK j≤
   1/(((j+1:ℕ):ℝ)^8)∧
  Dh j≤
   (dy j:ℝ)^2/
    (((j+1:ℕ):ℝ)^8)
instance mixedCanonicalScheduleErrorsHoldDecidable (j:ℕ):
  Decidable (Do j):=
 Classical.propDecidable _
def Bf
  (L N:ℕ) (Kb Ko:ℝ) (j:ℕ):ℝ:=
 if Do j∧
   32*A6 j≤ j∧
   L≤ 16*dy j∧
   Bn L N j then
  if dy j≤
    N/(dy j*dy j) then
   0
  else
   Aj L (dy j)
     A8 Kb AU Ko
     AC A1*
    Ar L
     AC A1 j*
    BA L N (dy j)
     AC A1
 else
  BP
   L N A8 Kb AU Ko
    AC A1 j
lemma QO
  {L N j:ℕ} {Kb Ko:ℝ} (hL:3≤ L):
  0≤ CY L N Kb Ko j:=by
 unfold CY
 split_ifs with hj
 ·rcases hj with ⟨_hdom,_hnear,hA,_hbulk⟩
  exact mul_nonneg
   (mul_nonneg
    (DU hL
     (by simpa [dy] using
      Nat.one_le_pow j 2 (by norm_num))
     By
     BT)
    (by unfold Ar;positivity))
   (F0 hL hA)
 ·norm_num
lemma QP
  {L N j:ℕ} {Kb Ko:ℝ} (hL:3≤ L):
  0≤ Bl L N Kb Ko j:=by
 unfold Bl
 split_ifs with hA
 ·exact mul_nonneg
   (mul_nonneg
    (DU hL
     (by simpa [dy] using
      Nat.one_le_pow j 2 (by norm_num))
     By
     BT)
    (by unfold Ax;positivity))
   (F0 hL hA)
 ·norm_num
lemma QQ
  {L N j:ℕ} {Kb Ko:ℝ} (hL:3≤ L):
  BP
    L N A8 Kb AU Ko
     AC A1 j≤
   CY L N Kb Ko j+
    Bl L N Kb Ko j+
    Bf L N Kb Ko j:=by
 have hC:=
  QO
   (L:=L) (N:=N) (j:=j) (Kb:=Kb) (Ko:=Ko) hL
 have hE:=
  QP
   (L:=L) (N:=N) (j:=j) (Kb:=Kb) (Ko:=Ko) hL
 by_cases hN:
   Do j∧
    32*A6 j≤ j∧
    L≤ 16*dy j∧
    Bn L N j
 ·rcases hN with
   ⟨hF,hD,hH,hG⟩
  have hI:¬16*dy j<L:=by omega
  have hA:
    C4 L (AD j)
      (dy j) (A6 j)
      AC A1≤
     Ar L
       AC A1 j+
      Ax j:=
   JA
    hF.1 hF.2
  have hJ:
    0≤ Aj L (dy j)
     A8 Kb AU Ko
     AC A1:=
   DU hL
    (by simpa [dy] using
     Nat.one_le_pow j 2 (by norm_num))
    By BT
  have hM:
    0≤ BA L N (dy j)
     AC A1:=
   F0 hL hG
  have hK:
    BP
      L N A8 Kb AU Ko
       AC A1 j≤
     Aj L (dy j)
       A8 Kb AU Ko
       AC A1*
      Ar L
       AC A1 j*
      BA L N (dy j)
       AC A1+
     Aj L (dy j)
       A8 Kb AU Ko
       AC A1*
      Ax j*
      BA L N (dy j)
       AC A1:=by
   rw [BP,if_neg hI,
    Dk,if_pos hG]
   unfold Ft
   calc
    _≤
     Aj L (dy j)
       A8 Kb AU Ko
       AC A1*
      (Ar L
        AC A1 j+
       Ax j)*
      BA L N (dy j)
       AC A1:=
     mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA hJ) hM
    _=_:=by ring
  by_cases hB:
    dy j≤
     N/(dy j*dy j)
  ·unfold CY
    Bl
    Bf
   rw [if_pos ⟨hD,hH,hG,hB⟩,
    if_pos hG,if_pos
     ⟨hF,hD,hH,hG⟩,if_pos hB]
   linarith
  ·unfold CY
    Bl
    Bf
   rw [if_neg (by
     intro h
     exact hB h.2.2.2),
    if_pos hG,if_pos
     ⟨hF,hD,hH,hG⟩,if_neg hB]
   linarith
 ·unfold Bf
  rw [if_neg hN]
  linarith
lemma QR
  {L N M:ℕ} {Kb Ko:ℝ} (hL:3≤ L):
  (∑j∈range M,
   BP
    L N A8 Kb AU Ko
     AC A1 j)≤
   (∑j∈range M,
    CY L N Kb Ko j)+
   (∑j∈range M,
    Bl L N Kb Ko j)+
   ∑j∈range M,
    Bf L N Kb Ko j:=by
 calc
  _≤ ∑j∈range M,
    (CY L N Kb Ko j+
     Bl L N Kb Ko j+
     Bf L N Kb Ko j):=by
   apply sum_le_sum
   intro j hj
   exact QQ hL
  _=_:=by
   rw [sum_add_distrib,sum_add_distrib]
lemma QS
  (J:ℕ) (Kb:ℝ):
  ∀ᶠ L:ℕ in atTop,∀ N:ℕ,
   (∑j∈range J,
    Bf
     L N Kb (A9 L) j)=0:=by
 filter_upwards
  [eventually_gt_atTop (16*dy J)] with L hA
 intro N
 apply sum_eq_zero
 intro j hj
 have hB:j≤ J:=
  Nat.le_of_lt (mem_range.mp hj)
 have hD:
   16*dy j<L:=
  (Nat.mul_le_mul_left 16 (Dl hB)).trans_lt hA
 have hC:¬L≤ 16*dy j:=by omega
 unfold Bf
 rw [if_neg (by
   intro h
   exact hC h.2.2.1)]
 rw [BP,if_pos hD]
end
end E3.A3

-- MixedMainSummation
namespace E3.A3
open Filter Finset Real
open scoped BigOperators
section
def AJ:ℝ:=1/10000
lemma JH:
  0<AJ:=by
 norm_num [AJ]
lemma FN:
  AS+AJ< -1:=by
 unfold AS AJ
  A8 AU
  AC A1
 norm_num at ⊢
 nlinarith [E3.Ie,E3.Fv]
lemma JI:
  Bk*log A1+
    AJ<1:=by
 unfold Bk A1 AJ
 norm_num at ⊢
 nlinarith [E3.Fv]
def BL (L:ℕ):ℕ:=Nat.log 2 L-4
lemma G5
  {L j:ℕ} (hB:L≤ 16*dy j):
  BL L≤ j:=by
 have hA:=
  Nat.log_mono_right (b:=2) hB
 have hC:
   16*dy j=2^(j+4):=by
  simp [dy,pow_add,mul_comm]
 rw [hC,Nat.log_pow (by norm_num:1<2)] at hA
 unfold BL
 omega
lemma Gv (H:ℕ):
  ∀ᶠ L:ℕ in atTop,H≤ BL L:=by
 filter_upwards [eventually_ge_atTop (2^(H+4))] with L hL
 have hA:
   H+4≤ Nat.log 2 L:=by
  simpa [Nat.log_pow (by norm_num:1<2)] using
   (Nat.log_mono_right (b:=2) hL)
 unfold BL
 omega
lemma JJ
  {L:ℕ} (hL:3≤ L)
  (hD:9≤ Nat.log 2 L):
  log (L:ℝ)/(2*log 2)≤
   (BL L:ℝ):=by
 let n:ℕ:=Nat.log 2 L
 have hA:0<log (2:ℝ):=log_pos (by norm_num)
 have hG:
   L<2^(n+1):=by
  dsimp [n]
  exact Nat.lt_pow_succ_log_self (by norm_num) L
 have hH:
   (L:ℝ)<((2^(n+1):ℕ):ℝ):=by
  exact_mod_cast hG
 have hB:
   log (L:ℝ)<
    log (((2^(n+1):ℕ):ℝ)):=
  Real.strictMonoOn_log
   (by
    simpa only [Set.mem_Ioi] using
     (show (0:ℝ)<(L:ℝ) by positivity))
   (by
    simpa only [Set.mem_Ioi] using
     (show (0:ℝ)<((2^(n+1):ℕ):ℝ) by
      positivity))
   hH
 have hC:
   log (((2^(n+1):ℕ):ℝ))=
    ((n+1:ℕ):ℝ)*log 2:=by
  norm_cast at hB ⊢
  simp [Real.log_pow]
 rw [hC] at hB
 have hE:9≤ n:=by simpa [n] using hD
 have hF:(9:ℝ)≤ (n:ℝ):=by
  exact_mod_cast hE
 have hI:
   ((n-4:ℕ):ℝ)=(n:ℝ)-4:=by
  rw [Nat.cast_sub (by omega:4≤ n)]
  norm_num
 change log (L:ℝ)/(2*log 2)≤ ((n-4:ℕ):ℝ)
 rw [hI]
 apply (div_le_iff₀ (mul_pos (by norm_num) hA)).2
 push_cast at hB
 nlinarith
lemma QT:
  ∀ᶠ j:ℕ in atTop,
   (((j+1:ℕ):ℝ)^AS)*
     log (((j+1:ℕ):ℝ))^(4:ℝ)≤
    (((j+1:ℕ):ℝ)^
     (AS+AJ)):=by
 filter_upwards
  [FI
   (4:ℝ) JH] with j hj
 have hx:(0:ℝ)<((j+1:ℕ):ℝ):=by positivity
 calc
  (((j+1:ℕ):ℝ)^AS)*
     log (((j+1:ℕ):ℝ))^(4:ℝ)
    ≤
   (((j+1:ℕ):ℝ)^AS)*
    (((j+1:ℕ):ℝ)^AJ):=
   mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hx.le _)
  _=(((j+1:ℕ):ℝ)^
     (AS+AJ)):=by
   rw [←Real.rpow_add hx]
def Cg:ℝ:=
 CX*
  CV
   (AS+AJ)*
  (1/(2*log 2))^
   (AS+AJ+1)
lemma QU:
  0<Cg:=by
 unfold Cg
 exact mul_pos
  (mul_pos FM
   (Gp
    FN))
  (Real.rpow_pos_of_pos
   (by positivity [log_pos (by norm_num:(1:ℝ)<2)]) _)
lemma QV
  (Kb:ℝ):
  ∀ᶠ L:ℕ in atTop,∀ N M:ℕ,
   (∑j∈range M,
    CY
     L N Kb (A9 L) j)≤
    B1 Kb*
     A1^A9 L*(N:ℝ)*
     Cg*
     log (L:ℝ)^(-2+AJ):=by
 rcases eventually_atTop.1
   QT with ⟨H,hH⟩
 filter_upwards
  [eventually_ge_atTop 3,
   Gv (max H 1),
   eventually_ge_atTop (2^9)] with L hL hV hB
 intro N M
 have hO:
   9≤ Nat.log 2 L:=by
  have h:=
   Nat.log_mono_right (b:=2) hB
  rw [Nat.log_pow (by norm_num:1<2)] at h
  exact h
 have hX:H≤ BL L:=
  (le_max_left H 1).trans hV
 have hW:1≤ BL L:=
  (le_max_right H 1).trans hV
 let C:ℝ:=
  B1 Kb*
   A1^A9 L*(N:ℝ)*
   log (L:ℝ)^BF
 have hN:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hA:0≤ C:=by
  dsimp [C]
  exact mul_nonneg
   (mul_nonneg
    (mul_nonneg (ES Kb).le
     (Real.rpow_nonneg
      (by linarith [BT]) _))
    (Nat.cast_nonneg N))
   (Real.rpow_nonneg hN.le _)
 have hT:
   ∀ j:ℕ,
    CY
      L N Kb (A9 L) j≤
     if L≤ 16*dy j then
      C*CX*
       ((((j+1:ℕ):ℝ)^
         AS)*
        log (((j+1:ℕ):ℝ))^(4:ℝ))
     else 0:=by
  intro j
  by_cases hR:L≤ 16*dy j
  ·rw [if_pos hR]
   unfold CY
   split_ifs with hj
   ·rcases hj with ⟨hE,_hnear,hG,hD⟩
    simpa [C,mul_assoc] using
     (QH
      (Kb:=Kb) (Ko:=A9 L)
      hL hE hR hG hD)
   ·exact mul_nonneg
     (mul_nonneg hA FM.le)
     (mul_nonneg
      (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (Real.log_natCast_nonneg _) _))
  ·rw [if_neg hR]
   unfold CY
   rw [if_neg (by
    intro hj
    exact hR hj.2.1)]
 have hU:
   (∑j∈range M,
     if L≤ 16*dy j then
      (((j+1:ℕ):ℝ)^AS)*
       log (((j+1:ℕ):ℝ))^(4:ℝ)
     else 0)≤
    ∑j∈Ico (BL L) M,
     (((j+1:ℕ):ℝ)^
      (AS+AJ)):=by
  calc
   _=
     ∑j∈(range M).filter
       (fun j↦L≤ 16*dy j),
      (((j+1:ℕ):ℝ)^AS)*
       log (((j+1:ℕ):ℝ))^(4:ℝ):=by
     rw [sum_filter]
   _≤
     ∑j∈(range M).filter
       (fun j↦L≤ 16*dy j),
      (((j+1:ℕ):ℝ)^
       (AS+AJ)):=by
     apply sum_le_sum
     intro j hj
     exact hH j
      (hX.trans
       (G5
        (mem_filter.mp hj).2))
   _≤
     ∑j∈Ico (BL L) M,
      (((j+1:ℕ):ℝ)^
       (AS+AJ)):=by
     apply sum_le_sum_of_subset_of_nonneg
     ·intro j hj
      rw [mem_filter] at hj
      exact mem_Ico.mpr
       ⟨G5 hj.2,
        mem_range.mp hj.1⟩
     ·intro j hJ hK
      exact Real.rpow_nonneg (by positivity) _
 have hZ:=
  J2
   FN hW
   (M:=M)
 have hQ:=
  JJ hL hO
 have hF:
   AS+
     AJ+1<0:=by
  linarith [FN]
 have hP:
   0<log (L:ℝ)/(2*log 2):=by
  positivity [log_pos (by norm_num:(1:ℝ)<2)]
 have hI:
   0<(1/(2*log 2):ℝ):=by
  positivity [log_pos (by norm_num:(1:ℝ)<2)]
 have hY:
   (BL L:ℝ)^
     (AS+
      AJ+1)≤
    (1/(2*log 2))^
      (AS+
       AJ+1)*
     log (L:ℝ)^
      (AS+
       AJ+1):=by
  have hC:=
   Real.rpow_le_rpow_of_nonpos
    hP hQ hF.le
  calc
   (BL L:ℝ)^
      (AS+
       AJ+1)
     ≤
    (log (L:ℝ)/(2*log 2))^
      (AS+
       AJ+1):=hC
   _=
    (1/(2*log 2))^
      (AS+
       AJ+1)*
     log (L:ℝ)^
      (AS+
       AJ+1):=by
    rw [show log (L:ℝ)/(2*log 2)=
      (1/(2*log 2))*log (L:ℝ) by ring,
     Real.mul_rpow hI.le hN.le]
 have hS:
   BF+
     (AS+
      AJ+1)=
    -2+AJ:=by
  calc
   BF+
      (AS+
       AJ+1)=
     (BF+
      (AM+
       AG+1))+
      AJ:=by
       rw [←Ew]
       ring
   _=-2+AJ:=by
    rw [QD]
 calc
  (∑j∈range M,
    CY
     L N Kb (A9 L) j)
    ≤
   ∑j∈range M,
    if L≤ 16*dy j then
     C*CX*
      ((((j+1:ℕ):ℝ)^
        AS)*
       log (((j+1:ℕ):ℝ))^(4:ℝ))
    else 0:=by
     apply sum_le_sum
     intro j hj
     exact hT j
  _=
   (C*CX)*
    (∑j∈range M,
     if L≤ 16*dy j then
      (((j+1:ℕ):ℝ)^AS)*
       log (((j+1:ℕ):ℝ))^(4:ℝ)
     else 0):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    split_ifs<;>ring
  _≤
   (C*CX)*
    (∑j∈Ico (BL L) M,
     (((j+1:ℕ):ℝ)^
      (AS+AJ))):=
   mul_le_mul_of_nonneg_left hU
    (mul_nonneg hA FM.le)
  _≤
   (C*CX)*
    (CV
      (AS+AJ)*
     (BL L:ℝ)^
      (AS+
       AJ+1)):=
   mul_le_mul_of_nonneg_left hZ
    (mul_nonneg hA FM.le)
  _≤
   (C*CX)*
    (CV
      (AS+AJ)*
     ((1/(2*log 2))^
       (AS+
        AJ+1)*
      log (L:ℝ)^
       (AS+
        AJ+1))):=by
   apply mul_le_mul_of_nonneg_left _
    (mul_nonneg hA FM.le)
   exact mul_le_mul_of_nonneg_left hY
    (Gp
     FN).le
  _=
   B1 Kb*
     A1^A9 L*(N:ℝ)*
     Cg*
     log (L:ℝ)^(-2+AJ):=by
   unfold C Cg
   have hM:
     log (L:ℝ)^BF*
       log (L:ℝ)^
        (AS+
         AJ+1)=
      log (L:ℝ)^(-2+AJ):=by
    rw [←Real.rpow_add hN,hS]
   rw [show
    B1 Kb*
       A1^A9 L*(N:ℝ)*
       log (L:ℝ)^BF*
       CX*
       (CV
         (AS+
          AJ)*
        ((1/(2*log 2))^
          (AS+
           AJ+1)*
         log (L:ℝ)^
          (AS+
           AJ+1)))=
      (B1 Kb*
       A1^A9 L*(N:ℝ)*
       CX*
       CV
        (AS+
         AJ)*
       (1/(2*log 2))^
        (AS+
         AJ+1))*
       (log (L:ℝ)^BF*
        log (L:ℝ)^
         (AS+
          AJ+1)) by ring,
    hM]
   ring
lemma JK:
  Bk*log A1<
   AB:=by
 have hA:
   log (2:ℝ)<log AC:=
  Real.strictMonoOn_log
   (by norm_num)
   (by
    simpa only [Set.mem_Ioi] using
     (show (0:ℝ)<AC by
      linarith [By]))
   (by norm_num [AC])
 norm_num [AC] at hA
 change
  (3.3912:ℝ)*log (1.34288:ℝ)<
   (1.000001:ℝ)*log (2.48933:ℝ)+
    (1.16312:ℝ)*log (1.34288:ℝ)
 norm_num at ⊢
 nlinarith [Real.log_two_gt_d9,E3.Fv]
lemma QW
  {L N J:ℕ} {Kb:ℝ}
  (hA:dy J<L):
  (∑j∈range J,
   Bl
    L N Kb (A9 L) j)=0:=by
 apply sum_eq_zero
 intro j hj
 unfold Bl
 rw [if_neg]
 intro hB
 have hC:j≤ J:=Nat.le_of_lt (mem_range.mp hj)
 have hD:dy j≤ dy J:=
  Dl hC
 exact (Nat.not_le_of_gt (hD.trans_lt hA)) hB.2.1
end
end E3.A3

-- MixedTerminalSummation
namespace E3.A3
open Filter Finset Real Topology
open scoped BigOperators
section
def BV
  (L N:ℕ) (Kb Ko:ℝ) (j:ℕ):ℝ:=
 if 32*A6 j≤ j∧
   L≤ 16*dy j∧
   Bn L N j∧
   N/(dy j*dy j)<dy j then
  Aj L (dy j)
    A8 Kb AU Ko
    AC A1*
   Ar L
    AC A1 j*
   BA L N (dy j)
    AC A1
 else 0
lemma QX
  {L N j:ℕ} {Kb Ko:ℝ} (hL:3≤ L):
  0≤ BV L N Kb Ko j:=by
 unfold BV
 split_ifs with hj
 ·exact mul_nonneg
   (mul_nonneg
    (DU hL
     (by
      simpa [dy] using
       Nat.one_le_pow j 2 (by norm_num))
     By BT)
    (by
     unfold Ar
     positivity))
   (F0 hL hj.2.2.1)
 ·norm_num
def D9:ℝ:=
 (2/log (2:ℝ))^(-AM)
lemma F1:
  0<D9:=by
 unfold D9
 positivity [Real.log_pos (by norm_num:(1:ℝ)<2)]
lemma JL
  {j:ℕ} (hj:1≤ j):
  log (dy j:ℝ)^AM≤
   D9*
    (((j+1:ℕ):ℝ)^AM):=by
 have hB:0<log (2:ℝ):=Real.log_pos (by norm_num)
 have hC:0<log (dy j:ℝ):=by
  rw [DP]
  positivity
 have hH:(1:ℝ)≤ 2/log (2:ℝ):=by
  apply (le_div_iff₀ hB).2
  linarith [Real.log_two_lt_d9]
 have hD:
   (((j+1:ℕ):ℝ))/log (dy j:ℝ)≤
    2/log (2:ℝ):=by
  rw [div_le_div_iff₀ hC hB,DP]
  push_cast
  have hA:(1:ℝ)≤ j:=by exact_mod_cast hj
  nlinarith
 have hE:=
  Cl
   (by positivity:(0:ℝ)<((j+1:ℕ):ℝ))
   hC hH
   (by
    linarith [J8]:
     0≤ -AM)
   hD
 unfold D9
 simpa using hE
def EB:ℝ:=
 (1/2:ℝ)^AG*
  log (2:ℝ)^AG
lemma JM:
  0<EB:=by
 unfold EB
 exact mul_pos
  (Real.rpow_pos_of_pos (by norm_num) _)
  (Real.rpow_pos_of_pos
   (Real.log_pos (by norm_num:(1:ℝ)<2)) _)
lemma QY
  {Q j:ℕ}
  (hY:2≤ Q/dy j^2):
  log (Q/dy j^2:ℕ)^
     AG≤
   EB*
    (((Ai Q j+1:ℕ):ℝ)^
     AG):=by
 let k:ℕ:=Ai Q j
 have hk:1≤ k:=by
  dsimp [k]
  exact Gm hY
 have hE:0<log (2:ℝ):=Real.log_pos (by norm_num)
 have hC:(0:ℝ)<(k:ℝ):=by exact_mod_cast hk
 have hF:
   (k:ℝ)*log 2≤ log (Q/dy j^2:ℕ):=by
  simpa [k] using Iq hY
 have hA:
   log (Q/dy j^2:ℕ)^
     AG≤
    ((k:ℝ)*log 2)^AG:=
  Real.rpow_le_rpow_of_nonpos
   (mul_pos hC hE) hF
   G1.le
 have hB:
   (((k+1:ℕ):ℝ)/2)≤ (k:ℝ):=by
  apply (div_le_iff₀ (by norm_num:(0:ℝ)<2)).2
  exact_mod_cast (show k+1≤ k*2 by omega)
 have hD:
   (k:ℝ)^AG≤
    (((k+1:ℕ):ℝ)/2)^
     AG:=
  Real.rpow_le_rpow_of_nonpos
   (by positivity) hB G1.le
 calc
  log (Q/dy j^2:ℕ)^
     AG
    ≤ ((k:ℝ)*log 2)^
      AG:=hA
  _=
    log 2^AG*
     (k:ℝ)^AG:=by
   rw [Real.mul_rpow hC.le hE.le]
   ring
  _≤
    log 2^AG*
     ((((k+1:ℕ):ℝ)/2)^
      AG):=
   mul_le_mul_of_nonneg_left hD
    (Real.rpow_nonneg hE.le _)
  _=
    EB*
     (((k+1:ℕ):ℝ)^
      AG):=by
   unfold EB
   rw [show (((k+1:ℕ):ℝ)/2)=
     (1/2:ℝ)*(((k+1:ℕ):ℝ)) by ring,
    Real.mul_rpow (by norm_num) (by positivity)]
   ring
def Dp:ℝ:=
 D9*
  EB*
  Cp
lemma JN:
  0<Dp:=by
 unfold Dp
 positivity [F1,
  JM,
  G4]
lemma QZ
  {L N j:ℕ} {Kb Ko:ℝ} (hL:3≤ L):
  BV L N Kb Ko j≤
   B1 Kb*
    A1^Ko*(N:ℝ)*
    log (L:ℝ)^BF*
    Dp*
    ((((j+1:ℕ):ℝ)^AM)*
     (((Ai N j+1:ℕ):ℝ)^
      AG)*
     log (((j+1:ℕ):ℝ))^(4:ℝ)):=by
 unfold BV
 split_ifs with hj
 ·rcases hj with ⟨hF,hP,hH,hT⟩
  have hD:=
   JC
    (Kb:=Kb) (Ko:=Ko) hL hF hP hH
  have hJ:1≤ j:=by
   have hz:=hH.1
   by_contra hI
   have:j=0:=Nat.eq_zero_of_not_pos hI
   subst j
   simp [AD,Bv,A6,
    AV] at hz
  have hB:
    2≤ N/dy j^2:=by
   have:=hH.2.2.2
   simpa [pow_two] using (show
    2≤ N/(dy j*dy j) by omega)
  have hC:
    2≤ N/(dy j*dy j):=by
   simpa [pow_two] using hB
  have hO:
    min (dy j)
      (N/(dy j*dy j))=
     N/(dy j*dy j):=
   min_eq_right hT.le
  have hG:=JL hJ
  have hR:=
   QY
    (Q:=N) (j:=j) hB
  have hN:=Gt hJ
  have hE:
    0≤ B1 Kb*
      A1^Ko*(N:ℝ)*
      log (L:ℝ)^BF:=by
   exact mul_nonneg
    (mul_nonneg
     (mul_nonneg (ES Kb).le
      (Real.rpow_nonneg
       (by linarith [BT]) _))
     (Nat.cast_nonneg N))
    (Real.rpow_nonneg
     (log_pos (by exact_mod_cast (show 1<L by omega))).le _)
  rw [hO] at hD
  have hS:
    log (N/(dy j*dy j):ℕ)^
       AG≤
     EB*
      (((Ai N j+1:ℕ):ℝ)^
       AG):=by
   simpa [pow_two] using hR
  have hQ:
    log (dy j:ℝ)^AM*
      log (N/(dy j*dy j):ℕ)^
       AG*
      A4 j^(2:ℝ)≤
     Dp*
      ((((j+1:ℕ):ℝ)^
        AM)*
       (((Ai N j+1:ℕ):ℝ)^
        AG)*
       log (((j+1:ℕ):ℝ))^(4:ℝ)):=by
   calc
    _≤
      (D9*
        (((j+1:ℕ):ℝ)^
         AM))*
       (EB*
        (((Ai N j+1:ℕ):ℝ)^
         AG))*
       (Cp*
        log (((j+1:ℕ):ℝ))^(4:ℝ)):=by
     have hM:
       0<log
         (N/(dy j*dy j):ℕ):=
      log_pos (by
       exact_mod_cast
        (show 1<N/
          (dy j*dy j) by
         exact lt_of_lt_of_le (by norm_num) hC))
     have hA:=
      mul_le_mul hG hS
       (Real.rpow_nonneg hM.le _)
       (mul_nonneg
        F1.le
        (Real.rpow_nonneg (by positivity) _))
     exact mul_le_mul hA hN
      (Real.rpow_nonneg
       (zero_le_one.trans (Br j)) _)
      (mul_nonneg
       (mul_nonneg
        F1.le
        (Real.rpow_nonneg (by positivity) _))
       (mul_nonneg
        JM.le
        (Real.rpow_nonneg (by positivity) _)))
   _=_:=by
    unfold Dp
    ring
  exact hD.trans
   (by
    calc
     _=
       (B1 Kb*
         A1^Ko*(N:ℝ)*
         log (L:ℝ)^BF)*
        (log (dy j:ℝ)^
          AM*
         log (N/
          (dy j*dy j):ℕ)^
           AG*
         A4 j^(2:ℝ)):=by ring
     _≤
       (B1 Kb*
         A1^Ko*(N:ℝ)*
         log (L:ℝ)^BF)*
        (Dp*
         ((((j+1:ℕ):ℝ)^
           AM)*
          (((Ai N j+1:ℕ):ℝ)^
           AG)*
          log (((j+1:ℕ):ℝ))^(4:ℝ))):=
      mul_le_mul_of_nonneg_left hQ hE
     _=_:=by ring)
 ·have hE:
    0≤ B1 Kb*
      A1^Ko*(N:ℝ)*
      log (L:ℝ)^BF*
      Dp:=by
   have hK:
     0<log (L:ℝ):=
    log_pos (by exact_mod_cast (show 1<L by omega))
   exact mul_nonneg
    (mul_nonneg
     (mul_nonneg
      (mul_nonneg (ES Kb).le
       (Real.rpow_nonneg
        (by linarith [BT]) _))
      (Nat.cast_nonneg N))
     (Real.rpow_nonneg hK.le _))
    JN.le
  exact mul_nonneg hE
   (mul_nonneg
    (mul_nonneg (Real.rpow_nonneg (by positivity) _)
     (Real.rpow_nonneg (by positivity) _))
    (Real.rpow_nonneg (Real.log_natCast_nonneg _) _))
def F2:ℝ:=
 -(AS+1)/2
lemma Qa:
  0<F2:=by
 unfold F2
 linarith [FL]
def Ay:ℝ:=
 AM+F2
lemma Qb:
  Ay<0:=by
 have hB:
   0<AG+1:=by
  linarith [G2]
 have hA:=J8
 have hC:
   AM+
     AG=
    AS:=
  Ew
 unfold Ay
  F2
 rw [←hC]
 linarith
lemma Qc:
  Ay+
    AG+1<0:=by
 unfold Ay
  F2
 have hA:=Ew
 linarith [FL]
def ET
  (L N M:ℕ):Finset ℕ:=
 (range M).filter (fun j↦
  32*A6 j≤ j∧
   L≤ 16*dy j∧
   Bn L N j∧
   N/(dy j*dy j)<dy j)
lemma Qd:
  ∀ᶠ j:ℕ in atTop,
   (((j+1:ℕ):ℝ)^AM)*
     log (((j+1:ℕ):ℝ))^(4:ℝ)≤
    (((j+1:ℕ):ℝ)^
     Ay):=by
 filter_upwards
  [FI
   (4:ℝ) Qa] with j hj
 have hx:(0:ℝ)<((j+1:ℕ):ℝ):=by positivity
 calc
  (((j+1:ℕ):ℝ)^AM)*
     log (((j+1:ℕ):ℝ))^(4:ℝ)
    ≤
   (((j+1:ℕ):ℝ)^AM)*
    (((j+1:ℕ):ℝ)^F2):=
   mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hx.le _)
  _=
   (((j+1:ℕ):ℝ)^
    Ay):=by
   rw [←Real.rpow_add hx]
   rfl
def FO:ℝ:=
 (1/3:ℝ)^Ay*
  CS AG
lemma Qe
  {L N M H:ℕ}
  (hL:3≤ L)
  (hS:H≤ BL L)
  (hE:∀ j≥ H,
   (((j+1:ℕ):ℝ)^AM)*
     log (((j+1:ℕ):ℝ))^(4:ℝ)≤
    (((j+1:ℕ):ℝ)^
     Ay)):
  (∑j∈ET L N M,
    (((j+1:ℕ):ℝ)^AM)*
     (((Ai N j+1:ℕ):ℝ)^
      AG)*
     log (((j+1:ℕ):ℝ))^(4:ℝ))≤
   FO*
    (((Nat.log 2 N+1:ℕ):ℝ)^
     (Ay+
      AG+1)):=by
 let s:Finset ℕ:=ET L N M
 let n:ℕ:=Nat.log 2 N
 have hR:
   ∀ j∈s,2*j≤ Nat.log 2 N:=by
  intro j hj
  have hH:=(mem_filter.mp hj).2
  have hB:
    2≤ N/dy j^2:=by
   have hA:=hH.2.2.1.2.2.2
   simpa [pow_two] using
    (show 2≤ N/(dy j*dy j) by omega)
  exact (Fy hB).le
 have hQ:=
  Is
   hR G2
   G1.le
 have hO:
   ∀ j∈s,
    (((j+1:ℕ):ℝ)^AM)*
      (((Ai N j+1:ℕ):ℝ)^
       AG)*
      log (((j+1:ℕ):ℝ))^(4:ℝ)≤
     (1/3:ℝ)^Ay*
      (((n+1:ℕ):ℝ)^
       Ay)*
      (((Ai N j+1:ℕ):ℝ)^
       AG):=by
  intro j hj
  have hH:=(mem_filter.mp hj).2
  rcases hH with ⟨_hdom,hM,hG,hU⟩
  have hJ:H≤ j:=
   hS.trans (G5 hM)
  have hD:=hE j hJ
  have hC:
    1≤ N/dy j^2:=by
   have hA:=hG.2.2.2
   simpa [pow_two] using
    (show 1≤ N/(dy j*dy j) by omega)
  have hN:
    n<3*j:=by
   dsimp [n]
   exact Ir
    hC (by simpa [pow_two] using hU)
  have hV:
    (((n+1:ℕ):ℝ)/3)≤
     ((j+1:ℕ):ℝ):=by
   apply (div_le_iff₀ (by norm_num:(0:ℝ)<3)).2
   exact_mod_cast (show n+1≤ (j+1)*3 by omega)
  have hI:
    (((j+1:ℕ):ℝ)^
      Ay)≤
     (1/3:ℝ)^Ay*
      (((n+1:ℕ):ℝ)^
       Ay):=by
   calc
    _≤
      ((((n+1:ℕ):ℝ)/3)^
       Ay):=
     Real.rpow_le_rpow_of_nonpos
      (by positivity) hV
      Qb.le
    _=_:=by
     rw [show (((n+1:ℕ):ℝ)/3)=
       (1/3:ℝ)*(((n+1:ℕ):ℝ)) by ring,
      Real.mul_rpow (by norm_num) (by positivity)]
  have hK:
    0≤ (((Ai N j+1:ℕ):ℝ)^
     AG):=
   Real.rpow_nonneg (by positivity) _
  calc
   _=
     ((((j+1:ℕ):ℝ)^AM)*
       log (((j+1:ℕ):ℝ))^(4:ℝ))*
      (((Ai N j+1:ℕ):ℝ)^
       AG):=by ring
   _≤
     (((j+1:ℕ):ℝ)^
       Ay)*
      (((Ai N j+1:ℕ):ℝ)^
       AG):=
    mul_le_mul_of_nonneg_right hD hK
   _≤ _:=mul_le_mul_of_nonneg_right hI hK
 have hT:
   (∑j∈s,
     (((j+1:ℕ):ℝ)^AM)*
      (((Ai N j+1:ℕ):ℝ)^
       AG)*
      log (((j+1:ℕ):ℝ))^(4:ℝ))≤
    ((1/3:ℝ)^Ay*
     (((n+1:ℕ):ℝ)^
      Ay))*
     (∑j∈s,
      (((Ai N j+1:ℕ):ℝ)^
       AG)):=by
  calc
   _≤ ∑j∈s,
     (1/3:ℝ)^Ay*
      (((n+1:ℕ):ℝ)^
       Ay)*
      (((Ai N j+1:ℕ):ℝ)^
       AG):=by
    apply sum_le_sum
    intro j hj
    exact hO j hj
   _=_:=by rw [mul_sum]
 have hF:
   0≤ (1/3:ℝ)^Ay*
    (((n+1:ℕ):ℝ)^
     Ay):=by positivity
 calc
  _≤
    ((1/3:ℝ)^Ay*
     (((n+1:ℕ):ℝ)^
      Ay))*
     (∑j∈s,
      (((Ai N j+1:ℕ):ℝ)^
       AG)):=hT
  _≤
    ((1/3:ℝ)^Ay*
     (((n+1:ℕ):ℝ)^
      Ay))*
     (CS AG*
      (((Nat.log 2 N+1:ℕ):ℝ)^
       (AG+1))):=
   mul_le_mul_of_nonneg_left hQ hF
  _=
   FO*
    (((Nat.log 2 N+1:ℕ):ℝ)^
     (Ay+
      AG+1)):=by
   dsimp [n]
   unfold FO
   have hx:(0:ℝ)<((Nat.log 2 N+1:ℕ):ℝ):=by
    positivity
   have hP:
     (((Nat.log 2 N+1:ℕ):ℝ)^
       Ay)*
      (((Nat.log 2 N+1:ℕ):ℝ)^
       (AG+1))=
      (((Nat.log 2 N+1:ℕ):ℝ)^
       (Ay+
        (AG+1))):=by
    rw [←Real.rpow_add hx]
   calc
    _=
      ((1/3:ℝ)^
        Ay*
       CS AG)*
       ((((Nat.log 2 N+1:ℕ):ℝ)^
         Ay)*
        (((Nat.log 2 N+1:ℕ):ℝ)^
         (AG+1))):=by ring
    _=_:=by rw [hP];ring_nf
lemma Qf:
  Tendsto (fun N:ℕ↦
   ((Nat.log 2 N+1:ℕ):ℝ)) atTop atTop:=by
 refine tendsto_atTop.2 fun b=>?_
 obtain ⟨m:ℕ,hm:b≤ m⟩:=exists_nat_ge b
 filter_upwards [eventually_ge_atTop (2^m)] with N hN
 have hA:
   m≤ Nat.log 2 N:=by
  have:=
   Nat.log_mono_right (b:=2) hN
  simpa [Nat.log_pow (by norm_num:1<2)] using this
 exact hm.trans (by
  exact_mod_cast (show m≤ Nat.log 2 N+1 by omega))
lemma Qg:
  Tendsto
   (fun N:ℕ↦
    (((Nat.log 2 N+1:ℕ):ℝ)^
     (Ay+
      AG+1)))
   atTop (𝓝 0):=by
 let a:ℝ:=
  -(Ay+
   AG+1)
 have ha:0<a:=by
  dsimp [a]
  linarith [Qc]
 have h:=
  (tendsto_rpow_neg_atTop ha).comp
   Qf
 change Tendsto
  (fun N:ℕ↦
   (((Nat.log 2 N+1:ℕ):ℝ)^(-a)))
  atTop (𝓝 0) at h
 simpa [a] using h
lemma Qh
  {L N j:ℕ}
  (hB:32*A6 j≤ j)
  (hC:¬Bn L N j):
  dy j<L∨
   N/(dy j*dy j)<L:=by
 have hz:2≤ AD j:=
  EM hB
 have hX:2≤ dy j:=
  hz.trans (E1 j)
 by_contra hA
 push_neg at hA
 apply hC
 exact ⟨hz,hA.1,
  E1 j,hA.2⟩
def As
  (L N:ℕ) (Kb Ko:ℝ) (j:ℕ):ℝ:=
 if L≤ 16*dy j∧
   (dy j<L∨
    N/(dy j*dy j)<L) then
  BP
   L N A8 Kb AU Ko
    AC A1 j
 else 0
lemma Qi:
  ∃ J:ℕ,∀ L N j:ℕ,J≤ j→∀ Kb Ko:ℝ,
   Bf L N Kb Ko j=
    BV L N Kb Ko j+
     As L N Kb Ko j:=by
 have hN:
   ∀ᶠ j:ℕ in atTop,
    Do j:=by
  filter_upwards
   [GTX,
    GU] with j ht hp
  exact ⟨ht,hp⟩
 have hA:
   ∀ᶠ j:ℕ in atTop,
    Do j∧
     32*A6 j≤ j:=hN.and
      En
 rcases eventually_atTop.1 hA with ⟨J,hJ⟩
 refine ⟨J,?_⟩
 intro L N j hj Kb Ko
 rcases hJ j hj with ⟨hH,hF⟩
 by_cases hK:L≤ 16*dy j
 ·by_cases hI:Bn L N j
  ·by_cases hO:
     N/(dy j*dy j)<dy j
   ·have hM:
      ¬dy j≤
       N/(dy j*dy j):=by omega
    have hL:
      ¬(L≤ 16*dy j∧
       (dy j<L∨
        N/(dy j*dy j)<L)):=by
     intro hb
     rcases hb.2 with hB | hC
     ·exact (Nat.not_lt_of_ge hI.2.1) hB
     ·exact (Nat.not_lt_of_ge hI.2.2.2) hC
    unfold Bf
     BV
     As
    rw [if_pos ⟨hH,hF,hK,hI⟩,
     if_neg hM,
     if_pos ⟨hF,hK,hI,hO⟩,
     if_neg hL]
    simp
   ·have hE:
      dy j≤
       N/(dy j*dy j):=by omega
    have hL:
      ¬(L≤ 16*dy j∧
       (dy j<L∨
        N/(dy j*dy j)<L)):=by
     intro hb
     rcases hb.2 with hB | hC
     ·exact (Nat.not_lt_of_ge hI.2.1) hB
     ·exact (Nat.not_lt_of_ge hI.2.2.2) hC
    unfold Bf
     BV
     As
    rw [if_pos ⟨hH,hF,hK,hI⟩,
     if_pos hE,
     if_neg (by
      intro ht
      exact hO ht.2.2.2),
     if_neg hL]
    simp
  ·have hD:=
    Qh hF hI
   unfold Bf
    BV
    As
   rw [if_neg (by
     intro h
     exact hI h.2.2.2),
    if_neg (by
     intro h
     exact hI h.2.2.1),
    if_pos ⟨hK,hD⟩]
   simp
 ·have hG:16*dy j<L:=by omega
  unfold Bf
   BV
   As
  rw [if_neg (by
    intro h
    exact hK h.2.2.1),
   if_neg (by
    intro h
    exact hK h.2.1),
   if_neg (by
    intro h
    exact hK h.1),
   BP,if_pos hG]
  simp
lemma Qj:
  ∃ J:ℕ,∀ J'≥ J,∀ L N M:ℕ,∀ Kb Ko:ℝ,
   (∑j∈Ico J' M,
    Bf L N Kb Ko j)=
    (∑j∈Ico J' M,
     BV L N Kb Ko j)+
    ∑j∈Ico J' M,
     As L N Kb Ko j:=by
 rcases Qi with
  ⟨J,hJ⟩
 refine ⟨J,?_⟩
 intro J' hA L N M Kb Ko
 calc
  _=∑j∈Ico J' M,
    (BV L N Kb Ko j+
     As L N Kb Ko j):=by
   apply sum_congr rfl
   intro j hj
   exact hJ L N j (hA.trans (mem_Ico.mp hj).1) Kb Ko
  _=_:=by rw [sum_add_distrib]
end
end E3.A3

-- MixedBudgetSummation
namespace E3.A3
open Filter Finset Real Topology
open scoped BigOperators
section
lemma Qk
  (Kb D:ℝ) (hD:0<D):
  ∀ᶠ L:ℕ in atTop,
   B1 Kb*
     Cg*
     A1^A9 L*
     log (L:ℝ)^(-2+AJ)≤
    E3.rho L/D:=by
 let η:ℝ:=
  2 -
   Bk*log A1 -
   AJ
 have hη:1<η:=by
  dsimp [η]
  linarith [JI]
 have hC:
   0≤ B1 Kb*
    Cg:=
  mul_nonneg (ES Kb).le
   QU.le
 have hB:=
  Es
   (C:=B1 Kb*
    Cg)
   (D:=D) (η:=η) (m:=0)
   hC hD hη
 filter_upwards [hB,eventually_ge_atTop 3] with L hE hL
 have hA:(1:ℝ)<L:=by
  exact_mod_cast (show 1<L by omega)
 have hG:0<log (L:ℝ):=log_pos hA
 rw [A9,FH
  (by linarith [BT]) hA]
 have hF:
   log (L:ℝ)^
      (Bk*log A1)*
     log (L:ℝ)^(-2+AJ)=
    log (L:ℝ)^(-η):=by
  rw [←Real.rpow_add hG]
  congr 1
  dsimp [η]
  ring
 calc
  B1 Kb*
     Cg*
     log (L:ℝ)^
      (Bk*log A1)*
     log (L:ℝ)^(-2+AJ)=
    (B1 Kb*
     Cg)*
     (log (L:ℝ)^
       (Bk*log A1)*
      log (L:ℝ)^(-2+AJ)):=by
   ring
  _=
    (B1 Kb*
     Cg)*
     log (L:ℝ)^(-η):=by
   rw [hF]
  _=
    (B1 Kb*
     Cg)*
     log (L:ℝ)^(-η)*
     log (log (L:ℝ))^(0:ℝ):=by
   rw [Real.rpow_zero,mul_one]
  _≤ E3.rho L/D:=hE
lemma Ql
  (Kb D:ℝ) (hD:0<D):
  ∀ᶠ L:ℕ in atTop,∀ N M:ℕ,
   (∑j∈range M,
    CY
     L N Kb (A9 L) j)≤
    (N:ℝ)*E3.rho L/D:=by
 filter_upwards
  [QV Kb,
   Qk
    Kb D hD] with L hC hB
 intro N M
 have hA:0≤ (N:ℝ):=Nat.cast_nonneg N
 calc
  (∑j∈range M,
    CY
     L N Kb (A9 L) j)
    ≤
   B1 Kb*
     A1^A9 L*(N:ℝ)*
     Cg*
     log (L:ℝ)^(-2+AJ):=hC N M
  _=
   (N:ℝ)*
    (B1 Kb*
     Cg*
     A1^A9 L*
     log (L:ℝ)^(-2+AJ)):=by
   ring
  _≤ (N:ℝ)*(E3.rho L/D):=
   mul_le_mul_of_nonneg_left hB hA
  _=(N:ℝ)*E3.rho L/D:=by
   ring
lemma Qm
  (Kb D:ℝ) (hD:0<D):
  ∀ᶠ L:ℕ in atTop,
   C6 Kb*
     A1^A9 L*
     log (L:ℝ)^CW≤
    E3.rho L/D:=by
 let η:ℝ:=
  AB+1 -
   Bk*log A1
 have hη:1<η:=by
  dsimp [η]
  linarith [JK]
 have hC:0≤ C6 Kb:=
  (JE Kb).le
 have hB:=
  Es
   (C:=C6 Kb)
   (D:=D) (η:=η) (m:=0)
   hC hD hη
 filter_upwards [hB,eventually_ge_atTop 3] with L hE hL
 have hA:(1:ℝ)<L:=by
  exact_mod_cast (show 1<L by omega)
 have hG:0<log (L:ℝ):=log_pos hA
 rw [A9,FH
  (by linarith [BT]) hA]
 have hF:
   log (L:ℝ)^
      (Bk*log A1)*
     log (L:ℝ)^CW=
    log (L:ℝ)^(-η):=by
  rw [←Real.rpow_add hG]
  congr 1
  unfold CW
  dsimp [η]
  ring
 calc
  C6 Kb*
     log (L:ℝ)^
      (Bk*log A1)*
     log (L:ℝ)^CW=
    C6 Kb*
     (log (L:ℝ)^
       (Bk*log A1)*
      log (L:ℝ)^CW):=by
   ring
  _=C6 Kb*
     log (L:ℝ)^(-η):=by
   rw [hF]
  _=C6 Kb*
     log (L:ℝ)^(-η)*
     log (log (L:ℝ))^(0:ℝ):=by
   rw [Real.rpow_zero,mul_one]
  _≤ E3.rho L/D:=hE
lemma Qn
  (Kb D:ℝ) (hD:0<D):
  ∀ᶠ L:ℕ in atTop,∀ N M:ℕ,
   (∑j∈range M,
    Bl
     L N Kb (A9 L) j)≤
    (N:ℝ)*E3.rho L/D:=by
 obtain ⟨J,hK⟩:=
  QK
   Kb (ε:=1) (by norm_num)
 filter_upwards
  [eventually_gt_atTop (dy J),
   eventually_ge_atTop 3,
   Qm Kb D hD]
   with L hE hL hC
 intro N M
 have hB:0≤ (N:ℝ):=Nat.cast_nonneg N
 by_cases hA:J≤ M
 ·have hI:=
   QW
    (N:=N) (Kb:=Kb) hE
  calc
   (∑j∈range M,
     Bl
      L N Kb (A9 L) j)=
    (∑j∈range J,
     Bl
      L N Kb (A9 L) j)+
    ∑j∈Ico J M,
     Bl
      L N Kb (A9 L) j:=
     (sum_range_add_sum_Ico _ hA).symm
   _=
    ∑j∈Ico J M,
     Bl
      L N Kb (A9 L) j:=by
     rw [hI,zero_add]
   _≤
    C6 Kb*
     A1^A9 L*(N:ℝ)*
     log (L:ℝ)^CW:=by
     simpa using hK J le_rfl L N M hL
   _=
    (N:ℝ)*
     (C6 Kb*
      A1^A9 L*
      log (L:ℝ)^CW):=by
     ring
   _≤ (N:ℝ)*(E3.rho L/D):=
    mul_le_mul_of_nonneg_left hC hB
   _=(N:ℝ)*E3.rho L/D:=by
    ring
 ·have hM:
    (∑j∈range M,
     Bl
      L N Kb (A9 L) j)=0:=by
    apply sum_eq_zero
    intro j hj
    unfold Bl
    rw [if_neg]
    intro hF
    have hG:j≤ J:=by
     have hH:=mem_range.mp hj
     omega
    have hJ:dy j≤ dy J:=
     Dl hG
    exact (Nat.not_le_of_gt (hJ.trans_lt hE)) hF.2.1
  rw [hM]
  exact div_nonneg
   (mul_nonneg hB (E3.roughDensity_pos hL).le)
   hD.le
lemma Qo
  (Kb D:ℝ) (hD:0<D):
  ∀ᶠ L:ℕ in atTop,∀ᶠ N:ℕ in atTop,∀ M:ℕ,
   (∑j∈range M,
    BV
     L N Kb (A9 L) j)≤
    (N:ℝ)*E3.rho L/D:=by
 rcases eventually_atTop.1
   Qd with ⟨H,hH⟩
 filter_upwards
  [eventually_ge_atTop 3,
   Gv H] with L hL hJ
 let C₀:ℝ:=
  B1 Kb*
   A1^A9 L*
   log (L:ℝ)^BF*
   Dp*
   FO
 have hF:=Qg
 have hI:
   Tendsto
    (fun N:ℕ↦
     C₀*(((Nat.log 2 N+1:ℕ):ℝ)^
      (Ay+
       AG+1)))
    atTop (𝓝 0):=by
  simpa using (tendsto_const_nhds.mul hF)
 have hM:
   0<E3.rho L/D:=
  div_pos (E3.roughDensity_pos hL) hD
 filter_upwards
  [(tendsto_order.1 hI).2
   (E3.rho L/D) hM] with N hN
 intro M
 let C:ℝ:=
  B1 Kb*
   A1^A9 L*(N:ℝ)*
   log (L:ℝ)^BF*
   Dp
 have hA:0≤ C:=by
  dsimp [C]
  have hC:
    0<log (L:ℝ):=
   log_pos (by exact_mod_cast (show 1<L by omega))
  exact mul_nonneg
   (mul_nonneg
    (mul_nonneg
     (mul_nonneg (ES Kb).le
      (Real.rpow_nonneg
       (by linarith [BT]) _))
     (Nat.cast_nonneg N))
    (Real.rpow_nonneg hC.le _))
   JN.le
 have hK:
   (∑j∈range M,
     BV
      L N Kb (A9 L) j)=
    ∑j∈ET L N M,
     BV
      L N Kb (A9 L) j:=by
  unfold ET
   BV
  rw [sum_filter]
  apply sum_congr rfl
  intro j hj
  by_cases hp:
    32*A6 j≤ j∧
     L≤ 16*dy j∧
     Bn L N j∧
     N/(dy j*dy j)<dy j
  ·rw [if_pos hp,if_pos hp]
  ·rw [if_neg hp,if_neg hp]
 have hE:
   ∀ j:ℕ,
    BV
      L N Kb (A9 L) j≤
     C*
      ((((j+1:ℕ):ℝ)^
        AM)*
       (((Ai N j+1:ℕ):ℝ)^
        AG)*
       log (((j+1:ℕ):ℝ))^(4:ℝ)):=by
  intro j
  simpa [C,mul_assoc] using
   (QZ
    (L:=L) (N:=N) (j:=j)
    (Kb:=Kb) (Ko:=A9 L) hL)
 have hG:=
  Qe
   (L:=L) (N:=N) (M:=M) hL hJ hH
 have hB:0≤ (N:ℝ):=Nat.cast_nonneg N
 calc
  (∑j∈range M,
    BV
     L N Kb (A9 L) j)=
   ∑j∈ET L N M,
    BV
     L N Kb (A9 L) j:=hK
  _≤
   ∑j∈ET L N M,
    C*
     ((((j+1:ℕ):ℝ)^
       AM)*
      (((Ai N j+1:ℕ):ℝ)^
       AG)*
      log (((j+1:ℕ):ℝ))^(4:ℝ)):=by
   apply sum_le_sum
   intro j hj
   exact hE j
  _=
   C*
    (∑j∈ET L N M,
     (((j+1:ℕ):ℝ)^
       AM)*
      (((Ai N j+1:ℕ):ℝ)^
       AG)*
      log (((j+1:ℕ):ℝ))^(4:ℝ)):=by
   rw [mul_sum]
  _≤
   C*(FO*
    (((Nat.log 2 N+1:ℕ):ℝ)^
     (Ay+
      AG+1))):=
   mul_le_mul_of_nonneg_left hG hA
  _=
   (N:ℝ)*
    (C₀*(((Nat.log 2 N+1:ℕ):ℝ)^
     (Ay+
      AG+1))):=by
   dsimp [C,C₀]
   ring
  _≤
   (N:ℝ)*(E3.rho L/D):=
   mul_le_mul_of_nonneg_left hN.le hB
  _=(N:ℝ)*E3.rho L/D:=by
   ring
end
end E3.A3

-- ScheduledResidualBounds
namespace E3.A3
open Finset
section
@[simp] lemma RV
  (L X:ℕ):
  BD L X 0=0:=by
 unfold BD
 simp
lemma Qp
  {L N X:ℕ} {qb qo:ℝ}
  (hA:N/(X*X)=0):
  D5 L N X qb qo=0:=by
 unfold D5
 rw [hA]
 simp
end
end E3.A3

-- ScheduledSupport
namespace E3.A3
section
lemma Qq
  {L N j:ℕ} {Ab Kb Ao Ko qb qo:ℝ}
  (hL:17≤ L)
  (hD:N/(dy j*dy j)=0):
  BP
   L N Ab Kb Ao Ko qb qo j=0:=by
 unfold BP
 by_cases hB:16*dy j<L
 ·rw [if_pos hB]
 ·rw [if_neg hB]
  have hC:¬Bn L N j:=by
   intro hj
   rcases hj with ⟨_hz,_hLX,_hzX,hY⟩
   omega
  rw [Dk,if_neg hC]
  unfold Er
  by_cases hA:D6 L j
  ·rw [if_pos hA]
   unfold Fu
   rw [Qp hD]
   ring
  ·rw [if_neg hA]
   unfold IZ
   rw [Oc
    hL hA]
   simp
end
end E3.A3

-- MixedBoundarySummation
namespace E3.A3
open Filter Finset Real Topology
open scoped BigOperators
section
def CZ (Kb Ko:ℝ):ℝ:=
 8*B0 Kb Ko*
  BK
lemma G6 (Kb Ko:ℝ):
  0<CZ Kb Ko:=by
 unfold CZ
 exact mul_pos
  (mul_pos (by norm_num)
   (E9 Kb Ko))
  Ey
def DA (Kb Ko:ℝ):ℝ:=
 9*B0 Kb Ko
lemma Gw (Kb Ko:ℝ):
  0<DA Kb Ko:=by
 unfold DA
 exact mul_pos (by norm_num)
  (E9 Kb Ko)
lemma Qr
  {L N j:ℕ} {Kb Ko:ℝ} (hL:3≤ L):
  0≤ BP
   L N A8 Kb AU Ko
    AC A1 j:=by
 have hA:=
  Ic
   (L:=L) (N:=N) (j:=j)
   (Ab:=A8) (Kb:=Kb)
   (Ao:=AU) (Ko:=Ko)
   (qb:=AC) (qo:=A1)
   hL By BT
   Go
 exact (Nat.cast_nonneg
  ((BW L N A8 Kb
   AU Ko (dy j)).card)).trans hA
lemma Qs
  {L N j:ℕ} {Kb Ko:ℝ} (hL:3≤ L):
  0≤ As L N Kb Ko j:=by
 unfold As
 split_ifs
 ·exact Qr hL
 ·norm_num
lemma Qt
  {L N j:ℕ}
  (hA:
   dy j<L∨
    N/(dy j*dy j)<L):
  EA L N
    AC A1 j=
   (N/(dy j*dy j):ℕ):=by
 unfold EA
 rw [if_neg]
 intro hB
 rcases hA with hX | hY
 ·exact (Nat.not_lt_of_ge hB.2.1) hX
 ·exact (Nat.not_lt_of_ge hB.2.2.2) hY
lemma Qu
  {L N j:ℕ} {Kb Ko:ℝ}
  (hL:3≤ L) (hj:1≤ j)
  (hJ:32*A6 j≤ j)
  (hP:Do j):
  As L N Kb Ko j≤
   CZ Kb Ko*(N:ℝ)*
     log (L:ℝ)^
      (-AB+
       AO)*
     log (dy j:ℝ)^
      AM*
     A4 j^(2:ℝ)+
    DA Kb Ko*(N:ℝ)*
     log (L:ℝ)^
      (-AB)*
     ((((j+1:ℕ):ℝ)^2)/
      (((j+1:ℕ):ℝ)^8)):=by
 unfold As
 split_ifs with hb
 ·rcases hb with ⟨hV,hF⟩
  have hB:2≤ dy j:=by
   simpa [dy] using
    Nat.pow_le_pow_right (by norm_num:0<2) hj
  have hW:=
   Gr
    (Kb:=Kb) (Ko:=Ko) hL hB
  have hR:=
   J9
    hL hJ hV
  have hG:
    C4 L (AD j)
      (dy j) (A6 j)
      AC A1≤
     Ar L
       AC A1 j+
      Ax j:=
   JA
    hP.1 hP.2
  have hK:=
   QN
    (L:=L) (N:=N) (j:=j)
    (Ab:=A8) (Kb:=Kb)
    (Ao:=AU) (Ko:=Ko)
    (qb:=AC) (qo:=A1)
    hL By BT
    (EM hJ)
    (Ib hj)
    hG
  rw [Qt hF]
   at hK
  have hX:
    0≤ Aj L (dy j)
     A8 Kb AU Ko
     AC A1:=
   DU hL
    (by simpa [dy] using Nat.one_le_pow j 2 (by norm_num))
    By BT
  have hY:
    0≤ B0 Kb Ko*
     log (dy j:ℝ)^
      AB*
     log (L:ℝ)^
      (-AB):=by
   exact mul_nonneg
    (mul_nonneg (E9 Kb Ko).le
     (Real.rpow_nonneg
      (log_pos (by exact_mod_cast
       (show 1<dy j by omega))).le _))
    (Real.rpow_nonneg
     (log_pos (by exact_mod_cast (show 1<L by omega))).le _)
  have hS:
    0≤ Ar L
     AC A1 j:=by
   unfold Ar
   positivity
  have hT:
    0≤ 8*BK*
     (dy j:ℝ)^2*
     log (dy j:ℝ)^
      Ae*
     log (L:ℝ)^AO*
     A4 j^(2:ℝ):=by
   exact mul_nonneg
    (mul_nonneg
     (mul_nonneg
      (mul_nonneg
       (mul_nonneg (by norm_num)
        Ey.le)
       (sq_nonneg (dy j:ℝ)))
      (Real.rpow_nonneg
       (log_pos (by exact_mod_cast
        (show 1<dy j by omega))).le _))
     (Real.rpow_nonneg
      (log_pos (by exact_mod_cast (show 1<L by omega))).le _))
    (Real.rpow_nonneg
     (zero_le_one.trans (Br j)) _)
  have hM:0≤ Ax j:=by
   unfold Ax
   positivity
  have hE:
    (0:ℝ)≤
     (N/(dy j*dy j):ℕ):=
   Nat.cast_nonneg _
  have hD:=Gs N j
  have hC:
    (dy j:ℝ)^2*
      (N/(dy j*dy j):ℕ)≤
     (N:ℝ):=by
   simpa [pow_two] using
    (show
     ((dy j*dy j*
      (N/(dy j*dy j)):ℕ):ℝ)≤
       (N:ℝ) by exact_mod_cast hD)
  have hQ:=
   JF hj
  have hU:
    Aj L (dy j)
       A8 Kb AU Ko
       AC A1*
      Ar L
       AC A1 j*
      (N/(dy j*dy j):ℕ)≤
     CZ Kb Ko*(N:ℝ)*
      log (L:ℝ)^
       (-AB+
        AO)*
      log (dy j:ℝ)^
       AM*
      A4 j^(2:ℝ):=by
   have hZ:
     Aj L (dy j)
        A8 Kb AU Ko
        AC A1*
       Ar L
        AC A1 j≤
      (B0 Kb Ko*
        log (dy j:ℝ)^
         AB*
        log (L:ℝ)^
         (-AB))*
       (8*BK*
        (dy j:ℝ)^2*
        log (dy j:ℝ)^
         Ae*
        log (L:ℝ)^AO*
        A4 j^(2:ℝ)):=by
    calc
     _≤
       (B0 Kb Ko*
         log (dy j:ℝ)^
          AB*
         log (L:ℝ)^
          (-AB))*
        Ar L
         AC A1 j:=
      mul_le_mul_of_nonneg_right hW hS
     _≤ _:=mul_le_mul_of_nonneg_left hR hY
   have hH:
     0≤ 8*B0 Kb Ko*
      BK*
      log (dy j:ℝ)^
       (AB+
        Ae)*
      log (L:ℝ)^
       (-AB+
        AO)*
      A4 j^(2:ℝ):=by
    exact mul_nonneg
     (mul_nonneg
      (mul_nonneg
       (mul_nonneg
        (mul_nonneg (by norm_num)
         (E9 Kb Ko).le)
        Ey.le)
       (Real.rpow_nonneg
        (log_pos (by exact_mod_cast
         (show 1<dy j by omega))).le _))
      (Real.rpow_nonneg
       (log_pos (by exact_mod_cast
        (show 1<L by omega))).le _))
     (Real.rpow_nonneg
      (zero_le_one.trans (Br j)) _)
   calc
    _≤
      ((B0 Kb Ko*
        log (dy j:ℝ)^
         AB*
        log (L:ℝ)^
         (-AB))*
       (8*BK*
        (dy j:ℝ)^2*
        log (dy j:ℝ)^
         Ae*
        log (L:ℝ)^AO*
        A4 j^(2:ℝ)))*
       (N/(dy j*dy j):ℕ):=
     mul_le_mul_of_nonneg_right hZ hE
    _=
      (8*B0 Kb Ko*
       BK*
       log (dy j:ℝ)^
        (AB+
         Ae)*
       log (L:ℝ)^
        (-AB+
         AO)*
       A4 j^(2:ℝ))*
       ((dy j:ℝ)^2*
        (N/(dy j*dy j):ℕ)):=by
     rw [Real.rpow_add
      (log_pos (by exact_mod_cast
       (show 1<dy j by omega)))]
     rw [Real.rpow_add
      (log_pos (by exact_mod_cast
       (show 1<L by omega)))]
     ring
    _≤
      (8*B0 Kb Ko*
       BK*
       log (dy j:ℝ)^
        (AB+
         Ae)*
       log (L:ℝ)^
        (-AB+
         AO)*
       A4 j^(2:ℝ))*(N:ℝ):=
     mul_le_mul_of_nonneg_left hC hH
    _=_:=by
     unfold CZ AM
     ring
  have hO:
    Aj L (dy j)
       A8 Kb AU Ko
       AC A1*
      Ax j*
      (N/(dy j*dy j):ℕ)≤
     DA Kb Ko*(N:ℝ)*
      log (L:ℝ)^
       (-AB)*
      ((((j+1:ℕ):ℝ)^2)/
       (((j+1:ℕ):ℝ)^8)):=by
   have hZ:
     Aj L (dy j)
        A8 Kb AU Ko
        AC A1*
       Ax j≤
      (B0 Kb Ko*
        log (dy j:ℝ)^
         AB*
        log (L:ℝ)^
         (-AB))*
       Ax j:=
    mul_le_mul_of_nonneg_right hW hM
   calc
    _≤
      ((B0 Kb Ko*
        log (dy j:ℝ)^
         AB*
        log (L:ℝ)^
         (-AB))*
       Ax j)*
       (N/(dy j*dy j):ℕ):=
     mul_le_mul_of_nonneg_right hZ hE
    _=
      (9*B0 Kb Ko*
       log (L:ℝ)^
        (-AB)*
       log (dy j:ℝ)^
        AB/
       (((j+1:ℕ):ℝ)^8))*
       ((dy j:ℝ)^2*
        (N/(dy j*dy j):ℕ)):=by
     unfold Ax
     ring
    _≤
      (9*B0 Kb Ko*
       log (L:ℝ)^
        (-AB)*
       log (dy j:ℝ)^
        AB/
       (((j+1:ℕ):ℝ)^8))*(N:ℝ):=by
     apply mul_le_mul_of_nonneg_left hC
     exact div_nonneg
      (mul_nonneg
       (mul_nonneg
        (mul_nonneg (by norm_num)
         (E9 Kb Ko).le)
        (Real.rpow_nonneg
         (log_pos (by exact_mod_cast
          (show 1<L by omega))).le _))
       (Real.rpow_nonneg
        (log_pos (by exact_mod_cast
         (show 1<dy j by omega))).le _))
      (by positivity)
    _≤
      (9*B0 Kb Ko*
       log (L:ℝ)^
        (-AB)*
       (((j+1:ℕ):ℝ)^2/
        (((j+1:ℕ):ℝ)^8)))*(N:ℝ):=by
     apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg N)
     let A:ℝ:=
      9*B0 Kb Ko*
       log (L:ℝ)^(-AB)
     have hA:0≤ A:=by
      dsimp [A]
      exact mul_nonneg
       (mul_nonneg (by norm_num)
        (E9 Kb Ko).le)
       (Real.rpow_nonneg
        (log_pos (by exact_mod_cast
         (show 1<L by omega))).le _)
     have hI:=
      div_le_div_of_nonneg_right hQ
       (by positivity:
        (0:ℝ)≤ (((j+1:ℕ):ℝ)^8))
     calc
      _=A*
        (log (dy j:ℝ)^
         AB/
         (((j+1:ℕ):ℝ)^8)):=by
       dsimp [A]
       ring
      _≤ A*
        ((((j+1:ℕ):ℝ)^2)/
         (((j+1:ℕ):ℝ)^8)):=
       mul_le_mul_of_nonneg_left hI hA
      _=_:=by
       dsimp [A]
    _=_:=by
     unfold DA
     ring
  calc
   _≤
     Aj L (dy j)
       A8 Kb AU Ko
       AC A1*
      (Ar L
        AC A1 j+
       Ax j)*
      (N/(dy j*dy j):ℕ):=hK
   _=
     Aj L (dy j)
       A8 Kb AU Ko
       AC A1*
      Ar L
       AC A1 j*
      (N/(dy j*dy j):ℕ)+
     Aj L (dy j)
       A8 Kb AU Ko
       AC A1*
      Ax j*
      (N/(dy j*dy j):ℕ):=by ring
   _≤ _:=add_le_add hU hO
 ·have hT:
    0≤ CZ Kb Ko*(N:ℝ)*
     log (L:ℝ)^
      (-AB+
       AO)*
     log (dy j:ℝ)^
      AM*
     A4 j^(2:ℝ):=by
   exact mul_nonneg
    (mul_nonneg
     (mul_nonneg
      (mul_nonneg (G6 Kb Ko).le
       (Nat.cast_nonneg N))
      (Real.rpow_nonneg
       (log_nonneg (by exact_mod_cast
        (show 1≤ L by omega))) _))
     (Real.rpow_nonneg
      (Real.log_natCast_nonneg _) _))
    (Real.rpow_nonneg
     (zero_le_one.trans (Br j)) _)
  have hN:
    0≤ DA Kb Ko*(N:ℝ)*
     log (L:ℝ)^
      (-AB)*
     ((((j+1:ℕ):ℝ)^2)/
      (((j+1:ℕ):ℝ)^8)):=by
   exact mul_nonneg
    (mul_nonneg
     (mul_nonneg (Gw Kb Ko).le
      (Nat.cast_nonneg N))
     (Real.rpow_nonneg
      (log_nonneg (by exact_mod_cast
       (show 1≤ L by omega))) _))
    (div_nonneg (by positivity) (by positivity))
  linarith
def DX (L M:ℕ):Finset ℕ:=
 (range M).filter fun j↦
  dy j<L∧L≤ 16*dy j
def Cv
  (L N M:ℕ):Finset ℕ:=
 (range M).filter fun j↦
  L≤ dy j∧
   0<N/(dy j*dy j)∧
   N/(dy j*dy j)<L
lemma Qv
  {L i j:ℕ}
  (hi:dy i<L)
  (hA:L≤ 16*dy j):
  i<j+4:=by
 have hB:
   2^i<2^(j+4):=by
  calc
   2^i=dy i:=by rfl
   _<L:=hi
   _≤ 16*dy j:=hA
   _=2^(j+4):=by
    simp [dy,pow_add]
    ring
 exact (Nat.pow_lt_pow_iff_right (by norm_num:1<2)).mp hB
lemma Qw
  (L M:ℕ):
  (DX L M).card≤ 4:=by
 let s:=DX L M
 by_cases hs:s.Nonempty
 ·let i:=s.min' hs
  have hE:s⊆Ico i (i+4):=by
   intro j hj
   have hB:i∈s:=Finset.min'_mem s hs
   have hC:i≤ j:=Finset.min'_le s j hj
   dsimp [s] at hB hj
   rw [DX,mem_filter] at hB hj
   exact mem_Ico.mpr
    ⟨hC,
     Qv
      hj.2.1 hB.2.2⟩
  have hA:=Finset.card_le_card hE
  simpa [s] using hA
 ·have hD:s=∅:=not_nonempty_iff_eq_empty.mp hs
  simp [s,hD]
lemma Qx
  {L N i J:ℕ}
  (hA:i≤ J)
  (hN:L*dy J^2≤ N):
  L≤ N/(dy i*dy i):=by
 have hC:dy i≤ dy J:=
  Dl hA
 have hD:dy i^2≤ dy J^2:=
  Nat.pow_le_pow_left hC 2
 have hB:
   L*(dy i*dy i)≤ N:=by
  simpa [pow_two] using
   (show L*dy i^2≤ N by
    exact (Nat.mul_le_mul_left L hD).trans hN)
 exact
  (Nat.le_div_iff_mul_le
   (Nat.mul_pos (CP i) (CP i))).2 hB
lemma Qy
  {L N i J:ℕ}
  (hB:N/(dy i*dy i)<L)
  (hN:L*dy J^2≤ N):
  J< i:=by
 by_contra hA
 exact (Nat.not_le_of_gt hB)
  (Qx
   (Nat.le_of_not_gt hA) hN)
lemma JO
  {N i j:ℕ}
  (hE:i<j)
  (hi:0<N/(dy i*dy i)):
  N/(dy j*dy j)<
   N/(dy i*dy i):=by
 have hH:i+1≤ j:=by omega
 have hG:
   2*dy i≤ dy j:=by
  have hF:=Dl hH
  simpa [dy,pow_succ,mul_comm,mul_left_comm,
   mul_assoc] using hF
 have hA:
   4*(dy i*dy i)≤
    dy j*dy j:=by
  calc
   4*(dy i*dy i)=
     (2*dy i)*(2*dy i):=by ring
   _≤ dy j*dy j:=
    Nat.mul_le_mul hG hG
 have hB:
   0<4*(dy i*dy i):=
  Nat.mul_pos (by norm_num)
   (Nat.mul_pos (CP i) (CP i))
 have hD:
   N/(dy j*dy j)≤
    N/(4*(dy i*dy i)):=
  Nat.div_le_div_left hA hB
 have hC:
   N/(4*(dy i*dy i))=
    (N/(dy i*dy i))/4:=by
  rw [Nat.div_div_eq_div_mul]
  congr 1
  ring
 calc
  N/(dy j*dy j)≤
    N/(4*(dy i*dy i)):=hD
  _=(N/(dy i*dy i))/4:=hC
  _<N/(dy i*dy i):=
   Nat.div_lt_self hi (by norm_num)
lemma Qz
  (L N M:ℕ):
  (Cv L N M).card≤ L:=by
 let s:=Cv L N M
 let f:ℕ→ℕ:=
  fun j↦N/(dy j*dy j)
 have hF:Set.InjOn f s:=by
  intro i hi j hj hA
  by_contra hD
  rcases lt_or_gt_of_ne hD with hE | hI
  ·have hB:0<f i:=by
    have hC:i∈s:=hi
    dsimp [s] at hC
    rw [Cv,mem_filter] at hC
    exact hC.2.2.1
   exact (Nat.ne_of_lt
    (JO hE hB)) hA.symm
  ·have hG:0<f j:=by
    have hH:j∈s:=hj
    dsimp [s] at hH
    rw [Cv,mem_filter] at hH
    exact hH.2.2.1
   exact (Nat.ne_of_lt
    (JO hI hG)) hA
 have hJ:s.image f⊆Ico 1 L:=by
  intro y hy
  rw [mem_image] at hy
  rcases hy with ⟨j,hj,rfl⟩
  dsimp [s] at hj
  rw [Cv,mem_filter] at hj
  exact mem_Ico.mpr ⟨hj.2.2.1,hj.2.2.2⟩
 calc
  s.card=(s.image f).card:=
   (Finset.card_image_of_injOn hF).symm
  _≤ (Ico 1 L).card:=Finset.card_le_card hJ
  _≤ L:=by simp
lemma R0
  {L N j:ℕ} {Kb Ko:ℝ} (hL:17≤ L):
  As L N Kb Ko j=
   (if dy j<L then
    As L N Kb Ko j else 0)+
   (if L≤ dy j∧
     0<N/(dy j*dy j)∧
     N/(dy j*dy j)<L then
    As L N Kb Ko j else 0):=by
 by_cases hX:dy j<L
 ·rw [if_pos hX,if_neg (by omega)]
  simp
 ·have hA:L≤ dy j:=Nat.le_of_not_gt hX
  rw [if_neg hX]
  by_cases hE:
    N/(dy j*dy j)<L
  ·by_cases hC:
     0<N/(dy j*dy j)
   ·rw [if_pos ⟨hA,hC,hE⟩]
    simp
   ·have hF:
      N/(dy j*dy j)=0:=
     Nat.eq_zero_of_not_pos hC
    have hD:
      BP
       L N A8 Kb AU Ko
        AC A1 j=0:=
     Qq
      hL hF
    rw [if_neg (by
     intro h
     exact hC h.2.1)]
    unfold As
    by_cases hB:L≤ 16*dy j
    ·rw [if_pos ⟨hB,Or.inr hE⟩,hD]
     simp
    ·rw [if_neg (by
      intro h
      exact hB h.1)]
     simp
  ·rw [if_neg (by
    intro h
    exact hE h.2.2)]
   unfold As
   rw [if_neg (by
    intro h
    rcases h.2 with hb | hb
    ·exact hX hb
    ·exact hE hb)]
   simp
lemma R1
  {L N M:ℕ} {Kb Ko:ℝ} (hL:17≤ L):
  (∑j∈range M,
    As L N Kb Ko j)=
   (∑j∈DX L M,
    As L N Kb Ko j)+
   ∑j∈Cv L N M,
    As L N Kb Ko j:=by
 calc
  _=∑j∈range M,
    ((if dy j<L then
      As L N Kb Ko j else 0)+
     (if L≤ dy j∧
       0<N/(dy j*dy j)∧
       N/(dy j*dy j)<L then
      As L N Kb Ko j else 0)):=by
   apply sum_congr rfl
   intro j hj
   exact R0 hL
  _=_:=by
   rw [sum_add_distrib]
   apply congrArg₂ (·+·)
   ·unfold DX
    rw [sum_filter]
    apply sum_congr rfl
    intro j hj
    by_cases hX:dy j<L
    ·rw [if_pos hX]
     by_cases hA:L≤ 16*dy j
     ·rw [if_pos ⟨hX,hA⟩]
     ·rw [if_neg (by
       intro h
       exact hA h.2)]
      unfold As
      rw [if_neg (by
       intro h
       exact hA h.1)]
    ·rw [if_neg hX,if_neg (by
      intro h
      exact hX h.1)]
   ·unfold Cv
    rw [sum_filter]
def Dq
  (L N:ℕ) (Kb Ko:ℝ) (j:ℕ):ℝ:=
 CZ Kb Ko*(N:ℝ)*
  log (L:ℝ)^
   (-AB+
    AO)*
  log (dy j:ℝ)^AM*
  A4 j^(2:ℝ)
def Dr
  (L N:ℕ) (Kb Ko:ℝ) (j:ℕ):ℝ:=
 DA Kb Ko*(N:ℝ)*
  log (L:ℝ)^(-AB)*
  ((((j+1:ℕ):ℝ)^2)/
   (((j+1:ℕ):ℝ)^8))
lemma JP
  {L N j:ℕ} {Kb Ko:ℝ}
  (hL:3≤ L) (hj:1≤ j)
  (hA:32*A6 j≤ j)
  (hB:Do j):
  As L N Kb Ko j≤
   Dq L N Kb Ko j+
    Dr L N Kb Ko j:=by
 simpa [Dq,Dr] using
  (Qu
   (L:=L) (N:=N) (j:=j)
   (Kb:=Kb) (Ko:=Ko) hL hj hA hB)
lemma JQ:
  ∃ H:ℕ,1≤ H∧∀ j≥ H,
   32*A6 j≤ j∧
    Do j:=by
 have hD:
   ∀ᶠ j:ℕ in atTop,
    32*A6 j≤ j∧
     Do j:=by
  filter_upwards
   [En,
    GTX,
    GU] with
    j hC hE hB
  exact ⟨hC,hE,hB⟩
 rcases eventually_atTop.1 hD with ⟨H₀,hA⟩
 refine ⟨max H₀ 1,le_max_right _ _,?_⟩
 intro j hj
 exact hA j ((le_max_left H₀ 1).trans hj)
lemma JR:
  AM+AJ<0:=by
 have hA:=FN
 have hB:=G2
 rw [←Ew] at hA
 linarith
def Ca:ℝ:=
 D9*Cp
lemma G7:
  0<Ca:=by
 unfold Ca
 exact mul_pos F1
  G4
lemma JS:
  ∀ᶠ j:ℕ in atTop,
   log (dy j:ℝ)^AM*
     A4 j^(2:ℝ)≤
    Ca*
     (((j+1:ℕ):ℝ)^
      (AM+
       AJ)):=by
 filter_upwards
  [FI
   (4:ℝ) JH,
   eventually_ge_atTop 1] with j hA hj
 have hC:=
  JL
   (j:=j) hj
 have hF:=Gt hj
 have hD:
   0≤ (((j+1:ℕ):ℝ)^
    AM):=
  Real.rpow_nonneg (by positivity) _
 have hE:
   0≤ log (((j+1:ℕ):ℝ))^(4:ℝ):=
  Real.rpow_nonneg (Real.log_natCast_nonneg _) _
 calc
  log (dy j:ℝ)^AM*
     A4 j^(2:ℝ)
    ≤
   (D9*
     (((j+1:ℕ):ℝ)^
      AM))*
    (Cp*
     log (((j+1:ℕ):ℝ))^(4:ℝ)):=
   mul_le_mul hC hF
    (by
     exact Real.rpow_nonneg
      (zero_le_one.trans (Br j)) _)
    (mul_nonneg F1.le hD)
  _≤
   (D9*
     Cp)*
    ((((j+1:ℕ):ℝ)^
      AM)*
     (((j+1:ℕ):ℝ)^AJ)):=by
   have hB:=
    mul_le_mul_of_nonneg_left hA hD
   calc
    _=
      (D9*
       Cp)*
      ((((j+1:ℕ):ℝ)^
        AM)*
       log (((j+1:ℕ):ℝ))^(4:ℝ)):=by ring
    _≤
      (D9*
       Cp)*
      ((((j+1:ℕ):ℝ)^
        AM)*
       (((j+1:ℕ):ℝ)^AJ)):=
     mul_le_mul_of_nonneg_left hB
      (mul_nonneg F1.le
       G4.le)
  _=_:=by
   unfold Ca
   rw [←Real.rpow_add (by positivity:
    (0:ℝ)<((j+1:ℕ):ℝ))]
lemma R2:
  Tendsto
   (fun j:ℕ↦
    (((j+1:ℕ):ℝ)^
     (AM+
      AJ)))
   atTop (𝓝 0):=by
 let η:ℝ:=
  -(AM+AJ)
 have hη:0<η:=by
  dsimp [η]
  linarith [JR]
 have ht:=tendsto_rpow_neg_atTop hη
 have hA:
   Tendsto (fun j:ℕ↦(((j+1:ℕ):ℝ)))
    atTop atTop:=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
 have hB:
   -η=
    AM+AJ:=by
  dsimp [η]
  ring
 rw [←hB]
 exact ht.comp hA
lemma R3:
  Tendsto
   (fun j:ℕ↦
    ((((j+1:ℕ):ℝ)^2)/
     (((j+1:ℕ):ℝ)^8)))
   atTop (𝓝 0):=by
 have ht:=tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<6)
 have hA:
   Tendsto (fun j:ℕ↦(((j+1:ℕ):ℝ)))
    atTop atTop:=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
 refine (ht.comp hA).congr' ?_
 filter_upwards with j
 simpa using Gu j
lemma R4
  (L:ℕ) (Kb:ℝ) (hL:17≤ L)
  {ε:ℝ} (hε:0<ε):
  ∀ᶠ N:ℕ in atTop,∀ M:ℕ,
   (∑j∈Cv L N M,
    As
     L N Kb (A9 L) j)≤
    ε*(N:ℝ):=by
 let CM:ℝ:=
  CZ Kb (A9 L)*
   log (L:ℝ)^
    (-AB+
     AO)*
   Ca
 let CE:ℝ:=
  DA Kb (A9 L)*
   log (L:ℝ)^(-AB)
 have hV:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have hB:0<CM:=by
  dsimp [CM]
  exact mul_pos
   (mul_pos (G6 _ _)
    (Real.rpow_pos_of_pos hV _))
   G7
 have hA:0<CE:=by
  dsimp [CE]
  exact mul_pos (Gw _ _)
   (Real.rpow_pos_of_pos hV _)
 have hJ:(0:ℝ)<L:=by exact_mod_cast (show 0<L by omega)
 have hY:
   ∀ᶠ j:ℕ in atTop,
    (((j+1:ℕ):ℝ)^
     (AM+
      AJ))<
     ε/(2*(L:ℝ)*CM):=
  (tendsto_order.1 R2).2
   _ (div_pos hε (mul_pos (mul_pos (by norm_num) hJ) hB))
 have hS:
   ∀ᶠ j:ℕ in atTop,
    ((((j+1:ℕ):ℝ)^2)/
     (((j+1:ℕ):ℝ)^8))<
     ε/(2*(L:ℝ)*CE):=
  (tendsto_order.1 R3).2
   _ (div_pos hε (mul_pos (mul_pos (by norm_num) hJ) hA))
 have hb:=JS
 rcases JQ with ⟨HS,hH,hG⟩
 rcases eventually_atTop.1 hY with ⟨HM,hE⟩
 rcases eventually_atTop.1 hS with ⟨HE,hD⟩
 rcases eventually_atTop.1 hb with ⟨HP,hF⟩
 let J:ℕ:=max HS (max HM (max HE HP))
 filter_upwards
  [eventually_ge_atTop (L*dy J^2)] with N hN
 intro M
 let s:=Cv L N M
 have ha:
   ∀ j∈s,
    As
      L N Kb (A9 L) j≤
     (ε/(L:ℝ))*(N:ℝ):=by
  intro j hj
  have hU:=hj
  dsimp [s] at hU
  rw [Cv,mem_filter] at hU
  have hI:
    J<j:=
   Qy
    hU.2.2.2 hN
  have hP:HS≤ j:=
   (le_max_left HS (max HM (max HE HP))).trans hI.le
  have hK:HM≤ j:=
   (le_max_left HM (max HE HP)).trans
    ((le_max_right HS (max HM (max HE HP))).trans hI.le)
  have hC:HE≤ j:=
   (le_max_left HE HP).trans
    ((le_max_right HM (max HE HP)).trans
     ((le_max_right HS (max HM (max HE HP))).trans hI.le))
  have hO:HP≤ j:=
   (le_max_right HE HP).trans
    ((le_max_right HM (max HE HP)).trans
     ((le_max_right HS (max HM (max HE HP))).trans hI.le))
  have hc:=
   JP
    (L:=L) (N:=N) (j:=j)
    (Kb:=Kb) (Ko:=A9 L)
    (by omega) (hH.trans hP) (hG j hP).1 (hG j hP).2
  have hX:=hF j hO
  have hZ:=(hE j hK).le
  have hT:=(hD j hC).le
  have hM:0≤ (N:ℝ):=Nat.cast_nonneg N
  have hW:
    Dq L N Kb (A9 L) j≤
     (ε/(2*(L:ℝ)))*(N:ℝ):=by
   calc
    Dq L N Kb (A9 L) j
      =
     ((N:ℝ)*
      (CZ Kb (A9 L)*
       log (L:ℝ)^
        (-AB+
         AO)))*
      (log (dy j:ℝ)^
        AM*
       A4 j^(2:ℝ)):=by
     unfold Dq
     ring
    _≤
     ((N:ℝ)*
      (CZ Kb (A9 L)*
       log (L:ℝ)^
        (-AB+
         AO)))*
      (Ca*
       (((j+1:ℕ):ℝ)^
        (AM+
         AJ))):=by
     apply mul_le_mul_of_nonneg_left hX
     exact mul_nonneg hM
      (mul_nonneg
       (G6 _ _).le
       (Real.rpow_nonneg hV.le _))
    _=
     (N:ℝ)*CM*
      (((j+1:ℕ):ℝ)^
       (AM+
        AJ)):=by
     dsimp [CM]
     ring
    _≤
     (N:ℝ)*CM*
      (ε/(2*(L:ℝ)*CM)):=
     mul_le_mul_of_nonneg_left hZ
      (mul_nonneg hM hB.le)
    _=(ε/(2*(L:ℝ)))*(N:ℝ):=by
     field_simp [hB.ne',hJ.ne']
  have hR:
    Dr L N Kb (A9 L) j≤
     (ε/(2*(L:ℝ)))*(N:ℝ):=by
   calc
    Dr L N Kb (A9 L) j=
      (N:ℝ)*CE*
       ((((j+1:ℕ):ℝ)^2)/
        (((j+1:ℕ):ℝ)^8)):=by
     unfold Dr
     dsimp [CE]
     ring
    _≤
      (N:ℝ)*CE*
       (ε/(2*(L:ℝ)*CE)):=
     mul_le_mul_of_nonneg_left hT
      (mul_nonneg hM hA.le)
    _=(ε/(2*(L:ℝ)))*(N:ℝ):=by
     field_simp [hA.ne',hJ.ne']
  calc
   _≤ Dq L N Kb (A9 L) j+
     Dr L N Kb (A9 L) j:=hc
   _≤
     (ε/(2*(L:ℝ)))*(N:ℝ)+
      (ε/(2*(L:ℝ)))*(N:ℝ):=
    add_le_add hW hR
   _=(ε/(L:ℝ))*(N:ℝ):=by ring
 have hd:=
  Finset.sum_le_card_nsmul s _
   ((ε/(L:ℝ))*(N:ℝ)) ha
 have hQ:s.card≤ L:=by
  dsimp [s]
  exact Qz L N M
 have he:
   0≤ (ε/(L:ℝ))*(N:ℝ):=
  mul_nonneg (div_nonneg hε.le hJ.le) (Nat.cast_nonneg N)
 calc
  (∑j∈Cv L N M,
    As L N Kb (A9 L) j)
    ≤ s.card • ((ε/(L:ℝ))*(N:ℝ)):=hd
  _=(s.card:ℝ)*((ε/(L:ℝ))*(N:ℝ)):=by simp
  _≤ (L:ℝ)*((ε/(L:ℝ))*(N:ℝ)):=
   mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) he
  _=ε*(N:ℝ):=by
   field_simp [hJ.ne']
def EU (Kb:ℝ):ℝ:=
 8*
  (AC^Kb*
   (5:ℝ)^AB)*
  BK
lemma R5 (Kb:ℝ):
  0<EU Kb:=by
 unfold EU
 positivity [By,
  Ey]
lemma R6 (Kb Ko:ℝ):
  CZ Kb Ko=
   EU Kb*
    A1^Ko:=by
 unfold CZ EU
  B0
 ring
def EV (Kb:ℝ):ℝ:=
 9*
  (AC^Kb*
   (5:ℝ)^AB)
lemma R7 (Kb:ℝ):
  0<EV Kb:=by
 unfold EV
 positivity [By]
lemma R8 (Kb Ko:ℝ):
  DA Kb Ko=
   EV Kb*
    A1^Ko:=by
 unfold DA EV
  B0
 ring
def DY (Kb:ℝ):ℝ:=
 EU Kb*
  Ca*
  (1/(2*log 2))^
   (AM+AJ)
lemma R9 (Kb:ℝ):
  0<DY Kb:=by
 unfold DY
 exact mul_pos
  (mul_pos (R5 Kb)
   G7)
  (Real.rpow_pos_of_pos
   (by positivity [log_pos (by norm_num:(1:ℝ)<2)]) _)
def DZ (Kb:ℝ):ℝ:=
 EV Kb*
  (1/(2*log 2))^(-6:ℝ)
lemma RA (Kb:ℝ):
  0<DZ Kb:=by
 unfold DZ
 exact mul_pos (R7 Kb)
  (Real.rpow_pos_of_pos
   (by positivity [log_pos (by norm_num:(1:ℝ)<2)]) _)
lemma RB
  (Kb D:ℝ) (hD:0<D):
  ∀ᶠ L:ℕ in atTop,
   DY Kb*
     A1^A9 L*
     log (L:ℝ)^(-2+AJ)≤
    E3.rho L/(16*D):=by
 let η:ℝ:=
  2-Bk*log A1 -
   AJ
 have hη:1<η:=by
  dsimp [η]
  linarith [JI]
 have hB:=
  Es
   (C:=DY Kb)
   (D:=16*D) (η:=η) (m:=0)
   (R9 Kb).le
   (mul_pos (by norm_num) hD) hη
 filter_upwards [hB,eventually_ge_atTop 3] with L hC hL
 have hA:(1:ℝ)<L:=by
  exact_mod_cast (show 1<L by omega)
 have hF:0<log (L:ℝ):=log_pos hA
 rw [A9,FH
  (by linarith [BT]) hA]
 have hE:
   log (L:ℝ)^
      (Bk*log A1)*
     log (L:ℝ)^(-2+AJ)=
    log (L:ℝ)^(-η):=by
  rw [←Real.rpow_add hF]
  congr 1
  dsimp [η]
  ring
 calc
  _=
   DY Kb*
    (log (L:ℝ)^
      (Bk*log A1)*
     log (L:ℝ)^(-2+AJ)):=by ring
  _=
   DY Kb*
    log (L:ℝ)^(-η):=by rw [hE]
  _=
   DY Kb*
    log (L:ℝ)^(-η)*
    log (log (L:ℝ))^(0:ℝ):=by
   rw [Real.rpow_zero,mul_one]
  _≤ _:=hC
lemma RC
  (Kb D:ℝ) (hD:0<D):
  ∀ᶠ L:ℕ in atTop,
   DZ Kb*
     A1^A9 L*
     log (L:ℝ)^
      (-AB-6)≤
    E3.rho L/(16*D):=by
 let η:ℝ:=
  AB+6 -
   Bk*log A1
 have hη:1<η:=by
  dsimp [η]
  linarith [JK]
 have hB:=
  Es
   (C:=DZ Kb)
   (D:=16*D) (η:=η) (m:=0)
   (RA Kb).le
   (mul_pos (by norm_num) hD) hη
 filter_upwards [hB,eventually_ge_atTop 3] with L hC hL
 have hA:(1:ℝ)<L:=by
  exact_mod_cast (show 1<L by omega)
 have hF:0<log (L:ℝ):=log_pos hA
 rw [A9,FH
  (by linarith [BT]) hA]
 have hE:
   log (L:ℝ)^
      (Bk*log A1)*
     log (L:ℝ)^
      (-AB-6)=
    log (L:ℝ)^(-η):=by
  rw [←Real.rpow_add hF]
  congr 1
  dsimp [η]
  ring
 calc
  _=
   DZ Kb*
    (log (L:ℝ)^
      (Bk*log A1)*
     log (L:ℝ)^
      (-AB-6)):=by ring
  _=
   DZ Kb*
    log (L:ℝ)^(-η):=by rw [hE]
  _=
   DZ Kb*
    log (L:ℝ)^(-η)*
    log (log (L:ℝ))^(0:ℝ):=by
   rw [Real.rpow_zero,mul_one]
  _≤ _:=hC
lemma RD
  (Kb D:ℝ) (hD:0<D):
  ∀ᶠ L:ℕ in atTop,∀ N M:ℕ,
   (∑j∈DX L M,
    As
     L N Kb (A9 L) j)≤
    (N:ℝ)*E3.rho L/(2*D):=by
 rcases JQ with ⟨HS,hC,hB⟩
 rcases eventually_atTop.1
   JS with ⟨HP,hA⟩
 let H:ℕ:=max HS HP
 filter_upwards
  [RB Kb D hD,
   RC Kb D hD,
   eventually_ge_atTop (2^9),
   eventually_ge_atTop 17,
   Gv (max H 1)] with
   L hZ hO hH hF hg
 intro N M
 have hG:3≤ L:=by omega
 have hW:9≤ Nat.log 2 L:=by
  have h:=
   Nat.log_mono_right (b:=2) hH
  rw [Nat.log_pow (by norm_num:1<2)] at h
  exact h
 have hi:H≤ BL L:=
  (le_max_left H 1).trans hg
 have hh:1≤ BL L:=
  (le_max_right H 1).trans hg
 have hX:=
  JJ hG hW
 have hV:0<log (L:ℝ):=
  log_pos (by exact_mod_cast (show 1<L by omega))
 have he:
   0<log (L:ℝ)/(2*log 2):=by
  positivity [log_pos (by norm_num:(1:ℝ)<2)]
 have hQ:0<(1/(2*log 2):ℝ):=by
  positivity [log_pos (by norm_num:(1:ℝ)<2)]
 let s:=DX L M
 have hc:
   ∀ j∈s,
    As
      L N Kb (A9 L) j≤
     (N:ℝ)*
       (E3.rho L/(16*D))+
      (N:ℝ)*
       (E3.rho L/(16*D)):=by
  intro j hj
  have hR:=hj
  dsimp [s] at hR
  rw [DX,mem_filter] at hR
  have ha:=hR.2.2
  have ho:
    BL L≤ j:=
   G5 ha
  have hE:H≤ j:=hi.trans ho
  have hK:HS≤ j:=(le_max_left HS HP).trans hE
  have hJ:HP≤ j:=(le_max_right HS HP).trans hE
  have hf:=
   JP
    (L:=L) (N:=N) (j:=j)
    (Kb:=Kb) (Ko:=A9 L)
    hG (hC.trans hK) (hB j hK).1 (hB j hK).2
  let r:ℝ:=
   AM+AJ
  have hr:r<0:=by
   dsimp [r]
   exact JR
  have hn:
    (0:ℝ)<BL L:=by
   exact_mod_cast (show 0<BL L by omega)
  have hk:
    (BL L:ℝ)≤
     (((j+1:ℕ):ℝ)):=by
   exact_mod_cast (show BL L≤ j+1 by omega)
  have hS:
    (((j+1:ℕ):ℝ)^r)≤
     (BL L:ℝ)^r:=
   Real.rpow_le_rpow_of_nonpos hn hk hr.le
  have hl:
    (BL L:ℝ)^r≤
     (1/(2*log 2))^r*
      log (L:ℝ)^r:=by
   have hL:=
    Real.rpow_le_rpow_of_nonpos
     he hX hr.le
   calc
    _≤ (log (L:ℝ)/(2*log 2))^r:=hL
    _=
      (1/(2*log 2))^r*
       log (L:ℝ)^r:=by
     rw [show log (L:ℝ)/(2*log 2)=
       (1/(2*log 2))*log (L:ℝ) by ring,
      Real.mul_rpow hQ.le hV.le]
  have hd:
    log (dy j:ℝ)^AM*
      A4 j^(2:ℝ)≤
     Ca*
      ((1/(2*log 2))^r*
       log (L:ℝ)^r):=by
   calc
    _≤ Ca*
      (((j+1:ℕ):ℝ)^r):=by
     simpa [r] using hA j hJ
    _≤ Ca*
      ((BL L:ℝ)^r):=
     mul_le_mul_of_nonneg_left hS
      G7.le
    _≤ Ca*
      ((1/(2*log 2))^r*
       log (L:ℝ)^r):=
     mul_le_mul_of_nonneg_left hl
      G7.le
  have hP:
    ((((j+1:ℕ):ℝ)^2)/
      (((j+1:ℕ):ℝ)^8))≤
     (1/(2*log 2))^(-6:ℝ)*
      log (L:ℝ)^(-6:ℝ):=by
   have hT:
     (((j+1:ℕ):ℝ)^(-6:ℝ))≤
      (BL L:ℝ)^(-6:ℝ):=
    Real.rpow_le_rpow_of_nonpos hn hk (by norm_num)
   have hm:
     (BL L:ℝ)^(-6:ℝ)≤
      (1/(2*log 2))^(-6:ℝ)*
       log (L:ℝ)^(-6:ℝ):=by
    have hL:=
     Real.rpow_le_rpow_of_nonpos
      he hX (by norm_num:(-6:ℝ)≤ 0)
    calc
     _≤ (log (L:ℝ)/(2*log 2))^(-6:ℝ):=hL
     _=
       (1/(2*log 2))^(-6:ℝ)*
        log (L:ℝ)^(-6:ℝ):=by
      rw [show log (L:ℝ)/(2*log 2)=
        (1/(2*log 2))*log (L:ℝ) by ring,
       Real.mul_rpow hQ.le hV.le]
   calc
    _=(((j+1:ℕ):ℝ)^(-6:ℝ)):=by
     simpa using (Gu j).symm
    _≤ _:=hT.trans hm
  have hY:
    Dq L N Kb (A9 L) j≤
     (N:ℝ)*
      (DY Kb*
       A1^A9 L*
       log (L:ℝ)^
        (-2+AJ)):=by
   calc
    _=
     (CZ Kb (A9 L)*(N:ℝ)*
      log (L:ℝ)^
       (-AB+
        AO))*
      (log (dy j:ℝ)^
        AM*
       A4 j^(2:ℝ)):=by
     unfold Dq
     ring
    _≤
     (CZ Kb (A9 L)*(N:ℝ)*
      log (L:ℝ)^
       (-AB+
        AO))*
      (Ca*
       ((1/(2*log 2))^r*
        log (L:ℝ)^r)):=by
     apply mul_le_mul_of_nonneg_left hd
     exact mul_nonneg
      (mul_nonneg
       (G6 _ _).le
       (Nat.cast_nonneg N))
      (Real.rpow_nonneg hV.le _)
    _=
     CZ Kb (A9 L)*(N:ℝ)*
      log (L:ℝ)^
       (-AB+
        AO)*
      (Ca*
       ((1/(2*log 2))^r*
        log (L:ℝ)^r)):=by
     ring
    _=_:=by
     rw [R6]
     unfold DY
     dsimp [r]
     have hb:
       -AB+
          AO+
         (AM+
          AJ)=
        -2+AJ:=by
      unfold AM
      calc
       _=
         Ae+
          AO+
          AJ:=by ring
       _=-2+AJ:=by
        rw [J7]
     have hU:
       log (L:ℝ)^
          (-AB+
           AO)*
         log (L:ℝ)^
          (AM+
           AJ)=
        log (L:ℝ)^
         (-2+AJ):=by
      rw [←Real.rpow_add hV,hb]
     rw [show
      EU Kb*
         A1^A9 L*(N:ℝ)*
         log (L:ℝ)^
          (-AB+
           AO)*
         (Ca*
          ((1/(2*log 2))^
            (AM+
             AJ)*
           log (L:ℝ)^
            (AM+
             AJ)))=
        (EU Kb*
         A1^A9 L*(N:ℝ)*
         Ca*
         (1/(2*log 2))^
          (AM+
           AJ))*
         (log (L:ℝ)^
           (-AB+
            AO)*
          log (L:ℝ)^
           (AM+
            AJ)) by ring,
      hU]
     ring
  have hN:
    Dr L N Kb (A9 L) j≤
     (N:ℝ)*
      (DZ Kb*
       A1^A9 L*
       log (L:ℝ)^
        (-AB-6)):=by
   calc
    _≤
     DA Kb (A9 L)*(N:ℝ)*
      log (L:ℝ)^(-AB)*
      ((1/(2*log 2))^(-6:ℝ)*
       log (L:ℝ)^(-6:ℝ)):=by
     unfold Dr
     apply mul_le_mul_of_nonneg_left hP
     exact mul_nonneg
      (mul_nonneg
       (Gw _ _).le
       (Nat.cast_nonneg N))
      (Real.rpow_nonneg hV.le _)
    _=_:=by
     rw [R8]
     unfold DZ
     have hU:
       log (L:ℝ)^(-AB)*
         log (L:ℝ)^(-6:ℝ)=
        log (L:ℝ)^
         (-AB-6):=by
      rw [←Real.rpow_add hV]
      congr 1
     rw [show
      EV Kb*
         A1^A9 L*(N:ℝ)*
         log (L:ℝ)^
          (-AB)*
         ((1/(2*log 2))^(-6:ℝ)*
          log (L:ℝ)^(-6:ℝ))=
        (EV Kb*
         A1^A9 L*(N:ℝ)*
         (1/(2*log 2))^(-6:ℝ))*
         (log (L:ℝ)^
           (-AB)*
          log (L:ℝ)^(-6:ℝ)) by ring,
      hU]
     ring
  have hI:0≤ (N:ℝ):=Nat.cast_nonneg N
  calc
   _≤ Dq L N Kb (A9 L) j+
     Dr L N Kb (A9 L) j:=hf
   _≤
     (N:ℝ)*
       (DY Kb*
        A1^A9 L*
        log (L:ℝ)^
         (-2+AJ))+
      (N:ℝ)*
       (DZ Kb*
        A1^A9 L*
        log (L:ℝ)^
         (-AB-6)):=
    add_le_add hY hN
   _≤
     (N:ℝ)*
       (E3.rho L/(16*D))+
      (N:ℝ)*
       (E3.rho L/(16*D)):=
    add_le_add
     (mul_le_mul_of_nonneg_left hZ hI)
     (mul_le_mul_of_nonneg_left hO hI)
 have hp:=
  Finset.sum_le_card_nsmul s _
   ((N:ℝ)*(E3.rho L/(16*D))+
    (N:ℝ)*(E3.rho L/(16*D))) hc
 have hM:s.card≤ 4:=by
  dsimp [s]
  exact Qw L M
 have hq:
   0≤
    (N:ℝ)*(E3.rho L/(16*D))+
     (N:ℝ)*(E3.rho L/(16*D)):=by
  positivity [E3.roughDensity_pos hG]
 calc
  (∑j∈DX L M,
    As L N Kb (A9 L) j)
    ≤ s.card •
     ((N:ℝ)*(E3.rho L/(16*D))+
      (N:ℝ)*(E3.rho L/(16*D))):=
   hp
  _=(s.card:ℝ)*
     ((N:ℝ)*(E3.rho L/(16*D))+
      (N:ℝ)*(E3.rho L/(16*D))):=by
   simp only [nsmul_eq_mul]
  _≤ (4:ℝ)*
     ((N:ℝ)*(E3.rho L/(16*D))+
      (N:ℝ)*(E3.rho L/(16*D))):=
   mul_le_mul_of_nonneg_right (by exact_mod_cast hM) hq
  _=(N:ℝ)*E3.rho L/(2*D):=by
   field_simp [hD.ne']
   <;>ring
lemma RE
  (Kb D:ℝ) (hD:0<D):
  ∀ᶠ L:ℕ in atTop,∀ᶠ N:ℕ in atTop,∀ M:ℕ,
   (∑j∈range M,
    As
     L N Kb (A9 L) j)≤
    (N:ℝ)*E3.rho L/D:=by
 filter_upwards
  [RD Kb D hD,
   eventually_ge_atTop 17] with L hC hL
 have hA:3≤ L:=by omega
 have hε:
   0<E3.rho L/(2*D):=
  div_pos (E3.roughDensity_pos hA)
   (mul_pos (by norm_num) hD)
 filter_upwards
  [R4
   L Kb hL hε] with N hB
 intro M
 rw [R1 hL]
 calc
  (∑j∈DX L M,
    As L N Kb (A9 L) j)+
    ∑j∈Cv L N M,
     As L N Kb (A9 L) j
    ≤
   (N:ℝ)*E3.rho L/(2*D)+
    (E3.rho L/(2*D))*(N:ℝ):=
   add_le_add (hC N M) (hB M)
  _=(N:ℝ)*E3.rho L/D:=by
   field_simp [hD.ne']
   <;>ring
lemma eventually_sum_mixedCanonicalBoundaryBlock_le_roughDensity
  (Kb:ℝ):
  ∀ᶠ L:ℕ in atTop,∀ᶠ N:ℕ in atTop,∀ M:ℕ,
   (∑j∈range M,
    As
     L N Kb (A9 L) j)≤
    (N:ℝ)*E3.rho L/512:=by
 simpa using
  (RE
   Kb (512:ℝ) (by norm_num))
end
end E3.A3

-- MixedFinalSummation
namespace E3.A3
open Filter Finset Real
open scoped BigOperators
section
lemma eventually_exists_forall_sum_mixedRefined_add_one_le_roughDensity
  (Kb:ℝ):
  ∀ᶠ L:ℕ in atTop,
   ∃ N₀:ℕ,∀ N≥ N₀,
    (∑j∈range (Nat.log 2 N+1),
     BP
      L N A8 Kb
       AU (A9 L)
       AC A1 j)+1≤
     (N:ℝ)*E3.rho L/64:=by
 obtain ⟨J,hO⟩:=
  Qj
 filter_upwards
  [Ql
    Kb (512:ℝ) (by norm_num),
   Qn
    Kb (512:ℝ) (by norm_num),
   Qo
    Kb (512:ℝ) (by norm_num),
   eventually_sum_mixedCanonicalBoundaryBlock_le_roughDensity Kb,
   QS J Kb,
   eventually_ge_atTop 17] with
   L hM hP hY hI hU hL
 have hB:3≤ L:=by omega
 rcases eventually_atTop.1 hY with ⟨Nt,hG⟩
 rcases eventually_atTop.1 hI with ⟨Nb,hC⟩
 obtain ⟨No,hE⟩:=
  Q1
   hB (D:=(512:ℝ)) (by norm_num)
 let N₀:ℕ:=max Nt (max Nb (max No (max (2^J) 2)))
 refine ⟨N₀,?_⟩
 intro N hN
 have hH:Nt≤ N:=
  (le_max_left Nt (max Nb (max No (max (2^J) 2)))).trans hN
 have hD:Nb≤ N:=
  (le_trans (le_max_left Nb (max No (max (2^J) 2)))
   (le_max_right Nt (max Nb (max No (max (2^J) 2))))).trans hN
 have hF:No≤ N:=
  (le_trans (le_max_left No (max (2^J) 2))
   (le_trans (le_max_right Nb (max No (max (2^J) 2)))
    (le_max_right Nt
     (max Nb (max No (max (2^J) 2)))))).trans hN
 have hT:2^J≤ N:=
  (le_trans (le_max_left (2^J) 2)
   (le_trans (le_max_right No (max (2^J) 2))
    (le_trans (le_max_right Nb (max No (max (2^J) 2)))
     (le_max_right Nt
      (max Nb (max No (max (2^J) 2))))))).trans hN
 let M:ℕ:=Nat.log 2 N+1
 have hA:J≤ M:=by
  dsimp [M]
  exact (Nat.le_log_of_pow_le (by norm_num) hT).trans
   (Nat.le_add_right _ _)
 have hb:
   (∑j∈range M,
    Bf
     L N Kb (A9 L) j)≤
    (∑j∈range M,
     BV
      L N Kb (A9 L) j)+
    ∑j∈range M,
     As
      L N Kb (A9 L) j:=by
  have hW:
    (∑j∈range M,
     Bf
      L N Kb (A9 L) j)=
     (∑j∈range J,
      Bf
       L N Kb (A9 L) j)+
     ∑j∈Ico J M,
      Bf
       L N Kb (A9 L) j:=
   (sum_range_add_sum_Ico _ hA).symm
  have hX:=
   hO J le_rfl L N M Kb (A9 L)
  have ha:
    (∑j∈Ico J M,
     BV
      L N Kb (A9 L) j)≤
     ∑j∈range M,
      BV
       L N Kb (A9 L) j:=by
   apply sum_le_sum_of_subset_of_nonneg
   ·intro j hj
    exact mem_range.mpr (mem_Ico.mp hj).2
   ·intro j hQ hR
    exact QX hB
  have hK:
    (∑j∈Ico J M,
     As
      L N Kb (A9 L) j)≤
     ∑j∈range M,
      As
       L N Kb (A9 L) j:=by
   apply sum_le_sum_of_subset_of_nonneg
   ·intro j hj
    exact mem_range.mpr (mem_Ico.mp hj).2
   ·intro j hQ hR
    exact Qs hB
  calc
   (∑j∈range M,
     Bf
      L N Kb (A9 L) j)=
    (∑j∈range J,
     Bf
      L N Kb (A9 L) j)+
    ∑j∈Ico J M,
     Bf
      L N Kb (A9 L) j:=hW
   _=
    ∑j∈Ico J M,
     Bf
      L N Kb (A9 L) j:=by
     rw [hU N,zero_add]
   _=
    (∑j∈Ico J M,
     BV
      L N Kb (A9 L) j)+
    ∑j∈Ico J M,
     As
      L N Kb (A9 L) j:=hX
   _≤
    (∑j∈range M,
     BV
      L N Kb (A9 L) j)+
    ∑j∈range M,
     As
      L N Kb (A9 L) j:=
    add_le_add ha hK
 have hV:=
  QR
   (L:=L) (N:=N) (M:=M)
   (Kb:=Kb) (Ko:=A9 L) hB
 have hZ:=hG N hH M
 have hJ:=hC N hD M
 have hS:=hE N hF
 have hc:0≤ E3.rho L:=
  (E3.roughDensity_pos hB).le
 calc
  (∑j∈range (Nat.log 2 N+1),
    BP
     L N A8 Kb
      AU (A9 L)
      AC A1 j)+1=
   (∑j∈range M,
    BP
     L N A8 Kb
      AU (A9 L)
      AC A1 j)+1:=by
    rfl
  _≤
   ((∑j∈range M,
     CY
      L N Kb (A9 L) j)+
    (∑j∈range M,
     Bl
      L N Kb (A9 L) j)+
    (∑j∈range M,
     BV
      L N Kb (A9 L) j)+
    (∑j∈range M,
     As
      L N Kb (A9 L) j))+1:=by
   gcongr
   exact hV.trans (by linarith [hb])
  _≤
   ((N:ℝ)*E3.rho L/512+
    (N:ℝ)*E3.rho L/512+
    (N:ℝ)*E3.rho L/512+
    (N:ℝ)*E3.rho L/512)+
    (N:ℝ)*E3.rho L/512:=by
   linarith [hM N M,hP N M,
    hZ,hJ,hS]
  _≤ (N:ℝ)*E3.rho L/64:=by
   have hx:
     0≤ (N:ℝ)*E3.rho L:=
    mul_nonneg (Nat.cast_nonneg N) hc
   nlinarith
end
end E3.A3

-- Unconditional
namespace E3.A3
open Filter Finset Real
open scoped BigOperators
section
lemma erdos327FullConclusion_unconditional:
  E3.Erdos327FullConclusion:=by
 obtain ⟨K,hK⟩:=Oq
 have hG:
   ∀ᶠ J:ℕ in atTop,
    ∃ N₀:ℕ,∀ N≥ N₀,
     (∑j∈range (Nat.log 2 N+1),
      BP
       (Ak J) N
        A8 K
        AU
         (A9 (Ak J))
        AC A1 j)+1≤
      (N:ℝ)*
       E3.rho (Ak J)/64:=
  Gq.eventually
   (eventually_exists_forall_sum_mixedRefined_add_one_le_roughDensity K)
 have hJ:
   ∀ᶠ J:ℕ in atTop,
    2*Cm
      AU BS*
      BS^(-A9 (Ak J))≤
     E3.rho (Ak J)/64:=
  Gq.eventually
   Pc
 obtain ⟨J,hO,hE,hI⟩:=
  ((eventually_exists_forall_card_rankBad_le_roughDensity K).and
   (hG.and hJ)).exists
 rcases hO with ⟨Ns,hO⟩
 rcases hE with ⟨Nm,hE⟩
 let L:ℕ:=Ak J
 let N₀:ℕ:=
  max Ns (max Nm (max L (4*AL L)))
 have hL:3≤ L:=by
  dsimp [L]
  exact FK J
 apply E3.erdos327FullConclusion_of_canonical_estimates
  (Ab:=A8) (Kb:=K)
  (Ao:=AU) (Ko:=A9 L)
  hL
 ·intro N hN
  exact
   (le_trans
    (le_max_right L (4*AL L))
    (le_trans
     (le_max_right Nm (max L (4*AL L)))
     (le_max_right Ns
      (max Nm (max L (4*AL L)))))).trans hN
 ·intro N hN
  have hD:Ns≤ N:=
   (le_max_left Ns
    (max Nm (max L (4*AL L)))).trans hN
  have hC:Nm≤ N:=
   (le_trans
    (le_max_left Nm (max L (4*AL L)))
    (le_max_right Ns
     (max Nm (max L (4*AL L))))).trans hN
  have hA:L≤ N:=
   (le_trans
    (le_max_left L (4*AL L))
    (le_trans
     (le_max_right Nm (max L (4*AL L)))
     (le_max_right Ns
      (max Nm (max L (4*AL L)))))).trans hN
  have hB:2≤ N:=by omega
  have hP:
    ((E3.rankBad (E3.upto N)
     (regularSource L A8 K N)
     ArithmeticFunction.cardFactors).card:ℝ)≤
      (N:ℝ)*E3.rho L/16:=by
   simpa [L] using hO N hD
  have hM:
    2*Cm
      AU BS*
      BS^(-A9 L)≤
     E3.rho L/64:=by
   simpa [L] using hI
  have hH:
    (∑j∈range (Nat.log 2 N+1),
     BP
      L N A8 K
       AU (A9 L)
       AC A1 j)+1≤
      (N:ℝ)*E3.rho L/64:=by
   simpa [L] using hE N hC
  have hF:=
   card_mixedEdges_le_refinedScheduled_sum_add_one
    (L:=L) (N:=N)
    (Ab:=A8) (Kb:=K)
    (Ao:=AU) (Ko:=A9 L)
    (qb:=AC) (qo:=A1)
    hL hB By
    BT Go
  exact
   ⟨Os
     hL hA hB hK,
    hP,
    irregularOddHost_le_one_sixty_fourth
     hL (by omega) (by omega) hM,
    hF.trans hH⟩
lemma erdos327Conclusion_unconditional:
  E3.Erdos327Conclusion:=
 erdos327FullConclusion_unconditional.1
end
end E3.A3
end

theorem OMA.solution : type_of% @OMA.S_erdos_327.main := by
  obtain ⟨c, hc, N₀, h⟩ := E3.A3.erdos327Conclusion_unconditional
  exact ⟨c, hc, Filter.eventually_atTop.mpr ⟨N₀, h⟩⟩

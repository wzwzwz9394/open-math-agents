import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @chrisneeley

namespace OMA.P_Erdos402_H2

open Real MeasureTheory Finset

private noncomputable def besselTerm (n : ℕ) (s : ℝ) : ℝ :=
  ((529 : ℝ) ^ n / (n.factorial : ℝ) ^ 2) * s ^ n

private noncomputable def besselF (s : ℝ) : ℝ :=
  ∑' n : ℕ, besselTerm n s

private lemma besselTerm_bound (n : ℕ) {R s : ℝ} (_hR : 0 ≤ R) (hs : |s| ≤ R) :
    ‖besselTerm n s‖ ≤ (529 * R) ^ n / (n.factorial : ℝ) := by
  have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hfac2 : (n.factorial : ℝ) ≤ (n.factorial : ℝ) ^ 2 := by nlinarith
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  rw [besselTerm, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_pow, abs_pow,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 529),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.factorial : ℝ))]
  calc
    (529 : ℝ) ^ n / (n.factorial : ℝ) ^ 2 * |s| ^ n
      ≤ (529 : ℝ) ^ n / (n.factorial : ℝ) * R ^ n := by
        gcongr
    _ = (529 * R) ^ n / (n.factorial : ℝ) := by rw [mul_pow]; ring

private lemma summable_besselTerm (s : ℝ) : Summable (fun n : ℕ => besselTerm n s) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => (529 * |s|) ^ n / (n.factorial : ℝ))
    (Real.summable_pow_div_factorial (529 * |s|)) (fun n => besselTerm_bound n (abs_nonneg s) le_rfl)

private lemma continuous_besselF : Continuous besselF := by
  rw [continuous_iff_continuousAt]
  intro s₀
  let R : ℝ := |s₀| + 1
  have hR : 0 ≤ R := by positivity
  have hcontOn : ContinuousOn besselF (Set.Icc (-R) R) := by
    refine continuousOn_tsum (f := fun n s => besselTerm n s)
      (u := fun n => (529 * R) ^ n / (n.factorial : ℝ))
      (fun n => by unfold besselTerm; fun_prop)
      (Real.summable_pow_div_factorial (529 * R))
      (fun n s hs => besselTerm_bound n hR (abs_le.mpr hs))
  exact hcontOn.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le s₀]) (by linarith [le_abs_self s₀]))

private lemma beta_int : ∀ n k : ℕ,
    ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ n * t ^ (2 * k) =
      ((4 : ℝ) ^ n * (n.factorial : ℝ) * ((n + k).factorial : ℝ) * ((2 * k).factorial : ℝ)) /
        ((k.factorial : ℝ) * ((2 * (n + k) + 1).factorial : ℝ))
  | 0, k => by
    simp only [pow_zero, one_mul, Nat.factorial_zero, zero_add, Nat.cast_one, mul_one,
      integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    have hfac : ((2 * k + 1).factorial : ℝ) = ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (2 * k)
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2kf : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
    have h2k1 : ((2 * k : ℝ) + 1) ≠ 0 := by positivity
    rw [hfac]
    push_cast
    field_simp
  | n + 1, k => by
    have hstep :
        ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (n + 1) * t ^ (2 * k) =
          (2 * ((n : ℝ) + 1) / (2 * (k : ℝ) + 1)) *
            ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ n * t ^ (2 * (k + 1)) := by
      let u : ℝ → ℝ := fun t => (1 - t ^ 2) ^ (n + 1)
      let u' : ℝ → ℝ := fun t => -2 * ((n : ℝ) + 1) * t * (1 - t ^ 2) ^ n
      let v : ℝ → ℝ := fun t => t ^ (2 * k + 1) / (2 * (k : ℝ) + 1)
      let v' : ℝ → ℝ := fun t => t ^ (2 * k)
      have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' x) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (0 - 2 * x ^ (2 - 1)) x :=
          (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
        have h2 := h1.pow (n + 1)
        refine h2.congr_deriv ?_
        dsimp only [u']
        push_cast
        ring
      have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' x) x := by
        intro x _
        have h1 := (hasDerivAt_pow (2 * k + 1) x).div_const (2 * (k : ℝ) + 1)
        have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
        refine h1.congr_deriv ?_
        dsimp only [v']
        push_cast
        field_simp
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
        (Continuous.intervalIntegrable (by unfold u'; fun_prop) 0 1)
        (Continuous.intervalIntegrable (by unfold v'; fun_prop) 0 1)
      have hbd : u 1 * v 1 - u 0 * v 0 = 0 := by
        simp [u, v, zero_pow (Nat.succ_ne_zero _)]
      rw [hbd, zero_sub] at hibp
      change ∫ t in (0 : ℝ)..1, u t * v' t = _
      rw [hibp, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
      congr 1
      ext t
      simp only [u', v]
      have hpow : t ^ (2 * (k + 1)) = t * t ^ (2 * k + 1) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ']
      rw [hpow]
      ring
    rw [hstep, beta_int n (k + 1)]
    have hnk : n + (k + 1) = (n + 1) + k := by omega
    rw [hnk]
    have hfn1 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ n
    have hfk1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hf2k2 : ((2 * (k + 1)).factorial : ℝ) =
        (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
      have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [hfn1, hfk1, hf2k2, pow_succ]
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2k1_ne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h2nk_ne : (((2 * (n + 1 + k) + 1).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    ring

private lemma hasSum_exp_add_exp_neg (z : ℂ) :
    HasSum (fun k : ℕ => (2 : ℂ) * z ^ (2 * k) / ((2 * k).factorial : ℂ))
      (Complex.exp z + Complex.exp (-z)) := by
  have h1 : HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have h2 : HasSum (fun n : ℕ => (-z) ^ n / (n.factorial : ℂ)) (Complex.exp (-z)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (-z)
  have hadd := h1.add h2
  have hs_even : Summable (fun k : ℕ =>
      z ^ (2 * k) / ((2 * k).factorial : ℂ) + (-z) ^ (2 * k) / ((2 * k).factorial : ℂ)) :=
    hadd.summable.comp_injective (fun a b h => by omega)
  have hs_odd : Summable (fun k : ℕ =>
      z ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ) + (-z) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)) :=
    hadd.summable.comp_injective (fun a b h => by omega)
  have hzero : ∀ k : ℕ, z ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ) +
      (-z) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ) = 0 := by
    intro k
    rw [neg_pow, Odd.neg_one_pow ⟨k, rfl⟩]
    ring
  have heven : ∀ k : ℕ, z ^ (2 * k) / ((2 * k).factorial : ℂ) +
      (-z) ^ (2 * k) / ((2 * k).factorial : ℂ) = (2 : ℂ) * z ^ (2 * k) / ((2 * k).factorial : ℂ) := by
    intro k
    rw [neg_pow, Even.neg_one_pow ⟨k, by omega⟩]
    ring
  have hsplit := tsum_even_add_odd (f := fun n : ℕ => z ^ n / (n.factorial : ℂ) + (-z) ^ n / (n.factorial : ℂ)) hs_even hs_odd
  simp only [hzero, tsum_zero, add_zero] at hsplit
  have hval : ∑' k : ℕ, (z ^ (2 * k) / ((2 * k).factorial : ℂ) +
      (-z) ^ (2 * k) / ((2 * k).factorial : ℂ)) = Complex.exp z + Complex.exp (-z) :=
    hsplit.trans hadd.tsum_eq
  have hres : HasSum (fun k : ℕ => z ^ (2 * k) / ((2 * k).factorial : ℂ) +
      (-z) ^ (2 * k) / ((2 * k).factorial : ℂ)) (Complex.exp z + Complex.exp (-z)) := by
    rw [← hval]; exact hs_even.hasSum
  simpa only [heven] using hres

private lemma hasSum_two_sinh (r : ℂ) :
    HasSum (fun m : ℕ => (2 : ℂ) * r ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ))
      (2 * Complex.sinh r) := by
  have h1 : HasSum (fun n : ℕ => r ^ n / (n.factorial : ℂ)) (Complex.exp r) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp r
  have h2 : HasSum (fun n : ℕ => (-r) ^ n / (n.factorial : ℂ)) (Complex.exp (-r)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (-r)
  have hsub := h1.sub h2
  have hsinh : Complex.exp r - Complex.exp (-r) = 2 * Complex.sinh r := by
    rw [Complex.sinh]; ring
  rw [hsinh] at hsub
  have hs_even : Summable (fun m : ℕ =>
      r ^ (2 * m) / ((2 * m).factorial : ℂ) - (-r) ^ (2 * m) / ((2 * m).factorial : ℂ)) :=
    hsub.summable.comp_injective (fun a b h => by omega)
  have hs_odd : Summable (fun m : ℕ =>
      r ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ) - (-r) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ)) :=
    hsub.summable.comp_injective (fun a b h => by omega)
  have heven : ∀ m : ℕ, r ^ (2 * m) / ((2 * m).factorial : ℂ) -
      (-r) ^ (2 * m) / ((2 * m).factorial : ℂ) = 0 := by
    intro m
    rw [neg_pow, Even.neg_one_pow ⟨m, by omega⟩]
    ring
  have hodd : ∀ m : ℕ, r ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ) -
      (-r) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ) =
      (2 : ℂ) * r ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ) := by
    intro m
    rw [neg_pow, Odd.neg_one_pow ⟨m, rfl⟩]
    ring
  have hsplit := tsum_even_add_odd (f := fun n : ℕ => r ^ n / (n.factorial : ℂ) - (-r) ^ n / (n.factorial : ℂ)) hs_even hs_odd
  simp only [heven, tsum_zero, zero_add] at hsplit
  have hval : ∑' m : ℕ, (r ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ) -
      (-r) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ)) = 2 * Complex.sinh r :=
    hsplit.trans hsub.tsum_eq
  have hres : HasSum (fun m : ℕ => r ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ) -
      (-r) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ)) (2 * Complex.sinh r) := by
    rw [← hval]; exact hs_odd.hasSum
  simpa only [hodd] using hres

private lemma integral_pow_cosh (n : ℕ) (y : ℂ) :
    ∫ t in (0 : ℝ)..1, (((1 - t ^ 2) ^ n : ℝ) : ℂ) * (Complex.exp (y * t) + Complex.exp (-(y * t))) =
      ∑' k : ℕ,
        (2 : ℂ) * y ^ (2 * k) / ((2 * k).factorial : ℂ) *
          (((4 : ℝ) ^ n * (n.factorial : ℝ) * ((n + k).factorial : ℝ) * ((2 * k).factorial : ℝ)) /
            ((k.factorial : ℝ) * ((2 * (n + k) + 1).factorial : ℝ)) : ℂ) := by
  have hsum : ∀ t : ℝ,
      HasSum (fun k : ℕ => (((1 - t ^ 2) ^ n : ℝ) : ℂ) *
        ((2 : ℂ) * (y * (t : ℂ)) ^ (2 * k) / ((2 * k).factorial : ℂ)))
        ((((1 - t ^ 2) ^ n : ℝ) : ℂ) * (Complex.exp (y * t) + Complex.exp (-(y * t)))) :=
    fun t => (hasSum_exp_add_exp_neg (y * t)).mul_left _
  have hbound : ∀ k : ℕ, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(((1 - t ^ 2) ^ n : ℝ) : ℂ) *
        ((2 : ℂ) * (y * (t : ℂ)) ^ (2 * k) / ((2 * k).factorial : ℂ))‖ ≤
        2 * ‖y‖ ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    intro k t ht
    have ht0 : 0 ≤ t := le_of_lt ht.1
    have ht1 : t ≤ 1 := ht.2
    have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith
    have h1t1 : 1 - t ^ 2 ≤ 1 := by nlinarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg h1t n),
      norm_div, norm_mul, Complex.norm_ofNat, norm_pow, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg ht0, Complex.norm_natCast]
    have hp1 : (1 - t ^ 2) ^ n ≤ 1 := pow_le_one₀ h1t h1t1
    have hp2 : t ^ (2 * k) ≤ 1 := pow_le_one₀ ht0 ht1
    have hmul : (‖y‖ * t) ^ (2 * k) ≤ ‖y‖ ^ (2 * k) := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg y) _) hp2
    calc
      (1 - t ^ 2) ^ n * (2 * (‖y‖ * t) ^ (2 * k) / ((2 * k).factorial : ℝ))
        ≤ 1 * (2 * ‖y‖ ^ (2 * k) / ((2 * k).factorial : ℝ)) := by gcongr
      _ = 2 * ‖y‖ ^ (2 * k) / ((2 * k).factorial : ℝ) := one_mul _
  have hsum_norm : Summable (fun k : ℕ => 2 * ‖y‖ ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
    have h := (Real.summable_pow_div_factorial ‖y‖).mul_left 2
    have hcomp : Summable (fun k : ℕ => 2 * (‖y‖ ^ (2 * k) / ((2 * k).factorial : ℝ))) :=
      h.comp_injective (i := fun k : ℕ => 2 * k) (fun a b hab => by dsimp at hab; omega)
    simpa [mul_div_assoc] using hcomp
  rw [intervalIntegral.integral_of_le zero_le_one]
  have heq : (fun t : ℝ => (((1 - t ^ 2) ^ n : ℝ) : ℂ) * (Complex.exp (y * t) + Complex.exp (-(y * t)))) =
      (fun t : ℝ => ∑' k : ℕ, (((1 - t ^ 2) ^ n : ℝ) : ℂ) *
        ((2 : ℂ) * (y * (t : ℂ)) ^ (2 * k) / ((2 * k).factorial : ℂ))) := by
    ext t; exact (hsum t).tsum_eq.symm
  rw [heq]
  rw [MeasureTheory.integral_tsum
    (fun k => (by fun_prop : Continuous fun t : ℝ => (((1 - t ^ 2) ^ n : ℝ) : ℂ) *
      ((2 : ℂ) * (y * (t : ℂ)) ^ (2 * k) / ((2 * k).factorial : ℂ))).aestronglyMeasurable)
    (by
      refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := ∑' k : ℕ, 2 * ‖y‖ ^ (2 * k) / ((2 * k).factorial : ℝ))))
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum_norm]
      refine ENNReal.tsum_le_tsum fun k => ?_
      calc
        ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖(((1 - t ^ 2) ^ n : ℝ) : ℂ) *
            ((2 : ℂ) * (y * (t : ℂ)) ^ (2 * k) / ((2 * k).factorial : ℂ))‖ₑ
          ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (2 * ‖y‖ ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
            refine MeasureTheory.setLIntegral_mono_ae measurable_const.aemeasurable ?_
            refine Filter.Eventually.of_forall fun t ht => ?_
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hbound k t ht)
        _ = ENNReal.ofReal (2 * ‖y‖ ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
            simp [Real.volume_Ioc])]
  congr 1
  ext k
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have hrewrite : (fun t : ℝ => (((1 - t ^ 2) ^ n : ℝ) : ℂ) *
      ((2 : ℂ) * (y * (t : ℂ)) ^ (2 * k) / ((2 * k).factorial : ℂ))) =
      (fun t : ℝ => ((2 : ℂ) * y ^ (2 * k) / ((2 * k).factorial : ℂ)) *
        ((((1 - t ^ 2) ^ n * t ^ (2 * k) : ℝ)) : ℂ)) := by
    ext t; push_cast; rw [mul_pow]; ring
  rw [hrewrite, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, beta_int n k]
  push_cast
  rfl

private lemma main_integral (y r : ℂ) (hr2 : r ^ 2 = 2116 + y ^ 2) (hr : r ≠ 0) :
    ∫ t in (0 : ℝ)..1, ((besselF (1 - t ^ 2) : ℝ) : ℂ) *
      (Complex.exp (y * t) + Complex.exp (-(y * t))) = 2 * Complex.sinh r / r := by
  have hsum_n : ∀ t : ℝ,
      HasSum (fun n : ℕ => ((besselTerm n (1 - t ^ 2) : ℝ) : ℂ) *
        (Complex.exp (y * t) + Complex.exp (-(y * t))))
        (((besselF (1 - t ^ 2) : ℝ) : ℂ) * (Complex.exp (y * t) + Complex.exp (-(y * t)))) := by
    intro t
    have h1 := Complex.ofRealCLM.hasSum ((summable_besselTerm (1 - t ^ 2)).hasSum)
    exact h1.mul_right _
  have hbound_n : ∀ n : ℕ, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖((besselTerm n (1 - t ^ 2) : ℝ) : ℂ) *
        (Complex.exp (y * t) + Complex.exp (-(y * t)))‖ ≤
        ((529 : ℝ) ^ n / (n.factorial : ℝ)) * (2 * Real.exp ‖y‖) := by
    intro n t ht
    have ht0 : 0 ≤ t := le_of_lt ht.1
    have ht1 : t ≤ 1 := ht.2
    have h1t : |1 - t ^ 2| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hb := besselTerm_bound n zero_le_one h1t
    rw [mul_one] at hb
    have hexp : ‖Complex.exp (y * t) + Complex.exp (-(y * t))‖ ≤ 2 * Real.exp ‖y‖ := by
      calc
        ‖Complex.exp (y * t) + Complex.exp (-(y * t))‖
          ≤ ‖Complex.exp (y * t)‖ + ‖Complex.exp (-(y * t))‖ := norm_add_le _ _
        _ = Real.exp (y * t).re + Real.exp (-(y * t)).re := by rw [Complex.norm_exp, Complex.norm_exp]
        _ ≤ Real.exp ‖y‖ + Real.exp ‖y‖ := by
            have hre1 : (y * (t : ℂ)).re ≤ ‖y‖ := by
              calc (y * (t : ℂ)).re ≤ ‖y * (t : ℂ)‖ := Complex.re_le_norm _
                _ = ‖y‖ * t := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
                _ ≤ ‖y‖ * 1 := by gcongr
                _ = ‖y‖ := mul_one _
            have hre2 : (-(y * (t : ℂ))).re ≤ ‖y‖ := by
              calc (-(y * (t : ℂ))).re ≤ ‖-(y * (t : ℂ))‖ := Complex.re_le_norm _
                _ = ‖y‖ * t := by rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
                _ ≤ ‖y‖ * 1 := by gcongr
                _ = ‖y‖ := mul_one _
            gcongr
        _ = 2 * Real.exp ‖y‖ := by ring
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul hb hexp (norm_nonneg _) (by positivity)
  rw [intervalIntegral.integral_of_le zero_le_one]
  have heq : (fun t : ℝ => ((besselF (1 - t ^ 2) : ℝ) : ℂ) *
      (Complex.exp (y * t) + Complex.exp (-(y * t)))) =
      (fun t : ℝ => ∑' n : ℕ, ((besselTerm n (1 - t ^ 2) : ℝ) : ℂ) *
        (Complex.exp (y * t) + Complex.exp (-(y * t)))) := by
    ext t; exact (hsum_n t).tsum_eq.symm
  rw [heq]
  rw [MeasureTheory.integral_tsum
    (fun n => (by unfold besselTerm; fun_prop : Continuous fun t : ℝ =>
      ((besselTerm n (1 - t ^ 2) : ℝ) : ℂ) *
        (Complex.exp (y * t) + Complex.exp (-(y * t)))).aestronglyMeasurable)
    (by
      refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r :=
        ∑' n : ℕ, ((529 : ℝ) ^ n / (n.factorial : ℝ)) * (2 * Real.exp ‖y‖))))
      have hsum_bd : Summable (fun n : ℕ => ((529 : ℝ) ^ n / (n.factorial : ℝ)) * (2 * Real.exp ‖y‖)) :=
        (Real.summable_pow_div_factorial 529).mul_right _
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_bd]
      refine ENNReal.tsum_le_tsum fun n => ?_
      calc
        ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖((besselTerm n (1 - t ^ 2) : ℝ) : ℂ) *
            (Complex.exp (y * t) + Complex.exp (-(y * t)))‖ₑ
          ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1,
              ENNReal.ofReal (((529 : ℝ) ^ n / (n.factorial : ℝ)) * (2 * Real.exp ‖y‖)) := by
            refine MeasureTheory.setLIntegral_mono_ae measurable_const.aemeasurable ?_
            refine Filter.Eventually.of_forall fun t ht => ?_
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hbound_n n t ht)
        _ = ENNReal.ofReal (((529 : ℝ) ^ n / (n.factorial : ℝ)) * (2 * Real.exp ‖y‖)) := by
            simp [Real.volume_Ioc])]
  let g : ℕ × ℕ → ℂ := fun p =>
    (2 : ℂ) * ((2116 : ℂ) ^ p.1 * (y ^ 2) ^ p.2 * (((p.1 + p.2).choose p.1 : ℕ) : ℂ)) /
      (((2 * (p.1 + p.2) + 1).factorial : ℕ) : ℂ)
  have hterm : ∀ n : ℕ,
      ∫ t in Set.Ioc (0 : ℝ) 1, ((besselTerm n (1 - t ^ 2) : ℝ) : ℂ) *
        (Complex.exp (y * t) + Complex.exp (-(y * t))) = ∑' k : ℕ, g (n, k) := by
    intro n
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hrw : (fun t : ℝ => ((besselTerm n (1 - t ^ 2) : ℝ) : ℂ) *
        (Complex.exp (y * t) + Complex.exp (-(y * t)))) =
        (fun t : ℝ => (((529 : ℝ) ^ n / (n.factorial : ℝ) ^ 2 : ℝ) : ℂ) *
          ((((1 - t ^ 2) ^ n : ℝ) : ℂ) * (Complex.exp (y * t) + Complex.exp (-(y * t))))) := by
      ext t; unfold besselTerm; push_cast; ring
    rw [hrw, intervalIntegral.integral_const_mul, integral_pow_cosh n y, ← tsum_mul_left]
    congr 1
    ext k
    simp only [g]
    have hchoose : (((n + k).choose n : ℕ) : ℂ) * (n.factorial : ℂ) * (k.factorial : ℂ) =
        (((n + k).factorial : ℕ) : ℂ) := by
      have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n k)
      rw [Nat.add_sub_cancel_left] at hc
      exact_mod_cast hc
    have h529 : (529 : ℂ) ^ n * (4 : ℂ) ^ n = (2116 : ℂ) ^ n := by
      rw [← mul_pow]; norm_num
    have hy2 : y ^ (2 * k) = (y ^ 2) ^ k := by rw [pow_mul]
    have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2kf : ((2 * k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
    have h2nkf : ((2 * (n + k) + 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * (n + k) + 1))
    push_cast
    rw [hy2, ← hchoose]
    field_simp
    rw [show (2116 : ℂ) ^ n = (529 : ℂ) ^ n * (4 : ℂ) ^ n from h529.symm]
    ring
  simp_rw [hterm]
  have hsum_g : Summable g := by
    have hnorm : ∀ p : ℕ × ℕ, ‖g p‖ ≤
        (2 * (2116 : ℝ) ^ p.1 / (p.1.factorial : ℝ)) * (‖y‖ ^ (2 * p.2) / (p.2.factorial : ℝ)) := by
      intro ⟨n, k⟩
      simp only [g, norm_div, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_natCast,
        show ‖(2116 : ℂ)‖ = 2116 by norm_num]
      have hfac_ineq : (n.factorial : ℝ) * (k.factorial : ℝ) * (((n + k).choose n : ℕ) : ℝ) ≤
          ((2 * (n + k) + 1).factorial : ℝ) := by
        have h1 : (n.factorial : ℝ) * (k.factorial : ℝ) * (((n + k).choose n : ℕ) : ℝ) =
            ((n + k).factorial : ℝ) := by
          have hc : (n + k).choose n * n.factorial * k.factorial = (n + k).factorial := by
            simpa [Nat.add_sub_cancel_left] using
              Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n k)
          exact_mod_cast (by rw [← hc]; ring : n.factorial * k.factorial * (n + k).choose n = (n + k).factorial)
        rw [h1]
        exact_mod_cast Nat.factorial_le (by omega)
      have hnf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
      have hkf : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      have h2nkf : (0 : ℝ) < ((2 * (n + k) + 1).factorial : ℝ) := by positivity
      have hy2 : (‖y‖ ^ 2) ^ k = ‖y‖ ^ (2 * k) := by rw [← pow_mul]
      rw [hy2, div_le_iff₀ h2nkf]
      calc
        2 * (2116 ^ n * ‖y‖ ^ (2 * k) * (((n + k).choose n : ℕ) : ℝ))
          = (2 * 2116 ^ n / (n.factorial : ℝ)) * (‖y‖ ^ (2 * k) / (k.factorial : ℝ)) *
              ((n.factorial : ℝ) * (k.factorial : ℝ) * (((n + k).choose n : ℕ) : ℝ)) := by
            field_simp
        _ ≤ (2 * 2116 ^ n / (n.factorial : ℝ)) * (‖y‖ ^ (2 * k) / (k.factorial : ℝ)) *
              ((2 * (n + k) + 1).factorial : ℝ) := by gcongr
    have hs1 : Summable (fun n : ℕ => 2 * (2116 : ℝ) ^ n / (n.factorial : ℝ)) := by
      simpa [mul_div_assoc] using (Real.summable_pow_div_factorial 2116).mul_left 2
    have hs2 : Summable (fun k : ℕ => ‖y‖ ^ (2 * k) / (k.factorial : ℝ)) := by
      simpa [pow_mul] using Real.summable_pow_div_factorial (‖y‖ ^ 2)
    exact Summable.of_norm_bounded (hs1.mul_of_nonneg hs2 (fun _ => by positivity) (fun _ => by positivity)) hnorm
  have hsum_row : ∀ n : ℕ, Summable (fun k : ℕ => g (n, k)) :=
    fun n => hsum_g.comp_injective (fun _ _ h => (Prod.mk.inj h).2)
  rw [← hsum_g.tsum_prod' hsum_row]
  have hdiag : ∑' p : ℕ × ℕ, g p = ∑' m : ℕ, (2 : ℂ) * r ^ (2 * m) / ((2 * m + 1).factorial : ℂ) := by
    let e := Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ => p.1 + p.2)
    have hsum_sigma : Summable (fun x : Σ m : ℕ, {p : ℕ × ℕ // p.1 + p.2 = m} => g (e x)) :=
      hsum_g.comp_injective e.injective
    have heq_sigma : ∑' p : ℕ × ℕ, g p = ∑' m : ℕ, ∑' x : {p : ℕ × ℕ // p.1 + p.2 = m}, g x.1 := by
      rw [← e.tsum_eq g]
      exact hsum_sigma.tsum_sigma' (fun m =>
        hsum_sigma.comp_injective (sigma_mk_injective (i := m)))
    rw [heq_sigma]
    congr 1
    ext m
    let em : Fin (m + 1) ≃ {p : ℕ × ℕ // p.1 + p.2 = m} :=
      { toFun := fun n => ⟨(n.val, m - n.val), Nat.add_sub_of_le (Nat.lt_succ_iff.mp n.isLt)⟩
        invFun := fun p => ⟨p.1.1, Nat.lt_succ_of_le (by have := p.2; omega)⟩
        left_inv := fun n => Fin.ext rfl
        right_inv := fun p => Subtype.ext (Prod.ext rfl (by dsimp; have := p.2; omega)) }
    rw [← em.tsum_eq (fun x => g x.1), tsum_fintype]
    change ∑ b : Fin (m + 1), g (b.val, m - b.val) = _
    rw [Fin.sum_univ_eq_sum_range (fun n => g (n, m - n))]
    have hrw : ∀ n ∈ Finset.range (m + 1),
        g (n, m - n) = ((2 : ℂ) / ((2 * m + 1).factorial : ℂ)) *
          ((2116 : ℂ) ^ n * (y ^ 2) ^ (m - n) * ((m.choose n : ℕ) : ℂ)) := by
      intro n hn
      have hnm : n + (m - n) = m := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
      simp only [g, hnm]
      ring
    rw [Finset.sum_congr rfl hrw, ← Finset.mul_sum, ← add_pow (2116 : ℂ) (y ^ 2) m, ← hr2, ← pow_mul]
    ring
  rw [hdiag]
  have hmul : r * (∑' m : ℕ, (2 : ℂ) * r ^ (2 * m) / ((2 * m + 1).factorial : ℂ)) =
      2 * Complex.sinh r := by
    rw [← tsum_mul_left]
    have heq2 : (fun m : ℕ => r * ((2 : ℂ) * r ^ (2 * m) / ((2 * m + 1).factorial : ℂ))) =
        (fun m : ℕ => (2 : ℂ) * r ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ)) := by
      ext m; rw [pow_succ']; ring
    rw [heq2]
    exact (hasSum_two_sinh r).tsum_eq
  exact eq_div_of_mul_eq hr (by rw [mul_comm]; exact hmul)

theorem solution_H2 :
    OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  refine ⟨besselF, continuous_besselF, fun s => (summable_besselTerm s).hasSum, ?_⟩
  intro y r hr2 hr
  have hrw : (fun t : ℝ => (((23 / Real.sinh 46 * besselF (1 - t ^ 2) : ℝ) : ℂ)) *
      (Complex.exp (y * t) + Complex.exp (-(y * t)))) =
      (fun t : ℝ => (((23 / Real.sinh 46 : ℝ) : ℂ)) *
        (((besselF (1 - t ^ 2) : ℝ) : ℂ) * (Complex.exp (y * t) + Complex.exp (-(y * t))))) := by
    ext t; push_cast; ring
  rw [hrw, intervalIntegral.integral_const_mul, main_integral y r hr2 hr]
  push_cast
  ring

end OMA.P_Erdos402_H2

theorem OMA.solution :
    OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 :=
  OMA.P_Erdos402_H2.solution_H2

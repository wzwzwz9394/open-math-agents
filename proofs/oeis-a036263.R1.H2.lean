import OMAReductions.R_oeis_a036263_R1

-- Credit: Adapted from the merged proof proofs/Erdos969.erdos_969.variants.prime_number_theorem.lean
-- (commit 207e1eb6174a4c7633d7edc0d12cc6368f8322f0) and the Fourier smoothing pattern in
-- proofs/Erdos200.erdos_200.variants.upper.lean (commit 70459e3ad481f061590ff338c1d2e8a40ebc2066,
-- credited to @marcusbuffett) on lefttosolve2/open-math-agents, with regularization of zeta
-- originally from PrimeNumberTheoremAnd (Alex Kontorovich, Terence Tao and contributors).

/-!
# Proof of `oeis-a036263.R1.H2`: `p_{n+1} + p_{n+2} ~ 2 p_n`

We adapt the compact-frequency Fourier smoothing proof of `M(n) = o(n)` from
`Erdos969.erdos_969.variants.prime_number_theorem` directly to the Chebyshev error
`(ψ(e^x) - e^x) / e^x`, whose Laplace transform for `re s > 0` equals
`-1 / (1 + s) - Z'(1 + s) / ((1 + s) Z(1 + s))` where `Z(w) = (w - 1) ζ(w)` is entire
and nonvanishing on `re w ≥ 1`. Monotonicity and linear upper growth of `ψ` yield
`ψ(x) / x → 1`, hence `θ(x) / x → 1`, hence for every `ε > 0` eventually `p_{n+1} ≤ (1 + ε) p_n`,
which immediately gives `p_{n+1} + p_{n+2} ~ 2 p_n`.
-/

open Filter Finset Asymptotics ArithmeticFunction Chebyshev
open scoped Topology BigOperators

namespace OMA.P_oeis_a036263_H2

noncomputable def Z : ℂ → ℂ := Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1

lemma Zdiff : Differentiable ℂ Z := by
  have away {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ Z s := by
    apply ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hs] with t ht using Function.update_of_ne ht ..
  intro s
  rcases eq_or_ne s 1 with rfl | hs
  · apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ _).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with t ht using away ht
    · exact continuousAt_update_same.mpr riemannZeta_residue_one
  · exact away hs

lemma Znonzero {s : ℂ} (hs : 1 ≤ s.re) : Z s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hn
  · simp [Z]
  · rw [Z, Function.update_of_ne hn]
    exact mul_ne_zero (sub_ne_zero.mpr hn) (riemannZeta_ne_zero_of_one_le_re hs)

lemma Z_deriv_cont : Continuous (deriv Z) := by
  have hana : AnalyticOnNhd ℂ Z Set.univ := fun s _ =>
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (Eventually.of_forall fun t => Zdiff t) (Zdiff s).continuousAt
  exact continuous_iff_continuousAt.mpr fun s => (hana.deriv s (Set.mem_univ s)).continuousAt

section Fourier
open MeasureTheory Set
open Complex hiding exp log
open scoped FourierTransform Convolution ComplexConjugate SchwartzMap ContDiff

private noncomputable def decay (s : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-s * x)

private theorem decay_cont (s : ℂ) : Continuous (decay s) := by
  unfold decay; fun_prop

private theorem norm_decay (s : ℂ) (x : ℝ) : ‖decay s x‖ = Real.exp (-s.re * x) := by
  rw [decay, Complex.norm_exp]; congr 1; simp

private theorem decay_add (s t : ℂ) (x : ℝ) :
    decay (s + t) x = decay s x * decay t x := by
  simp only [decay, ← Complex.exp_add]; congr 1; ring

private noncomputable def C0 : ℝ := Real.log 4 + 5

private lemma C0_pos : 0 < C0 := by
  have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold C0; linarith

private noncomputable def normalized (x : ℝ) : ℝ :=
  (Ioi (0 : ℝ)).indicator (fun t => (ψ (Real.exp t) - Real.exp t) / Real.exp t) x

private lemma normalized_of_nonpos {x : ℝ} (hx : x ≤ 0) : normalized x = 0 :=
  indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from not_lt.mpr hx) _

private lemma normalized_measurable : Measurable normalized := by
  have hm : Measurable (fun n : ℕ => ∑ i ∈ Ioc 0 n, Λ i) := measurable_of_countable _
  have hpsi : Measurable ψ := by
    change Measurable (fun x : ℝ => ∑ i ∈ Ioc 0 ⌊x⌋₊, Λ i)
    exact hm.comp Nat.measurable_floor
  unfold normalized
  exact Measurable.indicator (by fun_prop) measurableSet_Ioi

private lemma psi_nonneg (x : ℝ) : 0 ≤ ψ x :=
  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

private lemma normalized_ge_neg_one (x : ℝ) : -1 ≤ normalized x := by
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · rw [normalized, indicator_of_mem hx, le_div_iff₀ (Real.exp_pos x)]
    linarith [psi_nonneg (Real.exp x)]
  · rw [normalized, indicator_of_notMem hx]; norm_num

private lemma normalized_le_C0 (x : ℝ) : normalized x ≤ C0 := by
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · rw [normalized, indicator_of_mem hx, div_le_iff₀ (Real.exp_pos x)]
    have h := Chebyshev.psi_le_const_mul_self (Real.exp_pos x).le
    have he := Real.exp_pos x
    unfold C0; linarith
  · rw [normalized, indicator_of_notMem hx]; exact C0_pos.le

private lemma normalized_bound (x : ℝ) : ‖normalized x‖ ≤ C0 := by
  rw [Real.norm_eq_abs, abs_le]
  have h1 : (1 : ℝ) ≤ C0 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    unfold C0; linarith
  exact ⟨by linarith [normalized_ge_neg_one x], normalized_le_C0 x⟩

private theorem mul_decay_integrable {f : ℝ → ℂ} {C : ℝ} (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ C) (hz : ∀ x ≤ 0, f x = 0) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun x ↦ f x * decay s x) := by
  have hbInt : Integrable ((Set.Ioi 0).indicator (fun x ↦ C * Real.exp (-s.re * x))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul C)
  refine hbInt.mono' (hf.mul (decay_cont s).measurable).aestronglyMeasurable ?_
  filter_upwards [] with x
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hx, norm_mul, norm_decay]
    gcongr
    exact hb x
  · rw [indicator_of_notMem hx, hz x (le_of_not_gt fun h => hx h), zero_mul, norm_zero]

private noncomputable def laplaceBoundary (s : ℂ) : ℂ :=
  -(1 + s)⁻¹ - deriv Z (1 + s) / Z (1 + s) / (1 + s)

private theorem laplaceBoundary_cont : ContinuousOn laplaceBoundary {s | 0 ≤ s.re} := by
  intro s hs
  have hr : 1 ≤ (1 + s).re := by simp [add_re, show 0 ≤ s.re from hs]
  have h1ne : 1 + s ≠ 0 := Complex.ne_zero_of_re_pos (zero_lt_one.trans_le hr)
  have h : ContinuousAt (fun z : ℂ => 1 + z) s := continuousAt_const.add continuousAt_id
  have hinv : ContinuousAt (fun z : ℂ => -(1 + z)⁻¹) s := (h.inv₀ h1ne).neg
  have hnum : ContinuousAt (fun z : ℂ => deriv Z (1 + z)) s := Z_deriv_cont.continuousAt.comp h
  have hden : ContinuousAt (fun z : ℂ => Z (1 + z)) s := (Zdiff _).continuousAt.comp h
  have hfrac : ContinuousAt (fun z : ℂ => deriv Z (1 + z) / Z (1 + z) / (1 + z)) s :=
    (hnum.div hden (Znonzero hr)).div h h1ne
  exact (hinv.sub hfrac).continuousWithinAt

private theorem lam_bigO :
    (fun n : ℕ => ∑ i ∈ Finset.Icc 1 n, ‖(Λ i : ℂ)‖) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
  apply IsBigO.of_bound (Real.log 4 + 4)
  filter_upwards [] with n
  rw [Real.rpow_one, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have heq : ∑ i ∈ Finset.Icc 1 n, ‖(Λ i : ℂ)‖ = ψ (n : ℝ) := by
    rw [Chebyshev.psi, Nat.floor_natCast, show Finset.Icc 1 n = Finset.Ioc 0 n by
      ext k; simp; omega]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  rw [heq]
  exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)

private theorem psi_laplace {s : ℂ} (hs : 0 < s.re) :
    (∫ x, (normalized x : ℂ) * decay s x) = laplaceBoundary s := by
  have hσ : 1 < (1 + s).re := by simpa [add_re] using hs
  have hne := Complex.ne_zero_of_re_pos (zero_lt_one.trans hσ)
  have hsne := Complex.ne_zero_of_re_pos hs
  have h1 : 1 + s ≠ 1 := by simpa
  have hL : LSeries (fun n => (Λ n : ℂ)) (1 + s) =
      (1 + s) * ∫ y in Ioi (1 : ℝ), (ψ y : ℂ) * (y : ℂ) ^ (-(1 + s + 1)) := by
    have hraw := LSeries_eq_mul_integral' (fun n => (Λ n : ℂ)) (r := 1) zero_le_one hσ lam_bigO
    refine hraw.trans (congrArg ((1 + s) * ·) ?_)
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    congr 1
    rw [Chebyshev.psi, Complex.ofReal_sum, show Finset.Icc 1 ⌊y⌋₊ = Finset.Ioc 0 ⌊y⌋₊ by
      ext k; simp; omega]
  have hInt1 : IntegrableOn (fun y : ℝ => (ψ y : ℂ) * (y : ℂ) ^ (-(1 + s + 1))) (Ioi (1 : ℝ)) := by
    have hbInt : IntegrableOn (fun y : ℝ => (Real.log 4 + 4) * y ^ (-s.re - 1)) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
    have hm : Measurable (fun n : ℕ => ∑ i ∈ Ioc 0 n, Λ i) := measurable_of_countable _
    have hpsi : Measurable ψ := by
      change Measurable (fun y : ℝ => ∑ i ∈ Ioc 0 ⌊y⌋₊, Λ i)
      exact hm.comp Nat.measurable_floor
    refine hbInt.mono' ((hpsi.complex_ofReal.mul (by fun_prop)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := zero_lt_one.trans hy
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (psi_nonneg y),
      Complex.norm_cpow_eq_rpow_re_of_pos hy0]
    have hre : (-(1 + s + 1)).re = -s.re - 2 := by simp; ring
    rw [hre]
    calc ψ y * y ^ (-s.re - 2)
        ≤ (Real.log 4 + 4) * y * y ^ (-s.re - 2) := by
          gcongr; exact Chebyshev.psi_le_const_mul_self hy0.le
      _ = (Real.log 4 + 4) * (y ^ (1 : ℝ) * y ^ (-s.re - 2)) := by rw [Real.rpow_one]; ring
      _ = (Real.log 4 + 4) * y ^ (-s.re - 1) := by rw [← Real.rpow_add hy0]; ring_nf
  have hInt2 : IntegrableOn (fun y : ℝ => (y : ℂ) * (y : ℂ) ^ (-(1 + s + 1))) (Ioi (1 : ℝ)) := by
    have hbInt : IntegrableOn (fun y : ℝ => y ^ (-s.re - 1)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hbInt.mono' (ContinuousOn.aestronglyMeasurable (by
      intro y hy
      have hy0 : 0 < y := zero_lt_one.trans hy
      exact (Complex.continuous_ofReal.continuousAt.mul
        (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
          (Or.inl (by simpa [Complex.ofReal_re] using hy0)))).continuousWithinAt)
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := zero_lt_one.trans hy
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy0.le,
      Complex.norm_cpow_eq_rpow_re_of_pos hy0]
    have hre : (-(1 + s + 1)).re = -s.re - 2 := by simp; ring
    rw [hre]
    exact le_of_eq (calc y * y ^ (-s.re - 2) = y ^ (1 : ℝ) * y ^ (-s.re - 2) := by rw [Real.rpow_one]
      _ = y ^ (-s.re - 1) := by rw [← Real.rpow_add hy0]; ring_nf)
  have hpow : (∫ y in Ioi (1 : ℝ), (y : ℂ) * (y : ℂ) ^ (-(1 + s + 1))) = s⁻¹ := by
    have heq : EqOn (fun y : ℝ => (y : ℂ) * (y : ℂ) ^ (-(1 + s + 1)))
        (fun y : ℝ => (y : ℂ) ^ (-(s + 1))) (Ioi (1 : ℝ)) := by
      intro y hy
      have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hy).ne'
      calc (y : ℂ) * (y : ℂ) ^ (-(1 + s + 1))
          = (y : ℂ) ^ (1 : ℂ) * (y : ℂ) ^ (-(1 + s + 1)) := by rw [Complex.cpow_one]
        _ = (y : ℂ) ^ (1 + -(1 + s + 1)) := (Complex.cpow_add _ _ hy0).symm
        _ = (y : ℂ) ^ (-(s + 1)) := by congr 1; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one]
    simp only [Complex.ofReal_one, Complex.one_cpow, show -(s + 1) + 1 = -s by ring]
    simp [div_neg, neg_div]
  have htransform :
      (∫ x in Ioi (0 : ℝ), (((ψ (Real.exp x) - Real.exp x) / Real.exp x : ℝ) : ℂ) * decay s x) =
        ∫ y in Ioi (1 : ℝ), ((ψ y : ℂ) - (y : ℂ)) * (y : ℂ) ^ (-(1 + s + 1)) := by
    rw [← Real.exp_zero, ← integral_comp_exp_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero x)),
      ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp,
      Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_exp, decay]
    rw [show (x : ℂ) * -(1 + s + 1) = -s * x + -(x : ℂ) + -(x : ℂ) by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero]
  have hZderiv : deriv Z (1 + s) = riemannZeta (1 + s) + s * deriv riemannZeta (1 + s) := by
    have heq : Z =ᶠ[𝓝 (1 + s)] fun w : ℂ => (w - 1) * riemannZeta w := by
      filter_upwards [eventually_ne_nhds h1] with w hw using Function.update_of_ne hw ..
    rw [heq.deriv_eq]
    have hd : HasDerivAt (fun w : ℂ => (w - 1) * riemannZeta w)
        (1 * riemannZeta (1 + s) + (1 + s - 1) * deriv riemannZeta (1 + s)) (1 + s) :=
      ((hasDerivAt_id (1 + s)).sub_const 1).mul (differentiableAt_riemannZeta h1).hasDerivAt
    simpa [add_sub_cancel_left] using hd.deriv
  have hZval : Z (1 + s) = s * riemannZeta (1 + s) := by
    rw [Z, Function.update_of_ne h1, add_sub_cancel_left]
  have hζne : riemannZeta (1 + s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hσ.le
  calc (∫ x, (normalized x : ℂ) * decay s x)
      = ∫ x in Ioi (0 : ℝ), (((ψ (Real.exp x) - Real.exp x) / Real.exp x : ℝ) : ℂ) * decay s x := by
        rw [← integral_indicator measurableSet_Ioi]
        congr with x
        by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [normalized, hx]
    _ = ∫ y in Ioi (1 : ℝ), ((ψ y : ℂ) * (y : ℂ) ^ (-(1 + s + 1)) -
          (y : ℂ) * (y : ℂ) ^ (-(1 + s + 1))) := by
        rw [htransform]
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ => by ring
    _ = (∫ y in Ioi (1 : ℝ), (ψ y : ℂ) * (y : ℂ) ^ (-(1 + s + 1))) -
          (∫ y in Ioi (1 : ℝ), (y : ℂ) * (y : ℂ) ^ (-(1 + s + 1))) :=
        integral_sub hInt1 hInt2
    _ = LSeries (fun n => (Λ n : ℂ)) (1 + s) / (1 + s) - s⁻¹ := by
        rw [hL, mul_div_cancel_left₀ _ hne, hpow]
    _ = (-deriv riemannZeta (1 + s) / riemannZeta (1 + s)) / (1 + s) - s⁻¹ := by
        rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσ]
    _ = laplaceBoundary s := by
        rw [laplaceBoundary, hZderiv, hZval]
        field_simp [hne, hsne, hζne]
        ring

private noncomputable def freq (r : ℝ) : ℂ := (↑(2 * Real.pi * r) : ℂ) * I

private theorem freq_add (a b : ℝ) : freq (a + b) = freq a + freq b := by
  unfold freq; push_cast; ring

private theorem freq_re (r : ℝ) : (freq r).re = 0 := by
  simp [freq, Complex.mul_re]

private theorem fourier_real (f : ℝ → ℂ) (r : ℝ) :
    𝓕 f r = ∫ x, decay (freq r) x * f x := by
  rw [Real.fourier_eq']
  simp only [Real.inner_apply, smul_eq_mul, decay, freq]
  congr with x; congr 2; push_cast; ring

private theorem freq_cont : Continuous freq := by unfold freq; fun_prop

private theorem phase_bound (r x : ℝ) : ‖decay (freq r) x‖ = 1 := by
  simp [norm_decay, freq_re]

private theorem fourier_modulate (g : ℝ → ℂ) (x t : ℝ) :
    𝓕 (fun r ↦ decay (freq (-x)) r * g r) t = 𝓕 g (t - x) := by
  rw [fourier_real, fourier_real]
  congr with r
  rw [sub_eq_add_neg t x, freq_add, decay_add, mul_assoc]

private theorem damp_fourier (σ r : ℝ) (hσ : 0 < σ) :
    𝓕 (fun x ↦ (normalized x : ℂ) * decay σ x) r = laplaceBoundary ((σ : ℂ) + freq r) := by
  rw [fourier_real, ← psi_laplace (s := (σ : ℂ) + freq r) (by simpa [add_re, freq_re] using hσ)]
  simp_rw [decay_add]
  congr with x; ring

private theorem smoothed_decay (g : ℝ → ℂ) (hg : Integrable g)
    (hgc : HasCompactSupport g) (hfg : Integrable (𝓕 g)) :
    Tendsto (fun x ↦ ∫ y, (normalized y : ℂ) * 𝓕 g (y - x)) atTop (𝓝 0) := by
  let boundary : ℝ → ℂ := fun r ↦ laplaceBoundary (freq r) * g r
  have eq (x : ℝ) : (∫ y, (normalized y : ℂ) * 𝓕 g (y - x)) = 𝓕 boundary (-x) := by
    let modg : ℝ → ℂ := fun r ↦ decay (freq (-x)) r * g r
    have hmodg : Integrable modg := hg.bdd_mul (by unfold decay; fun_prop)
      (Eventually.of_forall fun r ↦ (phase_bound (-x) r).le)
    have hpos : ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ := self_mem_nhdsWithin
    have hsmall : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    have hfreq (r : ℝ) (σ : ℝ) : (((σ : ℂ) + freq r)).re = σ := by
      simp [add_re, freq_re]
    have hcont : Continuous (fun p : ℝ × ℝ ↦ ((p.1 : ℝ) : ℂ) + freq p.2) :=
      (Complex.continuous_ofReal.comp continuous_fst).add (freq_cont.comp continuous_snd)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod hgc.isCompact :
        IsCompact (Icc (0 : ℝ) 1 ×ˢ tsupport g)).exists_bound_of_continuousOn
      (laplaceBoundary_cont.comp hcont.continuousOn fun p hp ↦ by simpa [hfreq] using hp.1.1)
    have time :
        Tendsto (fun σ : ℝ ↦ ∫ y, ((normalized y : ℂ) * decay σ y) * 𝓕 g (y - x))
          (𝓝[>] 0) (𝓝 (∫ y, (normalized y : ℂ) * 𝓕 g (y - x))) := by
      have htrans : Integrable (fun y ↦ 𝓕 g (y - x)) := by
        simpa only [sub_eq_add_neg] using hfg.comp_add_right (-x)
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y ↦ C0 * ‖𝓕 g (y - x)‖) (Eventually.of_forall fun σ ↦ ?_)
        (hpos.mono fun σ hσ ↦ Eventually.of_forall fun y ↦ ?_)
        (htrans.norm.const_mul C0) (Eventually.of_forall fun y ↦ ?_)
      · exact (normalized_measurable.complex_ofReal.mul (decay_cont σ).measurable
          |>.aestronglyMeasurable).mul htrans.aestronglyMeasurable
      · by_cases hy : 0 < y
        · rw [norm_mul, norm_mul, norm_decay, Complex.norm_real, ofReal_re]
          have hb : Real.exp (-σ * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          gcongr
          exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans (normalized_bound y)
        · rw [normalized_of_nonpos (le_of_not_gt hy), Complex.ofReal_zero, zero_mul, zero_mul, norm_zero]
          exact mul_nonneg C0_pos.le (norm_nonneg _)
      · have hc : Continuous (fun σ : ℝ ↦ ((normalized y : ℂ) * decay σ y) * 𝓕 g (y - x)) := by
          unfold decay; fun_prop
        simpa [decay] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have spectral :
        Tendsto (fun σ : ℝ ↦ ∫ r, laplaceBoundary ((σ : ℂ) + freq r) * modg r)
          (𝓝[>] 0) (𝓝 (𝓕 boundary (-x))) := by
      rw [fourier_real]
      simp_rw [show ∀ r, decay (freq (-x)) r * boundary r =
        laplaceBoundary (freq r) * modg r by intro r; simp only [boundary, modg]; ring]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun r ↦ C * ‖modg r‖) (hpos.mono fun σ hσ ↦ ?_)
        ((hpos.and hsmall).mono fun σ hσ ↦ Eventually.of_forall fun r ↦ ?_)
        (hmodg.norm.const_mul C) (Eventually.of_forall fun r ↦ ?_)
      · have hc : Continuous (fun r : ℝ ↦ laplaceBoundary ((σ : ℂ) + freq r)) := by
          apply laplaceBoundary_cont.comp_continuous (continuous_const.add freq_cont)
          intro r
          change 0 ≤ ((σ : ℂ) + freq r).re
          rw [hfreq]; exact hσ.le
        exact hc.aestronglyMeasurable.mul hmodg.aestronglyMeasurable
      · by_cases hr : g r = 0
        · simp [modg, hr]
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_right
            (hC (σ, r) ⟨⟨hσ.1.le, hσ.2.le⟩, subset_closure hr⟩) (norm_nonneg _)
      · have hr : Tendsto (fun σ : ℝ ↦ (σ : ℂ) + freq r) (𝓝[>] 0)
            (𝓝[{s : ℂ | 0 ≤ s.re}] (freq r)) := by
          apply tendsto_nhdsWithin_iff.mpr
          refine ⟨?_, hpos.mono (by intro σ hσ; change 0 ≤ ((σ : ℂ) + freq r).re; simpa [hfreq] using hσ.le)⟩
          have hc : Continuous (fun σ : ℝ ↦ (σ : ℂ) + freq r) := Complex.continuous_ofReal.add continuous_const
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        have hc := laplaceBoundary_cont (freq r) (by simp [freq_re])
        exact (hc.tendsto.comp hr).mul_const _
    refine tendsto_nhds_unique (time.congr' ?_) spectral
    filter_upwards [hpos] with σ hσ
    have hd : Integrable (fun y ↦ (normalized y : ℂ) * decay σ y) :=
      mul_decay_integrable normalized_measurable.complex_ofReal
        (by simpa using normalized_bound)
        (fun y hy ↦ by simp [normalized_of_nonpos hy]) (by simpa)
    have flip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hd hmodg
    rw [flip_innerₗ] at flip
    change (∫ r, 𝓕 (fun y ↦ (normalized y : ℂ) * decay σ y) r * modg r) =
      ∫ y, ((normalized y : ℂ) * decay σ y) * 𝓕 modg y at flip
    simp_rw [damp_fourier _ _ hσ, show ∀ y, 𝓕 modg y = 𝓕 g (y - x) from fourier_modulate g x] at flip
    exact flip.symm
  simp_rw [eq]
  exact (Real.zero_at_infty_fourier boundary).comp
    (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)

private theorem fourier_reflect_conj (g : ℝ → ℂ) (r : ℝ) :
    𝓕 (fun x ↦ conj (g (-x))) r = conj (𝓕 g r) := by
  rw [fourier_real, fourier_real, ← integral_conj,
    ← integral_neg_eq_self (fun x ↦ decay (freq r) x * conj (g (-x)))]
  congr with x
  rw [neg_neg, map_mul]
  congr 1
  simp [decay, freq, ← Complex.exp_conj, map_ofNat]

private theorem positive_kernel :
    ∃ (g : ℝ → ℂ) (K : ℝ → ℝ), Integrable g ∧ HasCompactSupport g ∧
      Integrable K ∧ (∀ y, 0 ≤ K y) ∧ 0 < (∫ y, K y) ∧ ∀ y, 𝓕 g y = (K y : ℂ) := by
  let bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let b : ℝ → ℂ := fun x ↦ (bump x : ℝ)
  let b' : ℝ → ℂ := fun x ↦ conj (b (-x))
  have hbc : HasCompactSupport b := bump.hasCompactSupport.comp_left Complex.ofReal_zero
  have hbc' : HasCompactSupport b' :=
    (hbc.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (map_zero _)
  have hbd : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp bump.contDiff
  have hb : Integrable b := hbd.continuous.integrable_of_hasCompactSupport hbc
  have hb' : Integrable b' :=
    (Complex.continuous_conj.comp (hbd.continuous.comp continuous_neg)).integrable_of_hasCompactSupport hbc'
  let G : 𝓢(ℝ, ℂ) := 𝓕 (hbc.toSchwartzMap hbd)
  have hG : (G : ℝ → ℂ) = 𝓕 b := SchwartzMap.fourier_coe _
  let K : ℝ → ℝ := fun y ↦ ‖G y‖ ^ 2
  have hKn (y : ℝ) : 0 ≤ K y := sq_nonneg _
  have hKi : Integrable K := by
    refine (G.integrable.norm.const_mul (SchwartzMap.seminorm ℂ 0 0 G)).mono'
      (G.continuous.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (hKn y), show K y = ‖G y‖ * ‖G y‖ by simp [K, pow_two]]
    exact mul_le_mul_of_nonneg_right (G.norm_le_seminorm ℂ y) (norm_nonneg _)
  have hK0 : K 0 ≠ 0 := by
    have hb0 : (bump (0 : ℝ) : ℝ) = 1 := bump.one_of_mem_closedBall (by simp [bump])
    have hi : 0 < ∫ y : ℝ, (bump y : ℝ) :=
      bump.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero bump.hasCompactSupport
        (fun _ ↦ bump.nonneg) (by rw [hb0]; norm_num)
    have he : G 0 = Complex.ofReal (∫ y : ℝ, (bump y : ℝ)) := by
      rw [hG, fourier_real]
      simp [freq, decay, b, integral_complex_ofReal]
    change ‖G 0‖ ^ 2 ≠ 0
    rw [he, Complex.norm_real, Real.norm_of_nonneg hi.le]
    exact pow_ne_zero _ hi.ne'
  let g := b ⋆[ContinuousLinearMap.mul ℂ ℂ] b'
  refine ⟨g, K, hb.integrable_convolution _ hb', hbc.convolution _ hbc', hKi, hKn,
    integral_pos_of_integrable_nonneg_nonzero (G.continuous.norm.pow 2) hKi hKn hK0, fun y ↦ ?_⟩
  rw [Real.fourier_mul_convolution_eq hb hb', fourier_reflect_conj, Complex.mul_conj, ← Complex.sq_norm]
  exact congrArg (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) (congrFun hG y).symm

private theorem fourier_scale (g : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    𝓕 (fun r ↦ g (r / a)) t = (a : ℂ) * 𝓕 g (a * t) := by
  rw [fourier_real, fourier_real]
  calc
    _ = ∫ r, decay (freq (a * t)) (r / a) * g (r / a) := by
      congr with r; congr 1; unfold decay freq; congr 1; push_cast; field_simp [ha.ne']
    _ = _ := by
      rw [Measure.integral_comp_div (fun r ↦ decay (freq (a * t)) r * g r),
        abs_of_pos ha, Complex.real_smul]

private theorem scaled_average {g : ℝ → ℂ} {K : ℝ → ℝ}
    (hg : Integrable g) (hgc : HasCompactSupport g) (hKi : Integrable K)
    (hK : ∀ y, 𝓕 g y = (K y : ℂ)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x ↦ ∫ y, normalized (x + y / a) * K y) atTop (𝓝 0) := by
  let g' : ℝ → ℂ := fun r ↦ g (r / a)
  have hg' : Integrable g' := hg.comp_div ha.ne'
  have hgc' : HasCompactSupport g' := by
    let e : ℝ ≃ₜ ℝ := Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne')
    rw [show g' = g ∘ e by funext r; change g (r / a) = g (a⁻¹ * r); rw [div_eq_inv_mul]]
    exact hgc.comp_homeomorph e
  have he (y : ℝ) : 𝓕 g' y = (a : ℂ) * (K (a * y) : ℂ) := by
    rw [fourier_scale g ha, hK]
  have hfg' : Integrable (𝓕 g') := by
    rw [funext he]
    exact ((hKi.comp_mul_left' ha.ne').ofReal (𝕜 := ℂ)).const_mul _
  have ht := smoothed_decay g' hg' hgc' hfg'
  have heq (x : ℝ) : (∫ y, (normalized y : ℂ) * 𝓕 g' (y - x)) =
      Complex.ofReal (∫ y, normalized (x + y / a) * K y) := by
    simp_rw [he, ← Complex.ofReal_mul, integral_complex_ofReal]
    congr 1
    let F : ℝ → ℝ := fun y ↦ normalized (x + y / a) * K y
    calc
      (∫ y, normalized y * (a * K (a * (y - x)))) =
          ∫ y, a * F (a * (y - x)) := by
        congr with y
        have hh : x + a * (y - x) / a = y := by field_simp; ring
        simp only [F, hh]; ring
      _ = ∫ y, a * F (a * y) := integral_sub_right_eq_self (fun y ↦ a * F (a * y)) x
      _ = ∫ y, F y := by
        rw [integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul,
          abs_of_pos (inv_pos.mpr ha), ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  simp_rw [heq] at ht
  exact tendsto_ofReal_iff.mp (by simpa only [Complex.ofReal_zero] using ht)

private theorem kernel_tail {K : ℝ → ℝ} (hK : Integrable K) :
    Tendsto (fun R : ℝ ↦ ∫ y in (Icc (-R) R)ᶜ, K y) atTop (𝓝 0) := by
  have hunion : (⋃ R : ℝ, Icc (-R) R) = univ := by
    ext y; simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨|y|, neg_abs_le _, le_abs_self _⟩
  have hm : Monotone (fun R : ℝ ↦ Icc (-R) R) :=
    fun _ _ h ↦ Icc_subset_Icc (neg_le_neg h) h
  have ht := tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Icc) hm hK.integrableOn
  rw [hunion, setIntegral_univ] at ht
  have he (R : ℝ) : (∫ y in (Icc (-R) R)ᶜ, K y) = (∫ y, K y) - ∫ y in Icc (-R) R, K y :=
    eq_sub_of_add_eq' (integral_add_compl measurableSet_Icc hK)
  simp_rw [he]
  simpa using ht.const_sub (∫ y, K y)

private lemma psi_mono : Monotone ψ := by
  intro x y hxy
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy))
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

private theorem upper_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, normalized x ≤ ε := by
  obtain ⟨g, K, hg, hgc, hKi, hKn, hM, hK⟩ := positive_kernel
  let M := ∫ y, K y
  let τ := (ε * M / 4) / (1 + ε / 2)
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((kernel_tail hKi).eventually_lt_const hτ)
  let R' := max R 0
  have hR' : 0 ≤ R' := le_max_right _ _
  have htail := hR R' (le_max_left _ _)
  let d := Real.log ((1 + ε) / (1 + ε / 2))
  have hd : 0 < d := Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))
  have hde : Real.exp d = (1 + ε) / (1 + ε / 2) := Real.exp_log (by positivity)
  let a := 2 * (R' + 1) / d
  have ha : 0 < a := by unfold a; positivity
  have had : d / 2 * a = R' + 1 := by unfold a; field_simp [hd.ne']
  have ht := (scaled_average hg hgc hKi hK ha).comp
    (tendsto_atTop_add_const_right atTop (d / 2) tendsto_id)
  have hav : ∀ᶠ x : ℝ in atTop, (∫ y, normalized (x + d / 2 + y / a) * K y) < ε * M / 4 :=
    ht.eventually_lt_const (by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hav] with x hx hmean
  by_contra! hbad
  have hbad' : (1 + ε) * Real.exp x < ψ (Real.exp x) := by
    rw [normalized, indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx),
      lt_div_iff₀ (Real.exp_pos x)] at hbad
    linarith
  have hright (y : ℝ) (hy : y ∈ Icc (-R') R') : ε / 2 ≤ normalized (x + d / 2 + y / a) := by
    have hl : -(d / 2) ≤ y / a := (le_div_iff₀ ha).mpr (by rw [neg_mul, had]; linarith [hy.1])
    have hu : y / a ≤ d / 2 := (div_le_iff₀ ha).mpr (by rw [had]; linarith [hy.2])
    set z := x + d / 2 + y / a with hz_def
    have hz : z ∈ Ioi (0 : ℝ) := show 0 < z by linarith [hz_def]
    have hm : ψ (Real.exp x) ≤ ψ (Real.exp z) :=
      psi_mono (Real.exp_le_exp.mpr (by linarith [hz_def]))
    have he : Real.exp (z - x) ≤ (1 + ε) / (1 + ε / 2) := by
      rw [← hde]; exact Real.exp_le_exp.mpr (by linarith [hz_def])
    rw [Real.exp_sub, div_le_div_iff₀ (Real.exp_pos x) (by positivity)] at he
    rw [normalized, indicator_of_mem hz, le_div_iff₀ (Real.exp_pos z)]
    nlinarith [Real.exp_pos z]
  let S := Icc (-R') R'
  have htailInt : Integrable (Sᶜ.indicator K) := hKi.indicator measurableSet_Icc.compl
  have hshift : Measurable (fun y ↦ normalized (x + d / 2 + y / a)) :=
    normalized_measurable.comp (by fun_prop)
  have hcmp := integral_mono
    ((hKi.const_mul (ε / 2)).sub (htailInt.const_mul (1 + ε / 2)))
    (hKi.bdd_mul hshift.aestronglyMeasurable (Eventually.of_forall fun _ ↦ normalized_bound _))
    (fun y ↦ show ε / 2 * K y - (1 + ε / 2) * (Sᶜ.indicator K) y ≤
      normalized (x + d / 2 + y / a) * K y from by
        by_cases hy : y ∈ S
        · rw [indicator_of_notMem (show y ∉ Sᶜ from by simpa using hy), mul_zero, sub_zero]
          exact mul_le_mul_of_nonneg_right (hright y hy) (hKn _)
        · rw [indicator_of_mem (show y ∈ Sᶜ from hy), ← sub_mul,
            show ε / 2 - (1 + ε / 2) = -(1 : ℝ) by ring]
          exact mul_le_mul_of_nonneg_right (by linarith [normalized_ge_neg_one (x + d / 2 + y / a)]) (hKn _))
  rw [integral_sub' (hKi.const_mul _) (htailInt.const_mul _),
    integral_const_mul, integral_const_mul, integral_indicator measurableSet_Icc.compl] at hcmp
  have hsmall : (∫ y in Sᶜ, K y) * (1 + ε / 2) < ε * M / 4 :=
    (lt_div_iff₀ (show 0 < 1 + ε / 2 by positivity)).mp htail
  change ε / 2 * M - _ ≤ _ at hcmp
  nlinarith only [hcmp, hmean, hsmall]

private theorem lower_eventually (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ x : ℝ in atTop, -ε ≤ normalized x := by
  obtain ⟨g, K, hg, hgc, hKi, hKn, hM, hK⟩ := positive_kernel
  let M := ∫ y, K y
  let τ := (ε * M / 4) / (C0 + ε / 2)
  have hτ : 0 < τ := by have := C0_pos; unfold τ; positivity
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((kernel_tail hKi).eventually_lt_const hτ)
  let R' := max R 0
  have hR' : 0 ≤ R' := le_max_right _ _
  have htail := hR R' (le_max_left _ _)
  let d := Real.log ((1 - ε / 2) / (1 - ε))
  have hd : 0 < d := Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
  have hde : Real.exp d = (1 - ε / 2) / (1 - ε) :=
    Real.exp_log (div_pos (by linarith) (by linarith))
  let a := 2 * (R' + 1) / d
  have ha : 0 < a := by unfold a; positivity
  have had : d / 2 * a = R' + 1 := by unfold a; field_simp [hd.ne']
  have hav : ∀ᶠ x : ℝ in atTop, -(ε * M / 4) < ∫ y, normalized (x - d / 2 + y / a) * K y := by
    have hcomp := (scaled_average hg hgc hKi hK ha).comp
      (tendsto_atTop_add_const_right atTop (-(d / 2)) tendsto_id)
    have hneg : -(ε * M / 4) < 0 := by
      have hM' : 0 < M := hM
      linarith [show 0 < ε * M / 4 by positivity]
    exact (hcomp.eventually (Ioi_mem_nhds hneg)).mono fun x hx => by
      simpa [sub_eq_add_neg] using hx
  filter_upwards [eventually_gt_atTop d, hav] with x hx hmean
  by_contra! hbad
  have hbad' : ψ (Real.exp x) < (1 - ε) * Real.exp x := by
    rw [normalized, indicator_of_mem (show x ∈ Ioi (0 : ℝ) from lt_trans hd hx),
      div_lt_iff₀ (Real.exp_pos x)] at hbad
    linarith
  have hleft (y : ℝ) (hy : y ∈ Icc (-R') R') : normalized (x - d / 2 + y / a) ≤ -(ε / 2) := by
    have hl : -(d / 2) ≤ y / a := (le_div_iff₀ ha).mpr (by rw [neg_mul, had]; linarith [hy.1])
    have hu : y / a ≤ d / 2 := (div_le_iff₀ ha).mpr (by rw [had]; linarith [hy.2])
    set z := x - d / 2 + y / a with hz_def
    have hz : z ∈ Ioi (0 : ℝ) := show 0 < z by linarith [hz_def]
    have hm : ψ (Real.exp z) ≤ ψ (Real.exp x) :=
      psi_mono (Real.exp_le_exp.mpr (by linarith [hz_def]))
    have he : Real.exp (x - z) ≤ (1 - ε / 2) / (1 - ε) := by
      rw [← hde]; exact Real.exp_le_exp.mpr (by linarith [hz_def])
    rw [Real.exp_sub, div_le_div_iff₀ (Real.exp_pos z) (by linarith)] at he
    rw [normalized, indicator_of_mem hz, div_le_iff₀ (Real.exp_pos z)]
    nlinarith [Real.exp_pos z]
  let S := Icc (-R') R'
  have htailInt : Integrable (Sᶜ.indicator K) := hKi.indicator measurableSet_Icc.compl
  have hshift : Measurable (fun y ↦ normalized (x - d / 2 + y / a)) :=
    normalized_measurable.comp (by fun_prop)
  have hcmp := integral_mono
    (hKi.bdd_mul hshift.aestronglyMeasurable (Eventually.of_forall fun _ ↦ normalized_bound _))
    ((hKi.const_mul (-(ε / 2))).add (htailInt.const_mul (C0 + ε / 2)))
    (fun y ↦ show normalized (x - d / 2 + y / a) * K y ≤
      -(ε / 2) * K y + (C0 + ε / 2) * (Sᶜ.indicator K) y from by
        by_cases hy : y ∈ S
        · rw [indicator_of_notMem (show y ∉ Sᶜ from by simpa using hy), mul_zero, add_zero]
          exact mul_le_mul_of_nonneg_right (hleft y hy) (hKn _)
        · rw [indicator_of_mem (show y ∈ Sᶜ from hy), ← add_mul,
            show -(ε / 2) + (C0 + ε / 2) = C0 by ring]
          exact mul_le_mul_of_nonneg_right (normalized_le_C0 _) (hKn _))
  dsimp only [Pi.add_apply] at hcmp
  rw [integral_add (hKi.const_mul _) (htailInt.const_mul _),
    integral_const_mul, integral_const_mul, integral_indicator measurableSet_Icc.compl] at hcmp
  have hsmall : (∫ y in Sᶜ, K y) * (C0 + ε / 2) < ε * M / 4 :=
    (lt_div_iff₀ (by have := C0_pos; positivity)).mp htail
  change _ ≤ -(ε / 2) * M + _ at hcmp
  nlinarith only [hcmp, hmean, hsmall]

end Fourier

lemma psi_div_tendsto_one : Tendsto (fun x : ℝ => ψ x / x) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hu : ∀ᶠ x : ℝ in atTop, normalized (Real.log x) ≤ δ :=
    Real.tendsto_log_atTop.eventually (upper_eventually δ hδ)
  have hl : ∀ᶠ x : ℝ in atTop, -δ ≤ normalized (Real.log x) :=
    Real.tendsto_log_atTop.eventually (lower_eventually δ hδ hδ1)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hu, hl] with x hx hup hlo
  have hlog : 0 < Real.log x := Real.log_pos hx
  simp only [normalized, Set.indicator_of_mem (show Real.log x ∈ Set.Ioi 0 from hlog),
    Real.exp_log (zero_lt_one.trans hx)] at hup hlo
  have heq : (ψ x - x) / x = ψ x / x - 1 := by field_simp [(zero_lt_one.trans hx).ne']
  rw [heq] at hup hlo
  rw [Real.dist_eq, abs_lt]
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  constructor <;> linarith

lemma theta_div_tendsto_one : Tendsto (fun x : ℝ => θ x / x) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hdiff : Tendsto (fun x : ℝ => (ψ x - θ x) / x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      have h1 : Tendsto (fun x : ℝ => max C 0 / Real.sqrt x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
      exact h1)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hnn : 0 ≤ ψ x - θ x := sub_nonneg.mpr (Chebyshev.theta_le_psi x)
    rw [Real.norm_of_nonneg (div_nonneg hnn hx.le)]
    calc (ψ x - θ x) / x ≤ C * Real.sqrt x / x := by gcongr; exact hC x
      _ ≤ max C 0 * Real.sqrt x / x := by gcongr; exact le_max_left _ _
      _ = max C 0 / Real.sqrt x := by
          have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
          conv_lhs => rhs; rw [← Real.mul_self_sqrt hx.le]
          field_simp [hs.ne']
  have h := psi_div_tendsto_one.sub hdiff
  rw [sub_zero] at h
  exact h.congr fun x => by ring

lemma eventually_prime_in_ratio (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ (1 + ε) * x := by
  have ht : Tendsto (fun x : ℝ =>
      (1 + ε) * (θ ((1 + ε) * x) / ((1 + ε) * x)) - θ x / x) atTop (𝓝 ε) := by
    have hmul : Tendsto (fun x : ℝ => (1 + ε) * x) atTop atTop :=
      Tendsto.const_mul_atTop (by linarith) tendsto_id
    have h1 := (theta_div_tendsto_one.comp hmul).const_mul (1 + ε)
    simpa [mul_one, Function.comp_def] using h1.sub theta_div_tendsto_one
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (Ioi_mem_nhds hε)] with x hx hpos
  have hlt : θ x < θ ((1 + ε) * x) := by
    have heq : ((1 + ε) * (θ ((1 + ε) * x) / ((1 + ε) * x)) - θ x / x) * x =
        θ ((1 + ε) * x) - θ x := by
      field_simp [hx.ne', (show 1 + ε ≠ 0 by linarith)]
    nlinarith
  by_contra hnone
  push Not at hnone
  have hsub : (Ioc 0 ⌊(1 + ε) * x⌋₊).filter Nat.Prime ⊆ (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
    apply Nat.le_floor
    by_contra hgt
    push Not at hgt
    have hp_le : (p : ℝ) ≤ (1 + ε) * x :=
      le_trans (Nat.cast_le.mpr hp.1.2) (Nat.floor_le (by positivity))
    linarith [hnone p hp.2 hgt]
  have hle : θ ((1 + ε) * x) ≤ θ x := by
    rw [Chebyshev.theta, Chebyshev.theta]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
  linarith

end OMA.P_oeis_a036263_H2

theorem OMA.solution : OMA.R_oeis_a036263_R1.H2 := by
  unfold OMA.R_oeis_a036263_R1.H2
  rw [Asymptotics.isEquivalent_iff_exists_eq_mul]
  let f : ℕ → ℝ := fun n =>
    if OMA.S_oeis_a036263.prime n = 0 then 1
    else ((OMA.S_oeis_a036263.prime (n + 1) : ℝ) + (OMA.S_oeis_a036263.prime (n + 2) : ℝ)) /
      (2 * (OMA.S_oeis_a036263.prime n : ℝ))
  refine ⟨f, ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro η hη
    let ε := min (η / 3) 1
    have hε : 0 < ε := lt_min (by positivity) zero_lt_one
    have hε1 : ε ≤ 1 := min_le_right _ _
    have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have htop : Filter.Tendsto (fun n : ℕ => (Nat.nth Nat.Prime (n - 1) : ℝ)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun n => ?_)
        (Filter.tendsto_atTop_add_const_right _ (-1 : ℝ) tendsto_natCast_atTop_atTop)
      have h1 : (n - 1 : ℕ) ≤ Nat.nth Nat.Prime (n - 1) := hmono.le_apply
      have h2 : ((n - 1 : ℕ) : ℝ) ≤ (Nat.nth Nat.Prime (n - 1) : ℝ) := Nat.cast_le.mpr h1
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · norm_num
      · rw [Nat.cast_sub hn, Nat.cast_one] at h2; linarith
    have htop1 : Filter.Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun n => Nat.cast_le.mpr hmono.le_apply)
        tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop 1,
      htop.eventually (OMA.P_oeis_a036263_H2.eventually_prime_in_ratio ε hε),
      htop1.eventually (OMA.P_oeis_a036263_H2.eventually_prime_in_ratio ε hε)] with n hn hgap1 hgap2
    set p0 := Nat.nth Nat.Prime (n - 1)
    set p1 := Nat.nth Nat.Prime n
    set p2 := Nat.nth Nat.Prime (n + 1)
    have hp0_pos : 0 < p0 := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)).pos
    have hp0_posR : (0 : ℝ) < (p0 : ℝ) := by exact_mod_cast hp0_pos
    have hp0_ne : OMA.S_oeis_a036263.prime n ≠ 0 := by
      change (p0 : ℤ) ≠ 0; exact_mod_cast hp0_pos.ne'
    have hstep : ∀ k : ℕ, (∃ q : ℕ, q.Prime ∧ (Nat.nth Nat.Prime k : ℝ) < q ∧
        (q : ℝ) ≤ (1 + ε) * (Nat.nth Nat.Prime k : ℝ)) →
        (Nat.nth Nat.Prime (k + 1) : ℝ) ≤ (1 + ε) * (Nat.nth Nat.Prime k : ℝ) := by
      intro k ⟨q, hq, hgt, hle⟩
      have hq_eq : q = Nat.nth Nat.Prime (Nat.count Nat.Prime q) := (Nat.nth_count hq).symm
      have hk_lt : k < Nat.count Nat.Prime q := hmono.lt_iff_lt.mp (by rw [← hq_eq]; exact_mod_cast hgt)
      have hidx : Nat.nth Nat.Prime (k + 1) ≤ q := by
        calc Nat.nth Nat.Prime (k + 1)
            ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) := hmono.monotone (by omega)
          _ = q := hq_eq.symm
      exact (Nat.cast_le.mpr hidx).trans hle
    have hstep1 : (p1 : ℝ) ≤ (1 + ε) * (p0 : ℝ) := by
      have := hstep (n - 1) hgap1
      rwa [show n - 1 + 1 = n by omega] at this
    have hstep2 : (p2 : ℝ) ≤ (1 + ε) * (p1 : ℝ) := hstep n hgap2
    have hgt1 : (p0 : ℝ) < (p1 : ℝ) := Nat.cast_lt.mpr (hmono (by omega : n - 1 < n))
    have hgt2 : (p0 : ℝ) < (p2 : ℝ) := Nat.cast_lt.mpr (hmono (by omega : n - 1 < n + 1))
    have hp2_ub : (p2 : ℝ) ≤ (1 + ε) * ((1 + ε) * (p0 : ℝ)) :=
      hstep2.trans (mul_le_mul_of_nonneg_left hstep1 (by linarith))
    have hf_eq : f n = ((p1 : ℝ) + (p2 : ℝ)) / (2 * (p0 : ℝ)) := by
      change (if OMA.S_oeis_a036263.prime n = 0 then 1 else _) = _
      rw [if_neg hp0_ne]
      simp [OMA.S_oeis_a036263.prime, p0, p1, p2]
    rw [Real.dist_eq, hf_eq, abs_lt]
    have hlb : 1 ≤ ((p1 : ℝ) + (p2 : ℝ)) / (2 * (p0 : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hub : ((p1 : ℝ) + (p2 : ℝ)) / (2 * (p0 : ℝ)) ≤ 1 + (3 * ε + ε ^ 2) / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hεη : (3 * ε + ε ^ 2) / 2 < η := by
      have h1 : ε ≤ η / 3 := min_le_left _ _
      have h2 : ε ^ 2 ≤ ε := by nlinarith
      linarith
    constructor <;> linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h0 : OMA.S_oeis_a036263.prime n ≠ 0 := by
      change (Nat.nth Nat.Prime (n - 1) : ℤ) ≠ 0
      exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)).pos.ne'
    have h0' : (OMA.S_oeis_a036263.prime n : ℝ) ≠ 0 := by exact_mod_cast h0
    simp only [Pi.mul_apply, f, if_neg h0]
    field_simp [h0']

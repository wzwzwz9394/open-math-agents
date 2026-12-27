import OMAStatements.S_mo_413848

namespace Mo413848

open MeasureTheory Filter Topology Set
open scoped ContDiff Pointwise

/-! ### 1. Standard normal density/CDF and elementary exponential-polynomial bounds -/

private noncomputable def stdNormalPDF (r : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(r ^ 2) / 2)

private lemma stdNormalPDF_pos (r : ℝ) : 0 < stdNormalPDF r := by
  unfold stdNormalPDF; positivity

private lemma stdNormalPDF_nonneg (r : ℝ) : 0 ≤ stdNormalPDF r :=
  (stdNormalPDF_pos r).le

private lemma stdNormalPDF_neg (r : ℝ) : stdNormalPDF (-r) = stdNormalPDF r := by
  simp [stdNormalPDF]

private lemma continuous_stdNormalPDF : Continuous stdNormalPDF := by
  unfold stdNormalPDF; fun_prop

private lemma integrable_stdNormalPDF : Integrable stdNormalPDF volume := by
  have hg : Integrable (fun r : ℝ => Real.exp (-(1 / 2 : ℝ) * r ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  refine (hg.const_mul (1 / Real.sqrt (2 * Real.pi))).congr (Eventually.of_forall fun r => ?_)
  dsimp only [stdNormalPDF]; congr 2; ring

private lemma integral_stdNormalPDF : ∫ r : ℝ, stdNormalPDF r = 1 := by
  unfold stdNormalPDF
  rw [integral_const_mul]
  have h1 : (fun r : ℝ => Real.exp (-(r ^ 2) / 2)) =
      fun r : ℝ => Real.exp (-(1 / 2 : ℝ) * r ^ 2) := funext fun r => by ring_nf
  rw [h1, integral_gaussian (1 / 2 : ℝ)]
  have h2 : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [h2, one_div_mul_cancel (Real.sqrt_pos.mpr (by positivity)).ne']

private lemma stdNormalCDF_eq (z : ℝ) :
    OMA.S_mo_413848.stdNormalCDF z = ∫ r in Iic z, stdNormalPDF r := rfl

private lemma stdNormalCDF_nonneg (z : ℝ) : 0 ≤ OMA.S_mo_413848.stdNormalCDF z :=
  setIntegral_nonneg measurableSet_Iic fun r _ => stdNormalPDF_nonneg r

private lemma stdNormalCDF_le_one (z : ℝ) : OMA.S_mo_413848.stdNormalCDF z ≤ 1 := by
  rw [stdNormalCDF_eq, ← integral_stdNormalPDF]
  exact setIntegral_le_integral integrable_stdNormalPDF
    (Eventually.of_forall stdNormalPDF_nonneg)

private lemma integral_Ioi_stdNormalPDF (z : ℝ) :
    ∫ r in Ioi z, stdNormalPDF r = 1 - OMA.S_mo_413848.stdNormalCDF z := by
  have hadd := integral_add_compl (s := Iic z) measurableSet_Iic integrable_stdNormalPDF
  rw [compl_Iic, integral_stdNormalPDF, ← stdNormalCDF_eq] at hadd
  linarith

private lemma stdNormalCDF_neg (z : ℝ) :
    OMA.S_mo_413848.stdNormalCDF (-z) = 1 - OMA.S_mo_413848.stdNormalCDF z := by
  rw [← integral_Ioi_stdNormalPDF, stdNormalCDF_eq, ← integral_indicator measurableSet_Iic,
    ← integral_indicator measurableSet_Ioi,
    ← integral_neg_eq_self ((Ioi z).indicator stdNormalPDF) volume]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ r : ℝ, r ≠ -z := by rw [ae_iff]; simp
  filter_upwards [hne] with r hr
  by_cases h : r < -z
  · have h1 : r ∈ Iic (-z) := h.le
    have h2 : -r ∈ Ioi z := by simp only [mem_Ioi]; linarith
    rw [indicator_of_mem h1, indicator_of_mem h2, stdNormalPDF_neg]
  · have h1 : r ∉ Iic (-z) := fun hle => h (lt_of_le_of_ne hle hr)
    have h2 : -r ∉ Ioi z := by simp only [mem_Ioi]; linarith
    rw [indicator_of_notMem h1, indicator_of_notMem h2]

private lemma stdNormalCDF_zero : OMA.S_mo_413848.stdNormalCDF 0 = 1 / 2 := by
  have h := stdNormalCDF_neg 0
  rw [neg_zero] at h
  linarith

private lemma integral_Ioi_eq_cdf_neg (z : ℝ) :
    ∫ r in Ioi z, stdNormalPDF r = OMA.S_mo_413848.stdNormalCDF (-z) := by
  rw [integral_Ioi_stdNormalPDF, stdNormalCDF_neg]

private lemma tendsto_stdNormalCDF_atTop :
    Tendsto OMA.S_mo_413848.stdNormalCDF atTop (𝓝 1) := by
  have heq : OMA.S_mo_413848.stdNormalCDF =
      fun z : ℝ => ∫ r : ℝ, (Iic z).indicator stdNormalPDF r :=
    funext fun z => (integral_indicator measurableSet_Iic).symm
  rw [heq, ← integral_stdNormalPDF]
  refine tendsto_integral_filter_of_dominated_convergence stdNormalPDF ?_ ?_
    integrable_stdNormalPDF ?_
  · exact Eventually.of_forall fun z =>
      integrable_stdNormalPDF.aestronglyMeasurable.indicator measurableSet_Iic
  · exact Eventually.of_forall fun z => Eventually.of_forall fun r => by
      by_cases h : r ∈ Iic z
      · simp [h, abs_of_nonneg (stdNormalPDF_nonneg r)]
      · simp [h, stdNormalPDF_nonneg r]
  · exact Eventually.of_forall fun r =>
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop r] with z hz
        exact (indicator_of_mem (mem_Iic.mpr hz) stdNormalPDF).symm)

private lemma hasDerivAt_stdNormalCDF (z : ℝ) :
    HasDerivAt OMA.S_mo_413848.stdNormalCDF (stdNormalPDF z) z := by
  have hsplit : ∀ w : ℝ, OMA.S_mo_413848.stdNormalCDF w =
      OMA.S_mo_413848.stdNormalCDF 0 + ∫ r in (0 : ℝ)..w, stdNormalPDF r := fun w => by
    rcases le_total 0 w with hw | hw
    · rw [intervalIntegral.integral_of_le hw, stdNormalCDF_eq, stdNormalCDF_eq]
      have hu : Iic w = Iic (0 : ℝ) ∪ Ioc (0 : ℝ) w := (Iic_union_Ioc_eq_Iic hw).symm
      have hd0 : Disjoint (Iic (0 : ℝ)) (Ioc (0 : ℝ) w) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1 h2.1
      rw [hu, setIntegral_union hd0 measurableSet_Ioc
        integrable_stdNormalPDF.integrableOn integrable_stdNormalPDF.integrableOn]
    · rw [intervalIntegral.integral_of_ge hw, stdNormalCDF_eq, stdNormalCDF_eq]
      have hu : Iic (0 : ℝ) = Iic w ∪ Ioc w (0 : ℝ) := (Iic_union_Ioc_eq_Iic hw).symm
      have hsum : (∫ r in Iic (0 : ℝ), stdNormalPDF r) =
          (∫ r in Iic w, stdNormalPDF r) + (∫ r in Ioc w 0, stdNormalPDF r) := by
        have hdw : Disjoint (Iic w) (Ioc w (0 : ℝ)) :=
          Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1 h2.1
        rw [hu, setIntegral_union hdw measurableSet_Ioc
          integrable_stdNormalPDF.integrableOn integrable_stdNormalPDF.integrableOn]
      linarith
  have hfn : OMA.S_mo_413848.stdNormalCDF =
      fun w : ℝ => OMA.S_mo_413848.stdNormalCDF 0 + ∫ r in (0 : ℝ)..w, stdNormalPDF r :=
    funext hsplit
  rw [hfn]
  have hd := intervalIntegral.integral_hasDerivAt_right
    (integrable_stdNormalPDF.intervalIntegrable (a := 0) (b := z))
    (continuous_stdNormalPDF.stronglyMeasurableAtFilter volume (𝓝 z))
    continuous_stdNormalPDF.continuousAt
  simpa using hd.const_add (OMA.S_mo_413848.stdNormalCDF 0)

private lemma continuous_stdNormalCDF : Continuous OMA.S_mo_413848.stdNormalCDF :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_stdNormalCDF z).continuousAt

private lemma stdNormalCDF_strictMono : StrictMono OMA.S_mo_413848.stdNormalCDF :=
  strictMono_of_deriv_pos fun z => by
    rw [(hasDerivAt_stdNormalCDF z).deriv]; exact stdNormalPDF_pos z

private lemma pow_mul_exp_neg_le (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ k * Real.exp (-u) ≤ (k.factorial : ℝ) := by
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have h1 : u ^ k / (k.factorial : ℝ) ≤ Real.exp u := Real.pow_div_factorial_le_exp u hu k
  have h2 : u ^ k ≤ (k.factorial : ℝ) * Real.exp u := by linarith [(div_le_iff₀ hfac).mp h1]
  calc u ^ k * Real.exp (-u)
      ≤ ((k.factorial : ℝ) * Real.exp u) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    _ = (k.factorial : ℝ) := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        mul_one]

private lemma abs_mul_exp_neg_half_sq (z : ℝ) :
    |z| * Real.exp (-(z ^ 2) / 2) ≤ 1 := by
  have h1 : |z| ≤ 1 + z ^ 2 / 2 := by nlinarith [sq_abs z, sq_nonneg (|z| - 1)]
  have h2 : 1 + z ^ 2 / 2 ≤ Real.exp (z ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (z ^ 2 / 2)]
  calc |z| * Real.exp (-(z ^ 2) / 2)
      ≤ Real.exp (z ^ 2 / 2) * Real.exp (-(z ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero

private lemma sq_mul_exp_neg_half_sq (z : ℝ) :
    z ^ 2 * Real.exp (-(z ^ 2) / 2) ≤ 2 := by
  have h := pow_mul_exp_neg_le 1 (show (0 : ℝ) ≤ z ^ 2 / 2 by positivity)
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h
  have heq : -(z ^ 2 / 2) = -(z ^ 2) / 2 := by ring
  rw [heq] at h
  linarith

private lemma one_sub_exp_neg_le (u : ℝ) :
    1 - Real.exp (-u) ≤ u := by
  linarith [Real.add_one_le_exp (-u)]

/-- Off-diagonal exponential decay preserving a Gaussian tail in `w`. -/
private lemma offdiag_poly_exp_le (j k : ℕ) (hj : j ≤ 2) {w A d Amax : ℝ}
    (hA : 0 < A) (hAm : A ≤ Amax) (hd : 0 < d) (hw : d ≤ |w|) :
    (|w| / Real.sqrt A) ^ j * Real.exp (-(w ^ 2) / (2 * A)) ≤
      9 * (k.factorial : ℝ) * (8 / d ^ 2) ^ k * A ^ k *
        Real.exp (-(w ^ 2) / (4 * Amax)) := by
  have hAmax : 0 < Amax := hA.trans_le hAm
  have hsplit : Real.exp (-(w ^ 2) / (2 * A)) =
      Real.exp (-(w ^ 2 / (8 * A))) * Real.exp (-(w ^ 2 / (8 * A))) *
        Real.exp (-(w ^ 2) / (4 * A)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hf1 : (|w| / Real.sqrt A) ^ j * Real.exp (-(w ^ 2 / (8 * A))) ≤ 9 := by
    have hu : 0 ≤ w ^ 2 / (8 * A) := by positivity
    have hlin : (w ^ 2 / (8 * A)) * Real.exp (-(w ^ 2 / (8 * A))) ≤ 1 := by
      simpa using pow_mul_exp_neg_le 1 hu
    have hexp1 : Real.exp (-(w ^ 2 / (8 * A))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have hsq : (|w| / Real.sqrt A) ^ 2 = 8 * (w ^ 2 / (8 * A)) := by
      rw [div_pow, sq_abs, Real.sq_sqrt hA.le]; ring
    interval_cases j
    · simp; linarith
    · simp only [pow_one]
      have hle : |w| / Real.sqrt A ≤ 1 + (|w| / Real.sqrt A) ^ 2 := by
        nlinarith [sq_nonneg (|w| / Real.sqrt A)]
      calc (|w| / Real.sqrt A) * Real.exp (-(w ^ 2 / (8 * A)))
          ≤ (1 + 8 * (w ^ 2 / (8 * A))) * Real.exp (-(w ^ 2 / (8 * A))) := by
            rw [← hsq]; exact mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
        _ ≤ 1 + 8 * 1 := by nlinarith
        _ = 9 := by norm_num
    · rw [hsq]; nlinarith
  have hf2 : Real.exp (-(w ^ 2 / (8 * A))) ≤
      (k.factorial : ℝ) * (8 / d ^ 2) ^ k * A ^ k := by
    have hd2 : d ^ 2 ≤ w ^ 2 := by
      rw [← sq_abs w]; exact pow_le_pow_left₀ hd.le hw 2
    have hpk : (d ^ 2 / (8 * A)) ^ k ≤ (w ^ 2 / (8 * A)) ^ k :=
      pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right hd2 (by positivity)) k
    have hpos : 0 < (d ^ 2 / (8 * A)) ^ k := by positivity
    have hmul : (d ^ 2 / (8 * A)) ^ k * Real.exp (-(w ^ 2 / (8 * A))) ≤
        (k.factorial : ℝ) :=
      (mul_le_mul_of_nonneg_right hpk (Real.exp_nonneg _)).trans
        (pow_mul_exp_neg_le k (by positivity))
    calc Real.exp (-(w ^ 2 / (8 * A)))
        ≤ (k.factorial : ℝ) / (d ^ 2 / (8 * A)) ^ k := (le_div_iff₀ hpos).mpr (by linarith)
      _ = (k.factorial : ℝ) * (8 / d ^ 2) ^ k * A ^ k := by
          rw [div_eq_mul_inv, ← inv_pow, inv_div,
            show 8 * A / d ^ 2 = (8 / d ^ 2) * A by ring, mul_pow, ← mul_assoc]
  have hf3 : Real.exp (-(w ^ 2) / (4 * A)) ≤ Real.exp (-(w ^ 2) / (4 * Amax)) := by
    apply Real.exp_le_exp.mpr
    have hdiv : w ^ 2 / (4 * Amax) ≤ w ^ 2 / (4 * A) :=
      div_le_div_of_nonneg_left (sq_nonneg w) (by positivity) (by linarith)
    simp only [neg_div]; linarith
  rw [hsplit]
  calc (|w| / Real.sqrt A) ^ j *
        (Real.exp (-(w ^ 2 / (8 * A))) * Real.exp (-(w ^ 2 / (8 * A))) *
          Real.exp (-(w ^ 2) / (4 * A)))
      = ((|w| / Real.sqrt A) ^ j * Real.exp (-(w ^ 2 / (8 * A)))) *
          Real.exp (-(w ^ 2 / (8 * A))) * Real.exp (-(w ^ 2) / (4 * A)) := by ring
    _ ≤ 9 * ((k.factorial : ℝ) * (8 / d ^ 2) ^ k * A ^ k) *
          Real.exp (-(w ^ 2) / (4 * Amax)) := by
        refine mul_le_mul (mul_le_mul hf1 hf2 (Real.exp_nonneg _) (by positivity))
          hf3 (Real.exp_nonneg _) (by positivity)
    _ = 9 * (k.factorial : ℝ) * (8 / d ^ 2) ^ k * A ^ k *
          Real.exp (-(w ^ 2) / (4 * Amax)) := by ring

/-- Half-line fundamental theorem of calculus on `(-∞, a]`. -/
private lemma integral_Iic_eq_of_hasDerivAt {F F' : ℝ → ℝ} {a : ℝ}
    (hderiv : ∀ y ≤ a, HasDerivAt F (F' y) y)
    (hint : IntegrableOn F' (Iic a))
    (hbot : Tendsto F atBot (𝓝 0)) :
    ∫ y in Iic a, F' y = F a := by
  have hstep : ∀ R : ℝ, R ≤ a → ∫ y in Ioc R a, F' y = F a - F R := fun R hR => by
    rw [← intervalIntegral.integral_of_le hR]
    have hd : ∀ y ∈ uIcc R a, HasDerivAt F (F' y) y := fun y hy => by
      rw [uIcc_of_le hR] at hy; exact hderiv y hy.2
    have hi : IntervalIntegrable F' volume R a :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
        (hint.mono_set Ioc_subset_Iic_self)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have hlhs : Tendsto (fun R : ℝ => ∫ y in Ioc R a, F' y) atBot
      (𝓝 (∫ y in Iic a, F' y)) := by
    simp_rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Iic]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => ‖(Iic a).indicator F' y‖) ?_ ?_
      (hint.integrable_indicator measurableSet_Iic).norm ?_
    · filter_upwards [eventually_le_atBot a] with R _
      exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
        (hint.mono_set Ioc_subset_Iic_self).aestronglyMeasurable
    · filter_upwards [eventually_le_atBot a] with R _
      exact Eventually.of_forall fun y => by
        by_cases hy : y ∈ Ioc R a
        · simp [hy, Ioc_subset_Iic_self hy]
        · simp [hy]
    · exact Eventually.of_forall fun y => by
        by_cases hy : y ≤ a
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_lt_atBot y] with R hR
          rw [indicator_of_mem (mem_Ioc.mpr ⟨hR, hy⟩), indicator_of_mem (mem_Iic.mpr hy)]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_le_atBot a] with R _
          have h1 : y ∉ Ioc R a := fun h => hy h.2
          have h2 : y ∉ Iic a := hy
          rw [indicator_of_notMem h1, indicator_of_notMem h2]
  have hrhs : Tendsto (fun R : ℝ => ∫ y in Ioc R a, F' y) atBot (𝓝 (F a)) := by
    have h0 : Tendsto (fun R : ℝ => F a - F R) atBot (𝓝 (F a - 0)) :=
      tendsto_const_nhds.sub hbot
    rw [sub_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_le_atBot a] with R hR
    exact (hstep R hR).symm
  exact tendsto_nhds_unique hlhs hrhs

/-! ### 2. Gaussian heat-drift kernel: integrals, PDE, and off-diagonal bounds -/

private noncomputable def gaussKernel (A μ y : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * A)) * Real.exp (-((y - μ) ^ 2) / (2 * A))

private noncomputable def gaussDy (A μ y : ℝ) : ℝ :=
  -((y - μ) / A) * gaussKernel A μ y

private noncomputable def gaussDyy (A μ y : ℝ) : ℝ :=
  ((y - μ) ^ 2 / A ^ 2 - 1 / A) * gaussKernel A μ y

private noncomputable def gaussDs (A a μ y : ℝ) : ℝ :=
  (a / 2) * gaussDyy A μ y - gaussDy A μ y

private lemma heatDriftKernel_eq (m : ℝ → ℝ) (t x s y : ℝ) :
    OMA.S_mo_413848.heatDriftKernel m t x s y =
      gaussKernel (OMA.S_mo_413848.intDiffusivity m t s) (x + (s - t)) y := by
  unfold OMA.S_mo_413848.heatDriftKernel gaussKernel
  congr 3; ring

private lemma gaussKernel_pos {A : ℝ} (hA : 0 < A) (μ y : ℝ) :
    0 < gaussKernel A μ y := by
  unfold gaussKernel; positivity

private lemma gaussKernel_nonneg {A : ℝ} (hA : 0 < A) (μ y : ℝ) :
    0 ≤ gaussKernel A μ y := (gaussKernel_pos hA μ y).le

private lemma gaussKernel_le {A : ℝ} (hA : 0 < A) (μ y : ℝ) :
    gaussKernel A μ y ≤ 1 / Real.sqrt (2 * Real.pi * A) := by
  unfold gaussKernel
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

private lemma gaussKernel_eq_pdf {A : ℝ} (hA : 0 < A) (μ r : ℝ) :
    Real.sqrt A * gaussKernel A μ (μ + Real.sqrt A * r) = stdNormalPDF r := by
  unfold gaussKernel stdNormalPDF
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have h2p : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hexp : -((μ + Real.sqrt A * r - μ) ^ 2) / (2 * A) = -(r ^ 2) / 2 := by
    have h1 : (μ + Real.sqrt A * r - μ) ^ 2 = A * r ^ 2 := by
      rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt hA.le]
    rw [h1]; field_simp
  rw [hexp]; field_simp

private lemma integral_mul_gaussKernel {A : ℝ} (hA : 0 < A) (μ : ℝ) (f : ℝ → ℝ) :
    ∫ y : ℝ, f y * gaussKernel A μ y =
      ∫ r : ℝ, f (μ + Real.sqrt A * r) * stdNormalPDF r := by
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  let g : ℝ → ℝ := fun u => f (μ + u) * (Real.sqrt A * gaussKernel A μ (μ + u))
  have h1 : (fun r : ℝ => f (μ + Real.sqrt A * r) * stdNormalPDF r) =
      fun r : ℝ => g (Real.sqrt A * r) := funext fun r => by
    dsimp only [g]; rw [gaussKernel_eq_pdf hA μ r]
  rw [h1, Measure.integral_comp_mul_left g (Real.sqrt A),
    abs_of_pos (inv_pos.mpr hsA), smul_eq_mul, ← integral_const_mul]
  have h2 : (fun u : ℝ => (Real.sqrt A)⁻¹ * g u) =
      fun u : ℝ => f (μ + u) * gaussKernel A μ (μ + u) := funext fun u => by
    dsimp only [g]; field_simp
  rw [h2, integral_add_left_eq_self (fun y => f y * gaussKernel A μ y) μ]

private lemma integrable_gaussKernel {A : ℝ} (hA : 0 < A) (μ : ℝ) :
    Integrable (gaussKernel A μ) volume := by
  have hg : Integrable (fun u : ℝ => Real.exp (-(1 / (2 * A)) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  have hg2 := (hg.comp_sub_right μ).const_mul (1 / Real.sqrt (2 * Real.pi * A))
  refine hg2.congr (Eventually.of_forall fun y => ?_)
  dsimp only [gaussKernel]; congr 2; ring

private lemma integral_gaussKernel {A : ℝ} (hA : 0 < A) (μ : ℝ) :
    ∫ y : ℝ, gaussKernel A μ y = 1 := by
  have h := integral_mul_gaussKernel hA μ (fun _ => (1 : ℝ))
  simp only [one_mul] at h
  rw [h, integral_stdNormalPDF]

private lemma integral_gaussKernel_Ioi {A : ℝ} (hA : 0 < A) (μ : ℝ) :
    ∫ y in Ioi (0 : ℝ), gaussKernel A μ y =
      OMA.S_mo_413848.stdNormalCDF (μ / Real.sqrt A) := by
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  rw [← integral_indicator measurableSet_Ioi]
  have h1 : (fun y : ℝ => (Ioi (0 : ℝ)).indicator (gaussKernel A μ) y) =
      fun y : ℝ => (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) y * gaussKernel A μ y :=
    funext fun y => by by_cases hy : y ∈ Ioi (0 : ℝ) <;> simp [hy]
  rw [h1, integral_mul_gaussKernel hA μ]
  have h2 : (fun r : ℝ =>
      (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (μ + Real.sqrt A * r) * stdNormalPDF r) =
      (Ioi (-μ / Real.sqrt A)).indicator stdNormalPDF := funext fun r => by
    have hiff : 0 < μ + Real.sqrt A * r ↔ -μ / Real.sqrt A < r := by
      rw [div_lt_iff₀ hsA]; constructor <;> intro h <;> linarith
    by_cases hr : -μ / Real.sqrt A < r
    · have hr' : μ + Real.sqrt A * r ∈ Ioi (0 : ℝ) := hiff.mpr hr
      have hr'' : r ∈ Ioi (-μ / Real.sqrt A) := hr
      rw [indicator_of_mem hr', indicator_of_mem hr'', one_mul]
    · have hr' : μ + Real.sqrt A * r ∉ Ioi (0 : ℝ) := fun h => hr (hiff.mp h)
      have hr'' : r ∉ Ioi (-μ / Real.sqrt A) := hr
      rw [indicator_of_notMem hr', indicator_of_notMem hr'', zero_mul]
  rw [h2, integral_indicator measurableSet_Ioi, integral_Ioi_eq_cdf_neg]
  congr 1; ring

private lemma hasDerivAt_gaussKernel_y {A : ℝ} (hA : 0 < A) (μ y : ℝ) :
    HasDerivAt (gaussKernel A μ) (gaussDy A μ y) y := by
  have hq : HasDerivAt (fun z : ℝ => (z - μ) ^ 2) (2 * (y - μ)) y := by
    have h0 : HasDerivAt (fun z : ℝ => z - μ) 1 y := by
      simpa using (hasDerivAt_id y).sub_const μ
    exact (h0.pow 2).congr_deriv (by ring)
  have h1 : HasDerivAt (fun z : ℝ => -((z - μ) ^ 2) / (2 * A)) (-((y - μ) / A)) y := by
    have h1' := hq.neg.mul_const (2 * A)⁻¹
    refine h1'.congr_deriv ?_
    have : A ≠ 0 := hA.ne'
    field_simp
  have h2 := h1.exp.const_mul (1 / Real.sqrt (2 * Real.pi * A))
  refine h2.congr_deriv ?_
  unfold gaussDy gaussKernel; ring

private lemma hasDerivAt_gaussDy_y {A : ℝ} (hA : 0 < A) (μ y : ℝ) :
    HasDerivAt (gaussDy A μ) (gaussDyy A μ y) y := by
  have h1 : HasDerivAt (fun z : ℝ => -((z - μ) / A)) (-(1 / A)) y := by
    have h1' := (((hasDerivAt_id y).sub_const μ).mul_const A⁻¹).neg
    exact h1'.congr_deriv (by ring)
  have h2 := hasDerivAt_gaussKernel_y hA μ y
  refine (h1.mul h2).congr_deriv ?_
  have : A ≠ 0 := hA.ne'
  unfold gaussDyy gaussDy; field_simp; ring

private lemma hasDerivAt_gaussKernel_s {Af μf : ℝ → ℝ} {a s : ℝ} (y : ℝ)
    (hA : 0 < Af s) (hdA : HasDerivAt Af a s) (hdμ : HasDerivAt μf 1 s) :
    HasDerivAt (fun r => gaussKernel (Af r) (μf r) y) (gaussDs (Af s) a (μf s) y) s := by
  have h2p : 0 < 2 * Real.pi := by positivity
  have hprod : 0 < 2 * Real.pi * Af s := by positivity
  have hsq : HasDerivAt (fun r => Real.sqrt (2 * Real.pi * Af r))
      ((2 * Real.pi * a) / (2 * Real.sqrt (2 * Real.pi * Af s))) s :=
    (hdA.const_mul (2 * Real.pi)).sqrt hprod.ne'
  have hpref : HasDerivAt (fun r => 1 / Real.sqrt (2 * Real.pi * Af r))
      ((0 * Real.sqrt (2 * Real.pi * Af s) -
          1 * ((2 * Real.pi * a) / (2 * Real.sqrt (2 * Real.pi * Af s)))) /
        (Real.sqrt (2 * Real.pi * Af s)) ^ 2) s :=
    (hasDerivAt_const s (1 : ℝ)).div hsq (Real.sqrt_pos.mpr hprod).ne'
  have hnum : HasDerivAt (fun r => -((y - μf r) ^ 2)) (2 * (y - μf s)) s := by
    have hsub : HasDerivAt (fun r => y - μf r) (-1) s := by
      simpa using hdμ.const_sub y
    have hp := (hsub.pow 2).neg
    exact hp.congr_deriv (by ring)
  have hden : HasDerivAt (fun r => 2 * Af r) (2 * a) s := hdA.const_mul 2
  have harg : HasDerivAt (fun r => -((y - μf r) ^ 2) / (2 * Af r))
      ((2 * (y - μf s) * (2 * Af s) - -((y - μf s) ^ 2) * (2 * a)) /
        (2 * Af s) ^ 2) s :=
    hnum.div hden (by positivity)
  have hexp := harg.exp
  refine (hpref.mul hexp).congr_deriv ?_
  unfold gaussDs gaussDyy gaussDy gaussKernel
  set S := Real.sqrt (2 * Real.pi * Af s) with hSdef
  have hSpos : 0 < S := Real.sqrt_pos.mpr hprod
  have hS2 : S ^ 2 = 2 * Real.pi * Af s := Real.sq_sqrt hprod.le
  set E := Real.exp (-((y - μf s) ^ 2) / (2 * Af s))
  have hA0 : Af s ≠ 0 := hA.ne'
  have hS0 : S ≠ 0 := hSpos.ne'
  have hp0 : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  rw [hS2]
  ring

private lemma gaussDy_abs_le {A : ℝ} (hA : 0 < A) (μ y : ℝ) :
    |gaussDy A μ y| ≤ 1 / (A * Real.sqrt (2 * Real.pi)) := by
  unfold gaussDy gaussKernel
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have h2p : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos hA,
    abs_of_pos (show 0 < 1 / Real.sqrt (2 * Real.pi * A) by positivity),
    abs_of_pos (Real.exp_pos _), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  set z := (y - μ) / Real.sqrt A
  have hz : |z| * Real.exp (-(z ^ 2) / 2) ≤ 1 := abs_mul_exp_neg_half_sq z
  have hze : -(z ^ 2) / 2 = -((y - μ) ^ 2) / (2 * A) := by
    dsimp only [z]; rw [div_pow, Real.sq_sqrt hA.le]; ring
  have hza : |y - μ| / A * (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt A)) =
      (|z| / (A * Real.sqrt (2 * Real.pi))) := by
    dsimp only [z]; rw [abs_div, abs_of_pos hsA]
    have h1 : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA.le
    field_simp
  rw [← mul_assoc, hza, ← hze]
  calc |z| / (A * Real.sqrt (2 * Real.pi)) * Real.exp (-(z ^ 2) / 2)
      = (|z| * Real.exp (-(z ^ 2) / 2)) / (A * Real.sqrt (2 * Real.pi)) := by ring
    _ ≤ 1 / (A * Real.sqrt (2 * Real.pi)) :=
        div_le_div_of_nonneg_right hz (by positivity)

private lemma gaussDyy_abs_le {A : ℝ} (hA : 0 < A) (μ y : ℝ) :
    |gaussDyy A μ y| ≤ 3 / (A * Real.sqrt (2 * Real.pi * A)) := by
  unfold gaussDyy gaussKernel
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  set z := (y - μ) / Real.sqrt A
  have hz2 : z ^ 2 = (y - μ) ^ 2 / A := by
    dsimp only [z]; rw [div_pow, Real.sq_sqrt hA.le]
  have hze : -(z ^ 2) / 2 = -((y - μ) ^ 2) / (2 * A) := by rw [hz2]; ring
  have htri : |(y - μ) ^ 2 / A ^ 2 - 1 / A| ≤ (z ^ 2 + 1) / A := by
    have heq : (y - μ) ^ 2 / A ^ 2 - 1 / A = (z ^ 2 - 1) / A := by
      rw [hz2]; field_simp
    rw [heq, abs_div, abs_of_pos hA]
    refine div_le_div_of_nonneg_right ?_ hA.le
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg z), abs_one])
  have hbd : (z ^ 2 + 1) * Real.exp (-(z ^ 2) / 2) ≤ 3 := by
    have h1 := sq_mul_exp_neg_half_sq z
    have h2 : Real.exp (-(z ^ 2) / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have : 0 ≤ z ^ 2 := sq_nonneg z; linarith)
    linarith
  rw [abs_mul, abs_mul, abs_of_pos (show 0 < 1 / Real.sqrt (2 * Real.pi * A) by positivity),
    abs_of_pos (Real.exp_pos _), ← hze]
  calc |(y - μ) ^ 2 / A ^ 2 - 1 / A| *
        ((1 / Real.sqrt (2 * Real.pi * A)) * Real.exp (-(z ^ 2) / 2))
      ≤ ((z ^ 2 + 1) / A) *
        ((1 / Real.sqrt (2 * Real.pi * A)) * Real.exp (-(z ^ 2) / 2)) :=
        mul_le_mul_of_nonneg_right htri (by positivity)
    _ = ((z ^ 2 + 1) * Real.exp (-(z ^ 2) / 2)) / (A * Real.sqrt (2 * Real.pi * A)) := by ring
    _ ≤ 3 / (A * Real.sqrt (2 * Real.pi * A)) :=
        div_le_div_of_nonneg_right hbd (by positivity)

/-- Off-diagonal constant storing a universal bound on `g, ∂_y g, ∂_{yy} g, ∂_s g`. -/
private noncomputable def offdiagConst (d Amax amax : ℝ) : ℝ :=
  (1 + amax) * (1000 * (1 + (8 / d ^ 2) ^ 2 + (8 / d ^ 2) ^ 3) * (1 + Amax))

private lemma offdiagConst_pos (d Amax amax : ℝ) (ham : 0 ≤ amax) (hAm : 0 ≤ Amax) :
    0 < offdiagConst d Amax amax := by
  unfold offdiagConst; positivity

private lemma gauss_offdiag_bounds {A Amax a amax d μ y : ℝ}
    (hA : 0 < A) (hAm : A ≤ Amax) (ha0 : 0 ≤ a) (ham : a ≤ amax)
    (hd : 0 < d) (hw : d ≤ |y - μ|) :
    gaussKernel A μ y ≤
        18 * (8 / d ^ 2) ^ 2 * A * Real.sqrt A *
          Real.exp (-((y - μ) ^ 2) / (4 * Amax)) ∧
      gaussKernel A μ y ≤
        offdiagConst d Amax amax * Real.exp (-((y - μ) ^ 2) / (4 * Amax)) ∧
      |gaussDy A μ y| ≤
        offdiagConst d Amax amax * Real.sqrt A *
          Real.exp (-((y - μ) ^ 2) / (4 * Amax)) ∧
      |gaussDyy A μ y| ≤
        offdiagConst d Amax amax * Real.sqrt A *
          Real.exp (-((y - μ) ^ 2) / (4 * Amax)) ∧
      |gaussDs A a μ y| ≤
        offdiagConst d Amax amax * Real.sqrt A *
          Real.exp (-((y - μ) ^ 2) / (4 * Amax)) := by
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hA2 : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA.le
  have h2pi_ge : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
    Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
  have hinv_s : 1 / Real.sqrt (2 * Real.pi * A) ≤ 1 / Real.sqrt A := by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact one_div_le_one_div_of_le hsA (le_mul_of_one_le_left hsA.le h2pi_ge)
  set T := Real.exp (-((y - μ) ^ 2) / (4 * Amax))
  have hT : 0 < T := Real.exp_pos _
  set r2 := (8 / d ^ 2) ^ 2
  set r3 := (8 / d ^ 2) ^ 3
  have hr2 : 0 < r2 := by positivity
  have hr3 : 0 < r3 := by positivity
  have hAm0 : 0 < Amax := hA.trans_le hAm
  have ham0 : 0 ≤ amax := ha0.trans ham
  -- 1. gaussKernel with A^{3/2}
  have hg1 : gaussKernel A μ y ≤ 18 * r2 * A * Real.sqrt A * T := by
    have hb := offdiag_poly_exp_le 0 2 (by omega) hA hAm hd hw
    simp only [pow_zero, one_mul, Nat.factorial_two, Nat.cast_two] at hb
    unfold gaussKernel
    calc (1 / Real.sqrt (2 * Real.pi * A)) * Real.exp (-((y - μ) ^ 2) / (2 * A))
        ≤ (1 / Real.sqrt A) * (9 * 2 * r2 * A ^ 2 * T) :=
          mul_le_mul hinv_s hb (Real.exp_nonneg _) (by positivity)
      _ = 18 * r2 * A * Real.sqrt A * T := by
          have : A ^ 2 / Real.sqrt A = A * Real.sqrt A := by
            rw [div_eq_iff hsA.ne']; nlinarith [hA2]
          linarith [show (1 / Real.sqrt A) * (9 * 2 * r2 * A ^ 2 * T) =
            18 * r2 * (A ^ 2 / Real.sqrt A) * T by ring,
            congrArg (fun u => 18 * r2 * u * T) this]
  -- 2. gaussKernel without A^{3/2}
  have hg2 : gaussKernel A μ y ≤ offdiagConst d Amax amax * T := by
    have hb := offdiag_poly_exp_le 0 2 (by omega) hA hAm hd hw
    have hsA_le : A * Real.sqrt A ≤ (1 + Amax) * (1 + Amax) := by
      have h1 : Real.sqrt A ≤ 1 + A := by nlinarith [hA2, sq_nonneg (Real.sqrt A - 1)]
      have h2 : A ≤ 1 + Amax := by linarith
      have h3 : Real.sqrt A ≤ 1 + Amax := by linarith
      exact mul_le_mul h2 h3 hsA.le (by positivity)
    -- Use k = 1 instead so only one factor of (1 + Amax) is needed:
    have hb1 := offdiag_poly_exp_le 0 1 (by omega) hA hAm hd hw
    simp only [pow_zero, one_mul, Nat.factorial_one, Nat.cast_one, pow_one] at hb1
    have hsA1 : Real.sqrt A ≤ 1 + Amax := by
      nlinarith [hA2, sq_nonneg (Real.sqrt A - 1)]
    have hr1 : 8 / d ^ 2 ≤ 1 + r2 := by
      dsimp only [r2]; nlinarith [sq_nonneg (8 / d ^ 2 - 1)]
    have hgk : gaussKernel A μ y ≤ 9 * (8 / d ^ 2) * Real.sqrt A * T := by
      unfold gaussKernel
      calc (1 / Real.sqrt (2 * Real.pi * A)) * Real.exp (-((y - μ) ^ 2) / (2 * A))
          ≤ (1 / Real.sqrt A) * (9 * 1 * (8 / d ^ 2) * A * T) :=
            mul_le_mul hinv_s hb1 (Real.exp_nonneg _) (by positivity)
        _ = 9 * (8 / d ^ 2) * Real.sqrt A * T := by
            have : A / Real.sqrt A = Real.sqrt A := by
              rw [div_eq_iff hsA.ne']; linarith [hA2]
            calc (1 / Real.sqrt A) * (9 * 1 * (8 / d ^ 2) * A * T)
                = 9 * (8 / d ^ 2) * (A / Real.sqrt A) * T := by ring
              _ = 9 * (8 / d ^ 2) * Real.sqrt A * T := by rw [this]
    refine hgk.trans (mul_le_mul_of_nonneg_right ?_ hT.le)
    unfold offdiagConst
    have hmul : (8 / d ^ 2) * Real.sqrt A ≤ (1 + r2 + r3) * (1 + Amax) :=
      mul_le_mul (by linarith) hsA1 hsA.le (by positivity)
    have hbase : 0 ≤ (1 + r2 + r3) * (1 + Amax) := by positivity
    nlinarith
  -- 3. |gaussDy|
  have hdy_raw : |gaussDy A μ y| ≤ 18 * r2 * (1 + Amax) * Real.sqrt A * T := by
    have hb := offdiag_poly_exp_le 1 2 (by omega) hA hAm hd hw
    simp only [pow_one, Nat.factorial_two, Nat.cast_two] at hb
    unfold gaussDy gaussKernel
    rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos hA,
      abs_of_pos (show 0 < 1 / Real.sqrt (2 * Real.pi * A) by positivity),
      abs_of_pos (Real.exp_pos _)]
    have hsA1 : Real.sqrt A ≤ 1 + Amax := by
      nlinarith [hA2, sq_nonneg (Real.sqrt A - 1)]
    have h1 : |y - μ| / A * ((1 / Real.sqrt (2 * Real.pi * A)) *
        Real.exp (-((y - μ) ^ 2) / (2 * A))) ≤
        (1 / A) * (9 * 2 * r2 * A ^ 2 * T) := by
      calc |y - μ| / A * ((1 / Real.sqrt (2 * Real.pi * A)) *
            Real.exp (-((y - μ) ^ 2) / (2 * A)))
          ≤ |y - μ| / A * ((1 / Real.sqrt A) * Real.exp (-((y - μ) ^ 2) / (2 * A))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hinv_s (Real.exp_nonneg _)) (by positivity)
        _ = (1 / A) * ((|y - μ| / Real.sqrt A) * Real.exp (-((y - μ) ^ 2) / (2 * A))) := by ring
        _ ≤ (1 / A) * (9 * 2 * r2 * A ^ 2 * T) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
    have h2 : (1 / A) * (9 * 2 * r2 * A ^ 2 * T) =
        18 * r2 * Real.sqrt A * Real.sqrt A * T := by
      have : (1 / A) * A ^ 2 = A := by field_simp
      calc (1 / A) * (9 * 2 * r2 * A ^ 2 * T)
          = 18 * r2 * ((1 / A) * A ^ 2) * T := by ring
        _ = 18 * r2 * A * T := by rw [this]
        _ = 18 * r2 * Real.sqrt A * Real.sqrt A * T := by
            have hAeq : A = Real.sqrt A * Real.sqrt A := hA2.symm
            conv_lhs => rw [hAeq]
            ring
    rw [h2] at h1
    refine h1.trans ?_
    have : 18 * r2 * Real.sqrt A * Real.sqrt A * T ≤
        18 * r2 * (1 + Amax) * Real.sqrt A * T := by
      have hp : 0 ≤ 18 * r2 * Real.sqrt A * T := by positivity
      nlinarith
    exact this
  -- 4. |gaussDyy|
  have hdyy_raw : |gaussDyy A μ y| ≤ (54 * r3 + 18 * r2) * (1 + Amax) * Real.sqrt A * T := by
    have hb2 := offdiag_poly_exp_le 2 3 (by omega) hA hAm hd hw
    have hb0 := offdiag_poly_exp_le 0 2 (by omega) hA hAm hd hw
    have hfac3 : Nat.factorial 3 = 6 := rfl
    rw [hfac3, Nat.cast_ofNat] at hb2
    rw [pow_zero, one_mul, Nat.factorial_two, Nat.cast_two] at hb0
    have hsA1 : Real.sqrt A ≤ 1 + Amax := by
      nlinarith [hA2, sq_nonneg (Real.sqrt A - 1)]
    unfold gaussDyy gaussKernel
    rw [abs_mul, abs_mul, abs_of_pos (show 0 < 1 / Real.sqrt (2 * Real.pi * A) by positivity),
      abs_of_pos (Real.exp_pos _)]
    have htri : |(y - μ) ^ 2 / A ^ 2 - 1 / A| ≤
        (1 / A) * (|y - μ| / Real.sqrt A) ^ 2 + 1 / A := by
      have heq : (1 / A) * (|y - μ| / Real.sqrt A) ^ 2 = (y - μ) ^ 2 / A ^ 2 := by
        rw [div_pow, sq_abs, Real.sq_sqrt hA.le]; ring
      rw [heq]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)])
    set E := Real.exp (-((y - μ) ^ 2) / (2 * A))
    calc |(y - μ) ^ 2 / A ^ 2 - 1 / A| * ((1 / Real.sqrt (2 * Real.pi * A)) * E)
        ≤ ((1 / A) * (|y - μ| / Real.sqrt A) ^ 2 + 1 / A) * ((1 / Real.sqrt A) * E) :=
          mul_le_mul htri (mul_le_mul_of_nonneg_right hinv_s (Real.exp_nonneg _))
            (by positivity) (by positivity)
      _ = (1 / (A * Real.sqrt A)) * ((|y - μ| / Real.sqrt A) ^ 2 * E) +
            (1 / (A * Real.sqrt A)) * E := by ring
      _ ≤ (1 / (A * Real.sqrt A)) * (9 * 6 * r3 * A ^ 3 * T) +
            (1 / (A * Real.sqrt A)) * (9 * 2 * r2 * A ^ 2 * T) :=
          add_le_add (mul_le_mul_of_nonneg_left hb2 (by positivity))
            (mul_le_mul_of_nonneg_left hb0 (by positivity))
      _ = 54 * r3 * (A * Real.sqrt A) * T + 18 * r2 * Real.sqrt A * T := by
          have hc1 : A ^ 3 / (A * Real.sqrt A) = A * Real.sqrt A := by
            rw [div_eq_iff (mul_pos hA hsA).ne']
            have hAeq : A = Real.sqrt A * Real.sqrt A := hA2.symm
            calc A ^ 3 = A ^ 2 * A := by ring
              _ = A ^ 2 * (Real.sqrt A * Real.sqrt A) := by conv_lhs => arg 2; rw [hAeq]
              _ = A * Real.sqrt A * (A * Real.sqrt A) := by ring
          have hc2 : A ^ 2 / (A * Real.sqrt A) = Real.sqrt A := by
            rw [div_eq_iff (mul_pos hA hsA).ne']
            have hAeq : A = Real.sqrt A * Real.sqrt A := hA2.symm
            calc A ^ 2 = A * A := sq A
              _ = A * (Real.sqrt A * Real.sqrt A) := by conv_lhs => arg 2; rw [hAeq]
              _ = Real.sqrt A * (A * Real.sqrt A) := by ring
          have e1 : (1 / (A * Real.sqrt A)) * (9 * 6 * r3 * A ^ 3 * T) =
              54 * r3 * (A ^ 3 / (A * Real.sqrt A)) * T := by ring
          have e2 : (1 / (A * Real.sqrt A)) * (9 * 2 * r2 * A ^ 2 * T) =
              18 * r2 * (A ^ 2 / (A * Real.sqrt A)) * T := by ring
          rw [e1, e2, hc1, hc2]
      _ ≤ (54 * r3 + 18 * r2) * (1 + Amax) * Real.sqrt A * T := by
          have hA_le : A ≤ 1 + Amax := by linarith
          have ht1 : 54 * r3 * (A * Real.sqrt A) * T ≤
              54 * r3 * (1 + Amax) * Real.sqrt A * T := by
            calc 54 * r3 * (A * Real.sqrt A) * T
                = A * (54 * r3 * Real.sqrt A * T) := by ring
              _ ≤ (1 + Amax) * (54 * r3 * Real.sqrt A * T) :=
                  mul_le_mul_of_nonneg_right hA_le (by positivity)
              _ = 54 * r3 * (1 + Amax) * Real.sqrt A * T := by ring
          have ht2 : 18 * r2 * Real.sqrt A * T ≤
              18 * r2 * (1 + Amax) * Real.sqrt A * T := by
            calc 18 * r2 * Real.sqrt A * T
                = 1 * (18 * r2 * Real.sqrt A * T) := (one_mul _).symm
              _ ≤ (1 + Amax) * (18 * r2 * Real.sqrt A * T) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = 18 * r2 * (1 + Amax) * Real.sqrt A * T := by ring
          linarith
  have hdy : |gaussDy A μ y| ≤ offdiagConst d Amax amax * Real.sqrt A * T := by
    refine hdy_raw.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ hsA.le) hT.le)
    unfold offdiagConst
    have h1 : 18 * r2 * (1 + Amax) ≤ 1000 * (1 + r2 + r3) * (1 + Amax) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact h1.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  have hdyy : |gaussDyy A μ y| ≤ offdiagConst d Amax amax * Real.sqrt A * T := by
    refine hdyy_raw.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ hsA.le) hT.le)
    unfold offdiagConst
    have h1 : (54 * r3 + 18 * r2) * (1 + Amax) ≤ 1000 * (1 + r2 + r3) * (1 + Amax) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact h1.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  have hds : |gaussDs A a μ y| ≤ offdiagConst d Amax amax * Real.sqrt A * T := by
    unfold gaussDs
    have htri : |(a / 2) * gaussDyy A μ y - gaussDy A μ y| ≤
        (amax / 2) * |gaussDyy A μ y| + |gaussDy A μ y| := by
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    refine htri.trans ?_
    have hsum : (amax / 2) * ((54 * r3 + 18 * r2) * (1 + Amax)) +
        18 * r2 * (1 + Amax) ≤ offdiagConst d Amax amax := by
      unfold offdiagConst
      set Q := (1 + r2 + r3) * (1 + Amax)
      have hQ1 : (54 * r3 + 18 * r2) * (1 + Amax) ≤ 1000 * Q := by
        calc (54 * r3 + 18 * r2) * (1 + Amax)
            ≤ (1000 * (1 + r2 + r3)) * (1 + Amax) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 1000 * Q := by dsimp only [Q]; ring
      have hQ2 : 18 * r2 * (1 + Amax) ≤ 1000 * Q := by
        calc 18 * r2 * (1 + Amax)
            ≤ (1000 * (1 + r2 + r3)) * (1 + Amax) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 1000 * Q := by dsimp only [Q]; ring
      have h1 : (amax / 2) * ((54 * r3 + 18 * r2) * (1 + Amax)) ≤ amax * (1000 * Q) :=
        (mul_le_mul_of_nonneg_left hQ1 (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      linarith
    calc (amax / 2) * |gaussDyy A μ y| + |gaussDy A μ y|
        ≤ (amax / 2) * ((54 * r3 + 18 * r2) * (1 + Amax) * Real.sqrt A * T) +
            18 * r2 * (1 + Amax) * Real.sqrt A * T :=
          add_le_add (mul_le_mul_of_nonneg_left hdyy_raw (by positivity)) hdy_raw
      _ = ((amax / 2) * ((54 * r3 + 18 * r2) * (1 + Amax)) +
            18 * r2 * (1 + Amax)) * Real.sqrt A * T := by ring
      _ ≤ offdiagConst d Amax amax * Real.sqrt A * T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hsA.le) hT.le
  exact ⟨hg1, hg2, hdy, hdyy, hds⟩

/-! ### 3. Diffusivity `a(u) = (1 + m u)⁻²`, regularity of `m`, and `m(0) = 1` -/

private structure Hyp (ρ m : ℝ → ℝ) where
  hρ_cont : ContinuousOn ρ (Ici (0 : ℝ))
  hρ_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ ρ x
  M : ℝ
  hM_pos : 0 < M
  hρ_le : ∀ x : ℝ, 0 ≤ x → ρ x ≤ M
  hρ_int : IntegrableOn ρ (Ioi (0 : ℝ))
  hρ_mass : ∫ x in Ioi (0 : ℝ), ρ x = 1
  hm_c1 : ContDiffOn ℝ 1 m (Ici (0 : ℝ))
  hm_gt : ∀ t : ℝ, 0 ≤ t → -1 < m t
  hm_eq : OMA.S_mo_413848.SatisfiesMassEquation ρ m

private noncomputable def diffCoeff (m : ℝ → ℝ) (u : ℝ) : ℝ :=
  1 / (1 + m u) ^ 2

private lemma diffCoeff_pos {ρ m : ℝ → ℝ} (H : Hyp ρ m) {u : ℝ} (hu : 0 ≤ u) :
    0 < diffCoeff m u := by
  unfold diffCoeff
  have h1 : 0 < 1 + m u := by linarith [H.hm_gt u hu]
  positivity

private lemma continuousOn_diffCoeff {ρ m : ℝ → ℝ} (H : Hyp ρ m) :
    ContinuousOn (diffCoeff m) (Ici (0 : ℝ)) := by
  unfold diffCoeff
  refine continuousOn_const.div ((continuousOn_const.add H.hm_c1.continuousOn).pow 2) ?_
  intro u hu
  have h1 : 0 < 1 + m u := by linarith [H.hm_gt u hu]
  exact (pow_pos h1 2).ne'

private lemma diffCoeff_bounds {ρ m : ℝ → ℝ} (H : Hyp ρ m) {S : ℝ} (hS : 0 ≤ S) :
    ∃ c0 C0 : ℝ, 0 < c0 ∧ c0 ≤ C0 ∧
      ∀ u ∈ Icc (0 : ℝ) S, c0 ≤ diffCoeff m u ∧ diffCoeff m u ≤ C0 := by
  have hne : (Icc (0 : ℝ) S).Nonempty := nonempty_Icc.mpr hS
  have hc : ContinuousOn (diffCoeff m) (Icc (0 : ℝ) S) :=
    (continuousOn_diffCoeff H).mono Icc_subset_Ici_self
  obtain ⟨u1, hu1, hmin⟩ := isCompact_Icc.exists_isMinOn hne hc
  obtain ⟨u2, hu2, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc
  refine ⟨diffCoeff m u1, diffCoeff m u2, diffCoeff_pos H hu1.1, hmin hu2,
    fun u hu => ⟨hmin hu, hmax hu⟩⟩

private lemma differentiableAt_m {ρ m : ℝ → ℝ} (H : Hyp ρ m) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ m t :=
  (H.hm_c1.differentiableOn one_ne_zero).differentiableAt (Ici_mem_nhds ht)

private lemma deriv_m_eq_derivWithin {ρ m : ℝ → ℝ} (_ : Hyp ρ m) {t : ℝ} (ht : 0 < t) :
    deriv m t = derivWithin m (Ici (0 : ℝ)) t :=
  (derivWithin_of_mem_nhds (Ici_mem_nhds ht)).symm

private lemma continuousOn_deriv_m {ρ m : ℝ → ℝ} (H : Hyp ρ m) :
    ContinuousOn (deriv m) (Ioi (0 : ℝ)) := by
  have hdw : ContinuousOn (derivWithin m (Ici (0 : ℝ))) (Ioi (0 : ℝ)) :=
    (H.hm_c1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono Ioi_subset_Ici_self
  exact hdw.congr fun t ht => deriv_m_eq_derivWithin H ht

private lemma deriv_m_bound {ρ m : ℝ → ℝ} (H : Hyp ρ m) {S : ℝ} (hS : 0 ≤ S) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Ioo (0 : ℝ) S, |deriv m t| ≤ K := by
  have hc : ContinuousOn (fun t => |derivWithin m (Ici (0 : ℝ)) t|) (Icc (0 : ℝ) S) :=
    ((H.hm_c1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono
      Icc_subset_Ici_self).abs
  obtain ⟨u, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hS) hc
  refine ⟨max (|derivWithin m (Ici (0 : ℝ)) u|) 1, by positivity, fun t ht => ?_⟩
  rw [deriv_m_eq_derivWithin H ht.1]
  exact (hmax ⟨ht.1.le, ht.2.le⟩).trans (le_max_left _ _)

private lemma integral_deriv_m {ρ m : ℝ → ℝ} (H : Hyp ρ m) {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (deriv m) (Ioo (0 : ℝ) s) ∧
      ∫ t in Ioo (0 : ℝ) s, deriv m t = m s - m 0 := by
  obtain ⟨K, hK, hKb⟩ := deriv_m_bound H hs
  have hint : IntegrableOn (deriv m) (Ioo (0 : ℝ) s) := by
    have hck : IntegrableOn (fun _ : ℝ => K) (Ioo (0 : ℝ) s) := integrableOn_const (hs :=
      measure_Ioo_lt_top.ne)
    refine hck.mono' ((continuousOn_deriv_m H).mono Ioo_subset_Ioi_self
      |>.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]; exact hKb t ht
  refine ⟨hint, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs]
  have hi : IntervalIntegrable (deriv m) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mpr
      (hint.congr_set_ae Ioo_ae_eq_Ioc.symm)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
    (H.hm_c1.continuousOn.mono Icc_subset_Ici_self)
    (fun t ht => (differentiableAt_m H ht.1).hasDerivAt) hi

private lemma intDiffusivity_eq_interval (m : ℝ → ℝ) {t s : ℝ} (hts : t ≤ s) :
    OMA.S_mo_413848.intDiffusivity m t s = ∫ u in t..s, diffCoeff m u := by
  unfold OMA.S_mo_413848.intDiffusivity diffCoeff
  rw [intervalIntegral.integral_of_le hts, integral_Ioc_eq_integral_Ioo]

private lemma intDiffusivity_bounds {ρ m : ℝ → ℝ} (H : Hyp ρ m) {t s c0 C0 : ℝ}
    (hts : t ≤ s) (hc : ∀ u ∈ Icc t s, c0 ≤ diffCoeff m u ∧ diffCoeff m u ≤ C0)
    (ht0 : 0 ≤ t) :
    c0 * (s - t) ≤ OMA.S_mo_413848.intDiffusivity m t s ∧
      OMA.S_mo_413848.intDiffusivity m t s ≤ C0 * (s - t) := by
  have hint : IntegrableOn (diffCoeff m) (Ioo t s) :=
    ((continuousOn_diffCoeff H).mono (fun u hu => ht0.trans hu.1)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hlo : ∫ u in Ioo t s, c0 ≤ ∫ u in Ioo t s, diffCoeff m u :=
    setIntegral_mono_on (by simp) hint measurableSet_Ioo fun u hu => (hc u ⟨hu.1.le, hu.2.le⟩).1
  have hhi : ∫ u in Ioo t s, diffCoeff m u ≤ ∫ u in Ioo t s, C0 :=
    setIntegral_mono_on hint (by simp) measurableSet_Ioo fun u hu => (hc u ⟨hu.1.le, hu.2.le⟩).2
  have hc0i : ∫ _ in Ioo t s, c0 = c0 * (s - t) := by
    simp [Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hts), mul_comm]
  have hC0i : ∫ _ in Ioo t s, C0 = C0 * (s - t) := by
    simp [Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hts), mul_comm]
  rw [hc0i] at hlo; rw [hC0i] at hhi
  exact ⟨hlo, hhi⟩

private lemma intDiffusivity_pos {ρ m : ℝ → ℝ} (H : Hyp ρ m) {t s : ℝ}
    (ht : 0 ≤ t) (hts : t < s) :
    0 < OMA.S_mo_413848.intDiffusivity m t s := by
  obtain ⟨c0, C0, hc0, _, hbd⟩ := diffCoeff_bounds H (ht.trans hts.le)
  have h := (intDiffusivity_bounds H hts.le
    (fun u hu => hbd u ⟨ht.trans hu.1, hu.2⟩) ht).1
  exact lt_of_lt_of_le (mul_pos hc0 (sub_pos.mpr hts)) h

private lemma intDiffusivity_mono {ρ m : ℝ → ℝ} (H : Hyp ρ m) {t1 t2 s1 s2 : ℝ}
    (ht0 : 0 ≤ t1) (ht : t1 ≤ t2) (_ : t2 ≤ s1) (hs : s1 ≤ s2) :
    OMA.S_mo_413848.intDiffusivity m t2 s1 ≤ OMA.S_mo_413848.intDiffusivity m t1 s2 := by
  have hint : IntegrableOn (diffCoeff m) (Ioo t1 s2) :=
    ((continuousOn_diffCoeff H).mono (fun u hu => ht0.trans hu.1)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  exact setIntegral_mono_set hint
    (Eventually.of_forall fun u => show 0 ≤ diffCoeff m u from by unfold diffCoeff; positivity)
    (Eventually.of_forall fun u hu => ⟨lt_of_le_of_lt ht hu.1, lt_of_lt_of_le hu.2 hs⟩)

private lemma hasDerivAt_intDiffusivity_right {ρ m : ℝ → ℝ} (H : Hyp ρ m) {t s : ℝ}
    (ht : 0 ≤ t) (hts : t < s) :
    HasDerivAt (OMA.S_mo_413848.intDiffusivity m t) (diffCoeff m s) s := by
  have hs0 : 0 < s := lt_of_le_of_lt ht hts
  have hci : IntervalIntegrable (diffCoeff m) volume t s :=
    ((continuousOn_diffCoeff H).mono (by
      rw [uIcc_of_le hts.le]; exact fun u hu => ht.trans hu.1)).intervalIntegrable
  have hca : ContinuousAt (diffCoeff m) s :=
    (continuousOn_diffCoeff H).continuousAt (Ici_mem_nhds hs0)
  have hmeas : StronglyMeasurableAtFilter (diffCoeff m) (𝓝 s) volume :=
    ⟨Ici (0 : ℝ), Ici_mem_nhds hs0,
      (continuousOn_diffCoeff H).aestronglyMeasurable measurableSet_Ici⟩
  have hd := intervalIntegral.integral_hasDerivAt_right hci hmeas hca
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hts] with r hr
  exact intDiffusivity_eq_interval m hr.le

private lemma hasDerivAt_intDiffusivity_left {ρ m : ℝ → ℝ} (H : Hyp ρ m) {t s : ℝ}
    (ht : 0 < t) (hts : t < s) :
    HasDerivAt (fun r => OMA.S_mo_413848.intDiffusivity m r s) (-diffCoeff m t) t := by
  have hd0 := hasDerivAt_intDiffusivity_right H le_rfl ht
  have hsub : ∀ᶠ r in 𝓝 t, OMA.S_mo_413848.intDiffusivity m r s =
      OMA.S_mo_413848.intDiffusivity m 0 s - OMA.S_mo_413848.intDiffusivity m 0 r := by
    filter_upwards [Ioo_mem_nhds ht hts] with r hr
    rw [intDiffusivity_eq_interval m hr.2.le,
      intDiffusivity_eq_interval m (hr.1.trans hr.2).le,
      intDiffusivity_eq_interval m hr.1.le]
    have hi1 : IntervalIntegrable (diffCoeff m) volume 0 r :=
      ((continuousOn_diffCoeff H).mono (by
        rw [uIcc_of_le hr.1.le]; exact fun u hu => hu.1)).intervalIntegrable
    have hi2 : IntervalIntegrable (diffCoeff m) volume r s :=
      ((continuousOn_diffCoeff H).mono (by
        rw [uIcc_of_le hr.2.le]; exact fun u hu => hr.1.le.trans hu.1)).intervalIntegrable
    linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  exact (hd0.const_sub (OMA.S_mo_413848.intDiffusivity m 0 s)).congr_of_eventuallyEq hsub

private lemma intDiffusivity_eq_sub {ρ m : ℝ → ℝ} (H : Hyp ρ m) {t s : ℝ}
    (ht : 0 ≤ t) (hts : t ≤ s) :
    OMA.S_mo_413848.intDiffusivity m t s =
      OMA.S_mo_413848.intDiffusivity m 0 s - OMA.S_mo_413848.intDiffusivity m 0 t := by
  rw [intDiffusivity_eq_interval m hts, intDiffusivity_eq_interval m (ht.trans hts),
    intDiffusivity_eq_interval m ht]
  have hi1 : IntervalIntegrable (diffCoeff m) volume 0 t :=
    ((continuousOn_diffCoeff H).mono (by
      rw [uIcc_of_le ht]; exact fun u hu => hu.1)).intervalIntegrable
  have hi2 : IntervalIntegrable (diffCoeff m) volume t s :=
    ((continuousOn_diffCoeff H).mono (by
      rw [uIcc_of_le hts]; exact fun u hu => ht.trans hu.1)).intervalIntegrable
  linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]

private lemma continuousOn_intDiffusivity_zero {ρ m : ℝ → ℝ} (H : Hyp ρ m) :
    ContinuousOn (OMA.S_mo_413848.intDiffusivity m 0) (Ici (0 : ℝ)) := by
  intro s hs
  have hs0 : 0 ≤ s := hs
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨c0, C0, hc0, hle, hbd⟩ := diffCoeff_bounds H (by linarith [hs0] : (0 : ℝ) ≤ s + 1)
  have hC0 : 0 < C0 := lt_of_lt_of_le hc0 hle
  refine ⟨min 1 (ε / (2 * C0)), by positivity, fun r hr hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hrS : r ≤ s + 1 := by
    have : |r - s| < 1 := lt_of_lt_of_le hdist (min_le_left _ _)
    rw [abs_lt] at this; linarith
  have hlt : |r - s| < ε / (2 * C0) := lt_of_lt_of_le hdist (min_le_right _ _)
  rcases le_total s r with hsr | hrs
  · have hsub : OMA.S_mo_413848.intDiffusivity m 0 r -
        OMA.S_mo_413848.intDiffusivity m 0 s = OMA.S_mo_413848.intDiffusivity m s r :=
      (intDiffusivity_eq_sub H hs hsr).symm
    rw [hsub]
    have hb := intDiffusivity_bounds H hsr (fun u hu => hbd u ⟨hs.trans hu.1, hu.2.trans hrS⟩) hs
    rw [abs_of_nonneg (by nlinarith [hc0])]
    rw [abs_of_nonneg (sub_nonneg.mpr hsr)] at hlt
    have : C0 * (r - s) < ε / 2 := by
      have := mul_lt_mul_of_pos_left hlt hC0
      field_simp at this; linarith
    linarith [hb.2]
  · have hsub : OMA.S_mo_413848.intDiffusivity m 0 r -
        OMA.S_mo_413848.intDiffusivity m 0 s = -OMA.S_mo_413848.intDiffusivity m r s := by
      linarith [intDiffusivity_eq_sub H hr hrs]
    rw [hsub, abs_neg]
    have hb := intDiffusivity_bounds H hrs
      (fun u hu => hbd u ⟨(mem_Ici.mp hr).trans hu.1, hu.2.trans (by linarith [hs0])⟩) hr
    rw [abs_of_nonneg (by nlinarith [hc0])]
    have hsrl : s - r < ε / (2 * C0) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hrs)] at hlt; exact hlt
    have : C0 * (s - r) < ε / 2 := by
      have := mul_lt_mul_of_pos_left hsrl hC0
      field_simp at this; linarith
    linarith [hb.2]

private lemma tendsto_intDiffusivity_zero {ρ m : ℝ → ℝ} (H : Hyp ρ m) :
    Tendsto (OMA.S_mo_413848.intDiffusivity m 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h0 : OMA.S_mo_413848.intDiffusivity m 0 0 = 0 := by
    simp [OMA.S_mo_413848.intDiffusivity]
  have hc := ((continuousOn_intDiffusivity_zero H) 0 (mem_Ici.mpr le_rfl)).tendsto.mono_left
    (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  rwa [h0] at hc

private lemma m_zero_eq_one {ρ m : ℝ → ℝ} (H : Hyp ρ m) : m 0 = 1 := by
  obtain ⟨K, hK, hKb⟩ := deriv_m_bound H zero_le_one
  have ht1 : Tendsto (fun s : ℝ =>
      ∫ x in Ioi (0 : ℝ),
        OMA.S_mo_413848.stdNormalCDF
          ((x + s) / Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 s)) * ρ x)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in Ioi (0 : ℝ), ρ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence ρ ?_ ?_ H.hρ_int ?_
    · filter_upwards [self_mem_nhdsWithin] with s _
      exact ((continuous_stdNormalCDF.comp
        ((continuous_id.add continuous_const).div_const _)).aestronglyMeasurable).mul
          H.hρ_int.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s _
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdNormalCDF_nonneg _),
        abs_of_nonneg (H.hρ_nonneg x hx.le)]
      exact mul_le_of_le_one_left (H.hρ_nonneg x hx.le) (stdNormalCDF_le_one _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hsq : Tendsto (fun s : ℝ => Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 s))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h := (Real.continuous_sqrt.tendsto 0).comp (tendsto_intDiffusivity_zero H)
        rwa [Real.sqrt_zero] at h
      have hsq_pos : Tendsto (fun s : ℝ => Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 s))
          (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsq
          (by filter_upwards [self_mem_nhdsWithin] with s hs
              exact Real.sqrt_pos.mpr (intDiffusivity_pos H le_rfl hs))
      have harg : Tendsto
          (fun s : ℝ => (x + s) / Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 s))
          (𝓝[>] (0 : ℝ)) atTop := by
        refine Filter.tendsto_atTop_mono' _ ?_
          ((tendsto_inv_nhdsGT_zero.comp hsq_pos).const_mul_atTop hx)
        filter_upwards [self_mem_nhdsWithin] with s hs
        dsimp only [Function.comp_def]
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by linarith [mem_Ioi.mp hs]) (by positivity)
      simpa [one_mul] using (tendsto_stdNormalCDF_atTop.comp harg).mul_const (ρ x)
  have ht2 : Tendsto (fun s : ℝ =>
      ∫ t in Ioo (0 : ℝ) s,
        OMA.S_mo_413848.stdNormalCDF
          ((s - t) / Real.sqrt (OMA.S_mo_413848.intDiffusivity m t s)) * deriv m t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (show Tendsto (fun s : ℝ => K * s) (𝓝[>] (0 : ℝ)) (𝓝 0) by
        have h : Tendsto (fun s : ℝ => K * s) (𝓝 (0 : ℝ)) (𝓝 (K * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at h
        exact h.mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
    calc ‖∫ t in Ioo (0 : ℝ) s,
          OMA.S_mo_413848.stdNormalCDF
            ((s - t) / Real.sqrt (OMA.S_mo_413848.intDiffusivity m t s)) * deriv m t‖
        ≤ K * volume.real (Ioo (0 : ℝ) s) :=
          norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top fun t ht => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdNormalCDF_nonneg _)]
            exact (mul_le_of_le_one_left (abs_nonneg _) (stdNormalCDF_le_one _)).trans
              (hKb t ⟨ht.1, ht.2.trans hs.2⟩)
      _ = K * s := by rw [Real.volume_real_Ioo, sub_zero, max_eq_left hs.1.le]
  rw [H.hρ_mass] at ht1
  have hmr : Tendsto m (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (ht1.add ht2).congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (H.hm_eq s hs).symm)
  have hml : Tendsto m (𝓝[>] (0 : ℝ)) (𝓝 (m 0)) :=
    (H.hm_c1.continuousOn 0 (mem_Ici.mpr le_rfl)).mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  exact tendsto_nhds_unique hml hmr

/-! ### 4. Decomposition `p = p0 + q`, mass identity, and `∫_{y ≤ 0} p(s, y) dy = 0` -/

private noncomputable def p0 (ρ m : ℝ → ℝ) (s y : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), ρ x * OMA.S_mo_413848.heatDriftKernel m 0 x s y

private noncomputable def qTerm (m : ℝ → ℝ) (s y : ℝ) : ℝ :=
  ∫ t in Ioo (0 : ℝ) s, deriv m t * OMA.S_mo_413848.heatDriftKernel m t 0 s y

private lemma p_eq_add (ρ m : ℝ → ℝ) {s : ℝ} (hs : 0 < s) (y : ℝ) :
    OMA.S_mo_413848.candidateDensity ρ m s y = p0 ρ m s y + qTerm m s y :=
  if_neg hs.ne'

private lemma integrable_inv_sqrt_sub {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => 1 / Real.sqrt (s - t)) (Ioo (0 : ℝ) s) ∧
      ∫ t in Ioo (0 : ℝ) s, 1 / Real.sqrt (s - t) = 2 * Real.sqrt s := by
  have hstep : ∀ ε ∈ Ioo (0 : ℝ) s,
      ∫ t in Ioo (0 : ℝ) (s - ε), 1 / Real.sqrt (s - t) =
        2 * Real.sqrt s - 2 * Real.sqrt ε := fun ε hε => by
    have hse : 0 ≤ s - ε := by linarith [hε.2]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hse]
    let G : ℝ → ℝ := fun t => -2 * Real.sqrt (s - t)
    have hd : ∀ t ∈ uIcc 0 (s - ε), HasDerivAt G (1 / Real.sqrt (s - t)) t := fun t ht => by
      rw [uIcc_of_le hse] at ht
      have hpos : 0 < s - t := by linarith [ht.2, hε.1]
      have h1 : HasDerivAt (fun r => s - r) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub s
      refine ((h1.sqrt hpos.ne').const_mul (-2)).congr_deriv ?_
      have : Real.sqrt (s - t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp
    have hc : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (s - t)) (uIcc 0 (s - ε)) := by
      rw [uIcc_of_le hse]
      refine continuousOn_const.div
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub continuousOn_id)) ?_
      intro t ht; exact (Real.sqrt_pos.mpr (by linarith [ht.2, hε.1])).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    simp only [G, sub_zero, sub_sub_cancel] at hftc
    linarith
  have hlint : ∫⁻ t in Ioo (0 : ℝ) s, ENNReal.ofReal (1 / Real.sqrt (s - t)) ≤
      ENNReal.ofReal (2 * Real.sqrt s) := by
    let fk : ℕ → ℝ → ENNReal := fun k t =>
      (Ioo (0 : ℝ) (s - s / ((k : ℝ) + 2))).indicator
        (fun r => ENNReal.ofReal (1 / Real.sqrt (s - r))) t
    have hfk_m : ∀ k, AEMeasurable (fk k) (volume.restrict (Ioo (0 : ℝ) s)) := fun k => by
      refine ((Measurable.ennreal_ofReal ?_).indicator measurableSet_Ioo).aemeasurable
      exact measurable_const.div (Real.continuous_sqrt.measurable.comp
        (measurable_const.sub measurable_id))
    have hfk_lim : ∀ t ∈ Ioo (0 : ℝ) s,
        Tendsto (fun k => fk k t) atTop (𝓝 (ENNReal.ofReal (1 / Real.sqrt (s - t)))) := by
      intro t ht
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (s / (s - t))
      filter_upwards [eventually_ge_atTop N] with k hk
      have hpos : 0 < s - t := sub_pos.mpr ht.2
      have hk2 : s / (s - t) < (k : ℝ) + 2 :=
        hN.trans (by exact_mod_cast (by omega : N < k + 2))
      have hlt : s / ((k : ℝ) + 2) < s - t := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hpos).mp hk2
        linarith
      have hm1 : t ∈ Ioo (0 : ℝ) (s - s / ((k : ℝ) + 2)) := ⟨ht.1, by linarith⟩
      exact (indicator_of_mem hm1 (fun r => ENNReal.ofReal (1 / Real.sqrt (s - r)))).symm
    calc ∫⁻ t in Ioo (0 : ℝ) s, ENNReal.ofReal (1 / Real.sqrt (s - t))
        = ∫⁻ t in Ioo (0 : ℝ) s, liminf (fun k => fk k t) atTop :=
          setLIntegral_congr_fun measurableSet_Ioo fun t ht => (hfk_lim t ht).liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ t in Ioo (0 : ℝ) s, fk k t) atTop :=
          lintegral_liminf_le' hfk_m
      _ ≤ ENNReal.ofReal (2 * Real.sqrt s) := by
          refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
          obtain ⟨k, hk⟩ := hb.exists
          refine hk.trans ?_
          set ε := s / ((k : ℝ) + 2)
          have hε : ε ∈ Ioo (0 : ℝ) s := by
            refine ⟨by positivity, ?_⟩
            have h12 : (1 : ℝ) < (k : ℝ) + 2 := by
              have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
            exact (div_lt_iff₀ (by linarith)).mpr (by linarith [mul_lt_mul_of_pos_left h12 hs])
          have hsub : Ioo (0 : ℝ) (s - ε) ⊆ Ioo (0 : ℝ) s :=
            fun t ht => ⟨ht.1, by linarith [ht.2, hε.1]⟩
          have hc : IntegrableOn (fun r : ℝ => 1 / Real.sqrt (s - r)) (Ioo (0 : ℝ) (s - ε)) := by
            refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
            refine continuousOn_const.div
              (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub continuousOn_id)) ?_
            intro t ht; exact (Real.sqrt_pos.mpr (by linarith [ht.2, hε.1])).ne'
          have hli : ∫⁻ t in Ioo (0 : ℝ) s, fk k t =
              ∫⁻ t in Ioo (0 : ℝ) (s - ε), ENNReal.ofReal (1 / Real.sqrt (s - t)) := by
            dsimp only [fk]
            rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
              inter_eq_self_of_subset_left hsub]
          rw [hli, ← ofReal_integral_eq_lintegral_ofReal hc
            (Eventually.of_forall fun r => by positivity), hstep ε hε]
          exact ENNReal.ofReal_le_ofReal (by linarith [Real.sqrt_nonneg ε])
  have hint : IntegrableOn (fun t : ℝ => 1 / Real.sqrt (s - t)) (Ioo (0 : ℝ) s) := by
    refine ⟨(measurable_const.div (Real.continuous_sqrt.measurable.comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_).trans_lt
      (hlint.trans_lt ENNReal.ofReal_lt_top)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine ⟨hint, ?_⟩
  have hseq : Tendsto (fun k : ℕ =>
      ∫ t in Ioo (0 : ℝ) (s - s / ((k : ℝ) + 2)), 1 / Real.sqrt (s - t))
      atTop (𝓝 (∫ t in Ioo (0 : ℝ) s, 1 / Real.sqrt (s - t))) := by
    simp_rw [← integral_indicator measurableSet_Ioo]
    refine tendsto_integral_of_dominated_convergence
      (fun t => ‖(Ioo (0 : ℝ) s).indicator (fun r => 1 / Real.sqrt (s - r)) t‖)
      ?_ (hint.integrable_indicator measurableSet_Ioo).norm ?_ ?_
    · intro k
      have hsub : Ioo (0 : ℝ) (s - s / ((k : ℝ) + 2)) ⊆ Ioo (0 : ℝ) s :=
        fun t ht => ⟨ht.1, ht.2.trans (sub_lt_self s (by positivity))⟩
      exact (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
        (hint.mono_set hsub).aestronglyMeasurable
    · intro k; refine Eventually.of_forall fun t => ?_
      have hsub : Ioo (0 : ℝ) (s - s / ((k : ℝ) + 2)) ⊆ Ioo (0 : ℝ) s :=
        fun t ht => ⟨ht.1, ht.2.trans (sub_lt_self s (by positivity))⟩
      by_cases ht : t ∈ Ioo (0 : ℝ) (s - s / ((k : ℝ) + 2))
      · simp [ht, hsub ht]
      · simp [ht]
    · refine Eventually.of_forall fun t => ?_
      by_cases ht : t ∈ Ioo (0 : ℝ) s
      · refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (s / (s - t))
        filter_upwards [eventually_ge_atTop N] with k hk
        have hpos : 0 < s - t := sub_pos.mpr ht.2
        have hk2 : s / (s - t) < (k : ℝ) + 2 :=
          hN.trans (by exact_mod_cast (by omega : N < k + 2))
        have hlt : s / ((k : ℝ) + 2) < s - t := by
          rw [div_lt_iff₀ (by positivity)]
          linarith [(div_lt_iff₀ hpos).mp hk2]
        have hm1 : t ∈ Ioo (0 : ℝ) (s - s / ((k : ℝ) + 2)) := ⟨ht.1, by linarith⟩
        exact (indicator_of_mem ht (fun r => 1 / Real.sqrt (s - r))).trans
          (indicator_of_mem hm1 (fun r => 1 / Real.sqrt (s - r))).symm
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
        have hnot : t ∉ Ioo (0 : ℝ) (s - s / ((k : ℝ) + 2)) :=
          fun h => ht ⟨h.1, h.2.trans (sub_lt_self s (by positivity))⟩
        dsimp only; rw [indicator_of_notMem hnot, indicator_of_notMem ht]
  have hval : Tendsto (fun k : ℕ =>
      ∫ t in Ioo (0 : ℝ) (s - s / ((k : ℝ) + 2)), 1 / Real.sqrt (s - t))
      atTop (𝓝 (2 * Real.sqrt s)) := by
    have ht0 : Tendsto (fun k : ℕ => s / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hr : Tendsto (fun k : ℕ => 2 * Real.sqrt s - 2 * Real.sqrt (s / ((k : ℝ) + 2)))
        atTop (𝓝 (2 * Real.sqrt s - 2 * Real.sqrt 0)) :=
      tendsto_const_nhds.sub (((Real.continuous_sqrt.tendsto 0).comp ht0).const_mul 2)
    simp only [Real.sqrt_zero, mul_zero, sub_zero] at hr
    refine hr.congr' (Eventually.of_forall fun k => ?_)
    have hε : s / ((k : ℝ) + 2) ∈ Ioo (0 : ℝ) s :=
      ⟨by positivity, (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)).mpr
        (by have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; nlinarith)⟩
    exact (hstep _ hε).symm
  exact tendsto_nhds_unique hseq hval

private lemma p_mass_identities {ρ m : ℝ → ℝ} (H : Hyp ρ m) {s : ℝ} (hs : 0 < s) :
    Integrable (OMA.S_mo_413848.candidateDensity ρ m s) volume ∧
      (∫ y : ℝ, OMA.S_mo_413848.candidateDensity ρ m s y = m s) ∧
      (∫ y in Ioi (0 : ℝ), OMA.S_mo_413848.candidateDensity ρ m s y = m s) ∧
      (∫ y in Iic (0 : ℝ), OMA.S_mo_413848.candidateDensity ρ m s y = 0) := by
  have hA0 : 0 < OMA.S_mo_413848.intDiffusivity m 0 s := intDiffusivity_pos H le_rfl hs
  -- Fubini for p0
  let F0 : ℝ × ℝ → ℝ := fun q => ρ q.1 * OMA.S_mo_413848.heatDriftKernel m 0 q.1 s q.2
  have hF0_meas : AEStronglyMeasurable F0 ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hm1 : AEStronglyMeasurable (fun q : ℝ × ℝ => ρ q.1)
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
      H.hρ_int.aestronglyMeasurable.comp_fst
    have hc2 : Continuous (fun q : ℝ × ℝ =>
        OMA.S_mo_413848.heatDriftKernel m 0 q.1 s q.2) := by
      unfold OMA.S_mo_413848.heatDriftKernel; fun_prop
    exact hm1.mul hc2.aestronglyMeasurable
  have hF0_int : Integrable F0 ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [integrable_prod_iff hF0_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      simp_rw [F0, heatDriftKernel_eq]
      exact (integrable_gaussKernel hA0 (x + (s - 0))).const_mul (ρ x)
    · have heq : ∀ x ∈ Ioi (0 : ℝ), (∫ y : ℝ, ‖F0 (x, y)‖) = ρ x := fun x hx => by
        have hcon : ∀ y : ℝ, ‖F0 (x, y)‖ =
            ρ x * gaussKernel (OMA.S_mo_413848.intDiffusivity m 0 s) (x + (s - 0)) y :=
          fun y => by
            dsimp only [F0]; rw [heatDriftKernel_eq, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (H.hρ_nonneg x hx.le), abs_of_nonneg (gaussKernel_nonneg hA0 _ _)]
        simp_rw [hcon, integral_const_mul, integral_gaussKernel hA0, mul_one]
      exact H.hρ_int.congr_fun (fun x hx => (heq x hx).symm) measurableSet_Ioi
  have hp0_int : Integrable (p0 ρ m s) volume := hF0_int.integral_prod_right
  have hp0_all : ∫ y : ℝ, p0 ρ m s y = 1 := by
    dsimp only [p0]
    rw [← integral_integral_swap hF0_int]
    calc ∫ x in Ioi (0 : ℝ), ∫ y : ℝ, F0 (x, y)
        = ∫ x in Ioi (0 : ℝ), ρ x := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
          dsimp only [F0]; simp_rw [heatDriftKernel_eq]
          rw [integral_const_mul, integral_gaussKernel hA0, mul_one]
      _ = 1 := H.hρ_mass
  have hp0_pos : ∫ y in Ioi (0 : ℝ), p0 ρ m s y =
      ∫ x in Ioi (0 : ℝ),
        OMA.S_mo_413848.stdNormalCDF
          ((x + s) / Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 s)) * ρ x := by
    have hF0r : Integrable F0
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      hF0_int.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    rw [show (fun y => p0 ρ m s y) = fun y => ∫ x in Ioi (0 : ℝ), F0 (x, y) from rfl,
      ← integral_integral_swap hF0r]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    dsimp only [F0]; simp_rw [heatDriftKernel_eq, sub_zero]
    rw [integral_const_mul, integral_gaussKernel_Ioi hA0, mul_comm]
  -- Fubini for qTerm
  let F1 : ℝ × ℝ → ℝ := fun q =>
    deriv m q.1 * OMA.S_mo_413848.heatDriftKernel m q.1 0 s q.2
  have hcA : ContinuousOn (fun t : ℝ => OMA.S_mo_413848.intDiffusivity m t s)
      (Ioo (0 : ℝ) s) := fun t ht =>
    (hasDerivAt_intDiffusivity_left H ht.1 ht.2).continuousAt.continuousWithinAt
  have hF1_meas : AEStronglyMeasurable F1 ((volume.restrict (Ioo (0 : ℝ) s)).prod volume) := by
    have hco : ContinuousOn F1 (Ioo (0 : ℝ) s ×ˢ univ) := by
      refine (((continuousOn_deriv_m H).mono Ioo_subset_Ioi_self).comp
        continuousOn_fst (fun q hq => hq.1)).mul ?_
      unfold OMA.S_mo_413848.heatDriftKernel
      have hAq : ContinuousOn
          (fun q : ℝ × ℝ => OMA.S_mo_413848.intDiffusivity m q.1 s)
          (Ioo (0 : ℝ) s ×ˢ univ) := hcA.comp continuousOn_fst fun q hq => hq.1
      have hAp : ∀ q ∈ Ioo (0 : ℝ) s ×ˢ (univ : Set ℝ),
          0 < OMA.S_mo_413848.intDiffusivity m q.1 s :=
        fun q hq => intDiffusivity_pos H hq.1.1.le hq.1.2
      refine (continuousOn_const.div
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hAq))
        (fun q hq => (Real.sqrt_pos.mpr (mul_pos (by positivity) (hAp q hq))).ne')).mul ?_
      refine Real.continuous_exp.comp_continuousOn (ContinuousOn.div ?_
        (continuousOn_const.mul hAq) (fun q hq => (by linarith [hAp q hq])))
      exact ((continuousOn_snd.sub continuousOn_const |>.sub
        (continuousOn_const.sub continuousOn_fst)).pow 2).neg
    have hmp : (volume.restrict (Ioo (0 : ℝ) s)).prod (volume : Measure ℝ) =
        (volume.prod volume).restrict (Ioo (0 : ℝ) s ×ˢ (univ : Set ℝ)) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hmp]
    exact hco.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  have hF1_int : Integrable F1 ((volume.restrict (Ioo (0 : ℝ) s)).prod volume) := by
    rw [integrable_prod_iff hF1_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hAt := intDiffusivity_pos H ht.1.le ht.2
      have hfn1 : (fun y => F1 (t, y)) = fun y => deriv m t *
          gaussKernel (OMA.S_mo_413848.intDiffusivity m t s) (s - t) y :=
        funext fun y => by dsimp only [F1]; rw [heatDriftKernel_eq, zero_add]
      rw [hfn1]
      exact (integrable_gaussKernel hAt (s - t)).const_mul (deriv m t)
    · have heq : ∀ t ∈ Ioo (0 : ℝ) s, (∫ y : ℝ, ‖F1 (t, y)‖) = |deriv m t| := fun t ht => by
        have hAt := intDiffusivity_pos H ht.1.le ht.2
        have hcon : ∀ y : ℝ, ‖F1 (t, y)‖ =
            |deriv m t| * gaussKernel (OMA.S_mo_413848.intDiffusivity m t s) (0 + (s - t)) y :=
          fun y => by
            dsimp only [F1]; rw [heatDriftKernel_eq, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (gaussKernel_nonneg hAt _ _)]
        simp_rw [hcon]; rw [integral_const_mul, integral_gaussKernel hAt, mul_one]
      have hdm1 : Integrable (fun t => |deriv m t|) (volume.restrict (Ioo 0 s)) :=
        (integral_deriv_m H hs.le).1.abs
      exact hdm1.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact (heq t ht).symm)
  have hq_int : Integrable (qTerm m s) volume := hF1_int.integral_prod_right
  have hq_all : ∫ y : ℝ, qTerm m s y = m s - 1 := by
    dsimp only [qTerm]
    rw [← integral_integral_swap hF1_int]
    calc ∫ t in Ioo (0 : ℝ) s, ∫ y : ℝ, F1 (t, y)
        = ∫ t in Ioo (0 : ℝ) s, deriv m t := by
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          have hAt := intDiffusivity_pos H ht.1.le ht.2
          dsimp only [F1]; simp_rw [heatDriftKernel_eq]
          rw [integral_const_mul, integral_gaussKernel hAt, mul_one]
      _ = m s - m 0 := (integral_deriv_m H hs.le).2
      _ = m s - 1 := by rw [m_zero_eq_one H]
  have hq_pos : ∫ y in Ioi (0 : ℝ), qTerm m s y =
      ∫ t in Ioo (0 : ℝ) s,
        OMA.S_mo_413848.stdNormalCDF
          ((s - t) / Real.sqrt (OMA.S_mo_413848.intDiffusivity m t s)) * deriv m t := by
    have hF1r : Integrable F1
        ((volume.restrict (Ioo (0 : ℝ) s)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      hF1_int.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    rw [show (fun y => qTerm m s y) = fun y => ∫ t in Ioo (0 : ℝ) s, F1 (t, y) from rfl,
      ← integral_integral_swap hF1r]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hAt := intDiffusivity_pos H ht.1.le ht.2
    dsimp only [F1]; simp_rw [heatDriftKernel_eq, zero_add]
    rw [integral_const_mul, integral_gaussKernel_Ioi hAt, mul_comm]
  have hp_fn : OMA.S_mo_413848.candidateDensity ρ m s = fun y => p0 ρ m s y + qTerm m s y :=
    funext (p_eq_add ρ m hs)
  have hp_int : Integrable (OMA.S_mo_413848.candidateDensity ρ m s) volume := by
    rw [hp_fn]; exact hp0_int.add hq_int
  have hp_all : ∫ y : ℝ, OMA.S_mo_413848.candidateDensity ρ m s y = m s := by
    rw [hp_fn, integral_add hp0_int hq_int, hp0_all, hq_all]; ring
  have hp_pos : ∫ y in Ioi (0 : ℝ), OMA.S_mo_413848.candidateDensity ρ m s y = m s := by
    rw [hp_fn, integral_add hp0_int.integrableOn hq_int.integrableOn, hp0_pos, hq_pos,
      ← H.hm_eq s hs]
  have hp_neg : ∫ y in Iic (0 : ℝ), OMA.S_mo_413848.candidateDensity ρ m s y = 0 := by
    have hsp := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hp_int
    rw [compl_Iic, hp_pos, hp_all] at hsp
    linarith
  exact ⟨hp_int, hp_all, hp_pos, hp_neg⟩

/-! ### 5. Interior PDE for `s > 0, y ≠ 0`, joint continuity on `(0, ∞) × ℝ`, and left tails -/

private lemma p0_derivs {ρ m : ℝ → ℝ} (H : Hyp ρ m) {s : ℝ} (hs : 0 < s) (y : ℝ) :
    HasDerivAt (p0 ρ m s)
      (∫ x in Ioi (0 : ℝ), ρ x *
        gaussDy (OMA.S_mo_413848.intDiffusivity m 0 s) (x + s) y) y ∧
    HasDerivAt (fun z => ∫ x in Ioi (0 : ℝ), ρ x *
        gaussDy (OMA.S_mo_413848.intDiffusivity m 0 s) (x + s) z)
      (∫ x in Ioi (0 : ℝ), ρ x *
        gaussDyy (OMA.S_mo_413848.intDiffusivity m 0 s) (x + s) y) y ∧
    HasDerivAt (fun r => p0 ρ m r y)
      (∫ x in Ioi (0 : ℝ), ρ x *
        gaussDs (OMA.S_mo_413848.intDiffusivity m 0 s) (diffCoeff m s) (x + s) y) s := by
  set A := OMA.S_mo_413848.intDiffusivity m 0 s
  have hA : 0 < A := intDiffusivity_pos H le_rfl hs
  have hp0_eq : ∀ r y', p0 ρ m r y' =
      ∫ x in Ioi (0 : ℝ), ρ x *
        gaussKernel (OMA.S_mo_413848.intDiffusivity m 0 r) (x + r) y' := fun r y' => by
    dsimp only [p0]; simp_rw [heatDriftKernel_eq, sub_zero]
  -- 1. ∂_y p0
  have h1 : HasDerivAt (p0 ρ m s)
      (∫ x in Ioi (0 : ℝ), ρ x * gaussDy A (x + s) y) y := by
    have hfn : p0 ρ m s = fun z => ∫ x in Ioi (0 : ℝ), ρ x * gaussKernel A (x + s) z :=
      funext (hp0_eq s)
    rw [hfn]
    have hbd : IntegrableOn (fun x => (1 / (A * Real.sqrt (2 * Real.pi))) * ρ x) (Ioi 0) :=
      H.hρ_int.const_mul _
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun z x => ρ x * gaussDy A (x + s) z)
      (Metric.ball_mem_nhds y one_pos) ?_ ?_ ?_ ?_ hbd ?_).2
    · exact Eventually.of_forall fun z =>
        H.hρ_int.aestronglyMeasurable.mul
          (Continuous.aestronglyMeasurable (μ :=
            volume.restrict (Ioi 0)) (by unfold gaussKernel; fun_prop : Continuous (fun x =>
              gaussKernel A (x + s) z)))
    · refine (H.hρ_int.const_mul (1 / Real.sqrt (2 * Real.pi * A))).mono'
        (H.hρ_int.aestronglyMeasurable.mul
          (Continuous.aestronglyMeasurable (μ :=
            volume.restrict (Ioi 0)) (by unfold gaussKernel; fun_prop : Continuous (fun x =>
              gaussKernel A (x + s) y)))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (H.hρ_nonneg x hx.le),
        abs_of_nonneg (gaussKernel_nonneg hA _ _), mul_comm]
      exact mul_le_mul_of_nonneg_right (gaussKernel_le hA _ _) (H.hρ_nonneg x hx.le)
    · exact H.hρ_int.aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (μ :=
          volume.restrict (Ioi 0)) (by unfold gaussDy gaussKernel; fun_prop : Continuous (fun x =>
            gaussDy A (x + s) y)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (H.hρ_nonneg x hx.le), mul_comm]
      exact mul_le_mul_of_nonneg_right (gaussDy_abs_le hA _ _) (H.hρ_nonneg x hx.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _ z _
      exact (hasDerivAt_gaussKernel_y hA (x + s) z).const_mul (ρ x)
  -- 2. ∂_{yy} p0
  have h2 : HasDerivAt (fun z => ∫ x in Ioi (0 : ℝ), ρ x * gaussDy A (x + s) z)
      (∫ x in Ioi (0 : ℝ), ρ x * gaussDyy A (x + s) y) y := by
    have hbd : IntegrableOn
        (fun x => (3 / (A * Real.sqrt (2 * Real.pi * A))) * ρ x) (Ioi 0) :=
      H.hρ_int.const_mul _
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun z x => ρ x * gaussDyy A (x + s) z)
      (Metric.ball_mem_nhds y one_pos) ?_ ?_ ?_ ?_ hbd ?_).2
    · exact Eventually.of_forall fun z =>
        H.hρ_int.aestronglyMeasurable.mul
          (Continuous.aestronglyMeasurable (μ :=
            volume.restrict (Ioi 0)) (by unfold gaussDy gaussKernel; fun_prop : Continuous (fun x =>
              gaussDy A (x + s) z)))
    · refine (H.hρ_int.const_mul (1 / (A * Real.sqrt (2 * Real.pi)))).mono'
        (H.hρ_int.aestronglyMeasurable.mul
          (Continuous.aestronglyMeasurable (μ :=
            volume.restrict (Ioi 0)) (by unfold gaussDy gaussKernel; fun_prop : Continuous (fun x =>
              gaussDy A (x + s) y)))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (H.hρ_nonneg x hx.le), mul_comm]
      exact mul_le_mul_of_nonneg_right (gaussDy_abs_le hA _ _) (H.hρ_nonneg x hx.le)
    · exact H.hρ_int.aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (μ :=
          volume.restrict (Ioi 0)) (by unfold gaussDyy gaussKernel; fun_prop : Continuous (fun x =>
            gaussDyy A (x + s) y)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (H.hρ_nonneg x hx.le), mul_comm]
      exact mul_le_mul_of_nonneg_right (gaussDyy_abs_le hA _ _) (H.hρ_nonneg x hx.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _ z _
      exact (hasDerivAt_gaussDy_y hA (x + s) z).const_mul (ρ x)
  -- 3. ∂_s p0
  have h3 : HasDerivAt (fun r => p0 ρ m r y)
      (∫ x in Ioi (0 : ℝ), ρ x * gaussDs A (diffCoeff m s) (x + s) y) s := by
    have hfn3 : (fun r => p0 ρ m r y) = fun r =>
        ∫ x in Ioi (0 : ℝ), ρ x *
          gaussKernel (OMA.S_mo_413848.intDiffusivity m 0 r) (x + r) y :=
      funext fun r => hp0_eq r y
    rw [hfn3]
    set Alo := OMA.S_mo_413848.intDiffusivity m 0 (s / 2)
    have hAlo : 0 < Alo := intDiffusivity_pos H le_rfl (half_pos hs)
    obtain ⟨c0, C0, hc0, hle, hcd⟩ := diffCoeff_bounds H (show (0 : ℝ) ≤ 2 * s by linarith)
    set Cs := (C0 / 2) * (3 / (Alo * Real.sqrt (2 * Real.pi * Alo))) +
        1 / (Alo * Real.sqrt (2 * Real.pi))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun r x => ρ x *
        gaussDs (OMA.S_mo_413848.intDiffusivity m 0 r) (diffCoeff m r) (x + r) y)
      (Ioo_mem_nhds (half_lt_self hs) (show s < 2 * s by linarith))
      ?_ ?_ ?_ ?_ (H.hρ_int.const_mul Cs) ?_).2
    · filter_upwards [Ioo_mem_nhds (half_lt_self hs) (show s < 2 * s by linarith)] with r _
      exact H.hρ_int.aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (μ :=
          volume.restrict (Ioi 0)) (by unfold gaussKernel; fun_prop : Continuous (fun x =>
            gaussKernel (OMA.S_mo_413848.intDiffusivity m 0 r) (x + r) y)))
    · refine (H.hρ_int.const_mul (1 / Real.sqrt (2 * Real.pi * A))).mono'
        (H.hρ_int.aestronglyMeasurable.mul
          (Continuous.aestronglyMeasurable (μ :=
            volume.restrict (Ioi 0)) (by unfold gaussKernel; fun_prop : Continuous (fun x =>
              gaussKernel A (x + s) y)))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (H.hρ_nonneg x hx.le),
        abs_of_nonneg (gaussKernel_nonneg hA _ _), mul_comm]
      exact mul_le_mul_of_nonneg_right (gaussKernel_le hA _ _) (H.hρ_nonneg x hx.le)
    · exact H.hρ_int.aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (μ := volume.restrict (Ioi 0))
          (show Continuous (fun x => gaussDs A (diffCoeff m s) (x + s) y) from by
            unfold gaussDs gaussDyy gaussDy gaussKernel; fun_prop))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx r hr
      set Ar := OMA.S_mo_413848.intDiffusivity m 0 r
      have hAlo_le : Alo ≤ Ar := intDiffusivity_mono H le_rfl le_rfl (half_pos hs).le hr.1.le
      have hAr : 0 < Ar := hAlo.trans_le hAlo_le
      have har0 : 0 ≤ diffCoeff m r := (diffCoeff_pos H (by linarith [hr.1])).le
      have harC : diffCoeff m r ≤ C0 := (hcd r ⟨by linarith [hr.1], hr.2.le⟩).2
      have hds_le : |gaussDs Ar (diffCoeff m r) (x + r) y| ≤ Cs := by
        unfold gaussDs
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (by positivity)]
          refine mul_le_mul (by linarith) ((gaussDyy_abs_le hAr _ _).trans ?_)
            (abs_nonneg _) (by linarith [hc0, hle])
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          exact mul_le_mul hAlo_le (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hAlo_le
            (by positivity)))
            (by positivity) hAr.le
        · refine (gaussDy_abs_le hAr _ _).trans ?_
          refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
          exact mul_le_mul_of_nonneg_right hAlo_le (by positivity)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (H.hρ_nonneg x hx.le), mul_comm]
      exact mul_le_mul_of_nonneg_right hds_le (H.hρ_nonneg x hx.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _ r hr
      have hr0 : 0 < r := lt_trans (half_pos hs) hr.1
      have hmu : HasDerivAt (fun u => x + u) 1 r := by
        simpa using (hasDerivAt_id r).const_add x
      exact (hasDerivAt_gaussKernel_s y (intDiffusivity_pos H le_rfl hr0)
        (hasDerivAt_intDiffusivity_right H le_rfl hr0) hmu).const_mul (ρ x)
  exact ⟨h1, h2, h3⟩

/-- Pointwise bound on `g, ∂_y g, ∂_{yy} g, ∂_s g` for `qTerm` whenever `|y| ≥ 2 d > 0`. -/
private lemma qKernel_uniform_bound {ρ m : ℝ → ℝ} (H : Hyp ρ m)
    {S d : ℝ} (hS : 0 < S) (hd : 0 < d) :
    ∃ B : ℝ, 0 < B ∧
      ∀ s ∈ Ioc (0 : ℝ) S, ∀ y : ℝ, 2 * d ≤ |y| → ∀ t ∈ Ioo (0 : ℝ) s,
        let A := OMA.S_mo_413848.intDiffusivity m t s
        gaussKernel A (s - t) y ≤ B ∧
          |gaussDy A (s - t) y| ≤ B ∧
          |gaussDyy A (s - t) y| ≤ B ∧
          |gaussDs A (diffCoeff m s) (s - t) y| ≤ B := by
  obtain ⟨c0, C0, hc0, hle, hcd⟩ := diffCoeff_bounds H hS.le
  have hC0 : 0 < C0 := lt_of_lt_of_le hc0 hle
  set Amax := C0 * S
  have hAmax : 0 < Amax := mul_pos hC0 hS
  set Alo := c0 * d
  have hAlo : 0 < Alo := mul_pos hc0 hd
  set B1 := offdiagConst d Amax C0 * (1 + Real.sqrt Amax)
  set B2 := 1 / Real.sqrt (2 * Real.pi * Alo) + 1 / (Alo * Real.sqrt (2 * Real.pi)) +
      (1 + C0) * (3 / (Alo * Real.sqrt (2 * Real.pi * Alo)))
  refine ⟨B1 + B2, by
    have := offdiagConst_pos d Amax C0 hC0.le hAmax.le
    positivity, fun s hs y hy t ht => ?_⟩
  have hB1 : 0 < B1 := mul_pos (offdiagConst_pos d Amax C0 hC0.le hAmax.le) (by positivity)
  have hB2 : 0 < B2 := by positivity
  set A := OMA.S_mo_413848.intDiffusivity m t s
  have hAb := intDiffusivity_bounds H ht.2.le
    (fun u hu => hcd u ⟨ht.1.le.trans hu.1, hu.2.trans hs.2⟩) ht.1.le
  have hA : 0 < A := lt_of_lt_of_le (mul_pos hc0 (sub_pos.mpr ht.2)) hAb.1
  have hAm : A ≤ Amax := hAb.2.trans (by nlinarith [ht.1, hs.2])
  have has0 : 0 ≤ diffCoeff m s := (diffCoeff_pos H hs.1.le).le
  have hasC : diffCoeff m s ≤ C0 := (hcd s ⟨hs.1.le, hs.2⟩).2
  by_cases hst : s - t ≤ d
  · have hw : d ≤ |y - (s - t)| := by
      have htri : |y| ≤ |y - (s - t)| + |s - t| := by
        simpa using abs_add_le (y - (s - t)) (s - t)
      rw [abs_of_pos (sub_pos.mpr ht.2)] at htri; linarith
    obtain ⟨_, hg, hdy, hdyy, hds⟩ := gauss_offdiag_bounds hA hAm has0 hasC hd hw
    have hexp : Real.exp (-((y - (s - t)) ^ 2) / (4 * Amax)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hco : 0 < offdiagConst d Amax C0 := offdiagConst_pos d Amax C0 hC0.le hAmax.le
    have hsAm : Real.sqrt A ≤ Real.sqrt Amax := Real.sqrt_le_sqrt hAm
    have hcap1 : offdiagConst d Amax C0 * Real.exp (-((y - (s - t)) ^ 2) / (4 * Amax)) ≤
        B1 + B2 := by
      have : offdiagConst d Amax C0 * Real.exp (-((y - (s - t)) ^ 2) / (4 * Amax)) ≤
          offdiagConst d Amax C0 := mul_le_of_le_one_right hco.le hexp
      have : offdiagConst d Amax C0 ≤ B1 := by
        dsimp only [B1]; nlinarith [Real.sqrt_nonneg Amax]
      linarith
    have hcap2 : offdiagConst d Amax C0 * Real.sqrt A *
        Real.exp (-((y - (s - t)) ^ 2) / (4 * Amax)) ≤ B1 + B2 := by
      have h1 : offdiagConst d Amax C0 * Real.sqrt A *
          Real.exp (-((y - (s - t)) ^ 2) / (4 * Amax)) ≤
          offdiagConst d Amax C0 * Real.sqrt Amax :=
        (mul_le_of_le_one_right (by positivity) hexp).trans
          (mul_le_mul_of_nonneg_left hsAm hco.le)
      have h2 : offdiagConst d Amax C0 * Real.sqrt Amax ≤ B1 := by
        dsimp only [B1]; nlinarith
      linarith
    exact ⟨hg.trans hcap1, hdy.trans hcap2, hdyy.trans hcap2, hds.trans hcap2⟩
  · push Not at hst
    have hAlo_le : Alo ≤ A := (mul_le_mul_of_nonneg_left hst.le hc0.le).trans hAb.1
    have hg : gaussKernel A (s - t) y ≤ 1 / Real.sqrt (2 * Real.pi * Alo) :=
      (gaussKernel_le hA _ _).trans (one_div_le_one_div_of_le (by positivity)
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hAlo_le (by positivity))))
    have hdy : |gaussDy A (s - t) y| ≤ 1 / (Alo * Real.sqrt (2 * Real.pi)) :=
      (gaussDy_abs_le hA _ _).trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_right hAlo_le (by positivity)))
    have hdyy : |gaussDyy A (s - t) y| ≤ 3 / (Alo * Real.sqrt (2 * Real.pi * Alo)) :=
      (gaussDyy_abs_le hA _ _).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul hAlo_le (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hAlo_le (by positivity)))
          (by positivity) hA.le))
    have hds : |gaussDs A (diffCoeff m s) (s - t) y| ≤
        (C0 / 2) * (3 / (Alo * Real.sqrt (2 * Real.pi * Alo))) +
          1 / (Alo * Real.sqrt (2 * Real.pi)) := by
      unfold gaussDs
      refine (abs_sub _ _).trans (add_le_add ?_ hdy)
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hdyy (by positivity))
    have hpos1 : 0 ≤ 1 / Real.sqrt (2 * Real.pi * Alo) := by positivity
    have hpos2 : 0 ≤ 1 / (Alo * Real.sqrt (2 * Real.pi)) := by positivity
    have hpos3 : 0 ≤ 3 / (Alo * Real.sqrt (2 * Real.pi * Alo)) := by positivity
    have h1b : 1 / Real.sqrt (2 * Real.pi * Alo) ≤ B2 := by dsimp only [B2]; nlinarith
    have h2b : 1 / (Alo * Real.sqrt (2 * Real.pi)) ≤ B2 := by dsimp only [B2]; nlinarith
    have h3b : 3 / (Alo * Real.sqrt (2 * Real.pi * Alo)) ≤ B2 := by dsimp only [B2]; nlinarith
    have h4b : (C0 / 2) * (3 / (Alo * Real.sqrt (2 * Real.pi * Alo))) +
        1 / (Alo * Real.sqrt (2 * Real.pi)) ≤ B2 := by dsimp only [B2]; nlinarith
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma q_derivs {ρ m : ℝ → ℝ} (H : Hyp ρ m) {s y : ℝ} (hs : 0 < s) (hy : y ≠ 0) :
    HasDerivAt (qTerm m s)
      (∫ t in Ioo (0 : ℝ) s, deriv m t *
        gaussDy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) y) y ∧
    HasDerivAt (fun z => ∫ t in Ioo (0 : ℝ) s, deriv m t *
        gaussDy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) z)
      (∫ t in Ioo (0 : ℝ) s, deriv m t *
        gaussDyy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) y) y ∧
    HasDerivAt (fun r => qTerm m r y)
      (∫ t in Ioo (0 : ℝ) s, deriv m t *
        gaussDs (OMA.S_mo_413848.intDiffusivity m t s) (diffCoeff m s) (s - t) y) s := by
  set d := |y| / 4
  have hd : 0 < d := by positivity
  have hS : 0 < 2 * s := by positivity
  obtain ⟨B, hB, hBb⟩ := qKernel_uniform_bound H hS hd
  obtain ⟨K, hK, hKb⟩ := deriv_m_bound H hS.le
  have hq_eq : ∀ r z, qTerm m r z =
      ∫ t in Ioo (0 : ℝ) r, deriv m t *
        gaussKernel (OMA.S_mo_413848.intDiffusivity m t r) (r - t) z := fun r z => by
    dsimp only [qTerm]; simp_rw [heatDriftKernel_eq, zero_add]
  have hs_mem : s ∈ Ioc (0 : ℝ) (2 * s) := ⟨hs, by linarith⟩
  have hball_y : ∀ z ∈ Metric.ball y (2 * d), 2 * d ≤ |z| := fun z hz => by
    rw [Metric.mem_ball, Real.dist_eq] at hz
    have htri : |y| ≤ |z| + |z - y| := by
      have h1 : |z + (y - z)| ≤ |z| + |y - z| := abs_add_le z (y - z)
      rw [add_sub_cancel, abs_sub_comm] at h1; exact h1
    dsimp only [d] at hz ⊢; linarith
  have hcA : ContinuousOn (fun t : ℝ => OMA.S_mo_413848.intDiffusivity m t s) (Ioo 0 s) :=
    fun t ht => (hasDerivAt_intDiffusivity_left H ht.1 ht.2).continuousAt.continuousWithinAt
  have hAp : ∀ t ∈ Ioo (0 : ℝ) s, 0 < OMA.S_mo_413848.intDiffusivity m t s :=
    fun t ht => intDiffusivity_pos H ht.1.le ht.2
  have hmeas_g : ∀ z : ℝ, AEStronglyMeasurable
      (fun t => deriv m t * gaussKernel (OMA.S_mo_413848.intDiffusivity m t s) (s - t) z)
      (volume.restrict (Ioo 0 s)) := fun z => by
    refine ContinuousOn.aestronglyMeasurable
      (ContinuousOn.mul ((continuousOn_deriv_m H).mono Ioo_subset_Ioi_self) ?_)
      measurableSet_Ioo
    unfold gaussKernel
    refine (continuousOn_const.div
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hcA))
      (fun t ht => (Real.sqrt_pos.mpr (mul_pos (by positivity) (hAp t ht))).ne')).mul ?_
    refine Real.continuous_exp.comp_continuousOn (ContinuousOn.div ?_
      (continuousOn_const.mul hcA) (fun t ht => by linarith [hAp t ht]))
    exact ((continuousOn_const.sub (continuousOn_const.sub continuousOn_id)).pow 2).neg
  have hmeas_dy : ∀ z : ℝ, AEStronglyMeasurable
      (fun t => deriv m t * gaussDy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) z)
      (volume.restrict (Ioo 0 s)) := fun z => by
    have h1 : AEStronglyMeasurable
        (fun t => -((z - (s - t)) / OMA.S_mo_413848.intDiffusivity m t s))
        (volume.restrict (Ioo 0 s)) :=
      (((continuousOn_const.sub (continuousOn_const.sub continuousOn_id)).div hcA
        (fun t ht => (hAp t ht).ne')).neg).aestronglyMeasurable measurableSet_Ioo
    exact ((hmeas_g z).mul h1).congr (Eventually.of_forall fun t => by
      dsimp only [gaussDy, Pi.mul_apply]; ring)
  have hmeas_dyy : ∀ z : ℝ, AEStronglyMeasurable
      (fun t => deriv m t * gaussDyy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) z)
      (volume.restrict (Ioo 0 s)) := fun z => by
    have h1 : AEStronglyMeasurable
        (fun t => (z - (s - t)) ^ 2 / (OMA.S_mo_413848.intDiffusivity m t s) ^ 2 -
          1 / OMA.S_mo_413848.intDiffusivity m t s)
        (volume.restrict (Ioo 0 s)) :=
      ((((continuousOn_const.sub (continuousOn_const.sub continuousOn_id)).pow 2).div
        (hcA.pow 2) (fun t ht => (pow_pos (hAp t ht) 2).ne')).sub
        (continuousOn_const.div hcA (fun t ht => (hAp t ht).ne'))).aestronglyMeasurable
        measurableSet_Ioo
    exact ((hmeas_g z).mul h1).congr (Eventually.of_forall fun t => by
      dsimp only [gaussDyy, Pi.mul_apply]; ring)
  have hconst_i : IntegrableOn (fun _ : ℝ => K * B) (Ioo (0 : ℝ) s) := integrableOn_const (hs :=
    measure_Ioo_lt_top.ne)
  have hy2d : 2 * d ≤ |y| := by dsimp only [d]; linarith [abs_pos.mpr hy]
  -- 1. ∂_y q
  have h1 : HasDerivAt (qTerm m s)
      (∫ t in Ioo (0 : ℝ) s, deriv m t *
        gaussDy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) y) y := by
    have hfnq : qTerm m s = fun z => ∫ t in Ioo (0 : ℝ) s, deriv m t *
        gaussKernel (OMA.S_mo_413848.intDiffusivity m t s) (s - t) z := funext (hq_eq s)
    rw [hfnq]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun z t => deriv m t *
        gaussDy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) z)
      (Metric.ball_mem_nhds y (by positivity : 0 < 2 * d))
      (Eventually.of_forall hmeas_g) ?_ (hmeas_dy y) ?_ hconst_i ?_).2
    · refine hconst_i.mono' (hmeas_g y) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussKernel_nonneg (hAp t ht) _ _)]
      exact mul_le_mul (hKb t ⟨ht.1, by linarith [ht.2]⟩)
        (hBb s hs_mem y hy2d t ht).1 (gaussKernel_nonneg (hAp t ht) _ _) hK.le
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht z hz
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hKb t ⟨ht.1, by linarith [ht.2]⟩)
        (hBb s hs_mem z (hball_y z hz) t ht).2.1 (abs_nonneg _) hK.le
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht z _
      exact (hasDerivAt_gaussKernel_y (hAp t ht) (s - t) z).const_mul (deriv m t)
  -- 2. ∂_{yy} q
  have h2 : HasDerivAt (fun z => ∫ t in Ioo (0 : ℝ) s, deriv m t *
        gaussDy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) z)
      (∫ t in Ioo (0 : ℝ) s, deriv m t *
        gaussDyy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) y) y := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun z t => deriv m t *
        gaussDyy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) z)
      (Metric.ball_mem_nhds y (by positivity : 0 < 2 * d))
      (Eventually.of_forall hmeas_dy) ?_ (hmeas_dyy y) ?_ hconst_i ?_).2
    · refine hconst_i.mono' (hmeas_dy y) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hKb t ⟨ht.1, by linarith [ht.2]⟩)
        (hBb s hs_mem y hy2d t ht).2.1 (abs_nonneg _) hK.le
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht z hz
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hKb t ⟨ht.1, by linarith [ht.2]⟩)
        (hBb s hs_mem z (hball_y z hz) t ht).2.2.1 (abs_nonneg _) hK.le
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht z _
      exact (hasDerivAt_gaussDy_y (hAp t ht) (s - t) z).const_mul (deriv m t)
  -- 3. ∂_s q: extend kernel by 0 for t ≥ r and differentiate on Ioo 0 (2 * s)!
  have h3 : HasDerivAt (fun r => qTerm m r y)
      (∫ t in Ioo (0 : ℝ) s, deriv m t *
        gaussDs (OMA.S_mo_413848.intDiffusivity m t s) (diffCoeff m s) (s - t) y) s := by
    let G : ℝ → ℝ → ℝ := fun r t =>
      if t < r then
        deriv m t * gaussKernel (OMA.S_mo_413848.intDiffusivity m t r) (r - t) y
      else 0
    let G' : ℝ → ℝ → ℝ := fun r t =>
      if t < r then
        deriv m t *
          gaussDs (OMA.S_mo_413848.intDiffusivity m t r) (diffCoeff m r) (r - t) y
      else 0
    have hG_int : ∀ r ∈ Ioo (s / 2) (2 * s),
        qTerm m r y = ∫ t in Ioo (0 : ℝ) (2 * s), G r t := fun r hr => by
      rw [hq_eq r y, ← integral_indicator measurableSet_Ioo,
        ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Ioo (0 : ℝ) r
      · have ht2 : t ∈ Ioo (0 : ℝ) (2 * s) := ⟨ht.1, ht.2.trans hr.2⟩
        simp [G, ht, ht.2, ht2]
      · by_cases ht2 : t ∈ Ioo (0 : ℝ) (2 * s)
        · have hnr : ¬ t < r := fun h => ht ⟨ht2.1, h⟩
          simp [G, ht, ht2, hnr]
        · simp [ht, ht2]
    have hG'_int : (∫ t in Ioo (0 : ℝ) (2 * s), G' s t) =
        ∫ t in Ioo (0 : ℝ) s, deriv m t *
          gaussDs (OMA.S_mo_413848.intDiffusivity m t s) (diffCoeff m s) (s - t) y := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Ioo (0 : ℝ) s
      · have ht2 : t ∈ Ioo (0 : ℝ) (2 * s) := ⟨ht.1, by linarith [ht.2]⟩
        simp [G', ht, ht.2, ht2]
      · by_cases ht2 : t ∈ Ioo (0 : ℝ) (2 * s)
        · have hnr : ¬ t < s := fun h => ht ⟨ht2.1, h⟩
          simp [G', ht, ht2, hnr]
        · simp [ht, ht2]
    have hconst2 : IntegrableOn (fun _ : ℝ => K * B) (Ioo (0 : ℝ) (2 * s)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hmeasG : ∀ r ∈ Ioo (s / 2) (2 * s),
        AEStronglyMeasurable (G r) (volume.restrict (Ioo (0 : ℝ) (2 * s))) := fun r hr => by
      have hr0 : 0 < r := lt_trans (half_pos hs) hr.1
      have hcAr : ContinuousOn (fun t : ℝ => OMA.S_mo_413848.intDiffusivity m t r)
          (Ioo 0 r) := fun t ht =>
        (hasDerivAt_intDiffusivity_left H ht.1 ht.2).continuousAt.continuousWithinAt
      have hApr : ∀ t ∈ Ioo (0 : ℝ) r, 0 < OMA.S_mo_413848.intDiffusivity m t r :=
        fun t ht => intDiffusivity_pos H ht.1.le ht.2
      have hcr : ContinuousOn
          (fun t => deriv m t *
            gaussKernel (OMA.S_mo_413848.intDiffusivity m t r) (r - t) y) (Ioo 0 r) := by
        refine ((continuousOn_deriv_m H).mono Ioo_subset_Ioi_self).mul ?_
        unfold gaussKernel
        refine (continuousOn_const.div
          (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hcAr))
          (fun t ht => (Real.sqrt_pos.mpr (mul_pos (by positivity) (hApr t ht))).ne')).mul ?_
        refine Real.continuous_exp.comp_continuousOn (ContinuousOn.div ?_
          (continuousOn_const.mul hcAr) (fun t ht => by linarith [hApr t ht]))
        exact ((continuousOn_const.sub (continuousOn_const.sub continuousOn_id)).pow 2).neg
      have hm1 : AEStronglyMeasurable
          ((Ioo (0 : ℝ) r).indicator fun t => deriv m t *
            gaussKernel (OMA.S_mo_413848.intDiffusivity m t r) (r - t) y) volume :=
        (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
          (hcr.aestronglyMeasurable measurableSet_Ioo)
      refine hm1.restrict.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      by_cases htr : t < r
      · simp [G, htr, ht.1]
      · simp [G, htr]
    have hmeasG' : AEStronglyMeasurable (G' s) (volume.restrict (Ioo (0 : ℝ) (2 * s))) := by
      have hm_ds : AEStronglyMeasurable
          (fun t => deriv m t *
            gaussDs (OMA.S_mo_413848.intDiffusivity m t s) (diffCoeff m s) (s - t) y)
          (volume.restrict (Ioo (0 : ℝ) s)) := by
        refine (((hmeas_dyy y).const_mul (diffCoeff m s / 2)).sub (hmeas_dy y)).congr
          (Eventually.of_forall fun t => by dsimp only [gaussDs, Pi.sub_apply]; ring)
      refine ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hm_ds).restrict.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      by_cases hts : t < s
      · simp [G', hts, ht.1]
      · simp [G', hts]
    have hnhds : Ioo (s / 2) (2 * s) ∈ 𝓝 s :=
      Ioo_mem_nhds (half_lt_self hs) (by linarith)
    obtain ⟨c0, C0, hc0, hle, hcd⟩ := diffCoeff_bounds H hS.le
    have hC0 : 0 < C0 := lt_of_lt_of_le hc0 hle
    have hmain : HasDerivAt (fun r => ∫ t in Ioo (0 : ℝ) (2 * s), G r t)
        (∫ t in Ioo (0 : ℝ) (2 * s), G' s t) s := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds
        (by filter_upwards [hnhds] with r hr; exact hmeasG r hr)
        ?_ hmeasG' ?_ hconst2 ?_).2
      · refine hconst2.mono' (hmeasG s ⟨half_lt_self hs, by linarith⟩) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        dsimp only [G]
        split_ifs with hts
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussKernel_nonneg (hAp t ⟨ht.1, hts⟩) _ _)]
          exact mul_le_mul (hKb t ht) (hBb s hs_mem y hy2d t ⟨ht.1, hts⟩).1
            (gaussKernel_nonneg (hAp t ⟨ht.1, hts⟩) _ _) hK.le
        · simp [mul_nonneg hK.le hB.le]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht r hr
        dsimp only [G']
        split_ifs with htr
        · have hr_mem : r ∈ Ioc (0 : ℝ) (2 * s) :=
            ⟨lt_trans (half_pos hs) hr.1, hr.2.le⟩
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hKb t ht) (hBb r hr_mem y hy2d t ⟨ht.1, htr⟩).2.2.2
            (abs_nonneg _) hK.le
        · simp [mul_nonneg hK.le hB.le]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht r hr
        rcases lt_trichotomy t r with htr | rfl | hrt
        · dsimp only [G']
          rw [if_pos htr]
          have hr0 : 0 < r := lt_trans (half_pos hs) hr.1
          have hmu : HasDerivAt (fun u => u - t) 1 r := by
            simpa using (hasDerivAt_id r).sub_const t
          have hd0 := (hasDerivAt_gaussKernel_s y (intDiffusivity_pos H ht.1.le htr)
            (hasDerivAt_intDiffusivity_right H ht.1.le htr) hmu).const_mul (deriv m t)
          refine hd0.congr_of_eventuallyEq ?_
          filter_upwards [Ioi_mem_nhds htr] with u hu
          exact if_pos hu
        · -- Critical diagonal `r = t`: `|G u t| = O((u - t)^{3/2})` so `HasDerivAt _ 0 t`!
          dsimp only [G']
          rw [if_neg (lt_irrefl t), hasDerivAt_iff_isLittleO_nhds_zero]
          have hGt : G t t = 0 := if_neg (lt_irrefl t)
          simp only [hGt, sub_zero]
          rw [Asymptotics.isLittleO_iff]
          intro ε hε
          set Cdiag := K * (18 * (8 / d ^ 2) ^ 2 * C0 * Real.sqrt C0)
          have hCd : 0 < Cdiag := by positivity
          set δ := min (min d (2 * s - t)) ((ε / Cdiag) ^ 2)
          have hδ : 0 < δ := lt_min (lt_min hd (sub_pos.mpr ht.2)) (by positivity)
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
          by_cases hpos : 0 < h
          · have hlt : t < t + h := by linarith
            have hh_abs : |h| = h := abs_of_pos hpos
            rw [hh_abs] at hh
            have hhd : h < d := lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_left _ _))
            have hhs : t + h < 2 * s := by
              have := lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_right _ _))
              linarith
            have hhe : Real.sqrt h ≤ ε / Cdiag := by
              have := (lt_of_lt_of_le hh (min_le_right _ _)).le
              exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq (by positivity))
            have hw : d ≤ |y - (t + h - t)| := by
              have htri : |y| ≤ |y - h| + |h| := by simpa using abs_add_le (y - h) h
              rw [hh_abs] at htri; rw [add_sub_cancel_left]; linarith
            set A := OMA.S_mo_413848.intDiffusivity m t (t + h)
            have hAb := intDiffusivity_bounds H hlt.le
              (fun u hu => hcd u ⟨ht.1.le.trans hu.1, hu.2.trans hhs.le⟩) ht.1.le
            rw [add_sub_cancel_left] at hAb
            have hA : 0 < A := lt_of_lt_of_le (mul_pos hc0 hpos) hAb.1
            have hAm : A ≤ C0 * (2 * s) := hAb.2.trans (by nlinarith [ht.1, hhs])
            have hg1 := (gauss_offdiag_bounds hA hAm zero_le_one le_rfl hd hw).1
            have hexp : Real.exp (-((y - (t + h - t)) ^ 2) / (4 * (C0 * (2 * s)))) ≤ 1 :=
              Real.exp_le_one_iff.mpr
                (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
            have hgk : gaussKernel A (t + h - t) y ≤
                18 * (8 / d ^ 2) ^ 2 * C0 * Real.sqrt C0 * (h * Real.sqrt h) := by
              refine (hg1.trans (mul_le_of_le_one_right (by positivity) hexp)).trans ?_
              have hsA : Real.sqrt A ≤ Real.sqrt C0 * Real.sqrt h :=
                (Real.sqrt_le_sqrt hAb.2).trans_eq (Real.sqrt_mul hC0.le h)
              calc 18 * (8 / d ^ 2) ^ 2 * A * Real.sqrt A
                  ≤ 18 * (8 / d ^ 2) ^ 2 * (C0 * h) * (Real.sqrt C0 * Real.sqrt h) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hAb.2 (by positivity))
                      hsA (Real.sqrt_nonneg _) (by positivity)
                _ = 18 * (8 / d ^ 2) ^ 2 * C0 * Real.sqrt C0 * (h * Real.sqrt h) := by ring
            dsimp only [G]
            simp only [if_pos hlt, smul_zero, sub_zero]
            rw [Real.norm_eq_abs, Real.norm_eq_abs, hh_abs, abs_mul,
              abs_of_nonneg (gaussKernel_nonneg hA _ _)]
            calc |deriv m t| * gaussKernel A (t + h - t) y
                ≤ K * (18 * (8 / d ^ 2) ^ 2 * C0 * Real.sqrt C0 * (h * Real.sqrt h)) :=
                  mul_le_mul (hKb t ht) hgk (gaussKernel_nonneg hA _ _) hK.le
              _ = (Cdiag * Real.sqrt h) * h := by dsimp only [Cdiag]; ring
              _ ≤ ε * h := mul_le_mul_of_nonneg_right
                  ((mul_le_mul_of_nonneg_left hhe hCd.le).trans_eq
                    (mul_div_cancel₀ ε hCd.ne')) hpos.le
          · have hnl : ¬ t < t + h := by linarith
            dsimp only [G]; simp only [if_neg hnl, smul_zero, sub_zero, norm_zero]
            exact mul_nonneg hε.le (norm_nonneg h)
        · dsimp only [G']
          rw [if_neg (not_lt.mpr hrt.le)]
          exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq (by
            filter_upwards [Iio_mem_nhds hrt] with u hu
            exact if_neg (not_lt.mpr hu.le))
    rw [hG'_int] at hmain
    exact hmain.congr_of_eventuallyEq (by
      filter_upwards [hnhds] with r hr; exact hG_int r hr)
  exact ⟨h1, h2, h3⟩

/-- Full interior PDE for all `s > 0` and all `y ≠ 0` (both `y > 0` and `y < 0`). -/
private lemma p_interior_pde {ρ m : ℝ → ℝ} (H : Hyp ρ m) {s y : ℝ}
    (hs : 0 < s) (hy : y ≠ 0) :
    let p := OMA.S_mo_413848.candidateDensity ρ m
    DifferentiableAt ℝ (fun r => p r y) s ∧
      DifferentiableAt ℝ (p s) y ∧
      DifferentiableAt ℝ (deriv (p s)) y ∧
      deriv (fun r => p r y) s =
        (diffCoeff m s / 2) * deriv (deriv (p s)) y - deriv (p s) y ∧
      deriv (p s) y =
        (∫ x in Ioi (0 : ℝ), ρ x *
          gaussDy (OMA.S_mo_413848.intDiffusivity m 0 s) (x + s) y) +
        (∫ t in Ioo (0 : ℝ) s, deriv m t *
          gaussDy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) y) ∧
      deriv (deriv (p s)) y =
        (∫ x in Ioi (0 : ℝ), ρ x *
          gaussDyy (OMA.S_mo_413848.intDiffusivity m 0 s) (x + s) y) +
        (∫ t in Ioo (0 : ℝ) s, deriv m t *
          gaussDyy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) y) := by
  intro p
  obtain ⟨hp0y, hp0yy, hp0s⟩ := p0_derivs H hs y
  obtain ⟨hqy, hqyy, hqs⟩ := q_derivs H hs hy
  set dy0 := fun z => ∫ x in Ioi (0 : ℝ), ρ x *
    gaussDy (OMA.S_mo_413848.intDiffusivity m 0 s) (x + s) z
  set dy1 := fun z => ∫ t in Ioo (0 : ℝ) s, deriv m t *
    gaussDy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) z
  have hps_eq : p s = fun z => p0 ρ m s z + qTerm m s z := funext (p_eq_add ρ m hs)
  have hpy : HasDerivAt (p s) (dy0 y + dy1 y) y := by
    rw [hps_eq]; exact hp0y.add hqy
  have hpy_loc : ∀ᶠ z in 𝓝 y, deriv (p s) z = dy0 z + dy1 z := by
    filter_upwards [eventually_ne_nhds hy] with z hz
    have h : HasDerivAt (p s) (dy0 z + dy1 z) z := by
      rw [hps_eq]; exact (p0_derivs H hs z).1.add (q_derivs H hs hz).1
    exact h.deriv
  have hpyy : HasDerivAt (deriv (p s))
      ((∫ x in Ioi (0 : ℝ), ρ x *
          gaussDyy (OMA.S_mo_413848.intDiffusivity m 0 s) (x + s) y) +
        (∫ t in Ioo (0 : ℝ) s, deriv m t *
          gaussDyy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) y)) y :=
    (hp0yy.add hqyy).congr_of_eventuallyEq hpy_loc
  have hps : HasDerivAt (fun r => p r y)
      ((∫ x in Ioi (0 : ℝ), ρ x *
          gaussDs (OMA.S_mo_413848.intDiffusivity m 0 s) (diffCoeff m s) (x + s) y) +
        (∫ t in Ioo (0 : ℝ) s, deriv m t *
          gaussDs (OMA.S_mo_413848.intDiffusivity m t s) (diffCoeff m s) (s - t) y)) s :=
    (hp0s.add hqs).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hs] with r hr; exact p_eq_add ρ m hr y)
  -- Check linear combination of integrals for gaussDs = (a/2) gaussDyy - gaussDy
  set A0 := OMA.S_mo_413848.intDiffusivity m 0 s
  have hA0 : 0 < A0 := intDiffusivity_pos H le_rfl hs
  have hi0_dy : IntegrableOn (fun x => ρ x * gaussDy A0 (x + s) y) (Ioi 0) := by
    refine (H.hρ_int.const_mul (1 / (A0 * Real.sqrt (2 * Real.pi)))).mono'
      (H.hρ_int.aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (μ :=
          volume.restrict (Ioi 0)) (by unfold gaussDy gaussKernel; fun_prop : Continuous (fun x =>
            gaussDy A0 (x + s) y)))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (H.hρ_nonneg x hx.le), mul_comm]
    exact mul_le_mul_of_nonneg_right (gaussDy_abs_le hA0 _ _) (H.hρ_nonneg x hx.le)
  have hi0_dyy : IntegrableOn (fun x => ρ x * gaussDyy A0 (x + s) y) (Ioi 0) := by
    refine (H.hρ_int.const_mul (3 / (A0 * Real.sqrt (2 * Real.pi * A0)))).mono'
      (H.hρ_int.aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (μ :=
          volume.restrict (Ioi 0)) (by unfold gaussDyy gaussKernel; fun_prop : Continuous (fun x =>
            gaussDyy A0 (x + s) y)))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (H.hρ_nonneg x hx.le), mul_comm]
    exact mul_le_mul_of_nonneg_right (gaussDyy_abs_le hA0 _ _) (H.hρ_nonneg x hx.le)
  have h0_lin : (∫ x in Ioi (0 : ℝ), ρ x * gaussDs A0 (diffCoeff m s) (x + s) y) =
      (diffCoeff m s / 2) * (∫ x in Ioi (0 : ℝ), ρ x * gaussDyy A0 (x + s) y) -
        (∫ x in Ioi (0 : ℝ), ρ x * gaussDy A0 (x + s) y) := by
    have heq : (fun x => ρ x * gaussDs A0 (diffCoeff m s) (x + s) y) =
        fun x => (diffCoeff m s / 2) * (ρ x * gaussDyy A0 (x + s) y) -
          ρ x * gaussDy A0 (x + s) y := funext fun x => by unfold gaussDs; ring
    rw [heq, integral_sub (hi0_dyy.const_mul _) hi0_dy, integral_const_mul]
  obtain ⟨B, hB, hBb⟩ := qKernel_uniform_bound H hs (show 0 < |y| / 2 by positivity)
  obtain ⟨K, hK, hKb⟩ := deriv_m_bound H hs.le
  have hcA : ContinuousOn (fun t : ℝ => OMA.S_mo_413848.intDiffusivity m t s) (Ioo 0 s) :=
    fun t ht => (hasDerivAt_intDiffusivity_left H ht.1 ht.2).continuousAt.continuousWithinAt
  have hAp : ∀ t ∈ Ioo (0 : ℝ) s, 0 < OMA.S_mo_413848.intDiffusivity m t s :=
    fun t ht => intDiffusivity_pos H ht.1.le ht.2
  have hci : IntegrableOn (fun _ : ℝ => K * B) (Ioo (0 : ℝ) s) := integrableOn_const (hs :=
    measure_Ioo_lt_top.ne)
  have hcg : ContinuousOn
      (fun t => deriv m t * gaussKernel (OMA.S_mo_413848.intDiffusivity m t s) (s - t) y)
      (Ioo 0 s) := by
    refine ((continuousOn_deriv_m H).mono Ioo_subset_Ioi_self).mul ?_
    unfold gaussKernel
    refine (continuousOn_const.div
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hcA))
      (fun t ht => (Real.sqrt_pos.mpr (mul_pos (by positivity) (hAp t ht))).ne')).mul ?_
    refine Real.continuous_exp.comp_continuousOn (ContinuousOn.div ?_
      (continuousOn_const.mul hcA) (fun t ht => by linarith [hAp t ht]))
    exact ((continuousOn_const.sub (continuousOn_const.sub continuousOn_id)).pow 2).neg
  have hi1_dy : IntegrableOn
      (fun t => deriv m t * gaussDy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) y)
      (Ioo 0 s) := by
    have hco : ContinuousOn
        (fun t => deriv m t * gaussDy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) y)
        (Ioo 0 s) := by
      have hlin : ContinuousOn (fun t : ℝ => y - (s - t)) (Ioo 0 s) :=
        continuousOn_const.sub (continuousOn_const.sub continuousOn_id)
      refine (hcg.mul ((hlin.div hcA (fun t ht => (hAp t ht).ne')).neg)).congr fun t _ => by
        dsimp only [Pi.mul_apply, Pi.neg_apply, Pi.div_apply, gaussDy]; ring
    refine hci.mono' (hco.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hKb t ht)
      (hBb s ⟨hs, le_rfl⟩ y (by linarith [abs_pos.mpr hy]) t ht).2.1 (abs_nonneg _) hK.le
  have hi1_dyy : IntegrableOn
      (fun t => deriv m t * gaussDyy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) y)
      (Ioo 0 s) := by
    have hco : ContinuousOn
        (fun t => deriv m t * gaussDyy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) y)
        (Ioo 0 s) := by
      have hq1 : ContinuousOn (fun t : ℝ => (y - (s - t)) ^ 2) (Ioo 0 s) :=
        (continuousOn_const.sub (continuousOn_const.sub continuousOn_id)).pow 2
      have hq2 : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 s) := continuousOn_const
      refine (hcg.mul ((hq1.div (hcA.pow 2) (fun t ht => (pow_pos (hAp t ht) 2).ne')).sub
        (hq2.div hcA (fun t ht => (hAp t ht).ne')))).congr fun t _ => by
        dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply, gaussDyy]; ring
    refine hci.mono' (hco.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hKb t ht)
      (hBb s ⟨hs, le_rfl⟩ y (by linarith [abs_pos.mpr hy]) t ht).2.2.1 (abs_nonneg _) hK.le
  have h1_lin : (∫ t in Ioo (0 : ℝ) s, deriv m t *
        gaussDs (OMA.S_mo_413848.intDiffusivity m t s) (diffCoeff m s) (s - t) y) =
      (diffCoeff m s / 2) * (∫ t in Ioo (0 : ℝ) s, deriv m t *
        gaussDyy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) y) -
        (∫ t in Ioo (0 : ℝ) s, deriv m t *
          gaussDy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) y) := by
    have heq : (fun t => deriv m t *
          gaussDs (OMA.S_mo_413848.intDiffusivity m t s) (diffCoeff m s) (s - t) y) =
        fun t => (diffCoeff m s / 2) * (deriv m t *
          gaussDyy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) y) -
          deriv m t * gaussDy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) y :=
      funext fun t => by unfold gaussDs; ring
    rw [heq, integral_sub (hi1_dyy.const_mul _) hi1_dy, integral_const_mul]
  refine ⟨hps.differentiableAt, hpy.differentiableAt, hpyy.differentiableAt, ?_,
    hpy.deriv, hpyy.deriv⟩
  rw [hps.deriv, hpyy.deriv, hpy.deriv, h0_lin, h1_lin]
  dsimp only [dy0, dy1, A0]; ring

/-- Uniform Gaussian decay of `p, ∂_y p, ∂_{yy} p, ∂_s p` on `{y ≤ -ε}` for `s ∈ (0, S]`. -/
private lemma p_left_gaussian_decay {ρ m : ℝ → ℝ} (H : Hyp ρ m)
    {S ε : ℝ} (hS : 0 < S) (hε : 0 < ε) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ s ∈ Ioc (0 : ℝ) S, ∀ y ≤ -ε,
        let p := OMA.S_mo_413848.candidateDensity ρ m
        |p s y| ≤ C * Real.exp (-α * y ^ 2) ∧
          |deriv (p s) y| ≤ C * Real.exp (-α * y ^ 2) ∧
          |deriv (deriv (p s)) y| ≤ C * Real.exp (-α * y ^ 2) ∧
          |deriv (fun r => p r y) s| ≤ C * Real.exp (-α * y ^ 2) := by
  obtain ⟨c0, C0, hc0, hle, hcd⟩ := diffCoeff_bounds H hS.le
  have hC0 : 0 < C0 := lt_of_lt_of_le hc0 hle
  obtain ⟨K, hK, hKb⟩ := deriv_m_bound H hS.le
  set Amax := C0 * S
  have hAmax : 0 < Amax := mul_pos hC0 hS
  set α := 1 / (4 * Amax)
  have hα : 0 < α := by positivity
  set L := offdiagConst ε Amax C0 * (1 + Real.sqrt Amax)
  have hL : 0 < L := mul_pos (offdiagConst_pos ε Amax C0 hC0.le hAmax.le) (by positivity)
  set C1 := (1 + K * S) * L
  set C := (1 + C0) * C1
  refine ⟨C, α, by positivity, hα, fun s hs y hy => ?_⟩
  intro p
  have hy0 : y ≠ 0 := by linarith
  have has0 : 0 ≤ diffCoeff m s := (diffCoeff_pos H hs.1.le).le
  have hasC : diffCoeff m s ≤ C0 := (hcd s ⟨hs.1.le, hs.2⟩).2
  have hker : ∀ A μ : ℝ, 0 < A → A ≤ Amax → 0 ≤ μ →
      gaussKernel A μ y ≤ L * Real.exp (-α * y ^ 2) ∧
        |gaussDy A μ y| ≤ L * Real.exp (-α * y ^ 2) ∧
        |gaussDyy A μ y| ≤ L * Real.exp (-α * y ^ 2) := fun A μ hA hAm hμ => by
    have hw : ε ≤ |y - μ| := by rw [abs_of_neg (by linarith)]; linarith
    have hsq : y ^ 2 ≤ (y - μ) ^ 2 := by nlinarith
    have htail : Real.exp (-((y - μ) ^ 2) / (4 * Amax)) ≤ Real.exp (-α * y ^ 2) := by
      apply Real.exp_le_exp.mpr
      have : y ^ 2 / (4 * Amax) ≤ (y - μ) ^ 2 / (4 * Amax) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      have heq1 : -α * y ^ 2 = -(y ^ 2 / (4 * Amax)) := by dsimp only [α]; ring
      have heq2 : -((y - μ) ^ 2) / (4 * Amax) = -((y - μ) ^ 2 / (4 * Amax)) := neg_div _ _
      linarith
    obtain ⟨_, hg, hdy, hdyy, _⟩ := gauss_offdiag_bounds hA hAm has0 hasC hε hw
    have hco : 0 < offdiagConst ε Amax C0 := offdiagConst_pos ε Amax C0 hC0.le hAmax.le
    have h1 : offdiagConst ε Amax C0 ≤ L := by dsimp only [L]; nlinarith [Real.sqrt_nonneg Amax]
    have h2 : offdiagConst ε Amax C0 * Real.sqrt A ≤ L := by
      dsimp only [L]; nlinarith [Real.sqrt_le_sqrt hAm]
    exact ⟨hg.trans (mul_le_mul h1 htail (Real.exp_nonneg _) hL.le),
      hdy.trans (mul_le_mul h2 htail (Real.exp_nonneg _) hL.le),
      hdyy.trans (mul_le_mul h2 htail (Real.exp_nonneg _) hL.le)⟩
  set E := Real.exp (-α * y ^ 2)
  have hA0 : 0 < OMA.S_mo_413848.intDiffusivity m 0 s := intDiffusivity_pos H le_rfl hs.1
  have hA0m : OMA.S_mo_413848.intDiffusivity m 0 s ≤ Amax :=
    (intDiffusivity_bounds H hs.1.le
      (fun u hu => hcd u ⟨hu.1, hu.2.trans hs.2⟩) le_rfl).2.trans (by nlinarith [hs.2])
  have hAt_b : ∀ t ∈ Ioo (0 : ℝ) s,
      0 < OMA.S_mo_413848.intDiffusivity m t s ∧
        OMA.S_mo_413848.intDiffusivity m t s ≤ Amax := fun t ht =>
    ⟨intDiffusivity_pos H ht.1.le ht.2,
      (intDiffusivity_mono H le_rfl ht.1.le ht.2.le le_rfl).trans hA0m⟩
  have hsum_bd : ∀ (f0 f1 : ℝ → ℝ),
      (∀ x ∈ Ioi (0 : ℝ), |f0 x| ≤ L * E) →
      (∀ t ∈ Ioo (0 : ℝ) s, |f1 t| ≤ L * E) →
      |(∫ x in Ioi (0 : ℝ), ρ x * f0 x) + (∫ t in Ioo (0 : ℝ) s, deriv m t * f1 t)| ≤
        C1 * E := fun f0 f1 hf0 hf1 => by
    have hb0 : ‖∫ x in Ioi (0 : ℝ), ρ x * f0 x‖ ≤ L * E := by
      calc ‖∫ x in Ioi (0 : ℝ), ρ x * f0 x‖
          ≤ ∫ x in Ioi (0 : ℝ), ‖ρ x * f0 x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in Ioi (0 : ℝ), ρ x * (L * E) := by
            by_cases hi : IntegrableOn (fun x => ‖ρ x * f0 x‖) (Ioi 0)
            · refine setIntegral_mono_on hi (H.hρ_int.mul_const _) measurableSet_Ioi
                fun x hx => ?_
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (H.hρ_nonneg x hx.le)]
              exact mul_le_mul_of_nonneg_left (hf0 x hx) (H.hρ_nonneg x hx.le)
            · rw [integral_undef hi]
              exact setIntegral_nonneg measurableSet_Ioi
                fun x hx => mul_nonneg (H.hρ_nonneg x hx.le) (by positivity)
        _ = L * E := by rw [integral_mul_const, H.hρ_mass, one_mul]
    have hb1 : ‖∫ t in Ioo (0 : ℝ) s, deriv m t * f1 t‖ ≤ K * S * (L * E) := by
      have hnsi : ‖∫ t in Ioo (0 : ℝ) s, deriv m t * f1 t‖ ≤
          (K * (L * E)) * volume.real (Ioo (0 : ℝ) s) :=
        norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top fun t ht => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hKb t ⟨ht.1, ht.2.trans_le hs.2⟩) (hf1 t ht) (abs_nonneg _) hK.le
      refine hnsi.trans ?_
      rw [Real.volume_real_Ioo, sub_zero, max_eq_left hs.1.le]
      have hmul_eq : K * (L * E) * s = K * s * (L * E) := by ring
      rw [hmul_eq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2 hK.le) (by positivity)
    rw [← Real.norm_eq_abs]
    refine (norm_add_le _ _).trans ((add_le_add hb0 hb1).trans_eq ?_)
    dsimp only [C1]; ring
  obtain ⟨_, _, _, hpde, hpy_eq, hpyy_eq⟩ := p_interior_pde H hs.1 hy0
  have hC1_le : C1 * E ≤ C * E :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (by linarith)) (by positivity)
  have hp_bd : |p s y| ≤ C1 * E := by
    have heq : p s y =
        (∫ x in Ioi (0 : ℝ), ρ x *
          gaussKernel (OMA.S_mo_413848.intDiffusivity m 0 s) (x + s) y) +
        (∫ t in Ioo (0 : ℝ) s, deriv m t *
          gaussKernel (OMA.S_mo_413848.intDiffusivity m t s) (s - t) y) := by
      dsimp only [p]; rw [p_eq_add ρ m hs.1 y]; dsimp only [p0, qTerm]
      simp_rw [heatDriftKernel_eq, sub_zero, zero_add]
    rw [heq]
    refine hsum_bd _ _ (fun x hx => ?_) (fun t ht => ?_)
    · rw [abs_of_nonneg (gaussKernel_nonneg hA0 _ _)]
      exact (hker _ _ hA0 hA0m (by linarith [mem_Ioi.mp hx, hs.1])).1
    · rw [abs_of_nonneg (gaussKernel_nonneg (hAt_b t ht).1 _ _)]
      exact (hker _ _ (hAt_b t ht).1 (hAt_b t ht).2 (sub_nonneg.mpr ht.2.le)).1
  have hdy_bd : |deriv (p s) y| ≤ C1 * E := by
    rw [hpy_eq]
    exact hsum_bd _ _
      (fun x hx => (hker _ _ hA0 hA0m (by linarith [mem_Ioi.mp hx, hs.1])).2.1)
      (fun t ht => (hker _ _ (hAt_b t ht).1 (hAt_b t ht).2 (sub_nonneg.mpr ht.2.le)).2.1)
  have hdyy_bd : |deriv (deriv (p s)) y| ≤ C1 * E := by
    rw [hpyy_eq]
    exact hsum_bd _ _
      (fun x hx => (hker _ _ hA0 hA0m (by linarith [mem_Ioi.mp hx, hs.1])).2.2)
      (fun t ht => (hker _ _ (hAt_b t ht).1 (hAt_b t ht).2 (sub_nonneg.mpr ht.2.le)).2.2)
  have hds_bd : |deriv (fun r => p r y) s| ≤ C * E := by
    rw [hpde]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (diffCoeff m s / 2) * |deriv (deriv (p s)) y| + |deriv (p s) y|
        ≤ (C0 / 2) * (C1 * E) + C1 * E :=
          add_le_add (mul_le_mul (by linarith) hdyy_bd (abs_nonneg _) (by positivity)) hdy_bd
      _ ≤ C * E := by
          dsimp only [C]
          have : 0 ≤ C0 * (C1 * E) := by positivity
          linarith
  exact ⟨hp_bd.trans hC1_le, hdy_bd.trans hC1_le, hdyy_bd.trans hC1_le, hds_bd⟩

/-- Joint continuity of `(s, y) ↦ p(s, y)` on `(0, ∞) × ℝ`. -/
private lemma continuousOn_p_pos {ρ m : ℝ → ℝ} (H : Hyp ρ m) :
    ContinuousOn (Function.uncurry (OMA.S_mo_413848.candidateDensity ρ m))
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  intro ⟨s0, y0⟩ hq0
  have hs0 : 0 < s0 := hq0.1
  refine ContinuousAt.continuousWithinAt ?_
  have hnhds : Ioo (s0 / 2) (2 * s0) ×ˢ (univ : Set ℝ) ∈ 𝓝 (s0, y0) :=
    prod_mem_nhds (Ioo_mem_nhds (half_lt_self hs0) (by linarith)) univ_mem
  -- 1. Continuity of p0 at (s0, y0)
  have hc0 : ContinuousAt (fun q : ℝ × ℝ => p0 ρ m q.1 q.2) (s0, y0) := by
    set Alo := OMA.S_mo_413848.intDiffusivity m 0 (s0 / 2)
    have hAlo : 0 < Alo := intDiffusivity_pos H le_rfl (half_pos hs0)
    refine MeasureTheory.continuousAt_of_dominated ?_ ?_
      (H.hρ_int.const_mul (1 / Real.sqrt (2 * Real.pi * Alo))) ?_
    · filter_upwards [hnhds] with q hq
      exact H.hρ_int.aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (μ :=
          volume.restrict (Ioi 0)) (by unfold OMA.S_mo_413848.heatDriftKernel; fun_prop :
          Continuous fun x => OMA.S_mo_413848.heatDriftKernel m 0 x q.1 q.2))
    · filter_upwards [hnhds] with q hq
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hAlo_le : Alo ≤ OMA.S_mo_413848.intDiffusivity m 0 q.1 :=
        intDiffusivity_mono H le_rfl le_rfl (half_pos hs0).le hq.1.1.le
      have hAq : 0 < OMA.S_mo_413848.intDiffusivity m 0 q.1 := hAlo.trans_le hAlo_le
      rw [heatDriftKernel_eq, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (H.hρ_nonneg x hx.le), abs_of_nonneg (gaussKernel_nonneg hAq _ _),
        mul_comm]
      refine mul_le_mul_of_nonneg_right ((gaussKernel_le hAq _ _).trans ?_)
        (H.hρ_nonneg x hx.le)
      exact one_div_le_one_div_of_le (by positivity)
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hAlo_le (by positivity)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      refine continuousAt_const.mul ?_
      unfold OMA.S_mo_413848.heatDriftKernel
      have hcA : ContinuousAt
          (fun q : ℝ × ℝ => OMA.S_mo_413848.intDiffusivity m 0 q.1) (s0, y0) :=
        ContinuousAt.comp (g := OMA.S_mo_413848.intDiffusivity m 0)
          ((continuousOn_intDiffusivity_zero H).continuousAt (Ici_mem_nhds hs0))
          (show ContinuousAt Prod.fst (s0, y0) from continuousAt_fst)
      have hA0 : 0 < OMA.S_mo_413848.intDiffusivity m 0 s0 := intDiffusivity_pos H le_rfl hs0
      refine (continuousAt_const.div
        (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul hcA))
        (Real.sqrt_pos.mpr (mul_pos (by positivity) hA0)).ne').mul ?_
      refine Real.continuous_exp.continuousAt.comp (ContinuousAt.div ?_
        (continuousAt_const.mul hcA) (mul_pos two_pos hA0).ne')
      exact (((continuousAt_snd.sub continuousAt_const).sub
        (continuousAt_fst.sub continuousAt_const)).pow 2).neg
  -- 2. Continuity of qTerm at (s0, y0) via change of variables `t = s - u`
  have hc1 : ContinuousAt (fun q : ℝ × ℝ => qTerm m q.1 q.2) (s0, y0) := by
    obtain ⟨c0, C0, hc0p, _, hcd⟩ := diffCoeff_bounds H (show (0 : ℝ) ≤ 2 * s0 by linarith)
    obtain ⟨K, hK, hKb⟩ := deriv_m_bound H (show (0 : ℝ) ≤ 2 * s0 by linarith)
    let Q : ℝ × ℝ → ℝ → ℝ := fun q u =>
      if u < q.1 then
        deriv m (q.1 - u) *
          gaussKernel (OMA.S_mo_413848.intDiffusivity m (q.1 - u) q.1) u q.2
      else 0
    have hQ_eq : ∀ q ∈ Ioo (s0 / 2) (2 * s0) ×ˢ (univ : Set ℝ),
        qTerm m q.1 q.2 = ∫ u in Ioo (0 : ℝ) (2 * s0), Q q u := fun q hq => by
      have hq1 : 0 < q.1 := lt_trans (half_pos hs0) hq.1.1
      dsimp only [qTerm]
      simp_rw [heatDriftKernel_eq, zero_add]
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
        ← integral_sub_left_eq_self _ volume q.1]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      by_cases hu : u ∈ Ioo (0 : ℝ) q.1
      · have h1 : q.1 - u ∈ Ioo (0 : ℝ) q.1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
        have h2 : u ∈ Ioo (0 : ℝ) (2 * s0) := ⟨hu.1, hu.2.trans hq.1.2⟩
        simp [Q, h1, h2, hu.2, sub_sub_cancel]
      · have h1 : q.1 - u ∉ Ioo (0 : ℝ) q.1 := fun h => hu ⟨by linarith [h.2], by linarith [h.1]⟩
        by_cases h2 : u ∈ Ioo (0 : ℝ) (2 * s0)
        · have hnl : ¬ u < q.1 := fun h => hu ⟨h2.1, h⟩
          simp [Q, h1, h2, hnl]
        · simp [h1, h2]
    let bnd : ℝ → ℝ := fun u => (K / Real.sqrt (2 * Real.pi * c0)) * (1 / Real.sqrt u)
    have hbnd_i : IntegrableOn bnd (Ioo (0 : ℝ) (2 * s0)) := by
      have hi0 := (integrable_inv_sqrt_sub (show 0 < 2 * s0 by positivity)).1
      have hi1 : IntegrableOn (fun u : ℝ => 1 / Real.sqrt u) (Ioo (0 : ℝ) (2 * s0)) := by
        rw [← integrable_indicator_iff measurableSet_Ioo] at hi0 ⊢
        refine (hi0.comp_sub_left (2 * s0)).congr (Eventually.of_forall fun u => ?_)
        by_cases hu : u ∈ Ioo (0 : ℝ) (2 * s0)
        · have h1 : 2 * s0 - u ∈ Ioo (0 : ℝ) (2 * s0) :=
            ⟨by linarith [hu.2], by linarith [hu.1]⟩
          simp [hu, h1, sub_sub_cancel]
        · have h1 : 2 * s0 - u ∉ Ioo (0 : ℝ) (2 * s0) :=
            fun h => hu ⟨by linarith [h.2], by linarith [h.1]⟩
          simp [hu, h1]
      exact hi1.const_mul _
    have hcQ : ContinuousAt (fun q => ∫ u in Ioo (0 : ℝ) (2 * s0), Q q u) (s0, y0) := by
      refine MeasureTheory.continuousAt_of_dominated ?_ ?_ hbnd_i ?_
      · filter_upwards [hnhds] with q hq
        have hq1 : 0 < q.1 := lt_trans (half_pos hs0) hq.1.1
        have hco : ContinuousOn (Q q) (Ioo (0 : ℝ) q.1) := by
          refine (ContinuousOn.mul ?_ ?_).congr fun u hu => if_pos hu.2
          · exact ContinuousOn.comp (t := Ioo (0 : ℝ) q.1)
              ((continuousOn_deriv_m H).mono Ioo_subset_Ioi_self)
              (continuousOn_const.sub continuousOn_id)
              fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
          · have hcA : ContinuousOn
                (fun u => OMA.S_mo_413848.intDiffusivity m (q.1 - u) q.1) (Ioo 0 q.1) := by
              have hsub0 : ContinuousOn
                  (fun u => OMA.S_mo_413848.intDiffusivity m 0 q.1 -
                    OMA.S_mo_413848.intDiffusivity m 0 (q.1 - u)) (Ioo 0 q.1) :=
                continuousOn_const.sub ((continuousOn_intDiffusivity_zero H).comp
                  (continuousOn_const.sub continuousOn_id)
                  (t := Ici (0 : ℝ)) fun u hu =>
                    show 0 ≤ q.1 - u from by linarith [mem_Ioo.mp hu |>.2])
              exact hsub0.congr fun u hu =>
                intDiffusivity_eq_sub H (by linarith [hu.2]) (by linarith [hu.1])
            have hAp : ∀ u ∈ Ioo (0 : ℝ) q.1,
                0 < OMA.S_mo_413848.intDiffusivity m (q.1 - u) q.1 :=
              fun u hu => intDiffusivity_pos H (by linarith [hu.2]) (by linarith [hu.1])
            unfold gaussKernel
            refine (continuousOn_const.div
              (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hcA))
              (fun u hu => (Real.sqrt_pos.mpr (mul_pos (by positivity) (hAp u hu))).ne')).mul ?_
            refine Real.continuous_exp.comp_continuousOn (ContinuousOn.div
              (((continuousOn_const.sub continuousOn_id).pow 2).neg)
              (continuousOn_const.mul hcA) (fun u hu => by linarith [hAp u hu]))
        refine ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
          (hco.aestronglyMeasurable measurableSet_Ioo)).restrict.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        by_cases hul : u < q.1
        · rw [indicator_of_mem (mem_Ioo.mpr ⟨hu.1, hul⟩)]
        · rw [indicator_of_notMem (fun h => hul h.2)]; exact (if_neg hul).symm
      · filter_upwards [hnhds] with q hq
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        dsimp only [Q]
        split_ifs with hul
        · set A := OMA.S_mo_413848.intDiffusivity m (q.1 - u) q.1
          have hqu : q.1 - u ≤ q.1 := by linarith [hu.1]
          have hqu0 : 0 ≤ q.1 - u := by linarith [hul]
          have hAb := (intDiffusivity_bounds H hqu
            (fun r hr => hcd r ⟨hqu0.trans hr.1, hr.2.trans hq.1.2.le⟩) hqu0).1
          have hsub_u : q.1 - (q.1 - u) = u := sub_sub_cancel q.1 u
          rw [hsub_u] at hAb
          have hA : 0 < A := lt_of_lt_of_le (mul_pos hc0p hu.1) hAb
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussKernel_nonneg hA _ _)]
          have h1 : |deriv m (q.1 - u)| ≤ K :=
            hKb (q.1 - u) ⟨by linarith [hul], by linarith [hu.1, hq.1.2]⟩
          have h2 : gaussKernel A u q.2 ≤
              (1 / Real.sqrt (2 * Real.pi * c0)) * (1 / Real.sqrt u) := by
            refine (gaussKernel_le hA _ _).trans ?_
            have hu0 : 0 < u := hu.1
            have hpc : 0 < 2 * Real.pi * c0 * u := by positivity
            have hle_p : 2 * Real.pi * c0 * u ≤ 2 * Real.pi * A := by
              rw [mul_assoc (2 * Real.pi) c0]
              exact mul_le_mul_of_nonneg_left hAb (by positivity)
            refine (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hpc)
              (Real.sqrt_le_sqrt hle_p)).trans_eq ?_
            rw [Real.sqrt_mul (by positivity) u]; ring
          calc |deriv m (q.1 - u)| * gaussKernel A u q.2
              ≤ K * ((1 / Real.sqrt (2 * Real.pi * c0)) * (1 / Real.sqrt u)) :=
                mul_le_mul h1 h2 (gaussKernel_nonneg hA _ _) hK.le
            _ = bnd u := by dsimp only [bnd]; ring
        · rw [norm_zero]; dsimp only [bnd]; positivity
      · have hne : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) (2 * s0)), u ≠ s0 :=
          ae_restrict_of_ae (by rw [ae_iff]; simp)
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with u hu hne0
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · have hsub_pos : 0 < s0 - u := sub_pos.mpr hlt
          have hcdm : ContinuousAt (fun q : ℝ × ℝ => deriv m (q.1 - u)) (s0, y0) :=
            ContinuousAt.comp (g := deriv m) (f := fun q : ℝ × ℝ => q.1 - u)
              ((continuousOn_deriv_m H).continuousAt (Ioi_mem_nhds hsub_pos))
              (continuousAt_fst.sub continuousAt_const)
          have hcA : ContinuousAt
              (fun q : ℝ × ℝ => OMA.S_mo_413848.intDiffusivity m (q.1 - u) q.1) (s0, y0) := by
            have h1 : ContinuousAt
                (fun q : ℝ × ℝ => OMA.S_mo_413848.intDiffusivity m 0 q.1) (s0, y0) :=
              ContinuousAt.comp (g := OMA.S_mo_413848.intDiffusivity m 0)
                ((continuousOn_intDiffusivity_zero H).continuousAt (Ici_mem_nhds hs0))
                (show ContinuousAt Prod.fst (s0, y0) from continuousAt_fst)
            have h2 : ContinuousAt
                (fun q : ℝ × ℝ => OMA.S_mo_413848.intDiffusivity m 0 (q.1 - u)) (s0, y0) :=
              ContinuousAt.comp (g := OMA.S_mo_413848.intDiffusivity m 0)
                (f := fun q : ℝ × ℝ => q.1 - u)
                ((continuousOn_intDiffusivity_zero H).continuousAt (Ici_mem_nhds hsub_pos))
                (continuousAt_fst.sub continuousAt_const)
            refine (h1.sub h2).congr ?_
            filter_upwards [(continuous_fst.continuousAt (x :=
              (s0, y0))).eventually (Ioi_mem_nhds hlt)]
              with q hq
            have hqu : u < q.1 := hq
            exact (intDiffusivity_eq_sub H (sub_pos.mpr hqu).le (by linarith [hu.1])).symm
          have hA0 : 0 < OMA.S_mo_413848.intDiffusivity m (s0 - u) s0 :=
            intDiffusivity_pos H hsub_pos.le (by linarith [hu.1])
          have hcg : ContinuousAt (fun q : ℝ × ℝ =>
              gaussKernel (OMA.S_mo_413848.intDiffusivity m (q.1 - u) q.1) u q.2) (s0, y0) := by
            unfold gaussKernel
            refine (continuousAt_const.div
              (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul hcA))
              (Real.sqrt_pos.mpr (mul_pos (by positivity) hA0)).ne').mul ?_
            exact Real.continuous_exp.continuousAt.comp (ContinuousAt.div
              (((continuousAt_snd.sub continuousAt_const).pow 2).neg)
              (continuousAt_const.mul hcA) (mul_pos two_pos hA0).ne')
          refine (hcdm.mul hcg).congr ?_
          filter_upwards [(continuous_fst.continuousAt (x :=
            (s0, y0))).eventually (Ioi_mem_nhds hlt)]
            with q hq
          exact (if_pos hq).symm
        · refine (continuousAt_const : ContinuousAt (fun _ : ℝ × ℝ => (0 : ℝ)) (s0, y0)).congr ?_
          filter_upwards [(continuous_fst.continuousAt (x :=
            (s0, y0))).eventually (Iio_mem_nhds hgt)]
            with q hq
          exact (if_neg (not_lt.mpr (mem_Iio.mp hq).le)).symm
    exact hcQ.congr (by filter_upwards [hnhds] with q hq; exact (hQ_eq q hq).symm)
  exact (hc0.add hc1).congr (by
    filter_upwards [hnhds] with q hq
    exact (p_eq_add ρ m (lt_trans (half_pos hs0) hq.1.1) q.2).symm)

/-! ### 6. Left-boundary derivative, Robin identity, `L²(-∞, 0)` Grönwall, and `p(t, 0) = 0` -/

private noncomputable def pyLeft (ρ m : ℝ → ℝ) (s : ℝ) : ℝ :=
  (∫ x in Ioi (0 : ℝ), ρ x *
      gaussDy (OMA.S_mo_413848.intDiffusivity m 0 s) (x + s) 0) +
    (∫ t in Ioo (0 : ℝ) s, deriv m t *
      ((s - t) / OMA.S_mo_413848.intDiffusivity m t s) *
      gaussKernel (OMA.S_mo_413848.intDiffusivity m t s) (s - t) 0) +
    deriv m s / diffCoeff m s

/-- Exact integral of the single-layer jump kernel via 1D FTC on `2 (1 - Φ(ε / √A_{t,s}))`. -/
private lemma single_layer_weight_integral {ρ m : ℝ → ℝ} (H : Hyp ρ m)
    {s ε t1 : ℝ} (hs : 0 < s) (hε : 0 < ε) (ht1 : 0 ≤ t1) (ht1s : t1 < s) :
    let W : ℝ → ℝ := fun t =>
      diffCoeff m t * (ε / OMA.S_mo_413848.intDiffusivity m t s) *
        (1 / Real.sqrt (2 * Real.pi * OMA.S_mo_413848.intDiffusivity m t s)) *
        Real.exp (-(ε ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s))
    IntegrableOn W (Ioo t1 s) ∧
      (∀ t ∈ Ioo t1 s, 0 ≤ W t) ∧
      (∫ t in Ioo t1 s, W t =
        2 * (1 - OMA.S_mo_413848.stdNormalCDF
          (ε / Real.sqrt (OMA.S_mo_413848.intDiffusivity m t1 s)))) ∧
      (∫ t in Ioo t1 s, W t ≤ 1) := by
  intro W
  let G : ℝ → ℝ := fun t =>
    2 * (1 - OMA.S_mo_413848.stdNormalCDF
      (ε / Real.sqrt (OMA.S_mo_413848.intDiffusivity m t s)))
  have hW0 : ∀ t ∈ Ioo t1 s, 0 ≤ W t := fun t ht => by
    have hA := intDiffusivity_pos H (ht1.trans ht.1.le) ht.2
    have ha := diffCoeff_pos H (ht1.trans ht.1.le)
    dsimp only [W]; positivity
  have hG_deriv : ∀ t ∈ Ioo t1 s, HasDerivAt G (-W t) t := fun t ht => by
    have ht0 : 0 < t := lt_of_le_of_lt ht1 ht.1
    have hA := intDiffusivity_pos H ht0.le ht.2
    have hsA : 0 < Real.sqrt (OMA.S_mo_413848.intDiffusivity m t s) := Real.sqrt_pos.mpr hA
    have hdA := hasDerivAt_intDiffusivity_left H ht0 ht.2
    have hdsq := hdA.sqrt hA.ne'
    have hdarg : HasDerivAt
        (fun r => ε / Real.sqrt (OMA.S_mo_413848.intDiffusivity m r s))
        (ε * diffCoeff m t /
          (2 * OMA.S_mo_413848.intDiffusivity m t s *
            Real.sqrt (OMA.S_mo_413848.intDiffusivity m t s))) t := by
      have hdiv := (hasDerivAt_const t ε).div hdsq hsA.ne'
      refine hdiv.congr_deriv ?_
      have hsq2 : (Real.sqrt (OMA.S_mo_413848.intDiffusivity m t s)) ^ 2 =
          OMA.S_mo_413848.intDiffusivity m t s := Real.sq_sqrt hA.le
      have hA0 : OMA.S_mo_413848.intDiffusivity m t s ≠ 0 := hA.ne'
      have hsA0 : Real.sqrt (OMA.S_mo_413848.intDiffusivity m t s) ≠ 0 := hsA.ne'
      field_simp; rw [hsq2]; ring
    have hdcdf := (hasDerivAt_stdNormalCDF _).comp t hdarg
    refine ((hdcdf.const_sub 1).const_mul 2).congr_deriv ?_
    dsimp only [W, stdNormalPDF]
    have hA0 : OMA.S_mo_413848.intDiffusivity m t s ≠ 0 := hA.ne'
    have hsA0 : Real.sqrt (OMA.S_mo_413848.intDiffusivity m t s) ≠ 0 := hsA.ne'
    have h2p0 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hexp : -((ε / Real.sqrt (OMA.S_mo_413848.intDiffusivity m t s)) ^ 2) / 2 =
        -(ε ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s) := by
      rw [div_pow, Real.sq_sqrt hA.le]; ring
    rw [hexp]; field_simp
  have hstep : ∀ t2 ∈ Ioo t1 s, ∫ t in Ioo t1 t2, W t = G t1 - G t2 := fun t2 ht2 => by
    have hGc : ContinuousOn G (Icc t1 t2) := by
      refine continuousOn_const.mul (continuousOn_const.sub
        (continuous_stdNormalCDF.comp_continuousOn ?_))
      have hcA : ContinuousOn (fun r => OMA.S_mo_413848.intDiffusivity m r s) (Icc t1 t2) := by
        have h1 : ContinuousOn
            (fun r => OMA.S_mo_413848.intDiffusivity m 0 s -
              OMA.S_mo_413848.intDiffusivity m 0 r) (Icc t1 t2) :=
          continuousOn_const.sub ((continuousOn_intDiffusivity_zero H).mono
            (fun r hr => ht1.trans hr.1))
        exact h1.congr fun r hr =>
          intDiffusivity_eq_sub H (ht1.trans hr.1) (hr.2.trans ht2.2.le)
      exact continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn hcA) fun r hr =>
        (Real.sqrt_pos.mpr
          (intDiffusivity_pos H (ht1.trans hr.1) (lt_of_le_of_lt hr.2 ht2.2))).ne'
    have hWc : ContinuousOn W (Icc t1 t2) := by
      have hcA : ContinuousOn (fun r => OMA.S_mo_413848.intDiffusivity m r s) (Icc t1 t2) := by
        have h1 : ContinuousOn
            (fun r => OMA.S_mo_413848.intDiffusivity m 0 s -
              OMA.S_mo_413848.intDiffusivity m 0 r) (Icc t1 t2) :=
          continuousOn_const.sub ((continuousOn_intDiffusivity_zero H).mono
            (fun r hr => ht1.trans hr.1))
        exact h1.congr fun r hr =>
          intDiffusivity_eq_sub H (ht1.trans hr.1) (hr.2.trans ht2.2.le)
      have hAp : ∀ r ∈ Icc t1 t2, 0 < OMA.S_mo_413848.intDiffusivity m r s :=
        fun r hr => intDiffusivity_pos H (ht1.trans hr.1) (lt_of_le_of_lt hr.2 ht2.2)
      refine ((((continuousOn_diffCoeff H).mono (fun r hr => ht1.trans hr.1)).mul
        (continuousOn_const.div hcA (fun r hr => (hAp r hr).ne'))).mul
        (continuousOn_const.div
          (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hcA))
          (fun r hr => (Real.sqrt_pos.mpr (mul_pos (by positivity) (hAp r hr))).ne'))).mul ?_
      exact Real.continuous_exp.comp_continuousOn
        (continuousOn_const.div (continuousOn_const.mul hcA)
          (fun r hr => by linarith [hAp r hr]))
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht2.1.le]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht2.1.le hGc
      (fun t ht => hG_deriv t ⟨ht.1, ht.2.trans ht2.2⟩)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht2.1.le).mpr
        (hWc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).neg
    rw [intervalIntegral.integral_neg] at hftc
    linarith
  have hW_int : IntegrableOn W (Ioo t1 s) := by
    obtain ⟨c0, C0, hc0, hle, hcd⟩ := diffCoeff_bounds H hs.le
    have hC0 : 0 < C0 := lt_of_lt_of_le hc0 hle
    have hAmax : 0 < C0 * s := mul_pos hC0 hs
    have hW_bd : ∀ t ∈ Ioo t1 s, W t ≤
        C0 * offdiagConst ε (C0 * s) C0 * Real.sqrt (C0 * s) := fun t ht => by
      set A := OMA.S_mo_413848.intDiffusivity m t s
      have hA : 0 < A := intDiffusivity_pos H (ht1.trans ht.1.le) ht.2
      have hAm : A ≤ C0 * s :=
        (intDiffusivity_bounds H ht.2.le
          (fun u hu => hcd u ⟨(ht1.trans ht.1.le).trans hu.1, hu.2⟩)
          (ht1.trans ht.1.le)).2.trans (mul_le_mul_of_nonneg_left (by linarith [ht1, ht.1]) hC0.le)
      have hdy := (gauss_offdiag_bounds hA hAm (a := 0) le_rfl hC0.le hε
        (show ε ≤ |-ε - 0| by simp [abs_of_pos hε])).2.2.1
      have heq : W t = diffCoeff m t * |gaussDy A 0 (-ε)| := by
        dsimp only [W, gaussDy, gaussKernel]
        have h1 : -((-ε - 0) / A) = ε / A := by ring
        have h2 : (-ε - 0) ^ 2 = ε ^ 2 := by ring
        rw [h1, h2, abs_of_nonneg (by positivity)]; ring
      rw [heq]
      have hexp : Real.exp (-((-ε - 0) ^ 2) / (4 * (C0 * s))) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      have hco : 0 < offdiagConst ε (C0 * s) C0 := offdiagConst_pos ε (C0 * s) C0 hC0.le hAmax.le
      calc diffCoeff m t * |gaussDy A 0 (-ε)|
          ≤ C0 * (offdiagConst ε (C0 * s) C0 * Real.sqrt A) :=
            mul_le_mul (hcd t ⟨ht1.trans ht.1.le, ht.2.le⟩).2
              (hdy.trans (mul_le_of_le_one_right (mul_nonneg (offdiagConst_pos ε
                (C0 * s) C0 hC0.le hAmax.le).le (Real.sqrt_nonneg _)) hexp))
              (abs_nonneg _) hC0.le
        _ ≤ C0 * offdiagConst ε (C0 * s) C0 * Real.sqrt (C0 * s) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hAm) (by positivity)
    have hW_co : ContinuousOn W (Ioo t1 s) := by
      have hcA : ContinuousOn (fun r => OMA.S_mo_413848.intDiffusivity m r s) (Ioo t1 s) :=
        fun r hr => (hasDerivAt_intDiffusivity_left H
          (lt_of_le_of_lt ht1 hr.1) hr.2).continuousAt.continuousWithinAt
      have hAp : ∀ r ∈ Ioo t1 s, 0 < OMA.S_mo_413848.intDiffusivity m r s :=
        fun r hr => intDiffusivity_pos H (ht1.trans hr.1.le) hr.2
      refine ((((continuousOn_diffCoeff H).mono (fun r hr => ht1.trans hr.1.le)).mul
        (continuousOn_const.div hcA (fun r hr => (hAp r hr).ne'))).mul
        (continuousOn_const.div
          (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hcA))
          (fun r hr => (Real.sqrt_pos.mpr (mul_pos (by positivity) (hAp r hr))).ne'))).mul ?_
      exact Real.continuous_exp.comp_continuousOn
        (continuousOn_const.div (continuousOn_const.mul hcA)
          (fun r hr => by linarith [hAp r hr]))
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) : IntegrableOn
      (fun _ : ℝ => C0 * offdiagConst ε (C0 * s) C0 * Real.sqrt (C0 * s)) (Ioo t1 s)).mono'
      (hW_co.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hW0 t ht)]; exact hW_bd t ht
  -- Pass `t2 = s - (s - t1) / (k + 2) → s⁻`
  let tk : ℕ → ℝ := fun k => s - (s - t1) / ((k : ℝ) + 2)
  have htk_mem : ∀ k, tk k ∈ Ioo t1 s := fun k => by
    have hd : 0 < s - t1 := sub_pos.mpr ht1s
    have hlt : (s - t1) / ((k : ℝ) + 2) < s - t1 :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)).mpr
        (by have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; nlinarith)
    exact ⟨by dsimp only [tk]; linarith, sub_lt_self s (by positivity)⟩
  have hlhs : Tendsto (fun k => ∫ t in Ioo t1 (tk k), W t) atTop (𝓝 (∫ t in Ioo t1 s, W t)) := by
    simp_rw [← integral_indicator measurableSet_Ioo]
    refine tendsto_integral_of_dominated_convergence
      (fun t => ‖(Ioo t1 s).indicator W t‖) ?_
        (hW_int.integrable_indicator measurableSet_Ioo).norm ?_ ?_
    · intro k
      exact (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
        (hW_int.mono_set (Ioo_subset_Ioo_right (htk_mem k).2.le)).aestronglyMeasurable
    · intro k; refine Eventually.of_forall fun t => ?_
      by_cases ht : t ∈ Ioo t1 (tk k)
      · simp [ht, Ioo_subset_Ioo_right (htk_mem k).2.le ht]
      · simp [ht]
    · refine Eventually.of_forall fun t => ?_
      by_cases ht : t ∈ Ioo t1 s
      · refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt ((s - t1) / (s - t))
        filter_upwards [eventually_ge_atTop N] with k hk
        have hk2 : (s - t1) / (s - t) < (k : ℝ) + 2 :=
          hN.trans (by exact_mod_cast (by omega : N < k + 2))
        have hlt : (s - t1) / ((k : ℝ) + 2) < s - t := by
          rw [div_lt_iff₀ (by positivity)]
          linarith [(div_lt_iff₀ (sub_pos.mpr ht.2)).mp hk2]
        have hmt : t ∈ Ioo t1 (tk k) := ⟨ht.1, by dsimp only [tk]; linarith⟩
        exact (indicator_of_mem ht W).trans (indicator_of_mem hmt W).symm
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
        have hnot : t ∉ Ioo t1 (tk k) := fun h => ht ⟨h.1, h.2.trans (htk_mem k).2⟩
        dsimp only; rw [indicator_of_notMem hnot, indicator_of_notMem ht]
  have hGtk : Tendsto (fun k => G (tk k)) atTop (𝓝 0) := by
    obtain ⟨c0, C0, hc0, hle, hcd⟩ := diffCoeff_bounds H hs.le
    have hA_tend : Tendsto (fun k => Real.sqrt (OMA.S_mo_413848.intDiffusivity m (tk k) s))
        atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun k =>
          Real.sqrt_pos.mpr (intDiffusivity_pos H (ht1.trans (htk_mem k).1.le) (htk_mem k).2))
      have hd0 : Tendsto (fun k : ℕ => C0 * ((s - t1) / ((k : ℝ) + 2))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul C0
      have hA0 : Tendsto (fun k => OMA.S_mo_413848.intDiffusivity m (tk k) s) atTop (𝓝 0) :=
        squeeze_zero (fun k => (intDiffusivity_pos H (ht1.trans (htk_mem k).1.le)
          (htk_mem k).2).le)
          (fun k => by
            have hb := (intDiffusivity_bounds H (htk_mem k).2.le
              (fun u hu => hcd u ⟨(ht1.trans (htk_mem k).1.le).trans hu.1, hu.2⟩)
              (ht1.trans (htk_mem k).1.le)).2
            simpa [tk] using hb) hd0
      have hsq0 := (Real.continuous_sqrt.tendsto 0).comp hA0
      rwa [Real.sqrt_zero] at hsq0
    have harg : Tendsto
        (fun k => ε / Real.sqrt (OMA.S_mo_413848.intDiffusivity m (tk k) s)) atTop atTop := by
      simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp hA_tend).const_mul_atTop hε
    have hcdf := tendsto_stdNormalCDF_atTop.comp harg
    have h2 : Tendsto (fun k => G (tk k)) atTop (𝓝 (2 * (1 - 1))) :=
      (tendsto_const_nhds.sub hcdf).const_mul 2
    simpa using h2
  have hrhs : Tendsto (fun k => ∫ t in Ioo t1 (tk k), W t) atTop (𝓝 (G t1)) := by
    simpa using (tendsto_const_nhds.sub hGtk).congr'
      (Eventually.of_forall fun k => (hstep (tk k) (htk_mem k)).symm)
  have hval : ∫ t in Ioo t1 s, W t = G t1 := tendsto_nhds_unique hlhs hrhs
  have hle1 : G t1 ≤ 1 := by
    dsimp only [G]
    have hpos : 0 < ε / Real.sqrt (OMA.S_mo_413848.intDiffusivity m t1 s) :=
      div_pos hε (Real.sqrt_pos.mpr (intDiffusivity_pos H ht1 ht1s))
    have hgt : (1 / 2 : ℝ) < OMA.S_mo_413848.stdNormalCDF
        (ε / Real.sqrt (OMA.S_mo_413848.intDiffusivity m t1 s)) := by
      rw [← stdNormalCDF_zero]; exact stdNormalCDF_strictMono hpos
    linarith
  exact ⟨hW_int, hW0, hval, hval.trans_le hle1⟩

/-- Left-boundary limit `∂_y p(s, -ε) → pyLeft(s)` as `ε → 0⁺`, uniform bound on `[s1, s2]`,
and continuity of `pyLeft` on `(0, ∞)`. -/
private lemma pyLeft_properties {ρ m : ℝ → ℝ} (H : Hyp ρ m) :
    ContinuousOn (pyLeft ρ m) (Ioi (0 : ℝ)) ∧
      (∀ s : ℝ, 0 < s →
        Tendsto (fun ε : ℝ => deriv (OMA.S_mo_413848.candidateDensity ρ m s) (-ε))
          (𝓝[>] (0 : ℝ)) (𝓝 (pyLeft ρ m s))) ∧
      (∀ s1 s2 : ℝ, 0 < s1 → s1 ≤ s2 →
        ∃ U : ℝ, 0 < U ∧ ∀ s ∈ Icc s1 s2, ∀ ε ∈ Ioo (0 : ℝ) 1,
          |OMA.S_mo_413848.candidateDensity ρ m s (-ε)| ≤ U ∧
            |deriv (OMA.S_mo_413848.candidateDensity ρ m s) (-ε)| ≤ U) := by
  -- Helper splitting of `∂_y q(s, -ε)` into `I1 + I2 + I3`
  let I1 : ℝ → ℝ → ℝ := fun s ε =>
    ∫ t in Ioo (0 : ℝ) s, deriv m t *
      ((s - t) / OMA.S_mo_413848.intDiffusivity m t s) *
      gaussKernel (OMA.S_mo_413848.intDiffusivity m t s) (s - t) (-ε)
  let I2 : ℝ → ℝ → ℝ := fun s ε =>
    ∫ t in Ioo (0 : ℝ) s, deriv m t *
      (ε / OMA.S_mo_413848.intDiffusivity m t s) *
      (1 / Real.sqrt (2 * Real.pi * OMA.S_mo_413848.intDiffusivity m t s)) *
      (Real.exp (-((-ε - (s - t)) ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s)) -
        Real.exp (-(ε ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s)))
  let I3 : ℝ → ℝ → ℝ := fun s ε =>
    ∫ t in Ioo (0 : ℝ) s, (deriv m t / diffCoeff m t) *
      (diffCoeff m t * (ε / OMA.S_mo_413848.intDiffusivity m t s) *
        (1 / Real.sqrt (2 * Real.pi * OMA.S_mo_413848.intDiffusivity m t s)) *
        Real.exp (-(ε ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s)))
  -- Pointwise bounds on I1 and I2 integrands
  have hI1_pt : ∀ {s c0 K : ℝ}, 0 < c0 → (∀ t ∈ Ioo 0 s, |deriv m t| ≤ K) →
      (∀ t ∈ Ioo 0 s, c0 * (s - t) ≤ OMA.S_mo_413848.intDiffusivity m t s) →
      ∀ ε : ℝ, ∀ t ∈ Ioo (0 : ℝ) s,
        |deriv m t * ((s - t) / OMA.S_mo_413848.intDiffusivity m t s) *
          gaussKernel (OMA.S_mo_413848.intDiffusivity m t s) (s - t) (-ε)| ≤
          (K / (c0 * Real.sqrt (2 * Real.pi * c0))) * (1 / Real.sqrt (s - t)) := by
    intro s c0 K hc0 hKb hAb ε t ht
    set A := OMA.S_mo_413848.intDiffusivity m t s
    have hst : 0 < s - t := sub_pos.mpr ht.2
    have hA : 0 < A := lt_of_lt_of_le (mul_pos hc0 hst) (hAb t ht)
    rw [abs_mul, abs_mul, abs_of_pos (div_pos hst hA), abs_of_nonneg (gaussKernel_nonneg hA _ _)]
    have h1 : (s - t) / A ≤ 1 / c0 := by
      rw [div_le_div_iff₀ hA hc0]; linarith [hAb t ht]
    have h2 : gaussKernel A (s - t) (-ε) ≤
        (1 / Real.sqrt (2 * Real.pi * c0)) * (1 / Real.sqrt (s - t)) := by
      refine (gaussKernel_le hA _ _).trans ?_
      have hst0 : 0 < 2 * Real.pi * c0 * (s - t) := by positivity
      have : 2 * Real.pi * c0 * (s - t) ≤ 2 * Real.pi * A := by
        rw [mul_assoc (2 * Real.pi) c0]; exact mul_le_mul_of_nonneg_left (hAb t ht) (by positivity)
      refine (one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt this)).trans_eq ?_
      rw [Real.sqrt_mul (by positivity) (s - t)]; ring
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hKb t ht)
    calc |deriv m t| * ((s - t) / A) * gaussKernel A (s - t) (-ε)
        ≤ K * (1 / c0) * ((1 / Real.sqrt (2 * Real.pi * c0)) * (1 / Real.sqrt (s - t))) :=
          mul_le_mul (mul_le_mul (hKb t ht) h1 (div_nonneg hst.le hA.le) hK0) h2
            (gaussKernel_nonneg hA _ _) (mul_nonneg hK0 (by positivity))
      _ = (K / (c0 * Real.sqrt (2 * Real.pi * c0))) * (1 / Real.sqrt (s - t)) := by ring
  have hI2_pt : ∀ {s c0 K : ℝ}, 0 < c0 → (∀ t ∈ Ioo 0 s, |deriv m t| ≤ K) →
      (∀ t ∈ Ioo 0 s, c0 * (s - t) ≤ OMA.S_mo_413848.intDiffusivity m t s) →
      ∀ ε : ℝ, 0 < ε → ∀ t ∈ Ioo (0 : ℝ) s,
        |deriv m t * (ε / OMA.S_mo_413848.intDiffusivity m t s) *
          (1 / Real.sqrt (2 * Real.pi * OMA.S_mo_413848.intDiffusivity m t s)) *
          (Real.exp (-((-ε - (s - t)) ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s)) -
            Real.exp (-(ε ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s)))| ≤
          (2 * K / (c0 * Real.sqrt (2 * Real.pi * c0))) * (1 / Real.sqrt (s - t)) +
            K / (2 * c0 ^ 2 * Real.sqrt (2 * Real.pi)) := by
    intro s c0 K hc0 hKb hAb ε hε t ht
    set A := OMA.S_mo_413848.intDiffusivity m t s
    have hst : 0 < s - t := sub_pos.mpr ht.2
    have hA : 0 < A := lt_of_lt_of_le (mul_pos hc0 hst) (hAb t ht)
    have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hKb t ht)
    set u := (2 * ε * (s - t) + (s - t) ^ 2) / (2 * A)
    have hu : 0 ≤ u := by positivity
    have hexp_diff :
        |Real.exp (-((-ε - (s - t)) ^ 2) / (2 * A)) - Real.exp (-(ε ^ 2) / (2 * A))| ≤
          Real.exp (-(ε ^ 2) / (2 * A)) * u := by
      have hrew : -((-ε - (s - t)) ^ 2) / (2 * A) = -(ε ^ 2) / (2 * A) + (-u) := by
        dsimp only [u]; ring
      rw [hrew, Real.exp_add]
      have heq : Real.exp (-(ε ^ 2) / (2 * A)) * Real.exp (-u) -
          Real.exp (-(ε ^ 2) / (2 * A)) =
          -(Real.exp (-(ε ^ 2) / (2 * A)) * (1 - Real.exp (-u))) := by ring
      rw [heq, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
      exact mul_le_mul_of_nonneg_left (one_sub_exp_neg_le u) (Real.exp_nonneg _)
    set z := ε / Real.sqrt A
    have hz0 : 0 < z := by positivity
    have hz2 : z ^ 2 = ε ^ 2 / A := by dsimp only [z]; rw [div_pow, Real.sq_sqrt hA.le]
    have hze : -(z ^ 2) / 2 = -(ε ^ 2) / (2 * A) := by rw [hz2]; ring
    have hker_u : (ε / A) * (1 / Real.sqrt (2 * Real.pi * A)) *
        (Real.exp (-(ε ^ 2) / (2 * A)) * u) ≤
        (2 / (c0 * Real.sqrt (2 * Real.pi * c0))) * (1 / Real.sqrt (s - t)) +
          1 / (2 * c0 ^ 2 * Real.sqrt (2 * Real.pi)) := by
      have halg : (ε / A) * (1 / Real.sqrt (2 * Real.pi * A)) *
          (Real.exp (-(ε ^ 2) / (2 * A)) * u) =
          (z ^ 2 * Real.exp (-(z ^ 2) / 2)) *
            ((s - t) / (A * Real.sqrt (2 * Real.pi * A))) +
          (|z| * Real.exp (-(z ^ 2) / 2)) *
            ((s - t) ^ 2 / (2 * A ^ 2 * Real.sqrt (2 * Real.pi))) := by
        rw [abs_of_pos hz0, hze, hz2]
        dsimp only [z, u]
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        have hA2 : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA.le
        have hA0 : A ≠ 0 := hA.ne'
        have hsA0 : Real.sqrt A ≠ 0 := hsA.ne'
        have h2p0 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hA2' : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
        field_simp [hA2']
      rw [halg]
      have ht1 : (s - t) / (A * Real.sqrt (2 * Real.pi * A)) ≤
          (1 / (c0 * Real.sqrt (2 * Real.pi * c0))) * (1 / Real.sqrt (s - t)) := by
        have h1 : (s - t) / A ≤ 1 / c0 := by
          rw [div_le_div_iff₀ hA hc0]; linarith [hAb t ht]
        have h2 : 1 / Real.sqrt (2 * Real.pi * A) ≤
            (1 / Real.sqrt (2 * Real.pi * c0)) * (1 / Real.sqrt (s - t)) := by
          have hst0 : 0 < 2 * Real.pi * c0 * (s - t) := by positivity
          have : 2 * Real.pi * c0 * (s - t) ≤ 2 * Real.pi * A := by
            rw [mul_assoc (2 * Real.pi) c0]
            exact mul_le_mul_of_nonneg_left (hAb t ht) (by positivity)
          refine (one_div_le_one_div_of_le (by positivity)
            (Real.sqrt_le_sqrt this)).trans_eq ?_
          rw [Real.sqrt_mul (by positivity) (s - t)]; ring
        calc (s - t) / (A * Real.sqrt (2 * Real.pi * A))
            = ((s - t) / A) * (1 / Real.sqrt (2 * Real.pi * A)) := by ring
          _ ≤ (1 / c0) * ((1 / Real.sqrt (2 * Real.pi * c0)) * (1 / Real.sqrt (s - t))) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = (1 / (c0 * Real.sqrt (2 * Real.pi * c0))) * (1 / Real.sqrt (s - t)) := by ring
      have ht2 : (s - t) ^ 2 / (2 * A ^ 2 * Real.sqrt (2 * Real.pi)) ≤
          1 / (2 * c0 ^ 2 * Real.sqrt (2 * Real.pi)) := by
        have hsq : (c0 * (s - t)) ^ 2 ≤ A ^ 2 :=
          pow_le_pow_left₀ (by positivity) (hAb t ht) 2
        have hst2 : 0 < (s - t) ^ 2 := sq_pos_of_pos hst
        have hA2p : 0 < A ^ 2 := sq_pos_of_pos hA
        have hc02 : 0 < c0 ^ 2 := sq_pos_of_pos hc0
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h2p : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
        have hm1 : (s - t) ^ 2 * (2 * c0 ^ 2 * Real.sqrt (2 * Real.pi)) =
            (2 * Real.sqrt (2 * Real.pi)) * (c0 * (s - t)) ^ 2 := by ring
        have hm2 : 1 * (2 * A ^ 2 * Real.sqrt (2 * Real.pi)) =
            (2 * Real.sqrt (2 * Real.pi)) * A ^ 2 := by ring
        rw [hm1, hm2]; exact mul_le_mul_of_nonneg_left hsq (by positivity)
      have hq1 := mul_le_mul (sq_mul_exp_neg_half_sq z) ht1 (by positivity) (by positivity)
      have hq2 := mul_le_mul (abs_mul_exp_neg_half_sq z) ht2 (by positivity) zero_le_one
      have hq1' : (z ^ 2 * Real.exp (-(z ^ 2) / 2)) * ((s - t) / (A * Real.sqrt
        (2 * Real.pi * A))) ≤
          (2 / (c0 * Real.sqrt (2 * Real.pi * c0))) * (1 / Real.sqrt (s - t)) := by
        refine hq1.trans_eq (by ring)
      have hq2' : (|z| * Real.exp (-(z ^ 2) / 2)) *
          ((s - t) ^ 2 / (2 * A ^ 2 * Real.sqrt (2 * Real.pi))) ≤
          1 / (2 * c0 ^ 2 * Real.sqrt (2 * Real.pi)) := by rwa [one_mul] at hq2
      linarith
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos hε hA),
      abs_of_pos (show 0 < 1 / Real.sqrt (2 * Real.pi * A) by positivity)]
    calc |deriv m t| * (ε / A) * (1 / Real.sqrt (2 * Real.pi * A)) *
          |Real.exp (-((-ε - (s - t)) ^ 2) / (2 * A)) - Real.exp (-(ε ^ 2) / (2 * A))|
        = |deriv m t| * ((ε / A) * (1 / Real.sqrt (2 * Real.pi * A)) *
          |Real.exp (-((-ε - (s - t)) ^ 2) / (2 * A)) - Real.exp (-(ε ^ 2) / (2 * A))|) := by
          ring
      _ ≤ K * ((2 / (c0 * Real.sqrt (2 * Real.pi * c0))) * (1 / Real.sqrt (s - t)) +
            1 / (2 * c0 ^ 2 * Real.sqrt (2 * Real.pi))) :=
          mul_le_mul (hKb t ht)
            ((mul_le_mul_of_nonneg_left hexp_diff (by positivity)).trans hker_u)
            (by positivity) hK0
      _ = (2 * K / (c0 * Real.sqrt (2 * Real.pi * c0))) * (1 / Real.sqrt (s - t)) +
            K / (2 * c0 ^ 2 * Real.sqrt (2 * Real.pi)) := by ring
  -- Decomposition `∂_y q(s, -ε) = I1 s ε + I2 s ε + I3 s ε`
  have hdecomp : ∀ {s ε : ℝ}, 0 < s → 0 < ε →
      (∫ t in Ioo (0 : ℝ) s, deriv m t *
        gaussDy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) (-ε)) =
        I1 s ε + I2 s ε + I3 s ε := by
    intro s ε hs hε
    obtain ⟨c0, C0, hc0, _, hcd⟩ := diffCoeff_bounds H hs.le
    obtain ⟨K, hK, hKb⟩ := deriv_m_bound H hs.le
    have hAb : ∀ t ∈ Ioo (0 : ℝ) s, c0 * (s - t) ≤ OMA.S_mo_413848.intDiffusivity m t s :=
      fun t ht => (intDiffusivity_bounds H ht.2.le
        (fun u hu => hcd u ⟨ht.1.le.trans hu.1, hu.2⟩) ht.1.le).1
    have hcA : ContinuousOn (fun t => OMA.S_mo_413848.intDiffusivity m t s) (Ioo 0 s) :=
      fun t ht => (hasDerivAt_intDiffusivity_left H ht.1 ht.2).continuousAt.continuousWithinAt
    have hAp : ∀ t ∈ Ioo (0 : ℝ) s, 0 < OMA.S_mo_413848.intDiffusivity m t s :=
      fun t ht => intDiffusivity_pos H ht.1.le ht.2
    have hisq := (integrable_inv_sqrt_sub hs).1
    have hcdm : ContinuousOn (deriv m) (Ioo (0 : ℝ) s) :=
      (continuousOn_deriv_m H).mono Ioo_subset_Ioi_self
    have hc_sqrt : ContinuousOn
        (fun t => 1 / Real.sqrt (2 * Real.pi * OMA.S_mo_413848.intDiffusivity m t s))
        (Ioo 0 s) :=
      continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hcA))
        fun t ht => (Real.sqrt_pos.mpr (mul_pos (by positivity) (hAp t ht))).ne'
    have h1i : IntegrableOn (fun t => deriv m t *
        ((s - t) / OMA.S_mo_413848.intDiffusivity m t s) *
        gaussKernel (OMA.S_mo_413848.intDiffusivity m t s) (s - t) (-ε)) (Ioo 0 s) := by
      have hco : ContinuousOn (fun t => deriv m t *
          ((s - t) / OMA.S_mo_413848.intDiffusivity m t s) *
          gaussKernel (OMA.S_mo_413848.intDiffusivity m t s) (s - t) (-ε)) (Ioo 0 s) := by
        refine (hcdm.mul ((continuousOn_const.sub continuousOn_id).div hcA
          (fun t ht => (hAp t ht).ne'))).mul (hc_sqrt.mul ?_)
        exact Real.continuous_exp.comp_continuousOn (ContinuousOn.div
          (((continuousOn_const.sub (continuousOn_const.sub continuousOn_id)).pow 2).neg)
          (continuousOn_const.mul hcA) (fun t ht => by linarith [hAp t ht]))
      refine (hisq.const_mul (K / (c0 * Real.sqrt (2 * Real.pi * c0)))).mono'
        (hco.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs]; exact hI1_pt hc0 hKb hAb ε t ht
    have h2i : IntegrableOn (fun t => deriv m t *
        (ε / OMA.S_mo_413848.intDiffusivity m t s) *
        (1 / Real.sqrt (2 * Real.pi * OMA.S_mo_413848.intDiffusivity m t s)) *
        (Real.exp (-((-ε - (s - t)) ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s)) -
          Real.exp (-(ε ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s)))) (Ioo 0 s) := by
      have hco : ContinuousOn (fun t => deriv m t *
          (ε / OMA.S_mo_413848.intDiffusivity m t s) *
          (1 / Real.sqrt (2 * Real.pi * OMA.S_mo_413848.intDiffusivity m t s)) *
          (Real.exp (-((-ε - (s - t)) ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s)) -
            Real.exp (-(ε ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s)))) (Ioo 0 s) := by
        refine ((hcdm.mul (continuousOn_const.div hcA (fun t ht => (hAp t ht).ne'))).mul
          hc_sqrt).mul (ContinuousOn.sub ?_ ?_)
        · exact Real.continuous_exp.comp_continuousOn (ContinuousOn.div
            (((continuousOn_const.sub (continuousOn_const.sub continuousOn_id)).pow 2).neg)
            (continuousOn_const.mul hcA) (fun t ht => by linarith [hAp t ht]))
        · exact Real.continuous_exp.comp_continuousOn (continuousOn_const.div
            (continuousOn_const.mul hcA) (fun t ht => by linarith [hAp t ht]))
      have hci2 : IntegrableOn
          (fun _ : ℝ => K / (2 * c0 ^ 2 * Real.sqrt (2 * Real.pi))) (Ioo 0 s) :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      refine ((hisq.const_mul (2 * K / (c0 * Real.sqrt (2 * Real.pi * c0)))).add hci2).mono'
        (hco.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs]; exact hI2_pt hc0 hKb hAb ε hε t ht
    obtain ⟨hWi, hW0, _, _⟩ := single_layer_weight_integral H hs hε le_rfl hs
    have h3i : IntegrableOn (fun t => (deriv m t / diffCoeff m t) *
        (diffCoeff m t * (ε / OMA.S_mo_413848.intDiffusivity m t s) *
          (1 / Real.sqrt (2 * Real.pi * OMA.S_mo_413848.intDiffusivity m t s)) *
          Real.exp (-(ε ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s)))) (Ioo 0 s) := by
      have hcf : ContinuousOn (fun t => deriv m t / diffCoeff m t) (Ioo 0 s) :=
        hcdm.div ((continuousOn_diffCoeff H).mono (fun t ht => ht.1.le))
          fun t ht => (diffCoeff_pos H ht.1.le).ne'
      refine (hWi.const_mul (K / c0)).mono'
        ((hcf.aestronglyMeasurable measurableSet_Ioo).mul hWi.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hat := diffCoeff_pos H ht.1.le
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hat, abs_of_nonneg (hW0 t ht)]
      refine mul_le_mul_of_nonneg_right ?_ (hW0 t ht)
      rw [div_le_div_iff₀ hat hc0]
      calc |deriv m t| * c0 ≤ K * c0 := mul_le_mul_of_nonneg_right (hKb t ht) hc0.le
        _ ≤ K * diffCoeff m t := mul_le_mul_of_nonneg_left (hcd t ⟨ht.1.le, ht.2.le⟩).1 hK.le
    have h12i : IntegrableOn (fun t =>
        deriv m t * ((s - t) / OMA.S_mo_413848.intDiffusivity m t s) *
          gaussKernel (OMA.S_mo_413848.intDiffusivity m t s) (s - t) (-ε) +
        deriv m t * (ε / OMA.S_mo_413848.intDiffusivity m t s) *
          (1 / Real.sqrt (2 * Real.pi * OMA.S_mo_413848.intDiffusivity m t s)) *
          (Real.exp (-((-ε - (s - t)) ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s)) -
            Real.exp (-(ε ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s)))) (Ioo 0 s) :=
      h1i.add h2i
    have hsum12 := integral_add h1i h2i
    have hsum123 := integral_add h12i h3i
    refine (setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_).trans
      (hsum123.trans (congrArg (· + I3 s ε) hsum12))
    have hat : diffCoeff m t ≠ 0 := (diffCoeff_pos H ht.1.le).ne'
    dsimp only [Pi.add_apply, gaussDy, gaussKernel]
    field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  -- Part A: Continuity of `pyLeft` on `Ioi 0`
  · intro s0 (hs0 : 0 < s0)
    refine ContinuousAt.continuousWithinAt ?_
    unfold pyLeft
    have hnhds : Ioo (s0 / 2) (2 * s0) ∈ 𝓝 s0 :=
      Ioo_mem_nhds (half_lt_self hs0) (by linarith)
    -- Term 1: ∂_y p0(s, 0)
    have hc1 : ContinuousAt (fun s => ∫ x in Ioi (0 : ℝ), ρ x *
        gaussDy (OMA.S_mo_413848.intDiffusivity m 0 s) (x + s) 0) s0 := by
      set Alo := OMA.S_mo_413848.intDiffusivity m 0 (s0 / 2)
      have hAlo : 0 < Alo := intDiffusivity_pos H le_rfl (half_pos hs0)
      refine MeasureTheory.continuousAt_of_dominated ?_ ?_
        (H.hρ_int.const_mul (1 / (Alo * Real.sqrt (2 * Real.pi)))) ?_
      · filter_upwards [hnhds] with s _
        exact H.hρ_int.aestronglyMeasurable.mul
          (Continuous.aestronglyMeasurable (μ :=
            volume.restrict (Ioi 0)) (by unfold gaussDy gaussKernel; fun_prop : Continuous (fun x =>
            gaussDy (OMA.S_mo_413848.intDiffusivity m 0 s) (x + s) 0)))
      · filter_upwards [hnhds] with s hs
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hle : Alo ≤ OMA.S_mo_413848.intDiffusivity m 0 s :=
          intDiffusivity_mono H le_rfl le_rfl (half_pos hs0).le hs.1.le
        have hAs : 0 < OMA.S_mo_413848.intDiffusivity m 0 s := hAlo.trans_le hle
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (H.hρ_nonneg x hx.le), mul_comm]
        exact mul_le_mul_of_nonneg_right ((gaussDy_abs_le hAs _ _).trans
          (div_le_div_of_nonneg_left zero_le_one (by positivity)
            (mul_le_mul_of_nonneg_right hle (by positivity)))) (H.hρ_nonneg x hx.le)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
        have hcA : ContinuousAt (OMA.S_mo_413848.intDiffusivity m 0) s0 :=
          (continuousOn_intDiffusivity_zero H).continuousAt (Ici_mem_nhds hs0)
        have hA0 : 0 < OMA.S_mo_413848.intDiffusivity m 0 s0 := intDiffusivity_pos H le_rfl hs0
        unfold gaussDy gaussKernel
        refine continuousAt_const.mul ((ContinuousAt.neg (ContinuousAt.div
          (continuousAt_const.sub (continuousAt_const.add continuousAt_id)) hcA hA0.ne')).mul ?_)
        refine (continuousAt_const.div
          (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul hcA))
          (Real.sqrt_pos.mpr (mul_pos (by positivity) hA0)).ne').mul ?_
        exact Real.continuous_exp.continuousAt.comp (ContinuousAt.div
          (((continuousAt_const.sub (continuousAt_const.add continuousAt_id)).pow 2).neg)
          (continuousAt_const.mul hcA) (mul_pos two_pos hA0).ne')
    -- Term 2: I1(s, 0) via `t = s - u`
    have hc2 : ContinuousAt (fun s => I1 s 0) s0 := by
      obtain ⟨c0, C0, hc0, _, hcd⟩ := diffCoeff_bounds H (show (0 : ℝ) ≤ 2 * s0 by linarith)
      obtain ⟨K, hK, hKb⟩ := deriv_m_bound H (show (0 : ℝ) ≤ 2 * s0 by linarith)
      let R : ℝ → ℝ → ℝ := fun s u =>
        if u < s then
          deriv m (s - u) * (u / OMA.S_mo_413848.intDiffusivity m (s - u) s) *
            gaussKernel (OMA.S_mo_413848.intDiffusivity m (s - u) s) u 0
        else 0
      have hR_eq : ∀ s ∈ Ioo (s0 / 2) (2 * s0),
          I1 s 0 = ∫ u in Ioo (0 : ℝ) (2 * s0), R s u := fun s hs => by
        dsimp only [I1]
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
          ← integral_sub_left_eq_self _ volume s]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        by_cases hu : u ∈ Ioo (0 : ℝ) s
        · have h1 : s - u ∈ Ioo (0 : ℝ) s := ⟨by linarith [hu.2], by linarith [hu.1]⟩
          have h2 : u ∈ Ioo (0 : ℝ) (2 * s0) := ⟨hu.1, hu.2.trans hs.2⟩
          simp [R, h1, h2, hu.2, sub_sub_cancel]
        · have h1 : s - u ∉ Ioo (0 : ℝ) s := fun h => hu ⟨by linarith [h.2], by linarith [h.1]⟩
          by_cases h2 : u ∈ Ioo (0 : ℝ) (2 * s0)
          · have hnl : ¬ u < s := fun h => hu ⟨h2.1, h⟩
            simp [R, h1, h2, hnl]
          · simp [h1, h2]
      let bnd : ℝ → ℝ := fun u =>
        (K / (c0 * Real.sqrt (2 * Real.pi * c0))) * (1 / Real.sqrt u)
      have hbnd_i : IntegrableOn bnd (Ioo (0 : ℝ) (2 * s0)) := by
        have hi0 := (integrable_inv_sqrt_sub (show 0 < 2 * s0 by positivity)).1
        have hi1 : IntegrableOn (fun u : ℝ => 1 / Real.sqrt u) (Ioo (0 : ℝ) (2 * s0)) := by
          rw [← integrable_indicator_iff measurableSet_Ioo] at hi0 ⊢
          refine (hi0.comp_sub_left (2 * s0)).congr (Eventually.of_forall fun u => ?_)
          by_cases hu : u ∈ Ioo (0 : ℝ) (2 * s0)
          · have h1 : 2 * s0 - u ∈ Ioo (0 : ℝ) (2 * s0) :=
              ⟨by linarith [hu.2], by linarith [hu.1]⟩
            simp [hu, h1, sub_sub_cancel]
          · have h1 : 2 * s0 - u ∉ Ioo (0 : ℝ) (2 * s0) :=
              fun h => hu ⟨by linarith [h.2], by linarith [h.1]⟩
            simp [hu, h1]
        exact hi1.const_mul _
      have hcR : ContinuousAt (fun s => ∫ u in Ioo (0 : ℝ) (2 * s0), R s u) s0 := by
        refine MeasureTheory.continuousAt_of_dominated ?_ ?_ hbnd_i ?_
        · filter_upwards [hnhds] with s hs
          have hco : ContinuousOn (R s) (Ioo (0 : ℝ) s) := by
            have hcA : ContinuousOn
                (fun u => OMA.S_mo_413848.intDiffusivity m (s - u) s) (Ioo 0 s) := by
              have hsub0 : ContinuousOn
                  (fun u => OMA.S_mo_413848.intDiffusivity m 0 s -
                    OMA.S_mo_413848.intDiffusivity m 0 (s - u)) (Ioo 0 s) :=
                continuousOn_const.sub ((continuousOn_intDiffusivity_zero H).comp
                  (continuousOn_const.sub continuousOn_id)
                  (t := Ici (0 : ℝ)) fun u hu =>
                    show 0 ≤ s - u from by linarith [mem_Ioo.mp hu |>.2])
              exact hsub0.congr fun u hu =>
                intDiffusivity_eq_sub H (by linarith [hu.2]) (by linarith [hu.1])
            have hAp : ∀ u ∈ Ioo (0 : ℝ) s,
                0 < OMA.S_mo_413848.intDiffusivity m (s - u) s :=
              fun u hu => intDiffusivity_pos H (by linarith [hu.2]) (by linarith [hu.1])
            refine (ContinuousOn.mul (ContinuousOn.mul
              (ContinuousOn.comp (t := Ioo (0 : ℝ) s)
                ((continuousOn_deriv_m H).mono Ioo_subset_Ioi_self)
                (continuousOn_const.sub continuousOn_id)
                fun u hu => show s - u ∈ Ioo (0 : ℝ) s from
                  ⟨by linarith [mem_Ioo.mp hu |>.2], by linarith [mem_Ioo.mp hu |>.1]⟩)
              (ContinuousOn.div continuousOn_id hcA (fun u hu => (hAp u hu).ne'))) ?_).congr
              fun u hu => if_pos hu.2
            unfold gaussKernel
            refine (continuousOn_const.div
              (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hcA))
              (fun u hu => (Real.sqrt_pos.mpr (mul_pos (by positivity) (hAp u hu))).ne')).mul ?_
            exact Real.continuous_exp.comp_continuousOn (ContinuousOn.div
              (((continuousOn_const.sub continuousOn_id).pow 2).neg)
              (continuousOn_const.mul hcA) (fun u hu => by linarith [hAp u hu]))
          refine ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
            (hco.aestronglyMeasurable measurableSet_Ioo)).restrict.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          by_cases hul : u < s
          · rw [indicator_of_mem (mem_Ioo.mpr ⟨hu.1, hul⟩)]
          · rw [indicator_of_notMem (fun h => hul h.2)]; exact (if_neg hul).symm
        · filter_upwards [hnhds] with s hs
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          dsimp only [R]
          split_ifs with hul
          · have ht : s - u ∈ Ioo (0 : ℝ) s := ⟨by linarith, by linarith [hu.1]⟩
            have h := hI1_pt (s := s) hc0 (fun t ht' => hKb t ⟨ht'.1, ht'.2.trans hs.2⟩)
              (fun t ht' => (intDiffusivity_bounds H ht'.2.le
                (fun r hr => hcd r ⟨ht'.1.le.trans hr.1, hr.2.trans hs.2.le⟩) ht'.1.le).1)
              0 (s - u) ht
            rw [Real.norm_eq_abs]
            simpa [sub_sub_cancel, bnd] using h
          · rw [norm_zero]; dsimp only [bnd]; positivity
        · have hne : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) (2 * s0)), u ≠ s0 :=
            ae_restrict_of_ae (by rw [ae_iff]; simp)
          filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with u hu hne0
          rcases lt_or_gt_of_ne hne0 with hlt | hgt
          · have hsp : 0 < s0 - u := sub_pos.mpr hlt
            have hcdm : ContinuousAt (fun s => deriv m (s - u)) s0 :=
              ContinuousAt.comp (g := deriv m) (f := fun s : ℝ => s - u)
                ((continuousOn_deriv_m H).continuousAt (Ioi_mem_nhds hsp))
                (continuousAt_id.sub continuousAt_const)
            have hcA : ContinuousAt
                (fun s => OMA.S_mo_413848.intDiffusivity m (s - u) s) s0 := by
              have hsubA : ContinuousAt
                  (fun s => OMA.S_mo_413848.intDiffusivity m 0 (s - u)) s0 :=
                ContinuousAt.comp (g := OMA.S_mo_413848.intDiffusivity m 0)
                  (f := fun s : ℝ => s - u)
                  ((continuousOn_intDiffusivity_zero H).continuousAt (Ici_mem_nhds hsp))
                  (continuousAt_id.sub continuousAt_const)
              refine (((continuousOn_intDiffusivity_zero H).continuousAt
                (Ici_mem_nhds hs0)).sub hsubA).congr ?_
              filter_upwards [Ioi_mem_nhds hlt] with s hs
              have hsu : u < s := hs
              exact (intDiffusivity_eq_sub H (sub_pos.mpr hsu).le (by linarith [hu.1])).symm
            have hA0 : 0 < OMA.S_mo_413848.intDiffusivity m (s0 - u) s0 :=
              intDiffusivity_pos H hsp.le (by linarith [hu.1])
            have hcg : ContinuousAt (fun s =>
                gaussKernel (OMA.S_mo_413848.intDiffusivity m (s - u) s) u 0) s0 := by
              unfold gaussKernel
              refine (continuousAt_const.div
                (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul hcA))
                (Real.sqrt_pos.mpr (mul_pos (by positivity) hA0)).ne').mul ?_
              exact Real.continuous_exp.continuousAt.comp
                (continuousAt_const.div (continuousAt_const.mul hcA) (mul_pos two_pos hA0).ne')
            have hcu : ContinuousAt (fun _ : ℝ => u) s0 := continuousAt_const
            refine ((hcdm.mul (hcu.div hcA hA0.ne')).mul hcg).congr ?_
            filter_upwards [Ioi_mem_nhds hlt] with s hs
            exact (if_pos hs).symm
          · exact continuousAt_const.congr (by
              filter_upwards [Iio_mem_nhds hgt] with s hs
              exact (if_neg (not_lt.mpr (mem_Iio.mp hs).le)).symm)
      exact hcR.congr (by filter_upwards [hnhds] with s hs; exact (hR_eq s hs).symm)
    have hc2' : ContinuousAt (fun s => ∫ t in Ioo (0 : ℝ) s, deriv m t *
        ((s - t) / OMA.S_mo_413848.intDiffusivity m t s) *
        gaussKernel (OMA.S_mo_413848.intDiffusivity m t s) (s - t) 0) s0 := by
      simpa [I1] using hc2
    -- Term 3: deriv m s / diffCoeff m s
    have hc3 : ContinuousAt (fun s => deriv m s / diffCoeff m s) s0 :=
      ((continuousOn_deriv_m H).continuousAt (Ioi_mem_nhds hs0)).div
        ((continuousOn_diffCoeff H).continuousAt (Ici_mem_nhds hs0))
        (diffCoeff_pos H hs0.le).ne'
    exact (hc1.add hc2').add hc3
  -- Part B: `Tendsto (fun ε => deriv (p s) (-ε)) (𝓝[>] 0) (𝓝 (pyLeft ρ m s))`
  · intro s hs
    obtain ⟨c0, C0, hc0, _, hcd⟩ := diffCoeff_bounds H hs.le
    obtain ⟨K, hK, hKb⟩ := deriv_m_bound H hs.le
    have hAb : ∀ t ∈ Ioo (0 : ℝ) s, c0 * (s - t) ≤ OMA.S_mo_413848.intDiffusivity m t s :=
      fun t ht => (intDiffusivity_bounds H ht.2.le
        (fun u hu => hcd u ⟨ht.1.le.trans hu.1, hu.2⟩) ht.1.le).1
    have hisq := (integrable_inv_sqrt_sub hs).1
    have hcA : ContinuousOn (fun t => OMA.S_mo_413848.intDiffusivity m t s) (Ioo 0 s) :=
      fun t ht => (hasDerivAt_intDiffusivity_left H ht.1 ht.2).continuousAt.continuousWithinAt
    have hAp : ∀ t ∈ Ioo (0 : ℝ) s, 0 < OMA.S_mo_413848.intDiffusivity m t s :=
      fun t ht => intDiffusivity_pos H ht.1.le ht.2
    -- t0: ∂_y p0(s, -ε) → ∂_y p0(s, 0)
    have ht0 : Tendsto (fun ε : ℝ => ∫ x in Ioi (0 : ℝ), ρ x *
        gaussDy (OMA.S_mo_413848.intDiffusivity m 0 s) (x + s) (-ε))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ x in Ioi (0 : ℝ), ρ x *
          gaussDy (OMA.S_mo_413848.intDiffusivity m 0 s) (x + s) 0)) := by
      have hc := (p0_derivs H hs 0).2.1.continuousAt
      have hneg0 : Tendsto (fun ε : ℝ => -ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      exact hc.tendsto.comp hneg0
    -- t1: I1 s ε → I1 s 0
    have ht1 : Tendsto (I1 s) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ t in Ioo (0 : ℝ) s, deriv m t *
          ((s - t) / OMA.S_mo_413848.intDiffusivity m t s) *
          gaussKernel (OMA.S_mo_413848.intDiffusivity m t s) (s - t) 0)) := by
      refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
        (hisq.const_mul (K / (c0 * Real.sqrt (2 * Real.pi * c0)))) ?_
      · filter_upwards [self_mem_nhdsWithin] with ε _
        have hco : ContinuousOn (fun t => deriv m t *
            ((s - t) / OMA.S_mo_413848.intDiffusivity m t s) *
            gaussKernel (OMA.S_mo_413848.intDiffusivity m t s) (s - t) (-ε)) (Ioo 0 s) := by
          refine (((continuousOn_deriv_m H).mono Ioo_subset_Ioi_self).mul
            ((continuousOn_const.sub continuousOn_id).div hcA
              (fun t ht => (hAp t ht).ne'))).mul ?_
          unfold gaussKernel
          refine (continuousOn_const.div
            (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hcA))
            (fun t ht => (Real.sqrt_pos.mpr (mul_pos (by positivity) (hAp t ht))).ne')).mul ?_
          exact Real.continuous_exp.comp_continuousOn (ContinuousOn.div
            (((continuousOn_const.sub (continuousOn_const.sub continuousOn_id)).pow 2).neg)
            (continuousOn_const.mul hcA) (fun t ht => by linarith [hAp t ht]))
        exact hco.aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [self_mem_nhdsWithin] with ε _
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_eq_abs]; exact hI1_pt hc0 hKb hAb ε t ht
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hc : Continuous (fun ε : ℝ => deriv m t *
            ((s - t) / OMA.S_mo_413848.intDiffusivity m t s) *
            gaussKernel (OMA.S_mo_413848.intDiffusivity m t s) (s - t) (-ε)) := by
          unfold gaussKernel; fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    -- t2: I2 s ε → 0
    have ht2 : Tendsto (I2 s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ in Ioo (0 : ℝ) s, (0 : ℝ) := by simp
      change Tendsto (fun ε : ℝ => ∫ t in Ioo (0 : ℝ) s, deriv m t *
        (ε / OMA.S_mo_413848.intDiffusivity m t s) *
        (1 / Real.sqrt (2 * Real.pi * OMA.S_mo_413848.intDiffusivity m t s)) *
        (Real.exp (-((-ε - (s - t)) ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s)) -
          Real.exp (-(ε ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s))))
        (𝓝[>] (0 : ℝ)) (𝓝 0)
      rw [show (𝓝 (0 : ℝ)) = 𝓝 (∫ _ in Ioo (0 : ℝ) s, (0 : ℝ)) from congrArg 𝓝 h0]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun t => (2 * K / (c0 * Real.sqrt (2 * Real.pi * c0))) * (1 / Real.sqrt (s - t)) +
          K / (2 * c0 ^ 2 * Real.sqrt (2 * Real.pi))) ?_ ?_
        ((hisq.const_mul (2 * K / (c0 * Real.sqrt (2 * Real.pi * c0)))).add
          (integrableOn_const (hs := measure_Ioo_lt_top.ne))) ?_
      · filter_upwards [self_mem_nhdsWithin] with ε _
        have hco : ContinuousOn (fun t => deriv m t *
            (ε / OMA.S_mo_413848.intDiffusivity m t s) *
            (1 / Real.sqrt (2 * Real.pi * OMA.S_mo_413848.intDiffusivity m t s)) *
            (Real.exp (-((-ε - (s - t)) ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s)) -
              Real.exp (-(ε ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s)))) (Ioo 0 s) := by
          refine ((((continuousOn_deriv_m H).mono Ioo_subset_Ioi_self).mul
            (continuousOn_const.div hcA (fun t ht => (hAp t ht).ne'))).mul
            (continuousOn_const.div
              (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hcA))
              (fun t ht => (Real.sqrt_pos.mpr (mul_pos (by positivity) (hAp t ht))).ne'))).mul
            (ContinuousOn.sub ?_ ?_)
          · exact Real.continuous_exp.comp_continuousOn (ContinuousOn.div
              (((continuousOn_const.sub (continuousOn_const.sub continuousOn_id)).pow 2).neg)
              (continuousOn_const.mul hcA) (fun t ht => by linarith [hAp t ht]))
          · exact Real.continuous_exp.comp_continuousOn (continuousOn_const.div
              (continuousOn_const.mul hcA) (fun t ht => by linarith [hAp t ht]))
        exact hco.aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_eq_abs]; exact hI2_pt hc0 hKb hAb ε hε t ht
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hc : Continuous (fun ε : ℝ => deriv m t *
            (ε / OMA.S_mo_413848.intDiffusivity m t s) *
            (1 / Real.sqrt (2 * Real.pi * OMA.S_mo_413848.intDiffusivity m t s)) *
            (Real.exp (-((-ε - (s - t)) ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s)) -
              Real.exp (-(ε ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s)))) := by
          fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    -- t3: I3 s ε → deriv m s / diffCoeff m s
    have ht3 : Tendsto (I3 s) (𝓝[>] (0 : ℝ)) (𝓝 (deriv m s / diffCoeff m s)) := by
      let f : ℝ → ℝ := fun t => deriv m t / diffCoeff m t
      have hfc : ContinuousAt f s :=
        ((continuousOn_deriv_m H).continuousAt (Ioi_mem_nhds hs)).div
          ((continuousOn_diffCoeff H).continuousAt (Ici_mem_nhds hs))
          (diffCoeff_pos H hs.le).ne'
      have hfb : ∀ t ∈ Ioo (0 : ℝ) s, |f t - f s| ≤ 2 * (K / c0) + |f s| := fun t ht => by
        have hat := diffCoeff_pos H ht.1.le
        have hft : |f t| ≤ K / c0 := by
          dsimp only [f]; rw [abs_div, abs_of_pos hat, div_le_div_iff₀ hat hc0]
          calc |deriv m t| * c0 ≤ K * c0 := mul_le_mul_of_nonneg_right (hKb t ht) hc0.le
            _ ≤ K * diffCoeff m t :=
                mul_le_mul_of_nonneg_left (hcd t ⟨ht.1.le, ht.2.le⟩).1 hK.le
        have := abs_sub (f t) (f s)
        have : 0 < K / c0 := by positivity
        linarith
      rw [Metric.tendsto_nhds]
      intro η hη
      rw [Metric.continuousAt_iff] at hfc
      obtain ⟨δ, hδ, hδb⟩ := hfc (η / 3) (by positivity)
      set t1 := max (s / 2) (s - δ / 2)
      have ht1_pos : 0 < t1 := lt_of_lt_of_le (half_pos hs) (le_max_left _ _)
      have ht1_lt : t1 < s := max_lt (half_lt_self hs) (by linarith)
      have ht1_near : ∀ t ∈ Ioo t1 s, |f t - f s| ≤ η / 3 := fun t ht => by
        have hlt : |t - s| < δ := by
          rw [abs_of_neg (by linarith [ht.2])]
          have : s - δ / 2 < t := lt_of_le_of_lt (le_max_right _ _) ht.1
          linarith
        exact (hδb hlt).le
      have hw_lim : ∀ r : ℝ, 0 ≤ r → r < s →
          Tendsto (fun ε : ℝ => 2 * (1 - OMA.S_mo_413848.stdNormalCDF
            (ε / Real.sqrt (OMA.S_mo_413848.intDiffusivity m r s))))
            (𝓝[>] (0 : ℝ)) (𝓝 1) := fun r hr hrs => by
        have hc : Continuous (fun ε : ℝ => 2 * (1 - OMA.S_mo_413848.stdNormalCDF
            (ε / Real.sqrt (OMA.S_mo_413848.intDiffusivity m r s)))) :=
          continuous_const.mul (continuous_const.sub
            (continuous_stdNormalCDF.comp (continuous_id.div_const _)))
        have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        have hv : 2 * (1 - OMA.S_mo_413848.stdNormalCDF
            (0 / Real.sqrt (OMA.S_mo_413848.intDiffusivity m r s))) = 1 := by
          rw [zero_div, stdNormalCDF_zero]; norm_num
        rwa [hv] at h0
      have hev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          |f s| * |2 * (1 - OMA.S_mo_413848.stdNormalCDF
            (ε / Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 s))) - 1| < η / 3 := by
        have h := Metric.tendsto_nhds.mp (hw_lim 0 le_rfl hs)
          ((η / 3) / (|f s| + 1)) (by positivity)
        filter_upwards [h] with ε hε
        rw [Real.dist_eq] at hε
        calc |f s| * |2 * (1 - OMA.S_mo_413848.stdNormalCDF
              (ε / Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 s))) - 1|
            ≤ (|f s| + 1) * |2 * (1 - OMA.S_mo_413848.stdNormalCDF
              (ε / Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 s))) - 1| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < (|f s| + 1) * ((η / 3) / (|f s| + 1)) :=
              mul_lt_mul_of_pos_left hε (by positivity)
          _ = η / 3 := mul_div_cancel₀ _ (by positivity)
      set Mf := 2 * (K / c0) + |f s|
      have hMf : 0 < Mf := by positivity
      have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Mf * |(2 * (1 - OMA.S_mo_413848.stdNormalCDF
              (ε / Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 s)))) -
            (2 * (1 - OMA.S_mo_413848.stdNormalCDF
              (ε / Real.sqrt (OMA.S_mo_413848.intDiffusivity m t1 s))))| < η / 3 := by
        have hdiff := (hw_lim 0 le_rfl hs).sub (hw_lim t1 ht1_pos.le ht1_lt)
        rw [sub_self] at hdiff
        have h := Metric.tendsto_nhds.mp hdiff ((η / 3) / Mf) (by positivity)
        filter_upwards [h] with ε hε
        rw [Real.dist_eq, sub_zero] at hε
        exact (mul_lt_mul_of_pos_left hε hMf).trans_eq (mul_div_cancel₀ _ hMf.ne')
      filter_upwards [self_mem_nhdsWithin, hev1, hev2] with ε hε h1 h2
      rw [Real.dist_eq]
      let W : ℝ → ℝ := fun t =>
        diffCoeff m t * (ε / OMA.S_mo_413848.intDiffusivity m t s) *
          (1 / Real.sqrt (2 * Real.pi * OMA.S_mo_413848.intDiffusivity m t s)) *
          Real.exp (-(ε ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s))
      obtain ⟨hW0i, hW0p, hW0v, _⟩ := single_layer_weight_integral H hs hε le_rfl hs
      obtain ⟨hW1i, hW1p, hW1v, hW1le⟩ := single_layer_weight_integral H hs hε ht1_pos.le ht1_lt
      have hfWi : IntegrableOn (fun t => f t * W t) (Ioo 0 s) := by
        have hcf : ContinuousOn f (Ioo 0 s) :=
          ((continuousOn_deriv_m H).mono Ioo_subset_Ioi_self).div
            ((continuousOn_diffCoeff H).mono (fun t ht => ht.1.le))
            fun t ht => (diffCoeff_pos H ht.1.le).ne'
        refine (hW0i.const_mul (K / c0)).mono'
          ((hcf.aestronglyMeasurable measurableSet_Ioo).mul hW0i.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hat := diffCoeff_pos H ht.1.le
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW0p t ht)]
        refine mul_le_mul_of_nonneg_right ?_ (hW0p t ht)
        dsimp only [f]; rw [abs_div, abs_of_pos hat, div_le_div_iff₀ hat hc0]
        calc |deriv m t| * c0 ≤ K * c0 := mul_le_mul_of_nonneg_right (hKb t ht) hc0.le
          _ ≤ K * diffCoeff m t :=
              mul_le_mul_of_nonneg_left (hcd t ⟨ht.1.le, ht.2.le⟩).1 hK.le
      have hdiff_i : IntegrableOn (fun t => (f t - f s) * W t) (Ioo 0 s) :=
        (hfWi.sub (hW0i.const_mul (f s))).congr_fun (fun t _ =>
          (sub_mul _ _ _).symm) measurableSet_Ioo
      have hrew : I3 s ε - f s =
          (∫ t in Ioo (0 : ℝ) s, (f t - f s) * W t) +
            f s * ((∫ t in Ioo (0 : ℝ) s, W t) - 1) := by
        have : (∫ t in Ioo (0 : ℝ) s, (f t - f s) * W t) =
            I3 s ε - f s * (∫ t in Ioo (0 : ℝ) s, W t) := by
          simp_rw [sub_mul]
          rw [integral_sub hfWi (hW0i.const_mul (f s)), integral_const_mul]
        rw [this]; ring
      have hsplit_set : Ioo (0 : ℝ) s = Ioo (0 : ℝ) t1 ∪ (Ioc (0 : ℝ) t1 ∩ {t1}) ∪ Ioo t1 s := by
        ext t; simp only [mem_union, mem_inter_iff, mem_Ioo, mem_Ioc, mem_singleton_iff]
        constructor
        · intro ht
          rcases lt_trichotomy t t1 with h | rfl | h
          · exact Or.inl (Or.inl ⟨ht.1, h⟩)
          · exact Or.inl (Or.inr ⟨⟨ht.1, le_rfl⟩, rfl⟩)
          · exact Or.inr ⟨h, ht.2⟩
        · rintro ((h | ⟨_, rfl⟩) | h)
          · exact ⟨h.1, h.2.trans ht1_lt⟩
          · exact ⟨ht1_pos, ht1_lt⟩
          · exact ⟨ht1_pos.trans h.1, h.2⟩
      have hsplit_int : ∀ (g : ℝ → ℝ), IntegrableOn g (Ioo 0 s) →
          (∫ t in Ioo (0 : ℝ) s, g t) =
            (∫ t in Ioo (0 : ℝ) t1, g t) + (∫ t in Ioo t1 s, g t) := fun g hg => by
        have hu : Ioo (0 : ℝ) s = Ioc (0 : ℝ) t1 ∪ Ioo t1 s := by
          ext t; simp only [mem_union, mem_Ioo, mem_Ioc]
          exact ⟨fun h => (le_or_gt t t1).imp (fun hl => ⟨h.1, hl⟩) (fun hr => ⟨hr, h.2⟩),
            fun h => h.elim (fun hl => ⟨hl.1, lt_of_le_of_lt hl.2 ht1_lt⟩)
              (fun hr => ⟨ht1_pos.trans hr.1, hr.2⟩)⟩
        have hdisj : Disjoint (Ioc (0 : ℝ) t1) (Ioo t1 s) :=
          Set.disjoint_left.mpr fun t h1 h2 => not_lt.mpr h1.2 h2.1
        rw [hu, setIntegral_union hdisj measurableSet_Ioo
          (hg.mono_set (by rw [hu]; exact subset_union_left))
          (hg.mono_set (by rw [hu]; exact subset_union_right)),
          integral_Ioc_eq_integral_Ioo]
      have hW_low : ∫ t in Ioo (0 : ℝ) t1, W t =
          (∫ t in Ioo (0 : ℝ) s, W t) - (∫ t in Ioo t1 s, W t) := by
        linarith [hsplit_int W hW0i]
      have hb_low : |∫ t in Ioo (0 : ℝ) t1, (f t - f s) * W t| ≤
          Mf * (∫ t in Ioo (0 : ℝ) t1, W t) := by
        have hsub : Ioo (0 : ℝ) t1 ⊆ Ioo (0 : ℝ) s := fun t ht => ⟨ht.1, ht.2.trans ht1_lt⟩
        calc |∫ t in Ioo (0 : ℝ) t1, (f t - f s) * W t|
            ≤ ∫ t in Ioo (0 : ℝ) t1, |(f t - f s) * W t| := by
              simpa [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (f := fun t => (f t - f s) * W t)
                  (μ := volume.restrict (Ioo 0 t1))
          _ ≤ ∫ t in Ioo (0 : ℝ) t1, Mf * W t :=
              setIntegral_mono_on (hdiff_i.mono_set hsub).abs
                ((hW0i.mono_set hsub).const_mul Mf) measurableSet_Ioo fun t ht => by
                  rw [abs_mul, abs_of_nonneg (hW0p t (hsub ht))]
                  exact mul_le_mul_of_nonneg_right (hfb t (hsub ht)) (hW0p t (hsub ht))
          _ = Mf * (∫ t in Ioo (0 : ℝ) t1, W t) := integral_const_mul _ _
      have hb_hi : |∫ t in Ioo t1 s, (f t - f s) * W t| ≤ η / 3 := by
        have hsub : Ioo t1 s ⊆ Ioo (0 : ℝ) s := fun t ht => ⟨ht1_pos.trans ht.1, ht.2⟩
        calc |∫ t in Ioo t1 s, (f t - f s) * W t|
            ≤ ∫ t in Ioo t1 s, |(f t - f s) * W t| := by
              simpa [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (f := fun t => (f t - f s) * W t)
                  (μ := volume.restrict (Ioo t1 s))
          _ ≤ ∫ t in Ioo t1 s, (η / 3) * W t :=
              setIntegral_mono_on (hdiff_i.mono_set hsub).abs (hW1i.const_mul _)
                measurableSet_Ioo fun t ht => by
                  rw [abs_mul, abs_of_nonneg (hW1p t ht)]
                  exact mul_le_mul_of_nonneg_right (ht1_near t ht) (hW1p t ht)
          _ = (η / 3) * (∫ t in Ioo t1 s, W t) := integral_const_mul _ _
          _ ≤ η / 3 := mul_le_of_le_one_right (by positivity) hW1le
      have hb_low' : |∫ t in Ioo (0 : ℝ) t1, (f t - f s) * W t| < η / 3 := by
        refine lt_of_le_of_lt hb_low ?_
        have hnn : 0 ≤ ∫ t in Ioo (0 : ℝ) t1, W t :=
          setIntegral_nonneg measurableSet_Ioo fun t ht => hW0p t ⟨ht.1, ht.2.trans ht1_lt⟩
        have : ∫ t in Ioo (0 : ℝ) t1, W t = |∫ t in Ioo (0 : ℝ) t1, W t| :=
          (abs_of_nonneg hnn).symm
        rw [this, hW_low, hW0v, hW1v]
        exact h2
      have hb_tail : |f s * ((∫ t in Ioo (0 : ℝ) s, W t) - 1)| < η / 3 := by
        rw [abs_mul, hW0v]; exact h1
      rw [hrew, hsplit_int _ hdiff_i]
      have htri1 := abs_add_le
        ((∫ t in Ioo (0 : ℝ) t1, (f t - f s) * W t) + (∫ t in Ioo t1 s, (f t - f s) * W t))
        (f s * ((∫ t in Ioo (0 : ℝ) s, W t) - 1))
      have htri2 := abs_add_le
        (∫ t in Ioo (0 : ℝ) t1, (f t - f s) * W t) (∫ t in Ioo t1 s, (f t - f s) * W t)
      linarith
    have hsum := ((ht0.add ht1).add ht2).add ht3
    have hlim_eq :
        ((∫ x in Ioi (0 : ℝ), ρ x *
            gaussDy (OMA.S_mo_413848.intDiffusivity m 0 s) (x + s) 0) +
          (∫ t in Ioo (0 : ℝ) s, deriv m t *
            ((s - t) / OMA.S_mo_413848.intDiffusivity m t s) *
            gaussKernel (OMA.S_mo_413848.intDiffusivity m t s) (s - t) 0) + 0) +
          deriv m s / diffCoeff m s = pyLeft ρ m s := by
      unfold pyLeft; ring
    rw [hlim_eq] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hpy := (p_interior_pde H hs (neg_ne_zero.mpr hε.ne')).2.2.2.2.1
    rw [hpy, hdecomp hs hε]; ring
  -- Part C: Uniform bound on `|p s (-ε)|` and `|deriv (p s) (-ε)|` on `[s1, s2] × (0, 1)`
  · intro s1 s2 hs1 hs12
    have hs2 : 0 < s2 := lt_of_lt_of_le hs1 hs12
    obtain ⟨c0, C0, hc0, _, hcd⟩ := diffCoeff_bounds H hs2.le
    obtain ⟨K, hK, hKb⟩ := deriv_m_bound H hs2.le
    set Alo := OMA.S_mo_413848.intDiffusivity m 0 s1
    have hAlo : 0 < Alo := intDiffusivity_pos H le_rfl hs1
    set Up := 1 / Real.sqrt (2 * Real.pi * Alo) +
      (K / Real.sqrt (2 * Real.pi * c0)) * (2 * Real.sqrt s2)
    set Ud := 1 / (Alo * Real.sqrt (2 * Real.pi)) +
      (3 * K / (c0 * Real.sqrt (2 * Real.pi * c0))) * (2 * Real.sqrt s2) +
      s2 * (K / (2 * c0 ^ 2 * Real.sqrt (2 * Real.pi))) + K / c0
    refine ⟨Up + Ud, by positivity, fun s hs ε hε => ?_⟩
    have hs0 : 0 < s := lt_of_lt_of_le hs1 hs.1
    have hAlo_le : Alo ≤ OMA.S_mo_413848.intDiffusivity m 0 s :=
      intDiffusivity_mono H le_rfl le_rfl hs1.le hs.1
    have hA0 : 0 < OMA.S_mo_413848.intDiffusivity m 0 s := hAlo.trans_le hAlo_le
    have hAb : ∀ t ∈ Ioo (0 : ℝ) s, c0 * (s - t) ≤ OMA.S_mo_413848.intDiffusivity m t s :=
      fun t ht => (intDiffusivity_bounds H ht.2.le
        (fun u hu => hcd u ⟨ht.1.le.trans hu.1, hu.2.trans hs.2⟩) ht.1.le).1
    have hKbs : ∀ t ∈ Ioo (0 : ℝ) s, |deriv m t| ≤ K :=
      fun t ht => hKb t ⟨ht.1, ht.2.trans_le hs.2⟩
    obtain ⟨hisq, hsq_val⟩ := integrable_inv_sqrt_sub hs0
    have hss : Real.sqrt s ≤ Real.sqrt s2 := Real.sqrt_le_sqrt hs.2
    -- Bound on `|p s (-ε)|`
    have hp_b : |OMA.S_mo_413848.candidateDensity ρ m s (-ε)| ≤ Up := by
      rw [p_eq_add ρ m hs0 (-ε)]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · dsimp only [p0]
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hbi : IntegrableOn
            (fun x => ρ x * (1 / Real.sqrt (2 * Real.pi * Alo))) (Ioi 0) :=
          H.hρ_int.mul_const _
        have hle : ∀ x ∈ Ioi (0 : ℝ),
            ‖ρ x * OMA.S_mo_413848.heatDriftKernel m 0 x s (-ε)‖ ≤
              ρ x * (1 / Real.sqrt (2 * Real.pi * Alo)) := fun x hx => by
          rw [heatDriftKernel_eq, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (H.hρ_nonneg x hx.le), abs_of_nonneg (gaussKernel_nonneg hA0 _ _)]
          exact mul_le_mul_of_nonneg_left ((gaussKernel_le hA0 _ _).trans
            (one_div_le_one_div_of_le (by positivity)
              (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hAlo_le (by positivity)))))
                (H.hρ_nonneg x hx.le)
        calc ∫ x in Ioi (0 : ℝ), ‖ρ x * OMA.S_mo_413848.heatDriftKernel m 0 x s (-ε)‖
            ≤ ∫ x in Ioi (0 : ℝ), ρ x * (1 / Real.sqrt (2 * Real.pi * Alo)) := by
              by_cases hi : IntegrableOn
                  (fun x => ‖ρ x * OMA.S_mo_413848.heatDriftKernel m 0 x s (-ε)‖) (Ioi 0)
              · exact setIntegral_mono_on hi hbi measurableSet_Ioi hle
              · rw [integral_undef hi]
                exact setIntegral_nonneg measurableSet_Ioi fun x hx =>
                  mul_nonneg (H.hρ_nonneg x hx.le) (by positivity)
          _ = 1 / Real.sqrt (2 * Real.pi * Alo) := by
              rw [integral_mul_const, H.hρ_mass, one_mul]
      · dsimp only [qTerm]
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        set Cq := K / Real.sqrt (2 * Real.pi * c0)
        calc ∫ t in Ioo (0 : ℝ) s,
              ‖deriv m t * OMA.S_mo_413848.heatDriftKernel m t 0 s (-ε)‖
            ≤ ∫ t in Ioo (0 : ℝ) s, Cq * (1 / Real.sqrt (s - t)) := by
              by_cases hi : IntegrableOn
                  (fun t => ‖deriv m t * OMA.S_mo_413848.heatDriftKernel m t 0 s (-ε)‖)
                  (Ioo 0 s)
              · refine setIntegral_mono_on hi (hisq.const_mul Cq) measurableSet_Ioo fun t ht => ?_
                have hAt := intDiffusivity_pos H ht.1.le ht.2
                rw [heatDriftKernel_eq, Real.norm_eq_abs, abs_mul,
                  abs_of_nonneg (gaussKernel_nonneg hAt _ _)]
                have h2 : gaussKernel (OMA.S_mo_413848.intDiffusivity m t s) (0 + (s - t)) (-ε) ≤
                    (1 / Real.sqrt (2 * Real.pi * c0)) * (1 / Real.sqrt (s - t)) := by
                  refine (gaussKernel_le hAt _ _).trans ?_
                  have hst_p : 0 < s - t := sub_pos.mpr ht.2
                  have hlep : 2 * Real.pi * c0 * (s - t) ≤
                      2 * Real.pi * OMA.S_mo_413848.intDiffusivity m t s := by
                    rw [mul_assoc (2 * Real.pi) c0]
                    exact mul_le_mul_of_nonneg_left (hAb t ht) (by positivity)
                  refine (one_div_le_one_div_of_le (by positivity)
                    (Real.sqrt_le_sqrt hlep)).trans_eq ?_
                  rw [Real.sqrt_mul (by positivity) (s - t)]; ring
                calc |deriv m t| *
                      gaussKernel (OMA.S_mo_413848.intDiffusivity m t s) (0 + (s - t)) (-ε)
                    ≤ K * ((1 / Real.sqrt (2 * Real.pi * c0)) * (1 / Real.sqrt (s - t))) :=
                      mul_le_mul (hKbs t ht) h2 (gaussKernel_nonneg hAt _ _) hK.le
                  _ = Cq * (1 / Real.sqrt (s - t)) := by dsimp only [Cq]; ring
              · rw [integral_undef hi]
                exact setIntegral_nonneg measurableSet_Ioo fun t ht => by
                  have : 0 < s - t := sub_pos.mpr ht.2
                  positivity
          _ = Cq * (2 * Real.sqrt s) := by rw [integral_const_mul, hsq_val]
          _ ≤ Cq * (2 * Real.sqrt s2) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    -- Bound on `|deriv (p s) (-ε)|`
    have hd_b : |deriv (OMA.S_mo_413848.candidateDensity ρ m s) (-ε)| ≤ Ud := by
      rw [(p_interior_pde H hs0 (neg_ne_zero.mpr hε.1.ne')).2.2.2.2.1, hdecomp hs0 hε.1]
      have hb0 : |∫ x in Ioi (0 : ℝ), ρ x *
          gaussDy (OMA.S_mo_413848.intDiffusivity m 0 s) (x + s) (-ε)| ≤
          1 / (Alo * Real.sqrt (2 * Real.pi)) := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        calc ∫ x in Ioi (0 : ℝ),
              ‖ρ x * gaussDy (OMA.S_mo_413848.intDiffusivity m 0 s) (x + s) (-ε)‖
            ≤ ∫ x in Ioi (0 : ℝ), ρ x * (1 / (Alo * Real.sqrt (2 * Real.pi))) := by
              by_cases hi : IntegrableOn (fun x =>
                  ‖ρ x * gaussDy (OMA.S_mo_413848.intDiffusivity m 0 s) (x + s) (-ε)‖) (Ioi 0)
              · refine setIntegral_mono_on hi (H.hρ_int.mul_const _) measurableSet_Ioi
                  fun x hx => ?_
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (H.hρ_nonneg x hx.le)]
                exact mul_le_mul_of_nonneg_left ((gaussDy_abs_le hA0 _ _).trans
                  (div_le_div_of_nonneg_left zero_le_one (by positivity)
                    (mul_le_mul_of_nonneg_right hAlo_le (by positivity))))
                  (H.hρ_nonneg x hx.le)
              · rw [integral_undef hi]
                exact setIntegral_nonneg measurableSet_Ioi fun x hx =>
                  mul_nonneg (H.hρ_nonneg x hx.le) (by positivity)
          _ = 1 / (Alo * Real.sqrt (2 * Real.pi)) := by
              rw [integral_mul_const, H.hρ_mass, one_mul]
      have hb1 : |I1 s ε| ≤
          (K / (c0 * Real.sqrt (2 * Real.pi * c0))) * (2 * Real.sqrt s2) := by
        dsimp only [I1]; rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        set C1 := K / (c0 * Real.sqrt (2 * Real.pi * c0))
        calc ∫ t in Ioo (0 : ℝ) s, ‖deriv m t *
              ((s - t) / OMA.S_mo_413848.intDiffusivity m t s) *
              gaussKernel (OMA.S_mo_413848.intDiffusivity m t s) (s - t) (-ε)‖
            ≤ ∫ t in Ioo (0 : ℝ) s, C1 * (1 / Real.sqrt (s - t)) := by
              by_cases hi : IntegrableOn (fun t => ‖deriv m t *
                  ((s - t) / OMA.S_mo_413848.intDiffusivity m t s) *
                  gaussKernel (OMA.S_mo_413848.intDiffusivity m t s) (s - t) (-ε)‖) (Ioo 0 s)
              · refine setIntegral_mono_on hi (hisq.const_mul C1) measurableSet_Ioo fun t ht => ?_
                rw [Real.norm_eq_abs]; exact hI1_pt hc0 hKbs hAb ε t ht
              · rw [integral_undef hi]
                exact setIntegral_nonneg measurableSet_Ioo fun t ht => by
                  have : 0 < s - t := sub_pos.mpr ht.2; positivity
          _ = C1 * (2 * Real.sqrt s) := by rw [integral_const_mul, hsq_val]
          _ ≤ C1 * (2 * Real.sqrt s2) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hb2 : |I2 s ε| ≤
          (2 * K / (c0 * Real.sqrt (2 * Real.pi * c0))) * (2 * Real.sqrt s2) +
            s2 * (K / (2 * c0 ^ 2 * Real.sqrt (2 * Real.pi))) := by
        dsimp only [I2]; rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        set C1 := 2 * K / (c0 * Real.sqrt (2 * Real.pi * c0))
        set C2 := K / (2 * c0 ^ 2 * Real.sqrt (2 * Real.pi))
        calc ∫ t in Ioo (0 : ℝ) s, ‖deriv m t *
              (ε / OMA.S_mo_413848.intDiffusivity m t s) *
              (1 / Real.sqrt (2 * Real.pi * OMA.S_mo_413848.intDiffusivity m t s)) *
              (Real.exp (-((-ε - (s - t)) ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s)) -
                Real.exp (-(ε ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s)))‖
            ≤ ∫ t in Ioo (0 : ℝ) s, (C1 * (1 / Real.sqrt (s - t)) + C2) := by
              by_cases hi : IntegrableOn (fun t => ‖deriv m t *
                  (ε / OMA.S_mo_413848.intDiffusivity m t s) *
                  (1 / Real.sqrt (2 * Real.pi * OMA.S_mo_413848.intDiffusivity m t s)) *
                  (Real.exp (-((-ε - (s - t)) ^ 2) /
                      (2 * OMA.S_mo_413848.intDiffusivity m t s)) -
                    Real.exp (-(ε ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s)))‖) (Ioo 0 s)
              · refine setIntegral_mono_on hi ((hisq.const_mul C1).add (by simp))
                  measurableSet_Ioo fun t ht => ?_
                rw [Real.norm_eq_abs]; exact hI2_pt hc0 hKbs hAb ε hε.1 t ht
              · rw [integral_undef hi]
                exact setIntegral_nonneg measurableSet_Ioo fun t ht => by
                  have : 0 < s - t := sub_pos.mpr ht.2; positivity
          _ = C1 * (2 * Real.sqrt s) + s * C2 := by
              rw [integral_add (hisq.const_mul C1) (integrableOn_const (hs :=
                measure_Ioo_lt_top.ne)),
                integral_const_mul, hsq_val, MeasureTheory.setIntegral_const, smul_eq_mul,
                Real.volume_real_Ioo, sub_zero, max_eq_left hs0.le]
          _ ≤ C1 * (2 * Real.sqrt s2) + s2 * C2 :=
              add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
                (mul_le_mul_of_nonneg_right hs.2 (by positivity))
      have hb3 : |I3 s ε| ≤ K / c0 := by
        obtain ⟨hWi, hW0, _, hWle⟩ := single_layer_weight_integral H hs0 hε.1 le_rfl hs0
        dsimp only [I3]; rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        calc ∫ t in Ioo (0 : ℝ) s, ‖(deriv m t / diffCoeff m t) *
              (diffCoeff m t * (ε / OMA.S_mo_413848.intDiffusivity m t s) *
                (1 / Real.sqrt (2 * Real.pi * OMA.S_mo_413848.intDiffusivity m t s)) *
                Real.exp (-(ε ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s)))‖
            ≤ ∫ t in Ioo (0 : ℝ) s, (K / c0) *
              (diffCoeff m t * (ε / OMA.S_mo_413848.intDiffusivity m t s) *
                (1 / Real.sqrt (2 * Real.pi * OMA.S_mo_413848.intDiffusivity m t s)) *
                Real.exp (-(ε ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s))) := by
              by_cases hi : IntegrableOn (fun t => ‖(deriv m t / diffCoeff m t) *
                  (diffCoeff m t * (ε / OMA.S_mo_413848.intDiffusivity m t s) *
                    (1 / Real.sqrt (2 * Real.pi * OMA.S_mo_413848.intDiffusivity m t s)) *
                    Real.exp (-(ε ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s)))‖) (Ioo 0 s)
              · refine setIntegral_mono_on hi (hWi.const_mul _) measurableSet_Ioo fun t ht => ?_
                have hat := diffCoeff_pos H ht.1.le
                rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hat,
                  abs_of_nonneg (hW0 t ht)]
                refine mul_le_mul_of_nonneg_right ?_ (hW0 t ht)
                rw [div_le_div_iff₀ hat hc0]
                calc |deriv m t| * c0 ≤ K * c0 := mul_le_mul_of_nonneg_right (hKbs t ht) hc0.le
                  _ ≤ K * diffCoeff m t :=
                      mul_le_mul_of_nonneg_left (hcd t ⟨ht.1.le, ht.2.le.trans hs.2⟩).1 hK.le
              · rw [integral_undef hi]
                exact setIntegral_nonneg measurableSet_Ioo fun t ht =>
                  mul_nonneg (by positivity) (hW0 t ht)
          _ = (K / c0) * ∫ t in Ioo (0 : ℝ) s,
              diffCoeff m t * (ε / OMA.S_mo_413848.intDiffusivity m t s) *
                (1 / Real.sqrt (2 * Real.pi * OMA.S_mo_413848.intDiffusivity m t s)) *
                Real.exp (-(ε ^ 2) / (2 * OMA.S_mo_413848.intDiffusivity m t s)) :=
              integral_const_mul _ _
          _ ≤ K / c0 := mul_le_of_le_one_right (by positivity) hWle
      refine ((abs_add_le _ _).trans (add_le_add le_rfl
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)))).trans ?_
      have h3k : (K / (c0 * Real.sqrt (2 * Real.pi * c0))) * (2 * Real.sqrt s2) +
          (2 * K / (c0 * Real.sqrt (2 * Real.pi * c0))) * (2 * Real.sqrt s2) =
          (3 * K / (c0 * Real.sqrt (2 * Real.pi * c0))) * (2 * Real.sqrt s2) := by ring
      dsimp only [Ud]; linarith
    have : 0 < Up := by positivity
    have : 0 < Ud := by positivity
    exact ⟨by linarith, by linarith⟩

/-- Continuity of `s ↦ ∂_y p(s, -ε)` on `(0, ∞)` for fixed `ε > 0`. -/
private lemma continuousOn_deriv_p_neg {ρ m : ℝ → ℝ} (H : Hyp ρ m) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun s => deriv (OMA.S_mo_413848.candidateDensity ρ m s) (-ε)) (Ioi (0 : ℝ)) := by
  intro s0 (hs0 : 0 < s0)
  refine ContinuousAt.continuousWithinAt ?_
  have hnhds : Ioo (s0 / 2) (2 * s0) ∈ 𝓝 s0 :=
    Ioo_mem_nhds (half_lt_self hs0) (by linarith)
  have hS : 0 < 2 * s0 := by positivity
  -- Term 1: ∂_y p0(s, -ε)
  have hc0 : ContinuousAt (fun s => ∫ x in Ioi (0 : ℝ), ρ x *
      gaussDy (OMA.S_mo_413848.intDiffusivity m 0 s) (x + s) (-ε)) s0 := by
    set Alo := OMA.S_mo_413848.intDiffusivity m 0 (s0 / 2)
    have hAlo : 0 < Alo := intDiffusivity_pos H le_rfl (half_pos hs0)
    refine MeasureTheory.continuousAt_of_dominated ?_ ?_
      (H.hρ_int.const_mul (1 / (Alo * Real.sqrt (2 * Real.pi)))) ?_
    · filter_upwards [hnhds] with s _
      exact H.hρ_int.aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (μ :=
          volume.restrict (Ioi 0)) (by unfold gaussDy gaussKernel; fun_prop : Continuous (fun x =>
          gaussDy (OMA.S_mo_413848.intDiffusivity m 0 s) (x + s) (-ε))))
    · filter_upwards [hnhds] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hle : Alo ≤ OMA.S_mo_413848.intDiffusivity m 0 s :=
        intDiffusivity_mono H le_rfl le_rfl (half_pos hs0).le hs.1.le
      have hAs := hAlo.trans_le hle
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (H.hρ_nonneg x hx.le), mul_comm]
      exact mul_le_mul_of_nonneg_right ((gaussDy_abs_le hAs _ _).trans
        (div_le_div_of_nonneg_left zero_le_one (by positivity)
          (mul_le_mul_of_nonneg_right hle (by positivity)))) (H.hρ_nonneg x hx.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      have hcA : ContinuousAt (OMA.S_mo_413848.intDiffusivity m 0) s0 :=
        (continuousOn_intDiffusivity_zero H).continuousAt (Ici_mem_nhds hs0)
      have hA0 := intDiffusivity_pos H le_rfl hs0
      unfold gaussDy gaussKernel
      refine continuousAt_const.mul ((ContinuousAt.neg (ContinuousAt.div
        (continuousAt_const.sub (continuousAt_const.add continuousAt_id)) hcA hA0.ne')).mul ?_)
      refine (continuousAt_const.div
        (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul hcA))
        (Real.sqrt_pos.mpr (mul_pos (by positivity) hA0)).ne').mul ?_
      exact Real.continuous_exp.continuousAt.comp (ContinuousAt.div
        (((continuousAt_const.sub (continuousAt_const.add continuousAt_id)).pow 2).neg)
        (continuousAt_const.mul hcA) (mul_pos two_pos hA0).ne')
  -- Term 2: ∂_y q(s, -ε)
  have hc1 : ContinuousAt (fun s => ∫ t in Ioo (0 : ℝ) s, deriv m t *
      gaussDy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) (-ε)) s0 := by
    obtain ⟨B, hB, hBb⟩ := qKernel_uniform_bound H hS (half_pos hε)
    obtain ⟨K, hK, hKb⟩ := deriv_m_bound H hS.le
    let D : ℝ → ℝ → ℝ := fun s t =>
      if t < s then deriv m t * gaussDy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) (-ε)
      else 0
    have hDeq : ∀ s ∈ Ioo (s0 / 2) (2 * s0),
        (∫ t in Ioo (0 : ℝ) s, deriv m t *
          gaussDy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) (-ε)) =
        ∫ t in Ioo (0 : ℝ) (2 * s0), D s t := fun s hs => by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Ioo (0 : ℝ) s
      · have ht2 : t ∈ Ioo (0 : ℝ) (2 * s0) := ⟨ht.1, ht.2.trans hs.2⟩
        simp [D, ht, ht2, ht.2]
      · by_cases ht2 : t ∈ Ioo (0 : ℝ) (2 * s0)
        · have hnl : ¬ t < s := fun h => ht ⟨ht2.1, h⟩
          simp [D, ht, ht2, hnl]
        · simp [ht, ht2]
    have hcD : ContinuousAt (fun s => ∫ t in Ioo (0 : ℝ) (2 * s0), D s t) s0 := by
      have hdomD : Integrable (fun _ : ℝ => K * B) (volume.restrict (Ioo (0 : ℝ) (2 * s0))) :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      refine MeasureTheory.continuousAt_of_dominated ?_ ?_ hdomD ?_
      · filter_upwards [hnhds] with s hs
        have hcA : ContinuousOn (fun t => OMA.S_mo_413848.intDiffusivity m t s) (Ioo 0 s) :=
          fun t ht => (hasDerivAt_intDiffusivity_left H ht.1 ht.2).continuousAt.continuousWithinAt
        have hAp : ∀ t ∈ Ioo (0 : ℝ) s, 0 < OMA.S_mo_413848.intDiffusivity m t s :=
          fun t ht => intDiffusivity_pos H ht.1.le ht.2
        have hco : ContinuousOn (D s) (Ioo (0 : ℝ) s) := by
          refine (ContinuousOn.mul ((continuousOn_deriv_m H).mono Ioo_subset_Ioi_self)
            (ContinuousOn.mul (((continuousOn_const.sub
              (continuousOn_const.sub continuousOn_id)).div hcA
              (fun t ht => (hAp t ht).ne')).neg) ?_)).congr fun t ht => if_pos ht.2
          unfold gaussKernel
          refine (continuousOn_const.div
            (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hcA))
            (fun t ht => (Real.sqrt_pos.mpr (mul_pos (by positivity) (hAp t ht))).ne')).mul ?_
          exact Real.continuous_exp.comp_continuousOn (ContinuousOn.div
            (((continuousOn_const.sub (continuousOn_const.sub continuousOn_id)).pow 2).neg)
            (continuousOn_const.mul hcA) (fun t ht => by linarith [hAp t ht]))
        refine ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
          (hco.aestronglyMeasurable measurableSet_Ioo)).restrict.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        by_cases hts : t < s
        · rw [indicator_of_mem (mem_Ioo.mpr ⟨ht.1, hts⟩)]
        · rw [indicator_of_notMem (fun h => hts h.2)]; exact (if_neg hts).symm
      · filter_upwards [hnhds] with s hs
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        dsimp only [D]; split_ifs with hts
        · rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hKb t ht)
            (hBb s ⟨lt_trans (half_pos hs0) hs.1, hs.2.le⟩ (-ε)
              (by rw [abs_neg, abs_of_pos hε]; linarith) t ⟨ht.1, hts⟩).2.1 (abs_nonneg _) hK.le
        · simp [mul_nonneg hK.le hB.le]
      · have hne : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) (2 * s0)), t ≠ s0 :=
          ae_restrict_of_ae (by rw [ae_iff]; simp)
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with t ht hne0
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · have hcA : ContinuousAt (OMA.S_mo_413848.intDiffusivity m t) s0 :=
            (hasDerivAt_intDiffusivity_right H ht.1.le hlt).continuousAt
          have hA0 := intDiffusivity_pos H ht.1.le hlt
          have hcg : ContinuousAt
              (fun s => gaussDy (OMA.S_mo_413848.intDiffusivity m t s) (s - t) (-ε)) s0 := by
            unfold gaussDy gaussKernel
            refine (ContinuousAt.neg (ContinuousAt.div
              (continuousAt_const.sub (continuousAt_id.sub continuousAt_const))
              hcA hA0.ne')).mul ?_
            refine (continuousAt_const.div
              (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul hcA))
              (Real.sqrt_pos.mpr (mul_pos (by positivity) hA0)).ne').mul ?_
            exact Real.continuous_exp.continuousAt.comp (ContinuousAt.div
              (((continuousAt_const.sub (continuousAt_id.sub continuousAt_const)).pow 2).neg)
              (continuousAt_const.mul hcA) (mul_pos two_pos hA0).ne')
          exact (continuousAt_const.mul hcg).congr (by
            filter_upwards [Ioi_mem_nhds hlt] with s hs; exact (if_pos hs).symm)
        · exact continuousAt_const.congr (by
            filter_upwards [Iio_mem_nhds hgt] with s hs
            exact (if_neg (not_lt.mpr (mem_Iio.mp hs).le)).symm)
    exact hcD.congr (by filter_upwards [hnhds] with s hs; exact (hDeq s hs).symm)
  exact (hc0.add hc1).congr (by
    filter_upwards [hnhds] with s hs
    exact ((p_interior_pde H (lt_trans (half_pos hs0) hs.1)
      (neg_ne_zero.mpr hε.ne')).2.2.2.2.1).symm)

/-- Vanishing on the negative half-line and Dirichlet boundary condition `p(s, y) = 0` (`y ≤ 0`). -/
private lemma p_eq_zero_of_nonpos {ρ m : ℝ → ℝ} (H : Hyp ρ m)
    {s y : ℝ} (hs : 0 < s) (hy : y ≤ 0) :
    OMA.S_mo_413848.candidateDensity ρ m s y = 0 := by
  set p := OMA.S_mo_413848.candidateDensity ρ m
  obtain ⟨hpyL_cont, hpyL_lim, hpyL_bd⟩ := pyLeft_properties H
  -- Step 1: Truncated mass derivative on `(-∞, -ε]` for every `s > 0, ε > 0`
  have hJ_deriv : ∀ r ε : ℝ, 0 < r → 0 < ε →
      HasDerivAt (fun u => ∫ z in Iic (-ε), p u z)
        ((diffCoeff m r / 2) * deriv (p r) (-ε) - p r (-ε)) r := fun r ε hr hε => by
    obtain ⟨C, α, hC, hα, hdec⟩ := p_left_gaussian_decay H (show 0 < 2 * r by positivity) hε
    have hg_int : IntegrableOn (fun z : ℝ => C * Real.exp (-α * z ^ 2)) (Iic (-ε)) :=
      ((integrable_exp_neg_mul_sq hα).const_mul C).integrableOn
    have hnhds : Ioo (r / 2) (2 * r) ∈ 𝓝 r :=
      Ioo_mem_nhds (half_lt_self hr) (by linarith)
    have hd : HasDerivAt (fun u => ∫ z in Iic (-ε), p u z)
        (∫ z in Iic (-ε), deriv (fun u => p u z) r) r := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F' := fun u z => deriv (fun v => p v z) u) hnhds ?_ ?_ ?_ ?_ hg_int ?_).2
      · filter_upwards [hnhds] with u hu
        have hu0 : 0 < u := lt_trans (half_pos hr) hu.1
        exact (p_mass_identities H hu0).1.integrableOn.aestronglyMeasurable
      · exact (p_mass_identities H hr).1.integrableOn
      · have hseq : ∀ n : ℕ, AEStronglyMeasurable
            (fun z => (((n : ℝ) + 2) / r) * (p (r + r / ((n : ℝ) + 2)) z - p r z))
            (volume.restrict (Iic (-ε))) := fun n =>
          (((p_mass_identities H (by positivity)).1.integrableOn.aestronglyMeasurable).sub
            (p_mass_identities H hr).1.integrableOn.aestronglyMeasurable).const_mul _
        refine aestronglyMeasurable_of_tendsto_ae atTop hseq ?_
        filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz
        have hz0 : z ≠ 0 := by linarith [mem_Iic.mp hz, hε]
        have hdz := (p_interior_pde H hr hz0).1.hasDerivAt
        rw [hasDerivAt_iff_tendsto_slope_zero] at hdz
        have ht0 : Tendsto (fun n : ℕ => r / ((n : ℝ) + 2)) atTop (𝓝[≠] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
            (Eventually.of_forall fun n =>
              show r / ((n : ℝ) + 2) ≠ 0 from (div_pos hr (by positivity)).ne')
        exact (hdz.comp ht0).congr fun n => by
          dsimp only [Function.comp_def, smul_eq_mul]; rw [inv_div]
      · filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz u hu
        rw [Real.norm_eq_abs]
        exact (hdec u ⟨lt_trans (half_pos hr) hu.1, hu.2.le⟩ z hz).2.2.2
      · filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz u hu
        have hu0 : 0 < u := lt_trans (half_pos hr) hu.1
        have hz0 : z ≠ 0 := by linarith [mem_Iic.mp hz, hε]
        exact (p_interior_pde H hu0 hz0).1.hasDerivAt
    -- Evaluate `∫_{z ≤ -ε} ∂_s p(r, z) dz` by half-line FTC
    let F : ℝ → ℝ := fun z => (diffCoeff m r / 2) * deriv (p r) z - p r z
    let F' : ℝ → ℝ := fun z => deriv (fun u => p u z) r
    have hF_d : ∀ z ≤ -ε, HasDerivAt F (F' z) z := fun z hz => by
      have hz0 : z ≠ 0 := by linarith
      obtain ⟨_, hdy, hdyy, hpde, _, _⟩ := p_interior_pde H hr hz0
      exact ((hdyy.hasDerivAt.const_mul (diffCoeff m r / 2)).sub hdy.hasDerivAt).congr_deriv
        hpde.symm
    have hF'_i : IntegrableOn F' (Iic (-ε)) := by
      refine hg_int.mono' ?_ ?_
      ·
          have hseq : ∀ n : ℕ, AEStronglyMeasurable
              (fun z => (((n : ℝ) + 2) / r) * (p (r + r / ((n : ℝ) + 2)) z - p r z))
              (volume.restrict (Iic (-ε))) := fun n =>
            (((p_mass_identities H (by positivity)).1.integrableOn.aestronglyMeasurable).sub
              (p_mass_identities H hr).1.integrableOn.aestronglyMeasurable).const_mul _
          refine aestronglyMeasurable_of_tendsto_ae atTop hseq ?_
          filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz
          have hz0 : z ≠ 0 := by linarith [mem_Iic.mp hz, hε]
          have hdz := (p_interior_pde H hr hz0).1.hasDerivAt
          rw [hasDerivAt_iff_tendsto_slope_zero] at hdz
          have ht0 : Tendsto (fun n : ℕ => r / ((n : ℝ) + 2)) atTop (𝓝[≠] 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
              (Eventually.of_forall fun n =>
                show r / ((n : ℝ) + 2) ≠ 0 from (div_pos hr (by positivity)).ne')
          refine (hdz.comp ht0).congr fun n => ?_
          dsimp only [Function.comp_def, smul_eq_mul]
          rw [inv_div]
      · filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz
        rw [Real.norm_eq_abs]; exact (hdec r ⟨hr, by linarith⟩ z (mem_Iic.mp hz)).2.2.2
    have hF_bot : Tendsto F atBot (𝓝 0) := by
      have hexp0 : Tendsto (fun z : ℝ => ((diffCoeff m r / 2 + 1) * C) * Real.exp (-α * z ^ 2))
          atBot (𝓝 0) := by
        have hsq : Tendsto (fun z : ℝ => α * z ^ 2) atBot atTop :=
          (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
            tendsto_neg_atBot_atTop |>.const_mul_atTop hα |> fun h =>
            h.congr fun z => by simp
        have he : Tendsto (fun z : ℝ => Real.exp (-(α * z ^ 2))) atBot (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)
        simpa [neg_mul] using he.const_mul ((diffCoeff m r / 2 + 1) * C)
      refine squeeze_zero_norm' ?_ hexp0
      filter_upwards [eventually_le_atBot (-ε)] with z hz
      obtain ⟨hb1, hb2, _, _⟩ := hdec r ⟨hr, by linarith⟩ z hz
      have har := (diffCoeff_pos H hr.le).le
      dsimp only [F]; rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (diffCoeff m r / 2) * |deriv (p r) z| + |p r z|
          ≤ (diffCoeff m r / 2) * (C * Real.exp (-α * z ^ 2)) + C * Real.exp (-α * z ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hb2 (by positivity)) hb1
        _ = ((diffCoeff m r / 2 + 1) * C) * Real.exp (-α * z ^ 2) := by ring
    rwa [integral_Iic_eq_of_hasDerivAt hF_d hF'_i hF_bot] at hd
  -- Step 2: Robin identity `(diffCoeff m r / 2) * pyLeft ρ m r - p r 0 = 0` for all `r > 0`
  have hrobin : ∀ r : ℝ, 0 < r → (diffCoeff m r / 2) * pyLeft ρ m r - p r 0 = 0 := by
    let hfun : ℝ → ℝ := fun r => (diffCoeff m r / 2) * pyLeft ρ m r - p r 0
    have hfun_cont : ContinuousOn hfun (Ioi (0 : ℝ)) := by
      refine ((((continuousOn_diffCoeff H).mono Ioi_subset_Ici_self).div_const 2).mul
        hpyL_cont).sub ?_
      exact (continuousOn_p_pos H).comp (continuousOn_id.prodMk continuousOn_const)
        fun r hr => ⟨hr, trivial⟩
    have hfun_int_zero : ∀ s1 s2 : ℝ, 0 < s1 → s1 ≤ s2 →
        ∫ r in s1..s2, hfun r = 0 := fun s1 s2 hs1 hs12 => by
      obtain ⟨U, hU, hUb⟩ := hpyL_bd s1 s2 hs1 hs12
      obtain ⟨c0, C0, hc0, hle, hcd⟩ := diffCoeff_bounds H (hs1.trans_le hs12).le
      let εk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
      have hεk : ∀ k, εk k ∈ Ioo (0 : ℝ) 1 := fun k =>
        ⟨by positivity, (div_lt_one (by positivity : (0 : ℝ) < (k : ℝ) + 2)).mpr
          (by have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith)⟩
      have hεk_t : Tendsto εk atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          (Eventually.of_forall fun k => (hεk k).1)
      have hftc_k : ∀ k,
          (∫ z in Iic (-εk k), p s2 z) - (∫ z in Iic (-εk k), p s1 z) =
            ∫ r in s1..s2, ((diffCoeff m r / 2) * deriv (p r) (-εk k) - p r (-εk k)) :=
        fun k => by
          have hco : ContinuousOn
              (fun r => (diffCoeff m r / 2) * deriv (p r) (-εk k) - p r (-εk k))
              (uIcc s1 s2) := by
            rw [uIcc_of_le hs12]
            have hsub : Icc s1 s2 ⊆ Ioi (0 : ℝ) := fun r hr => lt_of_lt_of_le hs1 hr.1
            refine ((((continuousOn_diffCoeff H).mono
              (hsub.trans Ioi_subset_Ici_self)).div_const 2).mul
              ((continuousOn_deriv_p_neg H (hεk k).1).mono hsub)).sub ?_
            exact (continuousOn_p_pos H).comp (continuousOn_id.prodMk continuousOn_const)
              fun r hr => ⟨hsub hr, trivial⟩
          exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun r hr => by
              rw [uIcc_of_le hs12] at hr
              exact hJ_deriv r (εk k) (lt_of_lt_of_le hs1 hr.1) (hεk k).1)
            hco.intervalIntegrable).symm
      have hJ_lim : ∀ r : ℝ, 0 < r →
          Tendsto (fun k => ∫ z in Iic (-εk k), p r z) atTop (𝓝 0) := fun r hr => by
        rw [← (p_mass_identities H hr).2.2.2]
        simp_rw [← integral_indicator measurableSet_Iic]
        have hpi := (p_mass_identities H hr).1
        refine tendsto_integral_of_dominated_convergence (fun z => ‖p r z‖) ?_ hpi.norm ?_ ?_
        · intro k; exact hpi.aestronglyMeasurable.indicator measurableSet_Iic
        · intro k; refine Eventually.of_forall fun z => by
            by_cases hz : z ∈ Iic (-εk k) <;> simp [hz]
        · have hne : ∀ᵐ z : ℝ, z ≠ 0 := by rw [ae_iff]; simp
          filter_upwards [hne] with z hz
          rcases lt_or_gt_of_ne hz with hlt | hgt
          · refine tendsto_const_nhds.congr' ?_
            obtain ⟨N, hN⟩ := exists_nat_gt (1 / (-z))
            filter_upwards [eventually_ge_atTop N] with k hk
            have hk2 : 1 / (-z) < (k : ℝ) + 2 :=
              hN.trans (by exact_mod_cast (by omega : N < k + 2))
            have : εk k < -z := by
              dsimp only [εk]; rw [div_lt_iff₀ (by positivity)]
              linarith [(div_lt_iff₀ (neg_pos.mpr hlt)).mp hk2]
            exact (indicator_of_mem (mem_Iic.mpr hlt.le) _).trans
              (indicator_of_mem (mem_Iic.mpr (show z ≤ -εk k by linarith)) _).symm
          · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
            exact (indicator_of_notMem (show z ∉ Iic (0 : ℝ) from not_le.mpr hgt) _).trans
              (indicator_of_notMem (show z ∉ Iic (-εk k) from
                not_le.mpr (lt_trans (neg_neg_of_pos (hεk k).1) hgt)) _).symm
      have hlhs : Tendsto (fun k =>
          (∫ z in Iic (-εk k), p s2 z) - (∫ z in Iic (-εk k), p s1 z)) atTop (𝓝 0) := by
        simpa using (hJ_lim s2 (lt_of_lt_of_le hs1 hs12)).sub (hJ_lim s1 hs1)
      have hrhs : Tendsto (fun k =>
          ∫ r in s1..s2, ((diffCoeff m r / 2) * deriv (p r) (-εk k) - p r (-εk k)))
          atTop (𝓝 (∫ r in s1..s2, hfun r)) := by
        simp_rw [intervalIntegral.integral_of_le hs12]
        refine tendsto_integral_of_dominated_convergence
          (fun _ => (C0 / 2 + 1) * U) ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
        · intro k
          have hsub : Ioc s1 s2 ⊆ Ioi (0 : ℝ) := fun r hr => hs1.trans hr.1
          refine (ContinuousOn.sub
            ((((continuousOn_diffCoeff H).mono
              (hsub.trans Ioi_subset_Ici_self)).div_const 2).mul
              ((continuousOn_deriv_p_neg H (hεk k).1).mono hsub))
            ((continuousOn_p_pos H).comp (continuousOn_id.prodMk continuousOn_const)
              fun r hr => ⟨hsub hr, trivial⟩)).aestronglyMeasurable measurableSet_Ioc
        · intro k; filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have hr_cc : r ∈ Icc s1 s2 := ⟨hr.1.le, hr.2⟩
          obtain ⟨hpb, hdb⟩ := hUb r hr_cc (εk k) (hεk k)
          have har0 := (diffCoeff_pos H (hs1.trans hr.1).le).le
          have harC := (hcd r ⟨(hs1.trans hr.1).le, hr.2⟩).2
          rw [Real.norm_eq_abs]
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_of_nonneg (by positivity)]
          calc (diffCoeff m r / 2) * |deriv (p r) (-εk k)| + |p r (-εk k)|
              ≤ (C0 / 2) * U + U :=
                add_le_add (mul_le_mul (by linarith) hdb (abs_nonneg _) (by linarith [hc0, hle]))
                  hpb
            _ = (C0 / 2 + 1) * U := by ring
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have hr0 : 0 < r := hs1.trans hr.1
          have hd_t := (hpyL_lim r hr0).comp hεk_t
          have hp_c : ContinuousAt (p r) 0 := by
            have h1 := (continuousOn_p_pos H).continuousAt
              (prod_mem_nhds (Ioi_mem_nhds hr0) univ_mem : Ioi 0 ×ˢ univ ∈ 𝓝 (r, (0 : ℝ)))
            exact h1.comp (continuousAt_const.prodMk continuousAt_id)
          have hneg_k : Tendsto (fun k => -εk k) atTop (𝓝 0) := by
            have h0 := (continuous_neg.tendsto (0 : ℝ)).comp (hεk_t.mono_right nhdsWithin_le_nhds)
            rwa [neg_zero] at h0
          have hp_t : Tendsto (fun k => p r (-εk k)) atTop (𝓝 (p r 0)) := hp_c.tendsto.comp hneg_k
          exact (hd_t.const_mul (diffCoeff m r / 2)).sub hp_t
      have hlhs' := hlhs.congr hftc_k
      exact (tendsto_nhds_unique hlhs' hrhs).symm
    -- Deduce `hfun r = 0` for all `r > 0` by continuity
    intro r hr
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hneg' : hfun r < 0 := hneg
      have hc := Metric.continuousAt_iff.mp (hfun_cont.continuousAt (Ioi_mem_nhds hr))
        (-hfun r / 2) (by linarith [hneg'])
      obtain ⟨δ, hδ, hδb⟩ := hc
      set η := min (r / 2) (δ / 2)
      have hη : 0 < η := lt_min (half_pos hr) (half_pos hδ)
      have hη1 : η ≤ r / 2 := min_le_left _ _
      have hη2 : η ≤ δ / 2 := min_le_right _ _
      have hhi : ∀ u ∈ Icc (r - η) (r + η), hfun u ≤ hfun r / 2 := fun u hu => by
        have hlt : |u - r| < δ := by
          rw [abs_lt]; have := min_le_right (r / 2) (δ / 2); constructor <;> linarith [hu.1, hu.2]
        have := hδb hlt; rw [Real.dist_eq, abs_lt] at this; linarith
      have hz := hfun_int_zero (r - η) (r + η) (by linarith [hη1])
        (by linarith)
      rw [intervalIntegral.integral_of_le (by linarith)] at hz
      have hsub_r : Icc (r - η) (r + η) ⊆ Ioi (0 : ℝ) := fun u hu =>
        mem_Ioi.mpr (by linarith [hu.1, hη1, hr])
      have hle : ∫ u in Ioc (r - η) (r + η), hfun u ≤
          ∫ _ in Ioc (r - η) (r + η), (hfun r / 2) :=
        setIntegral_mono_on
          ((hfun_cont.mono hsub_r).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc fun u hu => hhi u ⟨hu.1.le, hu.2⟩
      have hval : ∫ _ in Ioc (r - η) (r + η), (hfun r / 2) = (2 * η) * (hfun r / 2) := by
        rw [MeasureTheory.setIntegral_const (μ := volume), smul_eq_mul, Real.volume_real_Ioc,
          show r + η - (r - η) = 2 * η by ring, max_eq_left (by positivity), mul_comm]
      rw [hz, hval] at hle
      have : (2 * η) * (hfun r / 2) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (by linarith [hneg'])
      linarith
    · have hpos' : 0 < hfun r := hpos
      have hc := Metric.continuousAt_iff.mp (hfun_cont.continuousAt (Ioi_mem_nhds hr))
        (hfun r / 2) (by linarith [hpos'])
      obtain ⟨δ, hδ, hδb⟩ := hc
      set η := min (r / 2) (δ / 2)
      have hη : 0 < η := lt_min (half_pos hr) (half_pos hδ)
      have hη1 : η ≤ r / 2 := min_le_left _ _
      have hη2 : η ≤ δ / 2 := min_le_right _ _
      have hlo : ∀ u ∈ Icc (r - η) (r + η), hfun r / 2 ≤ hfun u := fun u hu => by
        have hlt : |u - r| < δ := by
          rw [abs_lt]; have := min_le_right (r / 2) (δ / 2); constructor <;> linarith [hu.1, hu.2]
        have := hδb hlt; rw [Real.dist_eq, abs_lt] at this; linarith
      have hz := hfun_int_zero (r - η) (r + η) (by linarith [hη1])
        (by linarith)
      rw [intervalIntegral.integral_of_le (by linarith)] at hz
      have hsub_r : Icc (r - η) (r + η) ⊆ Ioi (0 : ℝ) := fun u hu =>
        mem_Ioi.mpr (by linarith [hu.1, hη1, hr])
      have hge : ∫ _ in Ioc (r - η) (r + η), (hfun r / 2) ≤
          ∫ u in Ioc (r - η) (r + η), hfun u :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          ((hfun_cont.mono hsub_r).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          measurableSet_Ioc fun u hu => hlo u ⟨hu.1.le, hu.2⟩
      have hval : ∫ _ in Ioc (r - η) (r + η), (hfun r / 2) = (2 * η) * (hfun r / 2) := by
        rw [MeasureTheory.setIntegral_const (μ := volume), smul_eq_mul, Real.volume_real_Ioc,
          show r + η - (r - η) = 2 * η by ring, max_eq_left (by positivity), mul_comm]
      rw [hz, hval] at hge
      have : 0 < (2 * η) * (hfun r / 2) := mul_pos (by positivity) (by linarith [hpos'])
      linarith
  -- Step 3: Truncated `L²(-∞, -ε]` energy inequality and Grönwall
  let Bf : ℝ → ℝ := fun r => ∫ u in (0 : ℝ)..r, (1 / diffCoeff m u)
  have hBf_deriv : ∀ r : ℝ, 0 < r → HasDerivAt Bf (1 / diffCoeff m r) r := fun r hr => by
    have hinv_c : ContinuousOn (fun u => 1 / diffCoeff m u) (Ici (0 : ℝ)) :=
      continuousOn_const.div (continuousOn_diffCoeff H) fun u hu => (diffCoeff_pos H hu).ne'
    have hca : ContinuousAt (fun u => 1 / diffCoeff m u) r :=
      hinv_c.continuousAt (Ici_mem_nhds hr)
    exact intervalIntegral.integral_hasDerivAt_right
      ((hinv_c.mono (by rw [uIcc_of_le hr.le]; exact Icc_subset_Ici_self)).intervalIntegrable)
      ⟨Ici (0 : ℝ), Ici_mem_nhds hr, hinv_c.aestronglyMeasurable measurableSet_Ici⟩ hca
  have hE_int : ∀ r : ℝ, 0 < r → IntegrableOn (fun z => (p r z) ^ 2) (Iic (0 : ℝ)) :=
    fun r hr => by
      obtain ⟨U, hU, hUb⟩ := hpyL_bd r r hr le_rfl
      obtain ⟨C, α, hC, hα, hdec⟩ := p_left_gaussian_decay H hr (half_pos one_pos)
      have hpm : AEStronglyMeasurable (fun z => (p r z) ^ 2) (volume.restrict (Iic 0)) :=
        ((p_mass_identities H hr).1.integrableOn.aestronglyMeasurable).pow 2
      have htail : IntegrableOn (fun z => C ^ 2 * Real.exp (-2 * α * z ^ 2)) (Iic (-1 / 2)) :=
        (((integrable_exp_neg_mul_sq (by positivity : 0 < 2 * α)).const_mul (C ^ 2)).congr
          (Eventually.of_forall fun z => by dsimp only; congr 2; ring)).integrableOn
      have h1 : IntegrableOn (fun z => (p r z) ^ 2) (Iic (-1 / 2)) := by
        refine htail.mono' (hpm.mono_set (Iic_subset_Iic.mpr (by norm_num))) ?_
        filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hb := (hdec r ⟨hr, le_rfl⟩ z (by have : z ≤ -1 / 2 := hz; linarith)).1
        calc (p r z) ^ 2 = |p r z| ^ 2 := (sq_abs _).symm
          _ ≤ (C * Real.exp (-α * z ^ 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
          _ = C ^ 2 * Real.exp (-2 * α * z ^ 2) := by
              rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      have h2 : IntegrableOn (fun z => (p r z) ^ 2) (Ioc (-1 / 2) 0) := by
        have hpc : ContinuousOn (fun z => (p r z) ^ 2) (Icc (-1 / 2) 0) :=
          (((continuousOn_p_pos H).comp (continuousOn_const.prodMk continuousOn_id)
            fun z _ => ⟨hr, trivial⟩).pow 2)
        exact hpc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hu : Iic (0 : ℝ) = Iic (-1 / 2 : ℝ) ∪ Ioc (-1 / 2 : ℝ) 0 :=
        (Iic_union_Ioc_eq_Iic (by norm_num)).symm
      rw [hu]; exact h1.union h2
  have hE_gronwall_eps : ∀ s1 s2 ε : ℝ, 0 < s1 → s1 ≤ s2 → ε ∈ Ioo (0 : ℝ) 1 →
      Real.exp (-Bf s2) * (∫ z in Iic (-ε), (p s2 z) ^ 2) -
        Real.exp (-Bf s1) * (∫ z in Iic (-ε), (p s1 z) ^ 2) ≤
      ∫ r in s1..s2, 2 * Real.exp (-Bf r) * p r (-ε) *
        ((diffCoeff m r / 2) * deriv (p r) (-ε) - p r (-ε)) := by
    intro s1 s2 ε hs1 hs12 hε
    let Eε : ℝ → ℝ := fun r => ∫ z in Iic (-ε), (p r z) ^ 2
    let gε : ℝ → ℝ := fun r =>
      2 * Real.exp (-Bf r) * p r (-ε) * ((diffCoeff m r / 2) * deriv (p r) (-ε) - p r (-ε))
    -- Derivative of `Eε` on `(0, ∞)`
    have hE_d : ∀ r : ℝ, 0 < r →
        ∃ dE : ℝ, HasDerivAt Eε dE r ∧
          dE - (1 / diffCoeff m r) * Eε r ≤
            2 * p r (-ε) * ((diffCoeff m r / 2) * deriv (p r) (-ε) - p r (-ε)) ∧
          dE = diffCoeff m r * p r (-ε) * deriv (p r) (-ε) -
            diffCoeff m r * (∫ z in Iic (-ε), (deriv (p r) z) ^ 2) - (p r (-ε)) ^ 2 := by
      intro r hr
      obtain ⟨C, α, hC, hα, hdec⟩ :=
        p_left_gaussian_decay H (show 0 < 2 * r by positivity) hε.1
      have hg2 : IntegrableOn (fun z : ℝ => 2 * C ^ 2 * Real.exp (-(2 * α) * z ^ 2))
          (Iic (-ε)) :=
        ((integrable_exp_neg_mul_sq (by positivity)).const_mul (2 * C ^ 2)).integrableOn
      have hnhds : Ioo (r / 2) (2 * r) ∈ 𝓝 r :=
        Ioo_mem_nhds (half_lt_self hr) (by linarith)
      have hmeas_ds : AEStronglyMeasurable (fun z => deriv (fun u => p u z) r)
          (volume.restrict (Iic (-ε))) := by
        have hseq : ∀ n : ℕ, AEStronglyMeasurable
            (fun z => (((n : ℝ) + 2) / r) * (p (r + r / ((n : ℝ) + 2)) z - p r z))
            (volume.restrict (Iic (-ε))) := fun n =>
          (((p_mass_identities H (by positivity)).1.integrableOn.aestronglyMeasurable).sub
            (p_mass_identities H hr).1.integrableOn.aestronglyMeasurable).const_mul _
        refine aestronglyMeasurable_of_tendsto_ae atTop hseq ?_
        filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz
        have hz0 : z ≠ 0 := by linarith [mem_Iic.mp hz, hε.1]
        have hdz := (p_interior_pde H hr hz0).1.hasDerivAt
        rw [hasDerivAt_iff_tendsto_slope_zero] at hdz
        have ht0 : Tendsto (fun n : ℕ => r / ((n : ℝ) + 2)) atTop (𝓝[≠] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
            (Eventually.of_forall fun n =>
              show r / ((n : ℝ) + 2) ≠ 0 from (div_pos hr (by positivity)).ne')
        exact (hdz.comp ht0).congr fun n => by
          dsimp only [Function.comp_def, smul_eq_mul]; rw [inv_div]
      have hd : HasDerivAt Eε
          (∫ z in Iic (-ε), 2 * p r z * deriv (fun u => p u z) r) r := by
        refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (F' := fun u z => 2 * p u z * deriv (fun v => p v z) u) hnhds ?_ ?_ ?_ ?_ hg2 ?_).2
        · filter_upwards [hnhds] with u hu
          exact ((hE_int u (lt_trans (half_pos hr) hu.1)).mono_set
            (Iic_subset_Iic.mpr (by linarith [hε.1]))).aestronglyMeasurable
        · exact (hE_int r hr).mono_set (Iic_subset_Iic.mpr (by linarith [hε.1]))
        · exact (((p_mass_identities H hr).1.integrableOn.aestronglyMeasurable).const_mul 2).mul
            hmeas_ds
        · filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz u hu
          obtain ⟨hb1, _, _, hb4⟩ := hdec u ⟨lt_trans (half_pos hr) hu.1, hu.2.le⟩ z hz
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
          calc 2 * |p u z| * |deriv (fun v => p v z) u|
              ≤ 2 * (C * Real.exp (-α * z ^ 2)) * (C * Real.exp (-α * z ^ 2)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hb1 zero_le_two) hb4
                  (abs_nonneg _) (by positivity)
            _ = 2 * C ^ 2 * Real.exp (-(2 * α) * z ^ 2) := by
                have : Real.exp (-α * z ^ 2) * Real.exp (-α * z ^ 2) =
                    Real.exp (-(2 * α) * z ^ 2) := by rw [← Real.exp_add]; congr 1; ring
                calc 2 * (C * Real.exp (-α * z ^ 2)) * (C * Real.exp (-α * z ^ 2))
                    = 2 * C ^ 2 * (Real.exp (-α * z ^ 2) * Real.exp (-α * z ^ 2)) := by ring
                  _ = 2 * C ^ 2 * Real.exp (-(2 * α) * z ^ 2) := by rw [this]
        · filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz u hu
          have hp1 : HasDerivAt (fun v => p v z) (deriv (fun v => p v z) u) u :=
            (p_interior_pde H (lt_trans (half_pos hr) hu.1)
              (by linarith [mem_Iic.mp hz, hε.1])).1.hasDerivAt
          exact (hp1.pow 2).congr_deriv (by ring)
      -- Evaluate `∫_{z ≤ -ε} 2 p ∂_s p` by IBP!
      have hexp2_bot : Tendsto (fun z : ℝ => Real.exp (-(2 * α) * z ^ 2)) atBot (𝓝 0) := by
        have hsq : Tendsto (fun z : ℝ => 2 * α * z ^ 2) atBot atTop :=
          ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
            tendsto_neg_atBot_atTop).const_mul_atTop (by positivity : 0 < 2 * α) |>.congr
            fun z => by simp [mul_assoc]
        exact (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)).congr
          fun z => by dsimp only [Function.comp_def]; rw [neg_mul]
      have hdy_c : ContinuousOn (deriv (p r)) (Iic (-ε)) := fun z hz =>
        (p_interior_pde H hr
          (by linarith [mem_Iic.mp hz, hε.1])).2.2.1.continuousAt.continuousWithinAt
      have hdy2_i : IntegrableOn (fun z => (deriv (p r) z) ^ 2) (Iic (-ε)) := by
        refine hg2.mono' ((hdy_c.pow 2).aestronglyMeasurable measurableSet_Iic) ?_
        filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz
        have hb2 := (hdec r ⟨hr, by linarith⟩ z hz).2.1
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        calc |deriv (p r) z| ^ 2 ≤ (C * Real.exp (-α * z ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hb2 2
          _ = C ^ 2 * Real.exp (-(2 * α) * z ^ 2) := by
              rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
          _ ≤ 2 * C ^ 2 * Real.exp (-(2 * α) * z ^ 2) := by
              have : 0 ≤ C ^ 2 * Real.exp (-(2 * α) * z ^ 2) := by positivity
              linarith
      have h2pds_i : IntegrableOn (fun z => 2 * p r z * deriv (fun u => p u z) r) (Iic (-ε)) := by
        refine hg2.mono'
          ((((p_mass_identities H hr).1.integrableOn.aestronglyMeasurable).const_mul 2).mul
            hmeas_ds) ?_
        filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz
        obtain ⟨hb1, _, _, hb4⟩ := hdec r ⟨hr, by linarith⟩ z hz
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
        calc 2 * |p r z| * |deriv (fun u => p u z) r|
            ≤ 2 * (C * Real.exp (-α * z ^ 2)) * (C * Real.exp (-α * z ^ 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hb1 zero_le_two) hb4
                (abs_nonneg _) (by positivity)
          _ = 2 * C ^ 2 * Real.exp (-(2 * α) * z ^ 2) := by
              have : Real.exp (-α * z ^ 2) * Real.exp (-α * z ^ 2) =
                  Real.exp (-(2 * α) * z ^ 2) := by rw [← Real.exp_add]; congr 1; ring
              rw [show 2 * (C * Real.exp (-α * z ^ 2)) * (C * Real.exp (-α * z ^ 2)) =
                2 * C ^ 2 * (Real.exp (-α * z ^ 2) * Real.exp (-α * z ^ 2)) by ring, this]
      let G1 : ℝ → ℝ := fun z => diffCoeff m r * p r z * deriv (p r) z - (p r z) ^ 2
      let G1' : ℝ → ℝ := fun z =>
        2 * p r z * deriv (fun u => p u z) r + diffCoeff m r * (deriv (p r) z) ^ 2
      have hG1_d : ∀ z ≤ -ε, HasDerivAt G1 (G1' z) z := fun z hz => by
        obtain ⟨_, hpy, hpyy, hpde, _, _⟩ := p_interior_pde H hr (y := z) (by linarith [hε.1])
        have h1 := ((hpy.hasDerivAt.const_mul (diffCoeff m r)).mul hpyy.hasDerivAt).sub
          (hpy.hasDerivAt.pow 2)
        refine h1.congr_deriv ?_
        dsimp only [G1']; rw [hpde]; ring
      have hG1_bot : Tendsto G1 atBot (𝓝 0) := by
        refine squeeze_zero_norm' ?_
          (by simpa using hexp2_bot.const_mul ((diffCoeff m r + 1) * C ^ 2))
        filter_upwards [eventually_le_atBot (-ε)] with z hz
        obtain ⟨hb1, hb2, _, _⟩ := hdec r ⟨hr, by linarith⟩ z hz
        have har := (diffCoeff_pos H hr.le).le
        dsimp only [G1]; rw [Real.norm_eq_abs]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg har, abs_of_nonneg (sq_nonneg (p r z)), ← sq_abs]
        have he2 : Real.exp (-α * z ^ 2) * Real.exp (-α * z ^ 2) =
            Real.exp (-(2 * α) * z ^ 2) := by rw [← Real.exp_add]; congr 1; ring
        have hp1 : diffCoeff m r * |p r z| * |deriv (p r) z| ≤
            diffCoeff m r * C ^ 2 * Real.exp (-(2 * α) * z ^ 2) := by
          calc diffCoeff m r * |p r z| * |deriv (p r) z|
              ≤ diffCoeff m r * (C * Real.exp (-α * z ^ 2)) * (C * Real.exp (-α * z ^ 2)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hb1 har) hb2 (abs_nonneg _) (by positivity)
            _ = diffCoeff m r * C ^ 2 * Real.exp (-(2 * α) * z ^ 2) := by
                rw [← he2]; ring
        have hp2 : |p r z| ^ 2 ≤ C ^ 2 * Real.exp (-(2 * α) * z ^ 2) := by
          calc |p r z| ^ 2 ≤ (C * Real.exp (-α * z ^ 2)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hb1 2
            _ = C ^ 2 * Real.exp (-(2 * α) * z ^ 2) := by rw [← he2]; ring
        exact (add_le_add hp1 hp2).trans_eq (by ring)
      have hibp1 := integral_Iic_eq_of_hasDerivAt hG1_d
        (h2pds_i.add (hdy2_i.const_mul _)) hG1_bot
      rw [integral_add h2pds_i (hdy2_i.const_mul _), integral_const_mul] at hibp1
      have hdE_eq : (∫ z in Iic (-ε), 2 * p r z * deriv (fun u => p u z) r) =
          diffCoeff m r * p r (-ε) * deriv (p r) (-ε) -
            diffCoeff m r * (∫ z in Iic (-ε), (deriv (p r) z) ^ 2) - (p r (-ε)) ^ 2 := by
        linarith
      -- Also `(p r (-ε))^2 ≤ a(r) ∫ (∂_y p)^2 + (1/a(r)) ∫ p^2`!
      have har : 0 < diffCoeff m r := diffCoeff_pos H hr.le
      have hp2_i : IntegrableOn (fun z => (p r z) ^ 2) (Iic (-ε)) :=
        (hE_int r hr).mono_set (Iic_subset_Iic.mpr (by linarith [hε.1]))
      have hpdy_i : IntegrableOn (fun z => 2 * p r z * deriv (p r) z) (Iic (-ε)) := by
        refine ((hdy2_i.const_mul (diffCoeff m r)).add
          (hp2_i.const_mul (1 / diffCoeff m r))).mono'
          ((((p_mass_identities H hr).1.integrableOn.aestronglyMeasurable).const_mul 2).mul
            (hdy_c.aestronglyMeasurable measurableSet_Iic)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Iic] with z _
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
        have hsq : 0 ≤ (Real.sqrt (diffCoeff m r) * |deriv (p r) z| -
            (1 / Real.sqrt (diffCoeff m r)) * |p r z|) ^ 2 := sq_nonneg _
        have hsr : 0 < Real.sqrt (diffCoeff m r) := Real.sqrt_pos.mpr har
        have hexp_sq : (Real.sqrt (diffCoeff m r) * |deriv (p r) z| -
            (1 / Real.sqrt (diffCoeff m r)) * |p r z|) ^ 2 =
            diffCoeff m r * (deriv (p r) z) ^ 2 + (1 / diffCoeff m r) * (p r z) ^ 2 -
              2 * |p r z| * |deriv (p r) z| := by
          have hs2 : Real.sqrt (diffCoeff m r) ^ 2 = diffCoeff m r := Real.sq_sqrt har.le
          have h1 : (Real.sqrt (diffCoeff m r) * |deriv (p r) z| -
              (1 / Real.sqrt (diffCoeff m r)) * |p r z|) ^ 2 =
              Real.sqrt (diffCoeff m r) ^ 2 * |deriv (p r) z| ^ 2 +
                (1 / Real.sqrt (diffCoeff m r) ^ 2) * |p r z| ^ 2 -
                2 * |p r z| * |deriv (p r) z| := by field_simp; ring
          rw [h1, hs2, sq_abs, sq_abs]
        dsimp only [Pi.add_apply]; linarith
      have hibp2 : ∫ z in Iic (-ε), 2 * p r z * deriv (p r) z = (p r (-ε)) ^ 2 := by
        refine integral_Iic_eq_of_hasDerivAt (F := fun z => (p r z) ^ 2)
          (fun z hz => ?_) hpdy_i ?_
        · have hpd := (p_interior_pde H hr (y := z) (by linarith [hε.1])).2.1.hasDerivAt
          exact (hpd.pow 2).congr_deriv (by ring)
        · refine squeeze_zero_norm' ?_ (by simpa using hexp2_bot.const_mul (C ^ 2))
          filter_upwards [eventually_le_atBot (-ε)] with z hz
          have hb1 := (hdec r ⟨hr, by linarith⟩ z hz).1
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          calc |p r z| ^ 2 ≤ (C * Real.exp (-α * z ^ 2)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hb1 2
            _ = C ^ 2 * Real.exp (-(2 * α * z ^ 2)) := by
                rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      have htrace : (p r (-ε)) ^ 2 ≤
          diffCoeff m r * (∫ z in Iic (-ε), (deriv (p r) z) ^ 2) +
            (1 / diffCoeff m r) * Eε r := by
        rw [← hibp2]
        calc ∫ z in Iic (-ε), 2 * p r z * deriv (p r) z
            ≤ ∫ z in Iic (-ε), (diffCoeff m r * (deriv (p r) z) ^ 2 +
                (1 / diffCoeff m r) * (p r z) ^ 2) := by
              refine setIntegral_mono_on hpdy_i
                ((hdy2_i.const_mul _).add (hp2_i.const_mul _)) measurableSet_Iic fun z _ => ?_
              have hsr : 0 < Real.sqrt (diffCoeff m r) := Real.sqrt_pos.mpr har
              have hs2 : Real.sqrt (diffCoeff m r) ^ 2 = diffCoeff m r := Real.sq_sqrt har.le
              have hnn : 0 ≤ (Real.sqrt (diffCoeff m r) * deriv (p r) z -
                  (1 / Real.sqrt (diffCoeff m r)) * p r z) ^ 2 := sq_nonneg _
              have hid : (Real.sqrt (diffCoeff m r) * deriv (p r) z -
                  (1 / Real.sqrt (diffCoeff m r)) * p r z) ^ 2 =
                  diffCoeff m r * (deriv (p r) z) ^ 2 + (1 / diffCoeff m r) * (p r z) ^ 2 -
                    2 * p r z * deriv (p r) z := by
                have h1 : (Real.sqrt (diffCoeff m r) * deriv (p r) z -
                    (1 / Real.sqrt (diffCoeff m r)) * p r z) ^ 2 =
                    Real.sqrt (diffCoeff m r) ^ 2 * (deriv (p r) z) ^ 2 +
                      (1 / Real.sqrt (diffCoeff m r) ^ 2) * (p r z) ^ 2 -
                      2 * p r z * deriv (p r) z := by field_simp; ring
                rw [h1, hs2]
              linarith
          _ = diffCoeff m r * (∫ z in Iic (-ε), (deriv (p r) z) ^ 2) +
                (1 / diffCoeff m r) * Eε r := by
              rw [integral_add (hdy2_i.const_mul _) (hp2_i.const_mul _),
                integral_const_mul, integral_const_mul]
      refine ⟨_, hd, ?_, hdE_eq⟩
      rw [hdE_eq]; linarith
    -- Differentiate `r ↦ exp(-Bf r) * Eε r` and integrate over `[s1, s2]`
    let Φε : ℝ → ℝ := fun r => Real.exp (-Bf r) * Eε r
    let Φε' : ℝ → ℝ := fun r =>
      Real.exp (-Bf r) * ((diffCoeff m r * p r (-ε) * deriv (p r) (-ε) -
        diffCoeff m r * (∫ z in Iic (-ε), (deriv (p r) z) ^ 2) - (p r (-ε)) ^ 2) -
        (1 / diffCoeff m r) * Eε r)
    have hΦ_d : ∀ r ∈ Icc s1 s2, HasDerivAt Φε (Φε' r) r := fun r hr => by
      have hr0 : 0 < r := lt_of_lt_of_le hs1 hr.1
      obtain ⟨dE, hdE, _, hdE_eq⟩ := hE_d r hr0
      have h1 := ((hBf_deriv r hr0).neg.exp).mul hdE
      refine h1.congr_deriv ?_
      dsimp only [Φε', Pi.neg_apply]; rw [← hdE_eq]; ring
    have hΦ_le : ∀ r ∈ Icc s1 s2, Φε' r ≤ gε r := fun r hr => by
      have hr0 : 0 < r := lt_of_lt_of_le hs1 hr.1
      obtain ⟨dE, _, hle, hdE_eq⟩ := hE_d r hr0
      dsimp only [Φε', gε]
      rw [← hdE_eq]
      calc Real.exp (-Bf r) * (dE - (1 / diffCoeff m r) * Eε r)
          ≤ Real.exp (-Bf r) *
              (2 * p r (-ε) * ((diffCoeff m r / 2) * deriv (p r) (-ε) - p r (-ε))) :=
            mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
        _ = 2 * Real.exp (-Bf r) * p r (-ε) *
              ((diffCoeff m r / 2) * deriv (p r) (-ε) - p r (-ε)) := by ring
    have hgε_c : ContinuousOn gε (Icc s1 s2) := by
      have hsub : Icc s1 s2 ⊆ Ioi (0 : ℝ) := fun r hr => lt_of_lt_of_le hs1 hr.1
      have hBfc : ContinuousOn Bf (Icc s1 s2) := fun r hr =>
        (hBf_deriv r (hsub hr)).continuousAt.continuousWithinAt
      have hac : ContinuousOn (diffCoeff m) (Icc s1 s2) :=
        (continuousOn_diffCoeff H).mono (hsub.trans Ioi_subset_Ici_self)
      have hpc : ContinuousOn (fun r => p r (-ε)) (Icc s1 s2) :=
        (continuousOn_p_pos H).comp (continuousOn_id.prodMk continuousOn_const)
          fun r hr => ⟨hsub hr, trivial⟩
      have hdc : ContinuousOn (fun r => deriv (p r) (-ε)) (Icc s1 s2) :=
        (continuousOn_deriv_p_neg H hε.1).mono hsub
      exact ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hBfc.neg)).mul
        hpc).mul ((hac.div_const 2).mul hdc |>.sub hpc)
    -- Direct monotonicity via `hΦ_d - hgε_deriv`: let `Ψ r = Φε r - ∫_{s1}^r gε`, then `Ψ' ≤ 0`!
    let Ψ : ℝ → ℝ := fun r => Φε r - ∫ u in s1..r, gε u
    have hΨ_d : ∀ r ∈ Ioo s1 s2, HasDerivAt Ψ (Φε' r - gε r) r := fun r hr => by
      have hrc : Icc s1 s2 ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
      have hca : ContinuousAt gε r := hgε_c.continuousAt hrc
      have hgi : IntervalIntegrable gε volume s1 r :=
        (hgε_c.mono (by
          rw [uIcc_of_le hr.1.le]; exact Icc_subset_Icc_right hr.2.le)).intervalIntegrable
      exact (hΦ_d r ⟨hr.1.le, hr.2.le⟩).sub
        (intervalIntegral.integral_hasDerivAt_right hgi
          ⟨Icc s1 s2, Icc_mem_nhds hr.1 hr.2,
            hgε_c.aestronglyMeasurable measurableSet_Icc⟩ hca)
    have hΨ_c : ContinuousOn Ψ (Icc s1 s2) := by
      have hΦ_c : ContinuousOn Φε (Icc s1 s2) := fun r hr =>
        (hΦ_d r hr).continuousAt.continuousWithinAt
      have hprim : ContinuousOn (fun r => ∫ u in s1..r, gε u) (uIcc s1 s2) :=
        intervalIntegral.continuousOn_primitive_interval'
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs12).mpr
            (hgε_c.integrableOn_Icc.mono_set Ioc_subset_Icc_self))
          left_mem_uIcc
      rw [uIcc_of_le hs12] at hprim
      exact hΦ_c.sub hprim
    have hanti : AntitoneOn Ψ (Icc s1 s2) :=
      antitoneOn_of_deriv_nonpos (convex_Icc s1 s2) hΨ_c
        (fun r hr => (hΨ_d r (by rwa [interior_Icc] at hr)).differentiableAt.differentiableWithinAt)
        (fun r hr => by
          rw [interior_Icc] at hr
          rw [(hΨ_d r hr).deriv]
          linarith [hΦ_le r ⟨hr.1.le, hr.2.le⟩])
    have hle := hanti (left_mem_Icc.mpr hs12) (right_mem_Icc.mpr hs12) hs12
    dsimp only [Ψ, Φε, Eε, gε] at hle
    rw [intervalIntegral.integral_same, sub_zero] at hle
    linarith
  -- Step 4: Let `ε → 0⁺` using the Robin identity `hrobin`
  have hE_mono : ∀ s1 : ℝ, 0 < s1 → s1 ≤ s →
      Real.exp (-Bf s) * (∫ z in Iic (0 : ℝ), (p s z) ^ 2) ≤
        Real.exp (-Bf s1) * (∫ z in Iic (0 : ℝ), (p s1 z) ^ 2) := fun s1 hs1 hs1s => by
    obtain ⟨U, hU, hUb⟩ := hpyL_bd s1 s hs1 hs1s
    obtain ⟨c0, C0, hc0, hle, hcd⟩ := diffCoeff_bounds H hs.le
    let εk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
    have hεk : ∀ k, εk k ∈ Ioo (0 : ℝ) 1 := fun k =>
      ⟨by positivity, (div_lt_one (by positivity : (0 : ℝ) < (k : ℝ) + 2)).mpr
        (by have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith)⟩
    have hεk_t : Tendsto εk atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun k => (hεk k).1)
    have hElim : ∀ r : ℝ, 0 < r →
        Tendsto (fun k => ∫ z in Iic (-εk k), (p r z) ^ 2) atTop
          (𝓝 (∫ z in Iic (0 : ℝ), (p r z) ^ 2)) := fun r hr => by
      have hi := hE_int r hr
      simp_rw [← integral_indicator measurableSet_Iic]
      refine tendsto_integral_of_dominated_convergence
        (fun z => ‖(Iic (0 : ℝ)).indicator (fun w => (p r w) ^ 2) z‖)
        ?_ (hi.integrable_indicator measurableSet_Iic).norm ?_ ?_
      · intro k
        exact (aestronglyMeasurable_indicator_iff measurableSet_Iic).mpr
          (hi.mono_set (Iic_subset_Iic.mpr (by linarith [(hεk k).1]))).aestronglyMeasurable
      · intro k; refine Eventually.of_forall fun z => by
          by_cases hz : z ∈ Iic (-εk k)
          · have hz0 : z ∈ Iic (0 : ℝ) := mem_Iic.mpr (by linarith [mem_Iic.mp hz, (hεk k).1])
            simp [hz, hz0]
          · simp [hz]
      · have hne : ∀ᵐ z : ℝ, z ≠ 0 := by rw [ae_iff]; simp
        filter_upwards [hne] with z hz
        rcases lt_or_gt_of_ne hz with hlt | hgt
        · refine tendsto_const_nhds.congr' ?_
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / (-z))
          filter_upwards [eventually_ge_atTop N] with k hk
          have hk2 : 1 / (-z) < (k : ℝ) + 2 :=
            hN.trans (by exact_mod_cast (by omega : N < k + 2))
          have : εk k < -z := by
            dsimp only [εk]; rw [div_lt_iff₀ (by positivity)]
            linarith [(div_lt_iff₀ (neg_pos.mpr hlt)).mp hk2]
          exact (indicator_of_mem (mem_Iic.mpr hlt.le) (fun w => (p r w) ^ 2)).trans
            (indicator_of_mem (mem_Iic.mpr (show z ≤ -εk k by linarith))
              (fun w => (p r w) ^ 2)).symm
        · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
          exact (indicator_of_notMem (show z ∉ Iic (0 : ℝ) from not_le.mpr hgt)
              (fun w => (p r w) ^ 2)).trans
            (indicator_of_notMem (show z ∉ Iic (-εk k) from
              not_le.mpr (lt_trans (neg_neg_of_pos (hεk k).1) hgt))
              (fun w => (p r w) ^ 2)).symm
    have hlhs : Tendsto (fun k =>
        Real.exp (-Bf s) * (∫ z in Iic (-εk k), (p s z) ^ 2) -
          Real.exp (-Bf s1) * (∫ z in Iic (-εk k), (p s1 z) ^ 2)) atTop
        (𝓝 (Real.exp (-Bf s) * (∫ z in Iic (0 : ℝ), (p s z) ^ 2) -
          Real.exp (-Bf s1) * (∫ z in Iic (0 : ℝ), (p s1 z) ^ 2))) :=
      ((hElim s hs).const_mul _).sub ((hElim s1 hs1).const_mul _)
    have hBf_nn : ∀ r : ℝ, 0 ≤ r → 0 ≤ Bf r := fun r hr => by
      dsimp only [Bf]; rw [intervalIntegral.integral_of_le hr]
      exact setIntegral_nonneg measurableSet_Ioc fun u hu =>
        (one_div_pos.mpr (diffCoeff_pos H hu.1.le)).le
    have hrhs : Tendsto (fun k =>
        ∫ r in s1..s, 2 * Real.exp (-Bf r) * p r (-εk k) *
          ((diffCoeff m r / 2) * deriv (p r) (-εk k) - p r (-εk k))) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ in Ioc s1 s, (0 : ℝ) := by simp
      rw [h0]
      simp_rw [intervalIntegral.integral_of_le hs1s]
      refine tendsto_integral_of_dominated_convergence
        (fun _ => 2 * U * ((C0 / 2 + 1) * U)) ?_ (integrableOn_const (hs :=
          measure_Ioc_lt_top.ne)) ?_ ?_
      · intro k
        have hsub : Ioc s1 s ⊆ Ioi (0 : ℝ) := fun r hr => hs1.trans hr.1
        have hBfc : ContinuousOn Bf (Ioc s1 s) := fun r hr =>
          (hBf_deriv r (hsub hr)).continuousAt.continuousWithinAt
        have hpc : ContinuousOn (fun r => p r (-εk k)) (Ioc s1 s) :=
          (continuousOn_p_pos H).comp (continuousOn_id.prodMk continuousOn_const)
            fun r hr => ⟨hsub hr, trivial⟩
        have hdc : ContinuousOn (fun r => deriv (p r) (-εk k)) (Ioc s1 s) :=
          (continuousOn_deriv_p_neg H (hεk k).1).mono hsub
        have hcgk : ContinuousOn (fun r => 2 * Real.exp (-Bf r) * p r (-εk k) *
            ((diffCoeff m r / 2) * deriv (p r) (-εk k) - p r (-εk k))) (Ioc s1 s) :=
          ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hBfc.neg)).mul
            hpc).mul ((((continuousOn_diffCoeff H).mono
              (hsub.trans Ioi_subset_Ici_self)).div_const 2).mul hdc |>.sub hpc)
        exact hcgk.aestronglyMeasurable measurableSet_Ioc
      · intro k; filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hr0 : 0 < r := hs1.trans hr.1
        obtain ⟨hpb, hdb⟩ := hUb r ⟨hr.1.le, hr.2⟩ (εk k) (hεk k)
        have he1 : Real.exp (-Bf r) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [hBf_nn r hr0.le])
        have harC := (hcd r ⟨hr0.le, hr.2⟩).2
        have hrob_b : |(diffCoeff m r / 2) * deriv (p r) (-εk k) - p r (-εk k)| ≤
            (C0 / 2 + 1) * U := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_of_nonneg (show 0 ≤ diffCoeff m r / 2 by
            linarith [diffCoeff_pos H hr0.le])]
          calc (diffCoeff m r / 2) * |deriv (p r) (-εk k)| + |p r (-εk k)|
              ≤ (C0 / 2) * U + U := add_le_add
                (mul_le_mul (by linarith) hdb (abs_nonneg _) (by linarith [hc0, hle])) hpb
            _ = (C0 / 2 + 1) * U := by ring
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (mul_le_mul (mul_le_of_le_one_right zero_le_two he1) hpb
          (abs_nonneg _) zero_le_two) hrob_b (abs_nonneg _) (by positivity)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hr0 : 0 < r := hs1.trans hr.1
        have hd_t := (hpyL_lim r hr0).comp hεk_t
        have hp_c : ContinuousAt (p r) 0 :=
          ((continuousOn_p_pos H).continuousAt
            (prod_mem_nhds (Ioi_mem_nhds hr0) univ_mem)).comp
            (continuousAt_const.prodMk continuousAt_id)
        have hneg_k : Tendsto (fun k => -εk k) atTop (𝓝 0) := by
          have h0 := (continuous_neg.tendsto (0 : ℝ)).comp (hεk_t.mono_right nhdsWithin_le_nhds)
          rwa [neg_zero] at h0
        have hp_t : Tendsto (fun k => p r (-εk k)) atTop (𝓝 (p r 0)) := hp_c.tendsto.comp hneg_k
        have hlim := ((hp_t.const_mul (2 * Real.exp (-Bf r))).mul
          ((hd_t.const_mul (diffCoeff m r / 2)).sub hp_t))
        simpa [hrobin r hr0] using hlim
    have hdiff_le := le_of_tendsto_of_tendsto hlhs hrhs
      (Eventually.of_forall fun k => hE_gronwall_eps s1 s (εk k) hs1 hs1s (hεk k))
    linarith
  -- Step 5: `lim_{s1 → 0⁺} E(s1) = 0`!
  have hE_zero : Tendsto (fun r => Real.exp (-Bf r) * (∫ z in Iic (0 : ℝ), (p r z) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    obtain ⟨c0, C0, hc0, hle, hcd⟩ := diffCoeff_bounds H hs.le
    obtain ⟨K, hK, hKb⟩ := deriv_m_bound H hs.le
    set Cinit := 2 * (H.M + 2 * K * Real.sqrt s / Real.sqrt (2 * Real.pi * c0)) ^ 2 *
      Real.sqrt Real.pi
    have hbound : ∀ r ∈ Ioo (0 : ℝ) s,
        Real.exp (-Bf r) * (∫ z in Iic (0 : ℝ), (p r z) ^ 2) ≤
          Cinit * Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 r) := fun r hr => by
      set A0 := OMA.S_mo_413848.intDiffusivity m 0 r
      have hA0 : 0 < A0 := intDiffusivity_pos H le_rfl hr.1
      have hpt : ∀ z : ℝ, z ≤ 0 →
          |p r z| ≤ (H.M + 2 * K * Real.sqrt s / Real.sqrt (2 * Real.pi * c0)) *
            Real.exp (-(z ^ 2) / (2 * A0)) := fun z hz => by
        rw [show p r z = p0 ρ m r z + qTerm m r z from p_eq_add ρ m hr.1 z]
        refine (abs_add_le _ _).trans ?_
        -- Bound `|p0 r z|`
        have hb0 : |p0 ρ m r z| ≤ H.M * Real.exp (-(z ^ 2) / (2 * A0)) := by
          have hp0_nn : 0 ≤ p0 ρ m r z :=
            setIntegral_nonneg measurableSet_Ioi fun x hx =>
              mul_nonneg (H.hρ_nonneg x hx.le) (by
                rw [heatDriftKernel_eq]; exact gaussKernel_nonneg hA0 _ _)
          rw [abs_of_nonneg hp0_nn]
          have hgi : IntegrableOn (gaussKernel A0 0) (Ioi 0) :=
            (integrable_gaussKernel hA0 0).integrableOn
          have hpt0 : ∀ x ∈ Ioi (0 : ℝ),
              ρ x * OMA.S_mo_413848.heatDriftKernel m 0 x r z ≤
                (H.M * Real.exp (-(z ^ 2) / (2 * A0))) * gaussKernel A0 0 x := fun x hx => by
            rw [heatDriftKernel_eq, sub_zero]
            have hsq : z ^ 2 + x ^ 2 ≤ (z - (x + r)) ^ 2 := by
              have hx0 : 0 < x := hx
              have hr0 : 0 < r := hr.1
              nlinarith
            have hexp : Real.exp (-((z - (x + r)) ^ 2) / (2 * A0)) ≤
                Real.exp (-(z ^ 2) / (2 * A0)) * Real.exp (-((x - 0) ^ 2) / (2 * A0)) := by
              rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
              have : (z ^ 2 + x ^ 2) / (2 * A0) ≤ (z - (x + r)) ^ 2 / (2 * A0) :=
                div_le_div_of_nonneg_right hsq (by positivity)
              rw [show -(z ^ 2) / (2 * A0) + -((x - 0) ^ 2) / (2 * A0) =
                -((z ^ 2 + x ^ 2) / (2 * A0)) by ring, neg_div]
              linarith
            calc ρ x * gaussKernel A0 (x + r) z
                ≤ H.M * ((1 / Real.sqrt (2 * Real.pi * A0)) *
                    (Real.exp (-(z ^ 2) / (2 * A0)) *
                      Real.exp (-((x - 0) ^ 2) / (2 * A0)))) := by
                  unfold gaussKernel
                  exact mul_le_mul (H.hρ_le x hx.le)
                    (mul_le_mul_of_nonneg_left hexp (by positivity))
                    (by positivity) H.hM_pos.le
              _ = (H.M * Real.exp (-(z ^ 2) / (2 * A0))) * gaussKernel A0 0 x := by
                  unfold gaussKernel; ring
          have hp0i : IntegrableOn (fun x => ρ x * OMA.S_mo_413848.heatDriftKernel m 0 x r z)
              (Ioi 0) := by
            refine (H.hρ_int.const_mul (1 / Real.sqrt (2 * Real.pi * A0))).mono'
              (H.hρ_int.aestronglyMeasurable.mul
                ((show Continuous fun x => OMA.S_mo_413848.heatDriftKernel m 0 x r z by
                  unfold OMA.S_mo_413848.heatDriftKernel; fun_prop).aestronglyMeasurable)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            rw [heatDriftKernel_eq, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (H.hρ_nonneg x hx.le), abs_of_nonneg (gaussKernel_nonneg hA0 _ _),
              mul_comm]
            exact mul_le_mul_of_nonneg_right (gaussKernel_le hA0 _ _) (H.hρ_nonneg x hx.le)
          calc p0 ρ m r z
              ≤ ∫ x in Ioi (0 : ℝ),
                  (H.M * Real.exp (-(z ^ 2) / (2 * A0))) * gaussKernel A0 0 x :=
                setIntegral_mono_on hp0i (hgi.const_mul _) measurableSet_Ioi hpt0
            _ = (H.M * Real.exp (-(z ^ 2) / (2 * A0))) *
                  (∫ x in Ioi (0 : ℝ), gaussKernel A0 0 x) := integral_const_mul _ _
            _ ≤ H.M * Real.exp (-(z ^ 2) / (2 * A0)) :=
                mul_le_of_le_one_right (mul_nonneg H.hM_pos.le (Real.exp_nonneg _))
                  (by rw [integral_gaussKernel_Ioi hA0]; exact stdNormalCDF_le_one _)
        -- Bound `|qTerm r z|`
        have hb1 : |qTerm m r z| ≤
            (2 * K * Real.sqrt s / Real.sqrt (2 * Real.pi * c0)) *
              Real.exp (-(z ^ 2) / (2 * A0)) := by
          obtain ⟨hisq, hsq_v⟩ := integrable_inv_sqrt_sub hr.1
          dsimp only [qTerm]; rw [← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          set Cq := (K / Real.sqrt (2 * Real.pi * c0)) * Real.exp (-(z ^ 2) / (2 * A0))
          calc ∫ t in Ioo (0 : ℝ) r,
                ‖deriv m t * OMA.S_mo_413848.heatDriftKernel m t 0 r z‖
              ≤ ∫ t in Ioo (0 : ℝ) r, Cq * (1 / Real.sqrt (r - t)) := by
                by_cases hi : IntegrableOn
                    (fun t => ‖deriv m t * OMA.S_mo_413848.heatDriftKernel m t 0 r z‖) (Ioo 0 r)
                · refine setIntegral_mono_on hi (hisq.const_mul Cq) measurableSet_Ioo
                    fun t ht => ?_
                  set At := OMA.S_mo_413848.intDiffusivity m t r
                  have hAb := (intDiffusivity_bounds H ht.2.le
                    (fun u hu => hcd u ⟨ht.1.le.trans hu.1, hu.2.trans hr.2.le⟩) ht.1.le).1
                  have hAt : 0 < At := lt_of_lt_of_le (mul_pos hc0 (sub_pos.mpr ht.2)) hAb
                  have hAt_le : At ≤ A0 := intDiffusivity_mono H le_rfl ht.1.le ht.2.le le_rfl
                  have hexp : Real.exp (-((z - (0 + (r - t))) ^ 2) / (2 * At)) ≤
                      Real.exp (-(z ^ 2) / (2 * A0)) := by
                    apply Real.exp_le_exp.mpr
                    have h1 : z ^ 2 / (2 * A0) ≤ z ^ 2 / (2 * At) :=
                      div_le_div_of_nonneg_left (sq_nonneg z) (by positivity) (by linarith)
                    have h2 : z ^ 2 / (2 * At) ≤ (z - (0 + (r - t))) ^ 2 / (2 * At) :=
                      div_le_div_of_nonneg_right (by nlinarith [ht.2]) (by positivity)
                    simp only [neg_div]; linarith
                  have hpr : 1 / Real.sqrt (2 * Real.pi * At) ≤
                      (1 / Real.sqrt (2 * Real.pi * c0)) * (1 / Real.sqrt (r - t)) := by
                    have hrt : 0 < r - t := sub_pos.mpr ht.2
                    have hlep : 2 * Real.pi * c0 * (r - t) ≤ 2 * Real.pi * At := by
                      rw [mul_assoc (2 * Real.pi) c0]
                      exact mul_le_mul_of_nonneg_left hAb (by positivity)
                    refine (one_div_le_one_div_of_le (by positivity)
                      (Real.sqrt_le_sqrt hlep)).trans_eq ?_
                    rw [Real.sqrt_mul (by positivity) (r - t)]; ring
                  rw [heatDriftKernel_eq, Real.norm_eq_abs, abs_mul,
                    abs_of_nonneg (gaussKernel_nonneg hAt _ _)]
                  unfold gaussKernel
                  calc |deriv m t| * ((1 / Real.sqrt (2 * Real.pi * At)) *
                        Real.exp (-((z - (0 + (r - t))) ^ 2) / (2 * At)))
                      ≤ K * (((1 / Real.sqrt (2 * Real.pi * c0)) * (1 / Real.sqrt (r - t))) *
                        Real.exp (-(z ^ 2) / (2 * A0))) :=
                        mul_le_mul (hKb t ⟨ht.1, ht.2.trans hr.2⟩)
                          (mul_le_mul hpr hexp (Real.exp_nonneg _) (by positivity))
                          (by positivity) hK.le
                    _ = Cq * (1 / Real.sqrt (r - t)) := by dsimp only [Cq]; ring
                · rw [integral_undef hi]
                  exact setIntegral_nonneg measurableSet_Ioo fun t ht => by
                    have : 0 < r - t := sub_pos.mpr ht.2; positivity
            _ = Cq * (2 * Real.sqrt r) := by rw [integral_const_mul, hsq_v]
            _ ≤ Cq * (2 * Real.sqrt s) :=
                mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_le_sqrt hr.2.le])
                  (by positivity)
            _ = (2 * K * Real.sqrt s / Real.sqrt (2 * Real.pi * c0)) *
                  Real.exp (-(z ^ 2) / (2 * A0)) := by dsimp only [Cq]; ring
        linarith
      set L0 := H.M + 2 * K * Real.sqrt s / Real.sqrt (2 * Real.pi * c0)
      have hgi : Integrable (fun z : ℝ => L0 ^ 2 * Real.exp (-(1 / A0) * z ^ 2)) volume :=
        (integrable_exp_neg_mul_sq (by positivity)).const_mul (L0 ^ 2)
      have hE_le : ∫ z in Iic (0 : ℝ), (p r z) ^ 2 ≤
          L0 ^ 2 * Real.sqrt Real.pi * Real.sqrt A0 := by
        calc ∫ z in Iic (0 : ℝ), (p r z) ^ 2
            ≤ ∫ z in Iic (0 : ℝ), L0 ^ 2 * Real.exp (-(1 / A0) * z ^ 2) :=
              setIntegral_mono_on (hE_int r hr.1) hgi.integrableOn measurableSet_Iic
                fun z hz => by
                  rw [← sq_abs]
                  refine (pow_le_pow_left₀ (abs_nonneg _) (hpt z hz) 2).trans_eq ?_
                  rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
          _ ≤ ∫ z : ℝ, L0 ^ 2 * Real.exp (-(1 / A0) * z ^ 2) :=
              setIntegral_le_integral hgi (Eventually.of_forall fun z => by positivity)
          _ = L0 ^ 2 * Real.sqrt Real.pi * Real.sqrt A0 := by
              rw [integral_const_mul, integral_gaussian (1 / A0),
                show Real.pi / (1 / A0) = Real.pi * A0 by field_simp,
                Real.sqrt_mul Real.pi_pos.le A0, mul_assoc]
      have hBf0 : 0 ≤ Bf r := by
        dsimp only [Bf]; rw [intervalIntegral.integral_of_le hr.1.le]
        exact setIntegral_nonneg measurableSet_Ioc fun u hu =>
          (one_div_pos.mpr (diffCoeff_pos H hu.1.le)).le
      have he1 : Real.exp (-Bf r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc Real.exp (-Bf r) * (∫ z in Iic (0 : ℝ), (p r z) ^ 2)
          ≤ 1 * (L0 ^ 2 * Real.sqrt Real.pi * Real.sqrt A0) :=
            mul_le_mul he1 hE_le
              (setIntegral_nonneg measurableSet_Iic fun z _ => sq_nonneg _) zero_le_one
        _ ≤ Cinit * Real.sqrt A0 := by
            dsimp only [Cinit]
            have : 0 ≤ L0 ^ 2 * Real.sqrt Real.pi * Real.sqrt A0 := by positivity
            linarith
    have hrhs0 : Tendsto
        (fun r => Cinit * Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 r))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).comp
        (tendsto_intDiffusivity_zero H)).const_mul Cinit
    refine squeeze_zero' (Eventually.of_forall fun r =>
      mul_nonneg (Real.exp_nonneg _)
        (setIntegral_nonneg measurableSet_Iic fun z _ => sq_nonneg _)) ?_ hrhs0
    filter_upwards [Ioo_mem_nhdsGT hs] with r hr
    exact hbound r hr
  -- Step 6: Conclude `∫_{z ≤ 0} p(s, z)^2 dz = 0` and hence `p s y = 0` for all `y ≤ 0`!
  have hle0 : Real.exp (-Bf s) * (∫ z in Iic (0 : ℝ), (p s z) ^ 2) ≤ 0 :=
    ge_of_tendsto hE_zero (by
      filter_upwards [Ioo_mem_nhdsGT hs] with s1 hs1
      exact hE_mono s1 hs1.1 hs1.2.le)
  have hge0 : 0 ≤ ∫ z in Iic (0 : ℝ), (p s z) ^ 2 :=
    setIntegral_nonneg measurableSet_Iic fun _ _ => sq_nonneg _
  have hEs0 : ∫ z in Iic (0 : ℝ), (p s z) ^ 2 = 0 := by
    have hexp : 0 < Real.exp (-Bf s) := Real.exp_pos _
    exact le_antisymm (nonpos_of_mul_nonpos_right hle0 hexp) hge0
  have hae0 : ∀ᵐ z ∂volume.restrict (Iic (0 : ℝ)), (p s z) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      (hE_int s hs)).mp hEs0
  have hpc : Continuous (p s) := continuous_iff_continuousAt.mpr fun z =>
    ((continuousOn_p_pos H).continuousAt
      (prod_mem_nhds (Ioi_mem_nhds hs) univ_mem)).comp
      (continuousAt_const.prodMk continuousAt_id)
  have hneg_zero : ∀ z < (0 : ℝ), p s z = 0 := fun z hz => by
    by_contra hne
    have hpos : 0 < (p s z) ^ 2 := sq_pos_of_ne_zero hne
    obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.mp (hpc.pow 2).continuousAt
      ((p s z) ^ 2 / 2) (half_pos hpos)
    set r := min (δ / 2) (-z / 2)
    have hr : 0 < r := lt_min (half_pos hδ) (by linarith)
    have hr1 : r ≤ δ / 2 := min_le_left _ _
    have hr2 : r ≤ -z / 2 := min_le_right _ _
    have hsub : Ioo (z - r) (z + r) ⊆ Iic (0 : ℝ) := fun w hw =>
      mem_Iic.mpr (by linarith [hw.2, hr2])
    have hpos_on : ∀ w ∈ Ioo (z - r) (z + r), 0 < (p s w) ^ 2 := fun w hw => by
      have hlt : |w - z| < δ := by
        rw [abs_lt]; constructor <;> linarith [hw.1, hw.2, hr1]
      have hd := hδb hlt
      rw [Real.dist_eq] at hd
      change |(p s w) ^ 2 - (p s z) ^ 2| < (p s z) ^ 2 / 2 at hd
      rw [abs_lt] at hd; linarith
    have hae_sub : ∀ᵐ w ∂volume.restrict (Ioo (z - r) (z + r)), (p s w) ^ 2 = 0 :=
      ae_restrict_of_ae_restrict_of_subset hsub hae0
    have hvol : volume (Ioo (z - r) (z + r)) ≠ 0 := by
      rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have : NeZero (volume.restrict (Ioo (z - r) (z + r))) :=
      ⟨mt Measure.restrict_eq_zero.mp hvol⟩
    obtain ⟨w, hw0, hw⟩ := (hae_sub.and (ae_restrict_mem measurableSet_Ioo)).exists
    exact (hpos_on w hw).ne' hw0
  rcases lt_or_eq_of_le hy with hlt | rfl
  · exact hneg_zero y hlt
  · have ht : Tendsto (p s) (𝓝[<] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with z hz; exact (hneg_zero z hz).symm)
    exact tendsto_nhds_unique (hpc.continuousAt.mono_left nhdsWithin_le_nhds) ht

/-! ### 7. Boundary compatibility `ρ(0) = 0`, global continuity on `[0, ∞)²`, and main theorem -/

private lemma rho_zero_eq_zero {ρ m : ℝ → ℝ} (H : Hyp ρ m) : ρ 0 = 0 := by
  obtain ⟨c0, C0, hc0, _, hcd⟩ := diffCoeff_bounds H zero_le_one
  obtain ⟨K, hK, hKb⟩ := deriv_m_bound H zero_le_one
  let rhoPos : ℝ → ℝ := fun x => if 0 < x then ρ x else 0
  have hrho_m : AEStronglyMeasurable rhoPos volume := by
    have heq : rhoPos = (Ioi (0 : ℝ)).indicator ρ := funext fun x => by
      dsimp only [rhoPos]; by_cases h : 0 < x <;> simp [h]
    rw [heq]; exact
      (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr H.hρ_int.aestronglyMeasurable
  have hp0_lim : Tendsto (fun s : ℝ => p0 ρ m s 0) (𝓝[>] (0 : ℝ)) (𝓝 (ρ 0 / 2)) := by
    have hp0_rew : ∀ s : ℝ, 0 < s → p0 ρ m s 0 =
        ∫ r : ℝ,
          rhoPos (-s + Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 s) * r) *
            stdNormalPDF r := fun s hs => by
      have hA : 0 < OMA.S_mo_413848.intDiffusivity m 0 s := intDiffusivity_pos H le_rfl hs
      dsimp only [p0]
      rw [← integral_indicator measurableSet_Ioi, ← integral_mul_gaussKernel hA (-s)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : 0 < x
      · have h1 : x ∈ Ioi (0 : ℝ) := hx
        rw [indicator_of_mem h1]; dsimp only [rhoPos]; rw [if_pos hx]
        congr 1; unfold OMA.S_mo_413848.heatDriftKernel gaussKernel; congr 3; ring
      · have h1 : x ∉ Ioi (0 : ℝ) := hx
        rw [indicator_of_notMem h1]; dsimp only [rhoPos]; rw [if_neg hx, zero_mul]
    have hlim_val : ρ 0 / 2 =
        ∫ r : ℝ, (if 0 < r then ρ 0 else 0) * stdNormalPDF r := by
      have heq : (fun r : ℝ => (if 0 < r then ρ 0 else 0) * stdNormalPDF r) =
          (Ioi (0 : ℝ)).indicator (fun r => ρ 0 * stdNormalPDF r) := funext fun r => by
        by_cases h : 0 < r <;> simp [h]
      rw [heq, integral_indicator measurableSet_Ioi, integral_const_mul,
        integral_Ioi_eq_cdf_neg, neg_zero, stdNormalCDF_zero]; ring
    rw [hlim_val]
    refine (tendsto_integral_filter_of_dominated_convergence
      (fun r => H.M * stdNormalPDF r) ?_ ?_ (integrable_stdNormalPDF.const_mul H.M) ?_).congr'
      (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (hp0_rew s hs).symm)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hsA : 0 < Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 s) :=
        Real.sqrt_pos.mpr (intDiffusivity_pos H le_rfl hs)
      have hqmp : Measure.QuasiMeasurePreserving
          (fun r : ℝ => -s + Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 s) * r)
          volume volume :=
        (measurePreserving_add_left volume (-s)).quasiMeasurePreserving.comp
          (⟨(continuous_const.mul continuous_id).measurable,
            Measure.AbsolutelyContinuous.mk fun S hSm hS0 => by
              have hpre : (fun r : ℝ =>
                  Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 s) * r) ⁻¹' S =
                  (Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 s))⁻¹ • S := by
                ext r; simp only [mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀
                  (inv_ne_zero hsA.ne'), inv_inv, smul_eq_mul]
              rw [Measure.map_apply (measurable_const_mul _) hSm,
                hpre, Measure.addHaar_smul, hS0, mul_zero]⟩)
      exact (hrho_m.comp_quasiMeasurePreserving hqmp).mul
        integrable_stdNormalPDF.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s _
      refine Eventually.of_forall fun r => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdNormalPDF_nonneg r)]
      refine mul_le_mul_of_nonneg_right ?_ (stdNormalPDF_nonneg r)
      dsimp only [rhoPos]; split_ifs with h
      · rw [abs_of_nonneg (H.hρ_nonneg _ h.le)]; exact H.hρ_le _ h.le
      · rw [abs_zero]; exact H.hM_pos.le
    · have hne : ∀ᵐ r : ℝ, r ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne] with r hr
      have harg0 : Tendsto
          (fun s : ℝ => -s + Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 s) * r)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h1 : Tendsto (fun s : ℝ => -s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        have h2 : Tendsto
            (fun s : ℝ => Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 s) * r)
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using ((Real.continuous_sqrt.tendsto 0).comp
            (tendsto_intDiffusivity_zero H)).mul_const r
        simpa using h1.add h2
      rcases lt_or_gt_of_ne hr with hlt | hgt
      · simp only [not_lt.mpr hlt.le, ↓reduceIte, zero_mul]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hneg : -s + Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 s) * r < 0 := by
          have : Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 s) * r ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hlt.le
          linarith [mem_Ioi.mp hs]
        dsimp only [rhoPos]; rw [if_neg (not_lt.mpr hneg.le), zero_mul]
      · simp only [hgt, ↓reduceIte]
        have hpos_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
            0 < -s + Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 s) * r := by
          filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (mul_pos hc0 (sq_pos_of_pos hgt)))]
            with s hs
          have hs1 : s < 1 := lt_of_lt_of_le hs.2 (min_le_left _ _)
          have hsc : s < c0 * r ^ 2 := lt_of_lt_of_le hs.2 (min_le_right _ _)
          have hAb := (intDiffusivity_bounds H hs.1.le
            (fun u hu => hcd u ⟨hu.1, hu.2.trans hs1.le⟩) le_rfl).1
          rw [sub_zero] at hAb
          have hsq : s ^ 2 < (Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 s) * r) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by nlinarith [hs.1])]
            calc s ^ 2 = s * s := sq s
              _ < s * (c0 * r ^ 2) := mul_lt_mul_of_pos_left hsc hs.1
              _ = (c0 * s) * r ^ 2 := by ring
              _ ≤ OMA.S_mo_413848.intDiffusivity m 0 s * r ^ 2 :=
                  mul_le_mul_of_nonneg_right hAb (sq_nonneg r)
          have hlt_s : s < Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 s) * r := by
            have hnn : 0 ≤ Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 s) * r :=
              mul_nonneg (Real.sqrt_nonneg _) hgt.le
            nlinarith [hs.1]
          linarith
        have harg_ici : Tendsto
            (fun s : ℝ => -s + Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 s) * r)
            (𝓝[>] (0 : ℝ)) (𝓝[≥] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg0
            (by filter_upwards [hpos_ev] with s hs; exact hs.le)
        refine (((H.hρ_cont 0 (mem_Ici.mpr le_rfl)).tendsto.comp harg_ici).mul_const
          (stdNormalPDF r)).congr' ?_
        filter_upwards [hpos_ev] with s hs
        dsimp only [Function.comp_def, rhoPos]; rw [if_pos hs]
  have hq_lim : Tendsto (fun s : ℝ => qTerm m s 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hrhs : Tendsto (fun s : ℝ =>
        (K / Real.sqrt (2 * Real.pi * c0)) * (2 * Real.sqrt s)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (((Real.continuous_sqrt.tendsto 0).mono_left
        nhdsWithin_le_nhds).const_mul 2).const_mul (K / Real.sqrt (2 * Real.pi * c0))
    refine squeeze_zero_norm' ?_ hrhs
    filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
    obtain ⟨hisq, hsq_v⟩ := integrable_inv_sqrt_sub hs.1
    dsimp only [qTerm]
    refine (norm_integral_le_integral_norm _).trans ?_
    set Cq := K / Real.sqrt (2 * Real.pi * c0)
    calc ∫ t in Ioo (0 : ℝ) s, ‖deriv m t * OMA.S_mo_413848.heatDriftKernel m t 0 s 0‖
        ≤ ∫ t in Ioo (0 : ℝ) s, Cq * (1 / Real.sqrt (s - t)) := by
          by_cases hi : IntegrableOn
              (fun t => ‖deriv m t * OMA.S_mo_413848.heatDriftKernel m t 0 s 0‖) (Ioo 0 s)
          · refine setIntegral_mono_on hi (hisq.const_mul Cq) measurableSet_Ioo fun t ht => ?_
            have hAb := (intDiffusivity_bounds H ht.2.le
              (fun u hu => hcd u ⟨ht.1.le.trans hu.1, hu.2.trans hs.2.le⟩) ht.1.le).1
            have hAt : 0 < OMA.S_mo_413848.intDiffusivity m t s :=
              lt_of_lt_of_le (mul_pos hc0 (sub_pos.mpr ht.2)) hAb
            rw [heatDriftKernel_eq, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (gaussKernel_nonneg hAt _ _)]
            have h2 : gaussKernel (OMA.S_mo_413848.intDiffusivity m t s) (0 + (s - t)) 0 ≤
                (1 / Real.sqrt (2 * Real.pi * c0)) * (1 / Real.sqrt (s - t)) := by
              refine (gaussKernel_le hAt _ _).trans ?_
              have hle_p :
                2 * Real.pi * c0 * (s - t) ≤ 2 * Real.pi * OMA.S_mo_413848.intDiffusivity m t s :=
                  by
                rw [mul_assoc (2 * Real.pi) c0]; exact mul_le_mul_of_nonneg_left hAb (by positivity)
              have hst_p : 0 < s - t := sub_pos.mpr ht.2
              refine (one_div_le_one_div_of_le (by positivity)
                (Real.sqrt_le_sqrt hle_p)).trans_eq ?_
              rw [Real.sqrt_mul (by positivity) (s - t)]; ring
            calc |deriv m t| *
                  gaussKernel (OMA.S_mo_413848.intDiffusivity m t s) (0 + (s - t)) 0
                ≤ K * ((1 / Real.sqrt (2 * Real.pi * c0)) * (1 / Real.sqrt (s - t))) :=
                  mul_le_mul (hKb t ⟨ht.1, ht.2.trans hs.2⟩) h2 (gaussKernel_nonneg hAt _ _) hK.le
              _ = Cq * (1 / Real.sqrt (s - t)) := by dsimp only [Cq]; ring
          · rw [integral_undef hi]
            exact setIntegral_nonneg measurableSet_Ioo fun t ht => by
              have : 0 < s - t := sub_pos.mpr ht.2; positivity
      _ = Cq * (2 * Real.sqrt s) := by rw [integral_const_mul, hsq_v]
  have hp_lim : Tendsto (fun s : ℝ => OMA.S_mo_413848.candidateDensity ρ m s 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (ρ 0 / 2)) := by
    simpa using (hp0_lim.add hq_lim).congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs; exact (p_eq_add ρ m hs 0).symm)
  have hp_z : Tendsto (fun s : ℝ => OMA.S_mo_413848.candidateDensity ρ m s 0)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (p_eq_zero_of_nonpos H hs le_rfl).symm)
  linarith [tendsto_nhds_unique hp_lim hp_z]

private lemma continuousOn_p_quarter {ρ m : ℝ → ℝ} (H : Hyp ρ m) :
    ContinuousOn (Function.uncurry (OMA.S_mo_413848.candidateDensity ρ m))
      (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) := by
  intro ⟨s0, y0⟩ hq0
  rcases lt_or_eq_of_le (mem_Ici.mp hq0.1) with hs0 | rfl
  · exact ((continuousOn_p_pos H).continuousAt
      (prod_mem_nhds (Ioi_mem_nhds hs0) univ_mem)).continuousWithinAt
  · -- `s0 = 0`, `y0 ≥ 0`: use continuous extension `rhoExt` (since `ρ 0 = 0`!)
    have hy0 : 0 ≤ y0 := hq0.2
    have hρ0 : ρ 0 = 0 := rho_zero_eq_zero H
    let rhoExt : ℝ → ℝ := fun x => if 0 ≤ x then ρ x else 0
    have hrho_c : Continuous rhoExt := by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · exact continuousAt_const.congr (by
          filter_upwards [Iio_mem_nhds hlt] with z hz
          exact (if_neg (not_le.mpr (mem_Iio.mp hz))).symm)
      · rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨δ, hδ, hb⟩ :=
          Metric.continuousWithinAt_iff.mp (H.hρ_cont 0 (mem_Ici.mpr le_rfl)) ε hε
        refine ⟨δ, hδ, fun z hz => ?_⟩
        dsimp only [rhoExt]; rw [if_pos le_rfl, hρ0]
        by_cases hz0 : 0 ≤ z
        · rw [if_pos hz0]; simpa [hρ0] using hb hz0 hz
        · rw [if_neg hz0, dist_self]; exact hε
      · exact (H.hρ_cont.continuousAt (Ici_mem_nhds hgt)).congr (by
          filter_upwards [Ioi_mem_nhds hgt] with z hz
          exact (if_pos (mem_Ioi.mp hz).le).symm)
    have hrho_b : ∀ x : ℝ, 0 ≤ rhoExt x ∧ rhoExt x ≤ H.M := fun x => by
      dsimp only [rhoExt]; split_ifs with hx
      · exact ⟨H.hρ_nonneg x hx, H.hρ_le x hx⟩
      · exact ⟨le_rfl, H.hM_pos.le⟩
    obtain ⟨c0, C0, hc0, _, hcd⟩ := diffCoeff_bounds H zero_le_one
    obtain ⟨K, hK, hKb⟩ := deriv_m_bound H zero_le_one
    -- Show joint convergence along `Ioi 0 ×ˢ Ici 0` to `ρ y0`
    have hpos_lim : Tendsto (Function.uncurry (OMA.S_mo_413848.candidateDensity ρ m))
        (𝓝[Ioi (0 : ℝ) ×ˢ Ici (0 : ℝ)] (0, y0)) (𝓝 (ρ y0)) := by
      have hp0_rew : ∀ q : ℝ × ℝ, 0 < q.1 →
          p0 ρ m q.1 q.2 =
            ∫ r : ℝ,
              rhoExt (q.2 - q.1 +
                Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 q.1) * r) *
              stdNormalPDF r := fun q hq => by
        have hA := intDiffusivity_pos H le_rfl hq
        dsimp only [p0]
        rw [← integral_indicator measurableSet_Ioi,
          ← integral_mul_gaussKernel hA (q.2 - q.1)]
        refine integral_congr_ae ?_
        have hne : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
        filter_upwards [hne] with x hx
        by_cases hxp : 0 < x
        · have hm1 : x ∈ Ioi (0 : ℝ) := hxp
          rw [indicator_of_mem hm1]; dsimp only [rhoExt]; rw [if_pos hxp.le]
          congr 1; unfold OMA.S_mo_413848.heatDriftKernel gaussKernel; congr 3; ring
        · have hm1 : x ∉ Ioi (0 : ℝ) := hxp
          have hxn : ¬ 0 ≤ x := fun h => hxp (lt_of_le_of_ne h hx.symm)
          rw [indicator_of_notMem hm1]; dsimp only [rhoExt]; rw [if_neg hxn, zero_mul]
      have ht0 : Tendsto (fun q : ℝ × ℝ => p0 ρ m q.1 q.2)
          (𝓝[Ioi (0 : ℝ) ×ˢ Ici (0 : ℝ)] (0, y0)) (𝓝 (ρ y0)) := by
        have hval : ρ y0 = ∫ r : ℝ, rhoExt y0 * stdNormalPDF r := by
          rw [integral_const_mul, integral_stdNormalPDF, mul_one]
          dsimp only [rhoExt]; rw [if_pos hy0]
        rw [hval]
        refine (tendsto_integral_filter_of_dominated_convergence
          (F := fun q r => rhoExt (q.2 - q.1 +
            Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 q.1) * r) * stdNormalPDF r)
          (fun r => H.M * stdNormalPDF r) ?_ ?_
          (integrable_stdNormalPDF.const_mul H.M) ?_).congr' ?_
        · exact Eventually.of_forall fun q =>
            ((hrho_c.comp (continuous_const.add
              (continuous_const.mul continuous_id))).mul
              continuous_stdNormalPDF).aestronglyMeasurable
        · exact Eventually.of_forall fun q => Eventually.of_forall fun r => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hrho_b _).1,
              abs_of_nonneg (stdNormalPDF_nonneg r)]
            exact mul_le_mul_of_nonneg_right (hrho_b _).2 (stdNormalPDF_nonneg r)
        · refine Eventually.of_forall fun r => ?_
          have hfst : Tendsto Prod.fst (𝓝[Ioi (0 : ℝ) ×ˢ Ici (0 : ℝ)] (0, y0)) (𝓝[>] 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
              (by filter_upwards [self_mem_nhdsWithin] with q hq; exact hq.1)
          have hsnd : Tendsto Prod.snd (𝓝[Ioi (0 : ℝ) ×ˢ Ici (0 : ℝ)] (0, y0)) (𝓝 y0) :=
            continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have harg : Tendsto (fun q : ℝ × ℝ => q.2 - q.1 +
              Real.sqrt (OMA.S_mo_413848.intDiffusivity m 0 q.1) * r)
              (𝓝[Ioi (0 : ℝ) ×ˢ Ici (0 : ℝ)] (0, y0)) (𝓝 y0) := by
            have h1 := hsnd.sub (hfst.mono_right nhdsWithin_le_nhds)
            have h2 := (((Real.continuous_sqrt.tendsto 0).comp
              (tendsto_intDiffusivity_zero H)).comp hfst).mul_const r
            simpa using h1.add h2
          exact ((hrho_c.tendsto y0).comp harg).mul_const (stdNormalPDF r)
        · filter_upwards [self_mem_nhdsWithin] with q hq; exact (hp0_rew q hq.1).symm
      have ht1 : Tendsto (fun q : ℝ × ℝ => qTerm m q.1 q.2)
          (𝓝[Ioi (0 : ℝ) ×ˢ Ici (0 : ℝ)] (0, y0)) (𝓝 0) := by
        have hfst : Tendsto Prod.fst (𝓝[Ioi (0 : ℝ) ×ˢ Ici (0 : ℝ)] (0, y0)) (𝓝 0) :=
          continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hrhs : Tendsto (fun q : ℝ × ℝ =>
            (K / Real.sqrt (2 * Real.pi * c0)) * (2 * Real.sqrt q.1))
            (𝓝[Ioi (0 : ℝ) ×ˢ Ici (0 : ℝ)] (0, y0)) (𝓝 0) := by
          simpa using (((Real.continuous_sqrt.tendsto 0).comp hfst).const_mul 2).const_mul
            (K / Real.sqrt (2 * Real.pi * c0))
        refine squeeze_zero_norm' ?_ hrhs
        have hev : ∀ᶠ q : ℝ × ℝ in 𝓝[Ioi (0 : ℝ) ×ˢ Ici (0 : ℝ)] (0, y0),
            q.1 ∈ Ioo (0 : ℝ) 1 := by
          filter_upwards [self_mem_nhdsWithin, hfst.eventually (Iio_mem_nhds one_pos)]
            with q hq h1
          exact ⟨hq.1, h1⟩
        filter_upwards [hev] with q hq
        obtain ⟨hisq, hsq_v⟩ := integrable_inv_sqrt_sub hq.1
        dsimp only [qTerm]
        refine (norm_integral_le_integral_norm _).trans ?_
        set Cq := K / Real.sqrt (2 * Real.pi * c0)
        calc ∫ t in Ioo (0 : ℝ) q.1,
              ‖deriv m t * OMA.S_mo_413848.heatDriftKernel m t 0 q.1 q.2‖
            ≤ ∫ t in Ioo (0 : ℝ) q.1, Cq * (1 / Real.sqrt (q.1 - t)) := by
              by_cases hi : IntegrableOn
                  (fun t => ‖deriv m t * OMA.S_mo_413848.heatDriftKernel m t 0 q.1 q.2‖)
                  (Ioo 0 q.1)
              · refine setIntegral_mono_on hi (hisq.const_mul Cq) measurableSet_Ioo
                  fun t ht => ?_
                have hAb := (intDiffusivity_bounds H ht.2.le
                  (fun u hu => hcd u ⟨ht.1.le.trans hu.1, hu.2.trans hq.2.le⟩) ht.1.le).1
                have hAt : 0 < OMA.S_mo_413848.intDiffusivity m t q.1 :=
                  lt_of_lt_of_le (mul_pos hc0 (sub_pos.mpr ht.2)) hAb
                rw [heatDriftKernel_eq, Real.norm_eq_abs, abs_mul,
                  abs_of_nonneg (gaussKernel_nonneg hAt _ _)]
                have h2 : gaussKernel (OMA.S_mo_413848.intDiffusivity m t q.1)
                    (0 + (q.1 - t)) q.2 ≤
                    (1 / Real.sqrt (2 * Real.pi * c0)) * (1 / Real.sqrt (q.1 - t)) := by
                  refine (gaussKernel_le hAt _ _).trans ?_
                  have hqt : 0 < q.1 - t := sub_pos.mpr ht.2
                  have hlep : 2 * Real.pi * c0 * (q.1 - t) ≤
                      2 * Real.pi * OMA.S_mo_413848.intDiffusivity m t q.1 := by
                    rw [mul_assoc (2 * Real.pi) c0]
                    exact mul_le_mul_of_nonneg_left hAb (by positivity)
                  refine (one_div_le_one_div_of_le (by positivity)
                    (Real.sqrt_le_sqrt hlep)).trans_eq ?_
                  rw [Real.sqrt_mul (by positivity) (q.1 - t)]; ring
                calc |deriv m t| * gaussKernel
                      (OMA.S_mo_413848.intDiffusivity m t q.1) (0 + (q.1 - t)) q.2
                    ≤ K * ((1 / Real.sqrt (2 * Real.pi * c0)) * (1 / Real.sqrt (q.1 - t))) :=
                      mul_le_mul (hKb t ⟨ht.1, ht.2.trans hq.2⟩) h2
                        (gaussKernel_nonneg hAt _ _) hK.le
                  _ = Cq * (1 / Real.sqrt (q.1 - t)) := by dsimp only [Cq]; ring
              · rw [integral_undef hi]
                exact setIntegral_nonneg measurableSet_Ioo fun t ht => by
                  have : 0 < q.1 - t := sub_pos.mpr ht.2; positivity
          _ = Cq * (2 * Real.sqrt q.1) := by rw [integral_const_mul, hsq_v]
      simpa using (ht0.add ht1).congr' (by
        filter_upwards [self_mem_nhdsWithin] with q hq
        exact (p_eq_add ρ m hq.1 q.2).symm)
    -- Combine `s = 0` slice and `s > 0` slice
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hp0_val : Function.uncurry (OMA.S_mo_413848.candidateDensity ρ m) (0, y0) = ρ y0 :=
      if_pos rfl
    rw [hp0_val]
    obtain ⟨δ1, hδ1, hb1⟩ := Metric.tendsto_nhdsWithin_nhds.mp hpos_lim ε hε
    obtain ⟨δ2, hδ2, hb2⟩ := Metric.continuousWithinAt_iff.mp (H.hρ_cont y0 hy0) ε hε
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun q hq hdist => ?_⟩
    rcases lt_or_eq_of_le (mem_Ici.mp hq.1) with hpos | hzero
    · exact hb1 ⟨hpos, hq.2⟩ (lt_of_lt_of_le hdist (min_le_left _ _))
    · have hq0_val : Function.uncurry (OMA.S_mo_413848.candidateDensity ρ m) q = ρ q.2 :=
        if_pos hzero.symm
      rw [hq0_val]
      have hd2 : dist q.2 y0 < δ2 :=
        lt_of_le_of_lt (le_max_right (dist q.1 0) (dist q.2 y0))
          (lt_of_lt_of_le hdist (min_le_right _ _))
      exact hb2 hq.2 hd2

theorem solution_main :
    ∀ ρ m : ℝ → ℝ,
      OMA.S_mo_413848.IsSmoothProbDensity ρ →
      ContDiffOn ℝ 1 m (Ici (0 : ℝ)) →
      (∀ t : ℝ, 0 ≤ t → -1 < m t) →
      OMA.S_mo_413848.SatisfiesMassEquation ρ m →
      OMA.S_mo_413848.SolvesPDESystem ρ (OMA.S_mo_413848.candidateDensity ρ m) m := by
  intro ρ m ⟨hρ_sm, hρ_nn, ⟨M0, hρ_M0⟩, hρ_int, hρ_mass⟩ hm_c1 hm_gt hm_eq
  have H : Hyp ρ m := {
    hρ_cont := hρ_sm.continuousOn
    hρ_nonneg := hρ_nn
    M := max M0 1
    hM_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    hρ_le := fun x hx => (hρ_M0 x hx).trans (le_max_left _ _)
    hρ_int := hρ_int
    hρ_mass := hρ_mass
    hm_c1 := hm_c1
    hm_gt := hm_gt
    hm_eq := hm_eq
  }
  refine ⟨continuousOn_p_quarter H, ?_, ?_, ?_, ?_⟩
  · intro t ht x hx
    obtain ⟨h1, h2, h3, hpde, _, _⟩ := p_interior_pde H ht hx.ne'
    refine ⟨h1, h2, h3, ?_⟩
    rw [hpde]; unfold diffCoeff
    have hm1 : 1 + m t ≠ 0 := (by linarith [hm_gt t ht.le] : 0 < 1 + m t).ne'
    field_simp
  · intro t ht
    rcases lt_or_eq_of_le ht with hpos | rfl
    · obtain ⟨hi, _, hm_pos, _⟩ := p_mass_identities H hpos
      exact ⟨hi.integrableOn, hm_pos.symm⟩
    · have h0 : OMA.S_mo_413848.candidateDensity ρ m 0 = ρ :=
        funext fun y => if_pos rfl
      rw [h0, m_zero_eq_one H]
      exact ⟨hρ_int, hρ_mass.symm⟩
  · intro x _
    exact if_pos rfl
  · intro t ht
    exact p_eq_zero_of_nonpos H ht le_rfl

end Mo413848

theorem OMA.solution : type_of% @OMA.S_mo_413848.main :=
  Mo413848.solution_main

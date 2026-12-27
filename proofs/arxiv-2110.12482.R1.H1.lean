-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2110_12482_R1

namespace OMA.P_arxiv_2110_12482_R1_H1

open MeasureTheory Filter Topology Set FourierTransform
open scoped BigOperators ENNReal RealInnerProductSpace
open OMA.S_arxiv_2110_12482 OMA.R_arxiv_2110_12482_R1

/-! ### Section 1: Plancherel identity on `L¹ ∩ L²` -/

private lemma eLpNorm_fourier_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {H : E → ℂ} (hH1 : Integrable H volume) (hH2 : MemLp H 2 volume) :
    eLpNorm (𝓕 H) 2 volume = eLpNorm H 2 volume := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let f : Lp (α := E) ℂ 2 := hH2.toLp H
  let F : Lp (α := E) ℂ 2 := 𝓕 f
  have hFH_cont : Continuous (𝓕 H) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hH1
  have hF_loc : LocallyIntegrable (F : E → ℂ) volume :=
    (Lp.memLp F).locallyIntegrable (by norm_num)
  have hdiff_loc : LocallyIntegrable (fun x => 𝓕 H x - (F : E → ℂ) x) volume :=
    hFH_cont.locallyIntegrable.sub hF_loc
  have hae : ∀ᵐ x ∂volume, 𝓕 H x - (F : E → ℂ) x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc ?_
    intro φ hφ_smooth hφ_cpt
    let gfun : E → ℂ := Complex.ofRealCLM ∘ φ
    have hg_cpt : HasCompactSupport gfun := hφ_cpt.comp_left rfl
    have hg_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) gfun := Complex.ofRealCLM.contDiff.comp hφ_smooth
    let g : SchwartzMap E ℂ := hg_cpt.toSchwartzMap hg_smooth
    have hg_apply : ∀ x, g x = (φ x : ℂ) := fun _ => rfl
    have hsmul : ∀ x, φ x • (𝓕 H x - (F : E → ℂ) x) =
        g x • 𝓕 H x - g x • (F : E → ℂ) x := by
      intro x
      simp only [hg_apply, Complex.real_smul, smul_eq_mul, mul_sub]
    simp_rw [hsmul]
    have hint1 : Integrable (fun x => g x • 𝓕 H x) volume := by
      have hcont : Continuous (fun x => g x • 𝓕 H x) := g.continuous.smul hFH_cont
      have hcpt : HasCompactSupport (fun x => g x • 𝓕 H x) := hg_cpt.smul_right
      exact hcont.integrable_of_hasCompactSupport hcpt
    have hint2 : Integrable (fun x => g x • (F : E → ℂ) x) volume :=
      (g.memLp 2 volume).integrable_mul (Lp.memLp F)
    rw [integral_sub hint1 hint2]
    have hF_int : ∫ x, g x • (F : E → ℂ) x = ∫ v, (𝓕 g) v • H v := by
      have hft : Lp.toTemperedDistribution F = 𝓕 (Lp.toTemperedDistribution f) :=
        (Lp.fourier_toTemperedDistribution_eq f).symm
      have h1 := Lp.toTemperedDistribution_apply F g
      have h2 := Lp.toTemperedDistribution_apply f (𝓕 g)
      rw [← h1, hft, TemperedDistribution.fourier_apply, h2]
      refine integral_congr_ae ?_
      filter_upwards [hH2.coeFn_toLp] with v hv
      rw [hv]
    have hFH_int : ∫ x, g x • 𝓕 H x = ∫ v, (𝓕 g) v • H v := by
      have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
        (μ := volume) (ν := volume) (L := innerₗ E) Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hH1 (g.integrable (μ := volume))
      have hflip : (innerₗ E).flip = innerₗ E := by
        ext x y
        exact real_inner_comm x y
      rw [hflip] at hswap
      have hcomm1 : (fun x => g x • 𝓕 H x) = (fun x => (𝓕 H x) • g x) := by
        ext x; simp [smul_eq_mul, mul_comm]
      have hcomm2 : (fun v => (𝓕 g) v • H v) =
          (fun v => H v • VectorFourier.fourierIntegral 𝐞 volume (innerₗ E) g v) := by
        ext v
        change (𝓕 (g : E → ℂ)) v * H v = H v * (𝓕 (g : E → ℂ)) v
        exact mul_comm _ _
      rw [hcomm1, hcomm2]
      exact hswap
    rw [hFH_int, hF_int, sub_self]
  have hEq : 𝓕 H =ᵐ[volume] (F : E → ℂ) := hae.mono fun x hx => sub_eq_zero.mp hx
  calc
    eLpNorm (𝓕 H) 2 volume = eLpNorm (F : E → ℂ) 2 volume := eLpNorm_congr_ae hEq
    _ = ENNReal.ofReal (eLpNorm (F : E → ℂ) 2 volume).toReal :=
        (ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top F)).symm
    _ = ENNReal.ofReal ‖F‖ := by rw [Lp.norm_def]
    _ = ENNReal.ofReal ‖f‖ := by rw [Lp.norm_fourier_eq f]
    _ = ENNReal.ofReal (eLpNorm (f : E → ℂ) 2 volume).toReal := by rw [Lp.norm_def]
    _ = eLpNorm (f : E → ℂ) 2 volume := ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)
    _ = eLpNorm H 2 volume := eLpNorm_congr_ae hH2.coeFn_toLp

/-! ### Section 2: Measure-preserving Euclidean identification of `Point d × ℝ` -/

private noncomputable def prodToEuclid (d : ℕ) :
    (Point d × ℝ) ≃ᵐ EuclideanSpace ℝ (Option (Fin d)) :=
  (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin d) => ℝ)).symm.trans
    (MeasurableEquiv.toLp 2 (Option (Fin d) → ℝ))

private lemma measurePreserving_prodToEuclid (d : ℕ) :
    MeasurePreserving (prodToEuclid d) volume volume := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin d) => ℝ)).symm volume volume := by
    refine ⟨(MeasurableEquiv.piOptionEquivProd _).symm.measurable, ?_⟩
    exact Measure.pi_map_piOptionEquivProd (fun _ : Option (Fin d) => (volume : Measure ℝ))
  have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Option (Fin d) → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Option (Fin d))).symm
  exact h2.comp h1

private lemma prodToEuclid_apply_none {d : ℕ} (p : Point d × ℝ) :
    (prodToEuclid d p) none = p.2 := by
  change ((MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin d) => ℝ)).symm p) none = p.2
  have h := congrArg Prod.snd
    ((MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin d) => ℝ)).apply_symm_apply p)
  exact h

private lemma prodToEuclid_apply_some {d : ℕ} (p : Point d × ℝ) (j : Fin d) :
    (prodToEuclid d p) (some j) = p.1 j := by
  change ((MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin d) => ℝ)).symm p) (some j) = p.1 j
  have h := congrFun (congrArg Prod.fst
    ((MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin d) => ℝ)).apply_symm_apply p)) j
  exact h

private lemma inner_prodToEuclid {d : ℕ} (p q : Point d × ℝ) :
    inner ℝ (prodToEuclid d p) (prodToEuclid d q) =
      (∑ j : Fin d, q.1 j * p.1 j) + q.2 * p.2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fintype.sum_option,
    prodToEuclid_apply_none, prodToEuclid_apply_some, add_comm]

private lemma eLpNorm_fourierProd_eq {d : ℕ} {H : Point d × ℝ → ℂ}
    (hH1 : Integrable H volume) (hH2 : MemLp H 2 volume) :
    eLpNorm (fun x : Point d × ℝ =>
      ∫ p : Point d × ℝ,
        Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * p.1 j) + x.2 * p.2) : ℝ) * Complex.I) * H p)
      2 volume = eLpNorm H 2 volume := by
  let e := prodToEuclid d
  have hmp : MeasurePreserving e volume volume := measurePreserving_prodToEuclid d
  have hmp_symm : MeasurePreserving e.symm volume volume := hmp.symm
  let H' : EuclideanSpace ℝ (Option (Fin d)) → ℂ := H ∘ e.symm
  have hH'1 : Integrable H' volume :=
    (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hH1
  have hH'2 : MemLp H' 2 volume := by
    refine ⟨hH2.aestronglyMeasurable.comp_measurePreserving hmp_symm, ?_⟩
    rw [eLpNorm_comp_measurePreserving hH2.aestronglyMeasurable hmp_symm]
    exact hH2.eLpNorm_lt_top
  have hF_eq : (fun x : Point d × ℝ =>
      ∫ p : Point d × ℝ,
        Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * p.1 j) + x.2 * p.2) : ℝ) * Complex.I) * H p) =
      (𝓕 H') ∘ e := by
    ext x
    simp only [Function.comp_apply, Real.fourier_eq', smul_eq_mul]
    rw [← hmp.integral_comp' (g := fun v =>
      Complex.exp ((↑(-2 * Real.pi * ⟪v, e x⟫) * Complex.I)) * H' v)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [H', Function.comp_apply, MeasurableEquiv.symm_apply_apply]
    rw [inner_prodToEuclid p x]
  have hFH'_meas : AEStronglyMeasurable (𝓕 H') volume :=
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hH'1).aestronglyMeasurable
  rw [hF_eq, eLpNorm_comp_measurePreserving hFH'_meas hmp, eLpNorm_fourier_eq hH'1 hH'2,
    eLpNorm_comp_measurePreserving hH2.aestronglyMeasurable hmp_symm]

/-! ### Section 3: 1D parabola change of variables and linear half-sum/difference map -/

private lemma image_two_mul_sq_Ici {c : ℝ} (hc : 0 < c) :
    (fun r : ℝ => 2 * r ^ 2) '' Ici (c / 2) = Ici (c ^ 2 / 2) := by
  ext σ
  constructor
  · rintro ⟨r, hr, rfl⟩
    simp only [mem_Ici] at hr ⊢
    nlinarith
  · intro hσ
    simp only [mem_Ici] at hσ
    refine ⟨Real.sqrt (σ / 2), ?_, ?_⟩
    · simp only [mem_Ici]
      have h1 : (c / 2) ^ 2 ≤ σ / 2 := by linarith
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by linarith)] at h2
    · have hσ0 : 0 ≤ σ / 2 := by nlinarith
      dsimp only
      rw [Real.sq_sqrt hσ0]
      ring

private lemma injOn_two_mul_sq_Ici {c : ℝ} (hc : 0 < c) :
    InjOn (fun r : ℝ => 2 * r ^ 2) (Ici (c / 2)) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  have hsq : x ^ 2 = y ^ 2 := by linarith
  nlinarith

private lemma hasDerivWithinAt_two_mul_sq (r : ℝ) (s : Set ℝ) :
    HasDerivWithinAt (fun x : ℝ => 2 * x ^ 2) (4 * r) s r := by
  have h : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * r) r := by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r ^ (2 - 1)) r := hasDerivAt_pow 2 r
    have h2 : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (2 * (2 * r ^ (2 - 1))) r := h1.const_mul 2
    convert h2 using 1
    ring
  exact h.hasDerivWithinAt

private lemma lintegral_two_mul_sq_Ici {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ≥0∞) :
    ∫⁻ σ in Ici (c ^ 2 / 2), f σ =
      ∫⁻ r in Ici (c / 2), ENNReal.ofReal (4 * r) * f (2 * r ^ 2) := by
  rw [← image_two_mul_sq_Ici hc,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ici
      (fun r _ => hasDerivWithinAt_two_mul_sq r (Ici (c / 2))) (injOn_two_mul_sq_Ici hc) f]
  refine setLIntegral_congr_fun measurableSet_Ici fun r hr => ?_
  simp only [mem_Ici] at hr
  rw [abs_of_nonneg (by linarith)]

private lemma integral_two_mul_sq_Ici {c : ℝ} (hc : 0 < c) (f : ℝ → ℂ) :
    ∫ σ in Ici (c ^ 2 / 2), f σ =
      ∫ r in Ici (c / 2), (4 * r) • f (2 * r ^ 2) := by
  rw [← image_two_mul_sq_Ici hc,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ici
      (fun r _ => hasDerivWithinAt_two_mul_sq r (Ici (c / 2))) (injOn_two_mul_sq_Ici hc) f]
  refine setIntegral_congr_fun measurableSet_Ici fun r hr => ?_
  simp only [mem_Ici] at hr
  rw [abs_of_nonneg (by linarith)]

private lemma lintegral_parabola_2d_one {c : ℝ} (hc : 0 < c)
    (Φ : ℝ → ℝ → ℝ≥0∞) (hΦ_meas : Measurable (Function.uncurry Φ))
    (hΦ_supp : ∀ a b, Φ a b ≠ 0 → c ≤ a - b) :
    ∫⁻ p : ℝ × ℝ,
      (if c ^ 2 / 2 ≤ p.2 - p.1 ^ 2 / 2 then
        ENNReal.ofReal ((4 * Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))⁻¹) *
          Φ (p.1 / 2 + Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))
            (p.1 / 2 - Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))
      else 0) =
    ∫⁻ p : ℝ × ℝ, Φ p.1 p.2 := by
  have hlhs_meas : Measurable (fun p : ℝ × ℝ =>
      if c ^ 2 / 2 ≤ p.2 - p.1 ^ 2 / 2 then
        ENNReal.ofReal ((4 * Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))⁻¹) *
          Φ (p.1 / 2 + Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))
            (p.1 / 2 - Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))
      else 0) := by
    have hdiff : Measurable (fun p : ℝ × ℝ => p.2 - p.1 ^ 2 / 2) := by fun_prop
    have hsqrt : Measurable (fun p : ℝ × ℝ => Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2)) := by fun_prop
    refine Measurable.ite (measurableSet_Ici.preimage hdiff) ?_ measurable_const
    refine (ENNReal.measurable_ofReal.comp (by fun_prop)).mul ?_
    exact hΦ_meas.comp ((by fun_prop : Measurable fun p : ℝ × ℝ =>
      p.1 / 2 + Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2)).prodMk
      (by fun_prop : Measurable fun p : ℝ × ℝ =>
        p.1 / 2 - Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2)))
  rw [Measure.volume_eq_prod, lintegral_prod _ hlhs_meas.aemeasurable]
  have hinner : ∀ u₀ : ℝ,
      (∫⁻ τ : ℝ,
        if c ^ 2 / 2 ≤ τ - u₀ ^ 2 / 2 then
          ENNReal.ofReal ((4 * Real.sqrt ((τ - u₀ ^ 2 / 2) / 2))⁻¹) *
            Φ (u₀ / 2 + Real.sqrt ((τ - u₀ ^ 2 / 2) / 2))
              (u₀ / 2 - Real.sqrt ((τ - u₀ ^ 2 / 2) / 2))
        else 0) =
      ∫⁻ b : ℝ, Φ (u₀ - b) b := by
    intro u₀
    have h1 := lintegral_sub_right_eq_self (μ := volume) (fun σ : ℝ =>
      if c ^ 2 / 2 ≤ σ then
        ENNReal.ofReal ((4 * Real.sqrt (σ / 2))⁻¹) *
          Φ (u₀ / 2 + Real.sqrt (σ / 2)) (u₀ / 2 - Real.sqrt (σ / 2))
      else 0) (u₀ ^ 2 / 2)
    rw [h1]
    have hind : (fun σ : ℝ =>
        if c ^ 2 / 2 ≤ σ then
          ENNReal.ofReal ((4 * Real.sqrt (σ / 2))⁻¹) *
            Φ (u₀ / 2 + Real.sqrt (σ / 2)) (u₀ / 2 - Real.sqrt (σ / 2))
        else 0) =
      (Ici (c ^ 2 / 2)).indicator (fun σ : ℝ =>
        ENNReal.ofReal ((4 * Real.sqrt (σ / 2))⁻¹) *
          Φ (u₀ / 2 + Real.sqrt (σ / 2)) (u₀ / 2 - Real.sqrt (σ / 2))) := by
      ext σ
      simp [Set.indicator, Set.mem_Ici]
    rw [hind, lintegral_indicator measurableSet_Ici, lintegral_two_mul_sq_Ici hc]
    have hcongr :
        ∫⁻ r in Ici (c / 2),
          ENNReal.ofReal (4 * r) *
            (ENNReal.ofReal ((4 * Real.sqrt (2 * r ^ 2 / 2))⁻¹) *
              Φ (u₀ / 2 + Real.sqrt (2 * r ^ 2 / 2)) (u₀ / 2 - Real.sqrt (2 * r ^ 2 / 2))) =
        ∫⁻ r in Ici (c / 2), Φ (u₀ / 2 + r) (u₀ / 2 - r) := by
      refine setLIntegral_congr_fun measurableSet_Ici fun r hr => ?_
      simp only [mem_Ici] at hr
      have hr0 : 0 < r := by linarith
      have hsq : Real.sqrt (2 * r ^ 2 / 2) = r := by
        rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.sqrt_sq hr0.le]
      rw [hsq, ← mul_assoc, ← ENNReal.ofReal_mul (by linarith),
        mul_inv_cancel₀ (by linarith), ENNReal.ofReal_one, one_mul]
    rw [hcongr]
    have hsupp_r :
        ∫⁻ r in Ici (c / 2), Φ (u₀ / 2 + r) (u₀ / 2 - r) =
        ∫⁻ r : ℝ, Φ (u₀ / 2 + r) (u₀ / 2 - r) := by
      rw [← lintegral_indicator measurableSet_Ici]
      refine lintegral_congr fun r => ?_
      by_cases hr : r ∈ Ici (c / 2)
      · simp [Set.indicator_of_mem hr]
      · simp only [Set.indicator_of_notMem hr]
        simp only [mem_Ici, not_le] at hr
        symm
        by_contra hne
        have := hΦ_supp _ _ hne
        linarith
    rw [hsupp_r]
    have hshift := lintegral_sub_left_eq_self (μ := volume)
      (fun b : ℝ => Φ (u₀ - b) b) (u₀ / 2)
    rw [← hshift]
    refine lintegral_congr fun r => ?_
    have ha : u₀ - (u₀ / 2 - r) = u₀ / 2 + r := by ring
    rw [ha]
  simp_rw [hinner]
  have hmeas_sub : AEMeasurable (fun p : ℝ × ℝ => Φ (p.1 - p.2) p.2) volume :=
    (hΦ_meas.comp ((measurable_fst.sub measurable_snd).prodMk measurable_snd)).aemeasurable
  rw [lintegral_lintegral_swap hmeas_sub]
  have hsub2 : ∀ b : ℝ, ∫⁻ u₀ : ℝ, Φ (u₀ - b) b = ∫⁻ a : ℝ, Φ a b :=
    fun b => lintegral_sub_right_eq_self (μ := volume) (fun a : ℝ => Φ a b) b
  simp_rw [hsub2]
  exact (lintegral_prod_symm _ hΦ_meas.aemeasurable).symm

private lemma lintegral_parabola_2d_two {c : ℝ} (hc : 0 < c)
    (Φ : ℝ → ℝ → ℝ≥0∞) (hΦ_meas : Measurable (Function.uncurry Φ))
    (hΦ_supp : ∀ a b, Φ a b ≠ 0 → c ≤ a - b) :
    ∫⁻ p : ℝ × ℝ,
      (if c ^ 2 / 2 ≤ p.2 - p.1 ^ 2 / 2 then
        (ENNReal.ofReal ((4 * Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))⁻¹) *
          Φ (p.1 / 2 + Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))
            (p.1 / 2 - Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))) ^ (2 : ℝ)
      else 0) ≤
    ENNReal.ofReal ((2 * c)⁻¹) * ∫⁻ p : ℝ × ℝ, Φ p.1 p.2 ^ (2 : ℝ) := by
  have hlhs_meas : Measurable (fun p : ℝ × ℝ =>
      if c ^ 2 / 2 ≤ p.2 - p.1 ^ 2 / 2 then
        (ENNReal.ofReal ((4 * Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))⁻¹) *
          Φ (p.1 / 2 + Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))
            (p.1 / 2 - Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))) ^ (2 : ℝ)
      else 0) := by
    have hdiff : Measurable (fun p : ℝ × ℝ => p.2 - p.1 ^ 2 / 2) := by fun_prop
    refine Measurable.ite (measurableSet_Ici.preimage hdiff) ?_ measurable_const
    refine Measurable.pow_const ?_ (2 : ℝ)
    refine (ENNReal.measurable_ofReal.comp (by fun_prop)).mul ?_
    exact hΦ_meas.comp ((by fun_prop : Measurable fun p : ℝ × ℝ =>
      p.1 / 2 + Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2)).prodMk
      (by fun_prop : Measurable fun p : ℝ × ℝ =>
        p.1 / 2 - Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2)))
  rw [Measure.volume_eq_prod, lintegral_prod _ hlhs_meas.aemeasurable]
  have hinner : ∀ u₀ : ℝ,
      (∫⁻ τ : ℝ,
        if c ^ 2 / 2 ≤ τ - u₀ ^ 2 / 2 then
          (ENNReal.ofReal ((4 * Real.sqrt ((τ - u₀ ^ 2 / 2) / 2))⁻¹) *
            Φ (u₀ / 2 + Real.sqrt ((τ - u₀ ^ 2 / 2) / 2))
              (u₀ / 2 - Real.sqrt ((τ - u₀ ^ 2 / 2) / 2))) ^ (2 : ℝ)
        else 0) ≤
      ENNReal.ofReal ((2 * c)⁻¹) * ∫⁻ b : ℝ, Φ (u₀ - b) b ^ (2 : ℝ) := by
    intro u₀
    have h1 := lintegral_sub_right_eq_self (μ := volume) (fun σ : ℝ =>
      if c ^ 2 / 2 ≤ σ then
        (ENNReal.ofReal ((4 * Real.sqrt (σ / 2))⁻¹) *
          Φ (u₀ / 2 + Real.sqrt (σ / 2)) (u₀ / 2 - Real.sqrt (σ / 2))) ^ (2 : ℝ)
      else 0) (u₀ ^ 2 / 2)
    rw [h1]
    have hind : (fun σ : ℝ =>
        if c ^ 2 / 2 ≤ σ then
          (ENNReal.ofReal ((4 * Real.sqrt (σ / 2))⁻¹) *
            Φ (u₀ / 2 + Real.sqrt (σ / 2)) (u₀ / 2 - Real.sqrt (σ / 2))) ^ (2 : ℝ)
        else 0) =
      (Ici (c ^ 2 / 2)).indicator (fun σ : ℝ =>
        (ENNReal.ofReal ((4 * Real.sqrt (σ / 2))⁻¹) *
          Φ (u₀ / 2 + Real.sqrt (σ / 2)) (u₀ / 2 - Real.sqrt (σ / 2))) ^ (2 : ℝ)) := by
      ext σ
      simp [Set.indicator, Set.mem_Ici]
    rw [hind, lintegral_indicator measurableSet_Ici, lintegral_two_mul_sq_Ici hc]
    have hle :
        ∫⁻ r in Ici (c / 2),
          ENNReal.ofReal (4 * r) *
            (ENNReal.ofReal ((4 * Real.sqrt (2 * r ^ 2 / 2))⁻¹) *
              Φ (u₀ / 2 + Real.sqrt (2 * r ^ 2 / 2)) (u₀ / 2 - Real.sqrt (2 * r ^ 2 / 2))) ^
                (2 : ℝ) ≤
        ∫⁻ r in Ici (c / 2), ENNReal.ofReal ((2 * c)⁻¹) * Φ (u₀ / 2 + r) (u₀ / 2 - r) ^ (2 : ℝ) := by
      refine setLIntegral_mono_ae' measurableSet_Ici (Filter.Eventually.of_forall fun r hr => ?_)
      simp only [mem_Ici] at hr
      have hr0 : 0 < r := by linarith
      have hsq : Real.sqrt (2 * r ^ 2 / 2) = r := by
        rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.sqrt_sq hr0.le]
      rw [hsq, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc]
      have hpow2 : (ENNReal.ofReal ((4 * r)⁻¹)) ^ (2 : ℝ) =
          ENNReal.ofReal ((4 * r)⁻¹) * ENNReal.ofReal ((4 * r)⁻¹) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq]
      rw [hpow2, ← mul_assoc, ← ENNReal.ofReal_mul (by linarith),
        mul_inv_cancel₀ (by linarith), ENNReal.ofReal_one, one_mul]
      have hinv_le : ENNReal.ofReal ((4 * r)⁻¹) ≤ ENNReal.ofReal ((2 * c)⁻¹) :=
        ENNReal.ofReal_le_ofReal (inv_anti₀ (by linarith) (by linarith))
      gcongr
    refine hle.trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have htail :
        ∫⁻ r in Ici (c / 2), Φ (u₀ / 2 + r) (u₀ / 2 - r) ^ (2 : ℝ) =
        ∫⁻ b : ℝ, Φ (u₀ - b) b ^ (2 : ℝ) := by
      have hsupp_r :
          ∫⁻ r in Ici (c / 2), Φ (u₀ / 2 + r) (u₀ / 2 - r) ^ (2 : ℝ) =
          ∫⁻ r : ℝ, Φ (u₀ / 2 + r) (u₀ / 2 - r) ^ (2 : ℝ) := by
        rw [← lintegral_indicator measurableSet_Ici]
        refine lintegral_congr fun r => ?_
        by_cases hr : r ∈ Ici (c / 2)
        · simp [Set.indicator_of_mem hr]
        · simp only [Set.indicator_of_notMem hr]
          simp only [mem_Ici, not_le] at hr
          have hzero : Φ (u₀ / 2 + r) (u₀ / 2 - r) = 0 := by
            by_contra hne
            have := hΦ_supp _ _ hne
            linarith
          simp [hzero]
      rw [hsupp_r]
      have hshift := lintegral_sub_left_eq_self (μ := volume)
        (fun b : ℝ => Φ (u₀ - b) b ^ (2 : ℝ)) (u₀ / 2)
      rw [← hshift]
      refine lintegral_congr fun r => ?_
      have ha : u₀ - (u₀ / 2 - r) = u₀ / 2 + r := by ring
      rw [ha]
    rw [htail]
  calc
    ∫⁻ u₀ : ℝ,
        ∫⁻ τ : ℝ,
          (if c ^ 2 / 2 ≤ τ - u₀ ^ 2 / 2 then
            (ENNReal.ofReal ((4 * Real.sqrt ((τ - u₀ ^ 2 / 2) / 2))⁻¹) *
              Φ (u₀ / 2 + Real.sqrt ((τ - u₀ ^ 2 / 2) / 2))
                (u₀ / 2 - Real.sqrt ((τ - u₀ ^ 2 / 2) / 2))) ^ (2 : ℝ)
          else 0)
        ≤ ∫⁻ u₀ : ℝ, ENNReal.ofReal ((2 * c)⁻¹) * ∫⁻ b : ℝ, Φ (u₀ - b) b ^ (2 : ℝ) :=
          lintegral_mono hinner
    _ = ENNReal.ofReal ((2 * c)⁻¹) * ∫⁻ u₀ : ℝ, ∫⁻ b : ℝ, Φ (u₀ - b) b ^ (2 : ℝ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((2 * c)⁻¹) * ∫⁻ p : ℝ × ℝ, Φ p.1 p.2 ^ (2 : ℝ) := by
          congr 1
          have hmeas_sub : AEMeasurable (fun p : ℝ × ℝ => Φ (p.1 - p.2) p.2 ^ (2 : ℝ)) volume :=
            ((hΦ_meas.comp ((measurable_fst.sub measurable_snd).prodMk measurable_snd)).pow_const
              (2 : ℝ)).aemeasurable
          rw [lintegral_lintegral_swap hmeas_sub]
          have hsub2 : ∀ b : ℝ, ∫⁻ u₀ : ℝ, Φ (u₀ - b) b ^ (2 : ℝ) = ∫⁻ a : ℝ, Φ a b ^ (2 : ℝ) :=
            fun b => lintegral_sub_right_eq_self (μ := volume) (fun a : ℝ => Φ a b ^ (2 : ℝ)) b
          simp_rw [hsub2]
          rw [Measure.volume_eq_prod]
          exact (lintegral_prod_symm _ (hΦ_meas.pow_const (2 : ℝ)).aemeasurable).symm

private lemma integral_parabola_2d {c : ℝ} (hc : 0 < c)
    (Ψ : ℝ → ℝ → ℂ) (hΨ_meas : Measurable (Function.uncurry Ψ))
    (hΨ_int : Integrable (Function.uncurry Ψ) volume)
    (hΨ_supp : ∀ a b, Ψ a b ≠ 0 → c ≤ a - b)
    (x₀ t : ℝ) :
    ∫ p : ℝ × ℝ,
      Complex.exp ((-2 * Real.pi * (x₀ * (p.1 + p.2) + t * (p.1 ^ 2 + p.2 ^ 2)) : ℝ) * Complex.I) *
        Ψ p.1 p.2 =
    ∫ p : ℝ × ℝ,
      Complex.exp ((-2 * Real.pi * (x₀ * p.1 + t * p.2) : ℝ) * Complex.I) *
        (if c ^ 2 / 2 ≤ p.2 - p.1 ^ 2 / 2 then
          (((4 * Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))⁻¹ : ℝ) : ℂ) *
            Ψ (p.1 / 2 + Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))
              (p.1 / 2 - Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))
        else 0) := by
  have hlhs_int : Integrable (fun p : ℝ × ℝ =>
      Complex.exp ((-2 * Real.pi * (x₀ * (p.1 + p.2) + t * (p.1 ^ 2 + p.2 ^ 2)) : ℝ) * Complex.I) *
        Ψ p.1 p.2) volume := by
    refine hΨ_int.norm.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact ((by fun_prop : Continuous fun p : ℝ × ℝ =>
        Complex.exp ((-2 * Real.pi * (x₀ * (p.1 + p.2) + t * (p.1 ^ 2 + p.2 ^ 2)) : ℝ) *
          Complex.I)).aestronglyMeasurable).mul hΨ_meas.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact le_rfl
  have hrhs_meas : Measurable (fun p : ℝ × ℝ =>
      Complex.exp ((-2 * Real.pi * (x₀ * p.1 + t * p.2) : ℝ) * Complex.I) *
        (if c ^ 2 / 2 ≤ p.2 - p.1 ^ 2 / 2 then
          (((4 * Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))⁻¹ : ℝ) : ℂ) *
            Ψ (p.1 / 2 + Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))
              (p.1 / 2 - Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))
        else 0)) := by
    have hdiff : Measurable (fun p : ℝ × ℝ => p.2 - p.1 ^ 2 / 2) := by fun_prop
    refine (by fun_prop : Continuous fun p : ℝ × ℝ =>
      Complex.exp ((-2 * Real.pi * (x₀ * p.1 + t * p.2) : ℝ) * Complex.I)).measurable.mul ?_
    refine Measurable.ite (measurableSet_Ici.preimage hdiff) ?_ measurable_const
    refine (by fun_prop : Measurable fun p : ℝ × ℝ =>
      (((4 * Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))⁻¹ : ℝ) : ℂ)).mul ?_
    exact hΨ_meas.comp ((by fun_prop : Measurable fun p : ℝ × ℝ =>
      p.1 / 2 + Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2)).prodMk
      (by fun_prop : Measurable fun p : ℝ × ℝ =>
        p.1 / 2 - Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2)))
  have hrhs_int : Integrable (fun p : ℝ × ℝ =>
      Complex.exp ((-2 * Real.pi * (x₀ * p.1 + t * p.2) : ℝ) * Complex.I) *
        (if c ^ 2 / 2 ≤ p.2 - p.1 ^ 2 / 2 then
          (((4 * Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))⁻¹ : ℝ) : ℂ) *
            Ψ (p.1 / 2 + Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))
              (p.1 / 2 - Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))
        else 0)) volume := by
    refine ⟨hrhs_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm_eq : ∀ p : ℝ × ℝ,
        ‖Complex.exp ((-2 * Real.pi * (x₀ * p.1 + t * p.2) : ℝ) * Complex.I) *
          (if c ^ 2 / 2 ≤ p.2 - p.1 ^ 2 / 2 then
            (((4 * Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))⁻¹ : ℝ) : ℂ) *
              Ψ (p.1 / 2 + Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))
                (p.1 / 2 - Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))
          else 0)‖ₑ =
        if c ^ 2 / 2 ≤ p.2 - p.1 ^ 2 / 2 then
          ENNReal.ofReal ((4 * Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))⁻¹) *
            ‖Ψ (p.1 / 2 + Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))
              (p.1 / 2 - Real.sqrt ((p.2 - p.1 ^ 2 / 2) / 2))‖ₑ
        else 0 := by
      intro p
      rw [enorm_mul, ← ofReal_norm, Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one,
        one_mul]
      split_ifs with h
      · rw [enorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      · simp
    simp_rw [hnorm_eq]
    have hΦ_meas : Measurable (Function.uncurry fun a b => ‖Ψ a b‖ₑ) :=
      hΨ_meas.enorm
    have hΦ_supp : ∀ a b, ‖Ψ a b‖ₑ ≠ 0 → c ≤ a - b := fun a b hne =>
      hΨ_supp a b (by intro hz; exact hne (by simp [hz]))
    rw [lintegral_parabola_2d_one hc (fun a b => ‖Ψ a b‖ₑ) hΦ_meas hΦ_supp]
    exact hΨ_int.hasFiniteIntegral
  rw [Measure.volume_eq_prod, integral_prod _ hlhs_int, integral_prod _ hrhs_int]
  rw [integral_integral_swap hlhs_int]
  have hsub1 : ∀ b : ℝ,
      (∫ a : ℝ,
        Complex.exp ((-2 * Real.pi * (x₀ * (a + b) + t * (a ^ 2 + b ^ 2)) : ℝ) * Complex.I) *
          Ψ a b) =
      ∫ u₀ : ℝ,
        Complex.exp ((-2 * Real.pi * (x₀ * u₀ + t * ((u₀ - b) ^ 2 + b ^ 2)) : ℝ) * Complex.I) *
          Ψ (u₀ - b) b := by
    intro b
    have h := integral_sub_right_eq_self (μ := volume) (fun a : ℝ =>
      Complex.exp ((-2 * Real.pi * (x₀ * (a + b) + t * (a ^ 2 + b ^ 2)) : ℝ) * Complex.I) *
        Ψ a b) b
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u₀ => ?_)
    dsimp only
    have hadd : u₀ - b + b = u₀ := sub_add_cancel u₀ b
    rw [hadd]
  simp_rw [hsub1]
  have hshear_int : Integrable (fun p : ℝ × ℝ =>
      Complex.exp ((-2 * Real.pi * (x₀ * p.2 + t * ((p.2 - p.1) ^ 2 + p.1 ^ 2)) : ℝ) *
        Complex.I) * Ψ (p.2 - p.1) p.1) volume := by
    let eShear : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
      { toFun := fun p => (p.2 - p.1, p.1)
        invFun := fun q => (q.2, q.1 + q.2)
        left_inv := fun p => Prod.ext rfl (sub_add_cancel p.2 p.1)
        right_inv := fun q => Prod.ext (add_sub_cancel_right q.1 q.2) rfl
        measurable_toFun := by
          change Measurable fun p : ℝ × ℝ => (p.2 - p.1, p.1)
          fun_prop
        measurable_invFun := by
          change Measurable fun q : ℝ × ℝ => (q.2, q.1 + q.2)
          fun_prop }
    have hmp : MeasurePreserving eShear volume volume :=
      (measurePreserving_sub_prod (volume : Measure ℝ) volume).comp
        Measure.measurePreserving_swap
    have hcomp := (hmp.integrable_comp_emb eShear.measurableEmbedding).mpr hlhs_int
    refine hcomp.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [Function.comp_apply, eShear, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    have hadd : p.2 - p.1 + p.1 = p.2 := sub_add_cancel p.2 p.1
    rw [hadd]
  rw [integral_integral_swap hshear_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u₀ => ?_)
  dsimp only
  have hshift_b := integral_sub_left_eq_self (μ := volume) (fun b : ℝ =>
    Complex.exp ((-2 * Real.pi * (x₀ * u₀ + t * ((u₀ - b) ^ 2 + b ^ 2)) : ℝ) * Complex.I) *
      Ψ (u₀ - b) b) (u₀ / 2)
  rw [← hshift_b]
  have hrewrite_r :
      (∫ r : ℝ,
        Complex.exp ((-2 * Real.pi * (x₀ * u₀ + t * ((u₀ - (u₀ / 2 - r)) ^ 2 +
          (u₀ / 2 - r) ^ 2)) : ℝ) * Complex.I) * Ψ (u₀ - (u₀ / 2 - r)) (u₀ / 2 - r)) =
      ∫ r in Ici (c / 2),
        Complex.exp ((-2 * Real.pi * (x₀ * u₀ + t * (u₀ ^ 2 / 2 + 2 * r ^ 2)) : ℝ) * Complex.I) *
          Ψ (u₀ / 2 + r) (u₀ / 2 - r) := by
    rw [← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    have ha : u₀ - (u₀ / 2 - r) = u₀ / 2 + r := by ring
    have hsq : (u₀ / 2 + r) ^ 2 + (u₀ / 2 - r) ^ 2 = u₀ ^ 2 / 2 + 2 * r ^ 2 := by ring
    by_cases hr : r ∈ Ici (c / 2)
    · simp only [Set.indicator_of_mem hr, ha, hsq]
    · simp only [Set.indicator_of_notMem hr]
      simp only [mem_Ici, not_le] at hr
      have hzero : Ψ (u₀ - (u₀ / 2 - r)) (u₀ / 2 - r) = 0 := by
        by_contra hne
        have := hΨ_supp _ _ hne
        linarith
      simp [hzero]
  rw [hrewrite_r]
  have hparab := integral_two_mul_sq_Ici hc (fun σ : ℝ =>
    Complex.exp ((-2 * Real.pi * (x₀ * u₀ + t * (u₀ ^ 2 / 2 + σ)) : ℝ) * Complex.I) *
      (((4 * Real.sqrt (σ / 2))⁻¹ : ℝ) : ℂ) *
      Ψ (u₀ / 2 + Real.sqrt (σ / 2)) (u₀ / 2 - Real.sqrt (σ / 2)))
  have hcongr_r :
      ∫ r in Ici (c / 2),
        Complex.exp ((-2 * Real.pi * (x₀ * u₀ + t * (u₀ ^ 2 / 2 + 2 * r ^ 2)) : ℝ) * Complex.I) *
          Ψ (u₀ / 2 + r) (u₀ / 2 - r) =
      ∫ r in Ici (c / 2),
        (4 * r) • (Complex.exp ((-2 * Real.pi * (x₀ * u₀ + t * (u₀ ^ 2 / 2 + 2 * r ^ 2)) : ℝ) *
            Complex.I) *
          (((4 * Real.sqrt (2 * r ^ 2 / 2))⁻¹ : ℝ) : ℂ) *
          Ψ (u₀ / 2 + Real.sqrt (2 * r ^ 2 / 2)) (u₀ / 2 - Real.sqrt (2 * r ^ 2 / 2))) := by
    refine setIntegral_congr_fun measurableSet_Ici fun r hr => ?_
    simp only [mem_Ici] at hr
    have hr0 : 0 < r := by linarith
    have hsq : Real.sqrt (2 * r ^ 2 / 2) = r := by
      rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.sqrt_sq hr0.le]
    rw [hsq, Complex.real_smul]
    have h4r : ((4 * r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (4 * r : ℝ) ≠ 0 by linarith)
    have hinv : ((4 * r : ℝ) : ℂ) * (((4 * r)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith), Complex.ofReal_one]
    calc
      Complex.exp ((-2 * Real.pi * (x₀ * u₀ + t * (u₀ ^ 2 / 2 + 2 * r ^ 2)) : ℝ) * Complex.I) *
          Ψ (u₀ / 2 + r) (u₀ / 2 - r)
          = ((4 * r : ℝ) : ℂ) * (((4 * r)⁻¹ : ℝ) : ℂ) *
            (Complex.exp ((-2 * Real.pi * (x₀ * u₀ + t * (u₀ ^ 2 / 2 + 2 * r ^ 2)) : ℝ) *
              Complex.I) * Ψ (u₀ / 2 + r) (u₀ / 2 - r)) := by rw [hinv, one_mul]
      _ = ((4 * r : ℝ) : ℂ) *
            (Complex.exp ((-2 * Real.pi * (x₀ * u₀ + t * (u₀ ^ 2 / 2 + 2 * r ^ 2)) : ℝ) *
              Complex.I) * (((4 * r)⁻¹ : ℝ) : ℂ) * Ψ (u₀ / 2 + r) (u₀ / 2 - r)) := by ring
  rw [hcongr_r, ← hparab, ← integral_indicator measurableSet_Ici]
  have hshift_τ := integral_sub_right_eq_self (μ := volume) (fun σ : ℝ =>
    (Ici (c ^ 2 / 2)).indicator (fun σ : ℝ =>
      Complex.exp ((-2 * Real.pi * (x₀ * u₀ + t * (u₀ ^ 2 / 2 + σ)) : ℝ) * Complex.I) *
        (((4 * Real.sqrt (σ / 2))⁻¹ : ℝ) : ℂ) *
        Ψ (u₀ / 2 + Real.sqrt (σ / 2)) (u₀ / 2 - Real.sqrt (σ / 2))) σ) (u₀ ^ 2 / 2)
  rw [← hshift_τ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  by_cases hτ : c ^ 2 / 2 ≤ τ - u₀ ^ 2 / 2
  · have hmem : τ - u₀ ^ 2 / 2 ∈ Ici (c ^ 2 / 2) := hτ
    simp only [Set.indicator_of_mem hmem, if_pos hτ, add_sub_cancel, mul_assoc]
  · have hnmem : τ - u₀ ^ 2 / 2 ∉ Ici (c ^ 2 / 2) := hτ
    simp only [Set.indicator_of_notMem hnmem, if_neg hτ, mul_zero]

/-! ### Section 4: Linear half-sum/difference equivalence on `(Fin n → ℝ) × (Fin n → ℝ)` -/

private noncomputable def halfSumDiff (n : ℕ) :
    ((Fin n → ℝ) × (Fin n → ℝ)) ≃ᵐ ((Fin n → ℝ) × (Fin n → ℝ)) where
  toFun p := ((2 : ℝ)⁻¹ • (p.1 + p.2), (2 : ℝ)⁻¹ • (p.1 - p.2))
  invFun q := (q.1 + q.2, q.1 - q.2)
  left_inv p := by
    ext j <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  right_inv q := by
    ext j <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  measurable_toFun := by
    change Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ((2 : ℝ)⁻¹ • (p.1 + p.2), (2 : ℝ)⁻¹ • (p.1 - p.2))
    fun_prop
  measurable_invFun := by
    change Measurable fun q : (Fin n → ℝ) × (Fin n → ℝ) => (q.1 + q.2, q.1 - q.2)
    fun_prop

private lemma halfSumDiff_symm_apply {n : ℕ} (q : (Fin n → ℝ) × (Fin n → ℝ)) :
    (halfSumDiff n).symm q = (q.1 + q.2, q.1 - q.2) := rfl

private lemma map_halfSumDiff (n : ℕ) :
    (volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))).map (halfSumDiff n) =
      ENNReal.ofReal ((2 : ℝ) ^ n) • volume := by
  let T₁ : ((Fin n → ℝ) × (Fin n → ℝ)) → ((Fin n → ℝ) × (Fin n → ℝ)) :=
    fun p => (p.1, p.1 - p.2)
  let T₂ : ((Fin n → ℝ) × (Fin n → ℝ)) → ((Fin n → ℝ) × (Fin n → ℝ)) :=
    fun p => (p.1, (2 : ℝ)⁻¹ • p.2)
  let T₃ : ((Fin n → ℝ) × (Fin n → ℝ)) → ((Fin n → ℝ) × (Fin n → ℝ)) :=
    fun p => (p.1 - p.2, p.2)
  have hcomp : (halfSumDiff n : ((Fin n → ℝ) × (Fin n → ℝ)) → _) = T₃ ∘ T₂ ∘ T₁ := by
    ext p j
    · simp only [halfSumDiff, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Function.comp_apply,
        T₁, T₂, T₃, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [halfSumDiff, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Function.comp_apply,
        T₁, T₂, T₃, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hT₁ : MeasurePreserving T₁ volume volume :=
    MeasurePreserving.skew_product (MeasurePreserving.id volume)
      (measurable_fst.sub measurable_snd)
      (Filter.Eventually.of_forall fun u' => Measure.map_sub_left_eq_self volume u')
  have hT₃ : MeasurePreserving T₃ volume volume :=
    measurePreserving_sub_prod volume volume
  have hT₂_map : (volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))).map T₂ =
      ENNReal.ofReal ((2 : ℝ) ^ n) • volume := by
    have hsmul_meas : Measurable (fun x : Fin n → ℝ => (2 : ℝ)⁻¹ • x) := by fun_prop
    change ((volume : Measure (Fin n → ℝ)).prod volume).map
      (Prod.map id (fun x : Fin n → ℝ => (2 : ℝ)⁻¹ • x)) = _
    rw [← Measure.map_prod_map volume volume measurable_id hsmul_meas, Measure.map_id]
    have hsmul : (volume : Measure (Fin n → ℝ)).map (fun x : Fin n → ℝ => (2 : ℝ)⁻¹ • x) =
        ENNReal.ofReal ((2 : ℝ) ^ n) • volume := by
      rw [Measure.map_addHaar_smul volume (by norm_num : (2 : ℝ)⁻¹ ≠ 0),
        Module.finrank_fin_fun, inv_pow, inv_inv, abs_of_nonneg (by positivity)]
    rw [hsmul, Measure.prod_smul_right, ← Measure.volume_eq_prod]
  rw [hcomp, ← Measure.map_map hT₃.measurable (by fun_prop),
    ← Measure.map_map (by fun_prop : Measurable T₂) hT₁.measurable,
    hT₁.map_eq, hT₂_map, Measure.map_smul, hT₃.map_eq]

private lemma lintegral_comp_halfSumDiff {n : ℕ} (f : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ≥0∞) :
    ∫⁻ p, f (halfSumDiff n p) = ENNReal.ofReal ((2 : ℝ) ^ n) * ∫⁻ q, f q := by
  rw [← lintegral_map_equiv f (halfSumDiff n), map_halfSumDiff n, lintegral_smul_measure,
    smul_eq_mul]

private lemma integral_comp_halfSumDiff {n : ℕ} (f : ((Fin n → ℝ) × (Fin n → ℝ)) → ℂ) :
    ∫ p, f (halfSumDiff n p) = ((2 : ℝ) ^ n) • ∫ q, f q := by
  rw [← integral_map_equiv (halfSumDiff n) f, map_halfSumDiff n, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]

/-! ### Section 5: Core separated-pair bilinear `L² × L² → L²` estimate -/

private def insCoord {n : ℕ} (i₀ : Fin (n + 1)) (a : ℝ) (u' : Fin n → ℝ) : Point (n + 1) :=
  i₀.insertNth (α := fun _ => ℝ) a u'

private lemma insCoord_apply_same {n : ℕ} (i₀ : Fin (n + 1)) (a : ℝ) (u' : Fin n → ℝ) :
    insCoord i₀ a u' i₀ = a :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) i₀ a u'

private lemma insCoord_apply_succAbove {n : ℕ} (i₀ : Fin (n + 1)) (a : ℝ) (u' : Fin n → ℝ)
    (k : Fin n) : insCoord i₀ a u' (i₀.succAbove k) = u' k :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i₀ a u' k

private lemma removeNth_insCoord {n : ℕ} (i₀ : Fin (n + 1)) (a : ℝ) (u' : Fin n → ℝ) :
    i₀.removeNth (insCoord i₀ a u') = u' :=
  Fin.removeNth_insertNth (α := fun _ => ℝ) i₀ a u'

private lemma measurable_insCoord {n : ℕ} (i₀ : Fin (n + 1)) :
    Measurable (fun q : ℝ × (Fin n → ℝ) => insCoord i₀ q.1 q.2) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i₀).symm.measurable

private lemma lintegral_insCoord {n : ℕ} (i₀ : Fin (n + 1)) {F : Point (n + 1) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ ξ' : Fin n → ℝ, ∫⁻ a : ℝ, F (insCoord i₀ a ξ')) = ∫⁻ ξ : Point (n + 1), F ξ := by
  rw [← (volume_preserving_piFinSuccAbove (fun _ => ℝ) i₀).symm.lintegral_comp_emb
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i₀).symm.measurableEmbedding,
    Measure.volume_eq_prod]
  exact (lintegral_prod_symm (fun q : ℝ × (Fin n → ℝ) => F (insCoord i₀ q.1 q.2))
    (hF.comp (measurable_insCoord i₀)).aemeasurable).symm

private noncomputable def splitProd {n : ℕ} (i₀ : Fin (n + 1)) :
    (Point (n + 1) × ℝ) ≃ᵐ (Fin n → ℝ) × (ℝ × ℝ) :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i₀).prodCongr
      (MeasurableEquiv.refl ℝ)).trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ)).trans
      (MeasurableEquiv.prodAssoc))

private lemma measurePreserving_splitProd {n : ℕ} (i₀ : Fin (n + 1)) :
    MeasurePreserving (splitProd i₀) volume volume := by
  have h1 : MeasurePreserving
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i₀).prodCongr
        (MeasurableEquiv.refl ℝ)) volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) i₀).prod (MeasurePreserving.id volume)
  have h2 : MeasurePreserving
      (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ) :
        ((ℝ × (Fin n → ℝ)) × ℝ) → (((Fin n → ℝ) × ℝ) × ℝ)) volume volume :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (((Fin n → ℝ) × ℝ) × ℝ) → ((Fin n → ℝ) × (ℝ × ℝ)))
      volume volume :=
    measurePreserving_prodAssoc volume volume volume
  exact h3.comp (h2.comp h1)

private lemma splitProd_symm_apply {n : ℕ} (i₀ : Fin (n + 1))
    (u' : Fin n → ℝ) (q : ℝ × ℝ) :
    (splitProd i₀).symm (u', q) = (insCoord i₀ q.1 u', q.2) := rfl

private noncomputable def paraShift {n : ℕ} (u' w' : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, ((u' k) ^ 2 + (w' k) ^ 2) / 2

private lemma continuous_paraShift {n : ℕ} :
    Continuous (Function.uncurry (paraShift (n := n))) := by
  unfold Function.uncurry paraShift
  refine continuous_finsetSum _ fun k _ => ?_
  fun_prop

private lemma measurable_paraShift {n : ℕ} :
    Measurable (Function.uncurry (paraShift (n := n))) :=
  continuous_paraShift.measurable

private noncomputable def paraG {n : ℕ} (i₀ : Fin (n + 1)) (f₀ f₁ : Point (n + 1) → ℂ)
    (u' w' : Fin n → ℝ) (a b : ℝ) : ℂ :=
  f₀ (insCoord i₀ a ((2 : ℝ)⁻¹ • (u' + w'))) *
  f₁ (insCoord i₀ b ((2 : ℝ)⁻¹ • (u' - w')))

private noncomputable def paraK {n : ℕ} (i₀ : Fin (n + 1)) (c : ℝ) (f₀ f₁ : Point (n + 1) → ℂ)
    (u' w' : Fin n → ℝ) (u₀ σ : ℝ) : ℂ :=
  if c ^ 2 / 2 ≤ σ - u₀ ^ 2 / 2 then
    (((4 * Real.sqrt ((σ - u₀ ^ 2 / 2) / 2))⁻¹ : ℝ) : ℂ) *
      paraG i₀ f₀ f₁ u' w' (u₀ / 2 + Real.sqrt ((σ - u₀ ^ 2 / 2) / 2))
        (u₀ / 2 - Real.sqrt ((σ - u₀ ^ 2 / 2) / 2))
  else 0

private noncomputable def paraJ {n : ℕ} (i₀ : Fin (n + 1)) (c : ℝ) (f₀ f₁ : Point (n + 1) → ℂ)
    (p : Point (n + 1) × ℝ) (w' : Fin n → ℝ) : ℂ :=
  paraK i₀ c f₀ f₁ (i₀.removeNth p.1) w' (p.1 i₀) (p.2 - paraShift (i₀.removeNth p.1) w')

private noncomputable def paraH {n : ℕ} (i₀ : Fin (n + 1)) (R c : ℝ) (f₀ f₁ : Point (n + 1) → ℂ)
    (p : Point (n + 1) × ℝ) : ℂ :=
  (((2 : ℝ) ^ n)⁻¹ : ℝ) • ∫ w' in Metric.closedBall (0 : Fin n → ℝ) (2 * R), paraJ i₀ c f₀ f₁ p w'

private lemma measurable_paraG_all {n : ℕ} (i₀ : Fin (n + 1)) {f₀ f₁ : Point (n + 1) → ℂ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) :
    Measurable (fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × (ℝ × ℝ) =>
      paraG i₀ f₀ f₁ q.1.1 q.1.2 q.2.1 q.2.2) := by
  have hadd : Measurable (fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × (ℝ × ℝ) =>
      (2 : ℝ)⁻¹ • (q.1.1 + q.1.2)) :=
    ((measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst)).const_smul (2 : ℝ)⁻¹
  have hsub : Measurable (fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × (ℝ × ℝ) =>
      (2 : ℝ)⁻¹ • (q.1.1 - q.1.2)) :=
    ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)).const_smul (2 : ℝ)⁻¹
  have hm0 : Measurable (fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × (ℝ × ℝ) =>
      insCoord i₀ q.2.1 ((2 : ℝ)⁻¹ • (q.1.1 + q.1.2))) :=
    (measurable_insCoord i₀).comp ((measurable_fst.comp measurable_snd).prodMk hadd)
  have hm1 : Measurable (fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × (ℝ × ℝ) =>
      insCoord i₀ q.2.2 ((2 : ℝ)⁻¹ • (q.1.1 - q.1.2))) :=
    (measurable_insCoord i₀).comp ((measurable_snd.comp measurable_snd).prodMk hsub)
  exact (hf₀.comp hm0).mul (hf₁.comp hm1)

private lemma measurable_paraG_ab {n : ℕ} (i₀ : Fin (n + 1)) {f₀ f₁ : Point (n + 1) → ℂ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) (u' w' : Fin n → ℝ) :
    Measurable (fun q : ℝ × ℝ => paraG i₀ f₀ f₁ u' w' q.1 q.2) := by
  have hc : Measurable (fun q : ℝ × ℝ => ((u', w'), q)) := measurable_const.prodMk measurable_id
  exact (measurable_paraG_all i₀ hf₀ hf₁).comp hc

private lemma measurable_paraK_all {n : ℕ} (i₀ : Fin (n + 1)) (c : ℝ) {f₀ f₁ : Point (n + 1) → ℂ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) :
    Measurable (fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × (ℝ × ℝ) =>
      paraK i₀ c f₀ f₁ q.1.1 q.1.2 q.2.1 q.2.2) := by
  have hu0 : Measurable (fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × (ℝ × ℝ) => q.2.1) :=
    measurable_fst.comp measurable_snd
  have hsig : Measurable (fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × (ℝ × ℝ) => q.2.2) :=
    measurable_snd.comp measurable_snd
  have hdiff : Measurable (fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × (ℝ × ℝ) =>
      q.2.2 - q.2.1 ^ 2 / 2) :=
    hsig.sub ((hu0.pow_const 2).div_const 2)
  have hsq : Measurable (fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × (ℝ × ℝ) =>
      Real.sqrt ((q.2.2 - q.2.1 ^ 2 / 2) / 2)) :=
    Real.continuous_sqrt.measurable.comp (hdiff.div_const 2)
  refine Measurable.ite (measurableSet_Ici.preimage hdiff) ?_ measurable_const
  refine (Complex.measurable_ofReal.comp ((hsq.const_mul 4).inv)).mul ?_
  exact (measurable_paraG_all i₀ hf₀ hf₁).comp (measurable_fst.prodMk
    (((hu0.div_const 2).add hsq).prodMk ((hu0.div_const 2).sub hsq)))

private lemma measurable_paraK_ab {n : ℕ} (i₀ : Fin (n + 1)) (c : ℝ) {f₀ f₁ : Point (n + 1) → ℂ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) (u' w' : Fin n → ℝ) :
    Measurable (fun q : ℝ × ℝ => paraK i₀ c f₀ f₁ u' w' q.1 q.2) := by
  have hc : Measurable (fun q : ℝ × ℝ => ((u', w'), q)) := measurable_const.prodMk measurable_id
  exact (measurable_paraK_all i₀ c hf₀ hf₁).comp hc

private lemma measurable_paraJ {n : ℕ} (i₀ : Fin (n + 1)) (c : ℝ) {f₀ f₁ : Point (n + 1) → ℂ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) :
    Measurable (fun q : (Point (n + 1) × ℝ) × (Fin n → ℝ) => paraJ i₀ c f₀ f₁ q.1 q.2) := by
  have hrem : Measurable (fun u : Point (n + 1) => i₀.removeNth u) :=
    measurable_snd.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i₀).measurable
  let φ : ((Point (n + 1) × ℝ) × (Fin n → ℝ)) → ((Fin n → ℝ) × (Fin n → ℝ)) × (ℝ × ℝ) :=
    fun q => ((i₀.removeNth q.1.1, q.2),
      (q.1.1 i₀, q.1.2 - paraShift (i₀.removeNth q.1.1) q.2))
  have hφ : Measurable φ := by
    refine ((hrem.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd).prodMk ?_
    refine ((measurable_pi_apply i₀).comp (measurable_fst.comp measurable_fst)).prodMk ?_
    exact (measurable_snd.comp measurable_fst).sub
      (measurable_paraShift.comp
        ((hrem.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd))
  exact (measurable_paraK_all i₀ c hf₀ hf₁).comp hφ

private lemma paraG_lint1 {n : ℕ} (i₀ : Fin (n + 1)) {f₀ f₁ : Point (n + 1) → ℂ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) :
    ∫⁻ q' : (Fin n → ℝ) × (Fin n → ℝ), ∫⁻ q : ℝ × ℝ, ‖paraG i₀ f₀ f₁ q'.1 q'.2 q.1 q.2‖ₑ =
    ENNReal.ofReal ((2 : ℝ) ^ n) * ((∫⁻ ξ, ‖f₀ ξ‖ₑ) * (∫⁻ η, ‖f₁ η‖ₑ)) := by
  have hre : ∀ q' : (Fin n → ℝ) × (Fin n → ℝ),
      (∫⁻ q : ℝ × ℝ, ‖paraG i₀ f₀ f₁ q'.1 q'.2 q.1 q.2‖ₑ) =
      (∫⁻ a : ℝ, ‖f₀ (insCoord i₀ a (halfSumDiff n q').1)‖ₑ) *
      (∫⁻ b : ℝ, ‖f₁ (insCoord i₀ b (halfSumDiff n q').2)‖ₑ) := by
    intro q'
    rw [Measure.volume_eq_prod, lintegral_prod _ (measurable_paraG_ab i₀ hf₀ hf₁ q'.1 q'.2).enorm.aemeasurable]
    have hmul : ∀ a b, ‖paraG i₀ f₀ f₁ q'.1 q'.2 a b‖ₑ =
        ‖f₀ (insCoord i₀ a (halfSumDiff n q').1)‖ₑ *
        ‖f₁ (insCoord i₀ b (halfSumDiff n q').2)‖ₑ := fun a b => enorm_mul _ _
    have hm₀ : Measurable (fun a : ℝ => ‖f₀ (insCoord i₀ a (halfSumDiff n q').1)‖ₑ) :=
      (hf₀.comp ((measurable_insCoord i₀).comp (measurable_id.prodMk measurable_const))).enorm
    have hm₁ : Measurable (fun b : ℝ => ‖f₁ (insCoord i₀ b (halfSumDiff n q').2)‖ₑ) :=
      (hf₁.comp ((measurable_insCoord i₀).comp (measurable_id.prodMk measurable_const))).enorm
    simp_rw [hmul, lintegral_const_mul _ hm₁]
    rw [lintegral_mul_const _ hm₀]
  simp_rw [hre]
  rw [lintegral_comp_halfSumDiff (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
    (∫⁻ a : ℝ, ‖f₀ (insCoord i₀ a p.1)‖ₑ) * (∫⁻ b : ℝ, ‖f₁ (insCoord i₀ b p.2)‖ₑ))]
  congr 1
  have hm0 : Measurable (fun ξ' : Fin n → ℝ => ∫⁻ a : ℝ, ‖f₀ (insCoord i₀ a ξ')‖ₑ) :=
    (hf₀.comp (measurable_insCoord i₀)).enorm.lintegral_prod_left'
  have hm1 : Measurable (fun η' : Fin n → ℝ => ∫⁻ b : ℝ, ‖f₁ (insCoord i₀ b η')‖ₑ) :=
    (hf₁.comp (measurable_insCoord i₀)).enorm.lintegral_prod_left'
  rw [Measure.volume_eq_prod, lintegral_prod_mul hm0.aemeasurable hm1.aemeasurable,
    lintegral_insCoord i₀ hf₀.enorm, lintegral_insCoord i₀ hf₁.enorm]

private lemma paraG_lint2 {n : ℕ} (i₀ : Fin (n + 1)) {f₀ f₁ : Point (n + 1) → ℂ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) :
    ∫⁻ q' : (Fin n → ℝ) × (Fin n → ℝ), ∫⁻ q : ℝ × ℝ, ‖paraG i₀ f₀ f₁ q'.1 q'.2 q.1 q.2‖ₑ ^ (2 : ℝ) =
    ENNReal.ofReal ((2 : ℝ) ^ n) * ((∫⁻ ξ, ‖f₀ ξ‖ₑ ^ (2 : ℝ)) * (∫⁻ η, ‖f₁ η‖ₑ ^ (2 : ℝ))) := by
  have hre : ∀ q' : (Fin n → ℝ) × (Fin n → ℝ),
      (∫⁻ q : ℝ × ℝ, ‖paraG i₀ f₀ f₁ q'.1 q'.2 q.1 q.2‖ₑ ^ (2 : ℝ)) =
      (∫⁻ a : ℝ, ‖f₀ (insCoord i₀ a (halfSumDiff n q').1)‖ₑ ^ (2 : ℝ)) *
      (∫⁻ b : ℝ, ‖f₁ (insCoord i₀ b (halfSumDiff n q').2)‖ₑ ^ (2 : ℝ)) := by
    intro q'
    rw [Measure.volume_eq_prod,
      lintegral_prod _ ((measurable_paraG_ab i₀ hf₀ hf₁ q'.1 q'.2).enorm.pow_const (2 : ℝ)).aemeasurable]
    have hmul : ∀ a b, ‖paraG i₀ f₀ f₁ q'.1 q'.2 a b‖ₑ ^ (2 : ℝ) =
        ‖f₀ (insCoord i₀ a (halfSumDiff n q').1)‖ₑ ^ (2 : ℝ) *
        ‖f₁ (insCoord i₀ b (halfSumDiff n q').2)‖ₑ ^ (2 : ℝ) := fun a b => by
      change ‖f₀ (insCoord i₀ a (halfSumDiff n q').1) *
          f₁ (insCoord i₀ b (halfSumDiff n q').2)‖ₑ ^ (2 : ℝ) = _
      rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    have hm₀ : Measurable (fun a : ℝ => ‖f₀ (insCoord i₀ a (halfSumDiff n q').1)‖ₑ ^ (2 : ℝ)) :=
      ((hf₀.comp ((measurable_insCoord i₀).comp (measurable_id.prodMk measurable_const))).enorm).pow_const
        (2 : ℝ)
    have hm₁ : Measurable (fun b : ℝ => ‖f₁ (insCoord i₀ b (halfSumDiff n q').2)‖ₑ ^ (2 : ℝ)) :=
      ((hf₁.comp ((measurable_insCoord i₀).comp (measurable_id.prodMk measurable_const))).enorm).pow_const
        (2 : ℝ)
    simp_rw [hmul, lintegral_const_mul _ hm₁]
    rw [lintegral_mul_const _ hm₀]
  simp_rw [hre]
  rw [lintegral_comp_halfSumDiff (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
    (∫⁻ a : ℝ, ‖f₀ (insCoord i₀ a p.1)‖ₑ ^ (2 : ℝ)) *
    (∫⁻ b : ℝ, ‖f₁ (insCoord i₀ b p.2)‖ₑ ^ (2 : ℝ)))]
  congr 1
  have hm0 : Measurable (fun ξ' : Fin n → ℝ => ∫⁻ a : ℝ, ‖f₀ (insCoord i₀ a ξ')‖ₑ ^ (2 : ℝ)) :=
    ((hf₀.comp (measurable_insCoord i₀)).enorm.pow_const (2 : ℝ)).lintegral_prod_left'
  have hm1 : Measurable (fun η' : Fin n → ℝ => ∫⁻ b : ℝ, ‖f₁ (insCoord i₀ b η')‖ₑ ^ (2 : ℝ)) :=
    ((hf₁.comp (measurable_insCoord i₀)).enorm.pow_const (2 : ℝ)).lintegral_prod_left'
  rw [Measure.volume_eq_prod, lintegral_prod_mul hm0.aemeasurable hm1.aemeasurable,
    lintegral_insCoord i₀ (hf₀.enorm.pow_const (2 : ℝ)),
    lintegral_insCoord i₀ (hf₁.enorm.pow_const (2 : ℝ))]

private lemma paraJ_lint1 {n : ℕ} (i₀ : Fin (n + 1)) {R c : ℝ} (hc : 0 < c)
    {f₀ f₁ : Point (n + 1) → ℂ} (hf₀ : Measurable f₀) (hf₁ : Measurable f₁)
    (hsupp_ab : ∀ u' w' a b, paraG i₀ f₀ f₁ u' w' a b ≠ 0 → c ≤ a - b)
    (hsupp_w' : ∀ u' w' a b, paraG i₀ f₀ f₁ u' w' a b ≠ 0 →
      w' ∈ Metric.closedBall (0 : Fin n → ℝ) (2 * R)) :
    ∫⁻ q : (Point (n + 1) × ℝ) × (Fin n → ℝ), ‖paraJ i₀ c f₀ f₁ q.1 q.2‖ₑ
      ∂(volume.prod (volume.restrict (Metric.closedBall (0 : Fin n → ℝ) (2 * R)))) =
    ENNReal.ofReal ((2 : ℝ) ^ n) * ((∫⁻ ξ, ‖f₀ ξ‖ₑ) * (∫⁻ η, ‖f₁ η‖ₑ)) := by
  let W' : Set (Fin n → ℝ) := Metric.closedBall 0 (2 * R)
  have hJ_meas := measurable_paraJ i₀ c hf₀ hf₁
  have hmp_split := measurePreserving_splitProd i₀
  rw [lintegral_prod_symm _ hJ_meas.enorm.aemeasurable]
  have hsplit_inner : ∀ w' : Fin n → ℝ,
      (∫⁻ p : Point (n + 1) × ℝ, ‖paraJ i₀ c f₀ f₁ p w'‖ₑ) =
      ∫⁻ u' : Fin n → ℝ, ∫⁻ q : ℝ × ℝ, ‖paraG i₀ f₀ f₁ u' w' q.1 q.2‖ₑ := by
    intro w'
    have hJ_split_meas : Measurable (fun r : (Fin n → ℝ) × (ℝ × ℝ) =>
        ‖paraJ i₀ c f₀ f₁ ((splitProd i₀).symm r) w'‖ₑ) :=
      (hJ_meas.comp ((splitProd i₀).symm.measurable.prodMk measurable_const)).enorm
    rw [← hmp_split.symm.lintegral_comp_emb (splitProd i₀).symm.measurableEmbedding,
      Measure.volume_eq_prod, lintegral_prod _ hJ_split_meas.aemeasurable]
    refine lintegral_congr fun u' => ?_
    have hsimp : ∀ q : ℝ × ℝ, ‖paraJ i₀ c f₀ f₁ ((splitProd i₀).symm (u', q)) w'‖ₑ =
        ‖paraK i₀ c f₀ f₁ u' w' q.1 (q.2 - paraShift u' w')‖ₑ := by
      intro q
      simp only [paraJ, splitProd_symm_apply, removeNth_insCoord, insCoord_apply_same]
    simp_rw [hsimp]
    have hK_meas_q : Measurable (fun q : ℝ × ℝ =>
        ‖paraK i₀ c f₀ f₁ u' w' q.1 (q.2 - paraShift u' w')‖ₑ) :=
      ((measurable_paraK_ab i₀ c hf₀ hf₁ u' w').comp
        (measurable_fst.prodMk (measurable_snd.sub measurable_const))).enorm
    rw [Measure.volume_eq_prod, lintegral_prod _ hK_meas_q.aemeasurable]
    have hsh : ∀ u₀ : ℝ,
        (∫⁻ τ : ℝ, ‖paraK i₀ c f₀ f₁ u' w' u₀ (τ - paraShift u' w')‖ₑ) =
        ∫⁻ σ : ℝ, ‖paraK i₀ c f₀ f₁ u' w' u₀ σ‖ₑ :=
      fun u₀ => lintegral_sub_right_eq_self (μ := volume)
        (fun σ => ‖paraK i₀ c f₀ f₁ u' w' u₀ σ‖ₑ) (paraShift u' w')
    simp_rw [hsh]
    rw [← lintegral_prod _ (measurable_paraK_ab i₀ c hf₀ hf₁ u' w').enorm.aemeasurable,
      ← Measure.volume_eq_prod]
    have hK_norm : ∀ q : ℝ × ℝ, ‖paraK i₀ c f₀ f₁ u' w' q.1 q.2‖ₑ =
        if c ^ 2 / 2 ≤ q.2 - q.1 ^ 2 / 2 then
          ENNReal.ofReal ((4 * Real.sqrt ((q.2 - q.1 ^ 2 / 2) / 2))⁻¹) *
            ‖paraG i₀ f₀ f₁ u' w' (q.1 / 2 + Real.sqrt ((q.2 - q.1 ^ 2 / 2) / 2))
              (q.1 / 2 - Real.sqrt ((q.2 - q.1 ^ 2 / 2) / 2))‖ₑ
        else 0 := by
      intro q
      dsimp only [paraK]
      split_ifs
      · rw [enorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      · simp
    simp_rw [hK_norm]
    exact lintegral_parabola_2d_one hc (fun a b => ‖paraG i₀ f₀ f₁ u' w' a b‖ₑ)
      (measurable_paraG_ab i₀ hf₀ hf₁ u' w').enorm
      (fun a b hne => hsupp_ab u' w' a b (by intro hz; exact hne (by simp [hz])))
  simp_rw [hsplit_inner]
  have hmeas_Gint : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∫⁻ q : ℝ × ℝ, ‖paraG i₀ f₀ f₁ p.1 p.2 q.1 q.2‖ₑ) :=
    (measurable_paraG_all i₀ hf₀ hf₁).enorm.lintegral_prod_right'
  have hmeas_Gint_swap : AEMeasurable
      (Function.uncurry fun w' u' => ∫⁻ q : ℝ × ℝ, ‖paraG i₀ f₀ f₁ u' w' q.1 q.2‖ₑ)
      ((volume.restrict W').prod volume) :=
    (hmeas_Gint.comp measurable_swap).aemeasurable
  rw [lintegral_lintegral_swap hmeas_Gint_swap]
  have hW'_drop : ∀ u' : Fin n → ℝ,
      (∫⁻ w' in W', ∫⁻ q : ℝ × ℝ, ‖paraG i₀ f₀ f₁ u' w' q.1 q.2‖ₑ) =
      ∫⁻ w' : Fin n → ℝ, ∫⁻ q : ℝ × ℝ, ‖paraG i₀ f₀ f₁ u' w' q.1 q.2‖ₑ := by
    intro u'
    have hW'_meas : MeasurableSet W' := measurableSet_closedBall
    rw [← lintegral_indicator hW'_meas]
    refine lintegral_congr fun w' => ?_
    by_cases hw' : w' ∈ W'
    · rw [Set.indicator_of_mem hw']
    · rw [Set.indicator_of_notMem hw']
      symm
      rw [lintegral_eq_zero_iff (measurable_paraG_ab i₀ hf₀ hf₁ u' w').enorm]
      refine Filter.Eventually.of_forall fun q => ?_
      have hz : paraG i₀ f₀ f₁ u' w' q.1 q.2 = 0 := by
        by_contra hne
        exact hw' (hsupp_w' u' w' q.1 q.2 hne)
      simp [hz]
  simp_rw [hW'_drop]
  rw [← lintegral_prod _ hmeas_Gint.aemeasurable, ← Measure.volume_eq_prod]
  exact paraG_lint1 i₀ hf₀ hf₁

private lemma paraJ_lint2 {n : ℕ} (i₀ : Fin (n + 1)) {R c : ℝ} (hc : 0 < c)
    {f₀ f₁ : Point (n + 1) → ℂ} (hf₀ : Measurable f₀) (hf₁ : Measurable f₁)
    (hsupp_ab : ∀ u' w' a b, paraG i₀ f₀ f₁ u' w' a b ≠ 0 → c ≤ a - b)
    (hsupp_w' : ∀ u' w' a b, paraG i₀ f₀ f₁ u' w' a b ≠ 0 →
      w' ∈ Metric.closedBall (0 : Fin n → ℝ) (2 * R)) :
    ∫⁻ p : Point (n + 1) × ℝ,
      ∫⁻ w' in Metric.closedBall (0 : Fin n → ℝ) (2 * R), ‖paraJ i₀ c f₀ f₁ p w'‖ₑ ^ (2 : ℝ) ≤
    ENNReal.ofReal ((2 * c)⁻¹) *
      (ENNReal.ofReal ((2 : ℝ) ^ n) *
        ((∫⁻ ξ, ‖f₀ ξ‖ₑ ^ (2 : ℝ)) * (∫⁻ η, ‖f₁ η‖ₑ ^ (2 : ℝ)))) := by
  let W' : Set (Fin n → ℝ) := Metric.closedBall 0 (2 * R)
  have hJ_meas := measurable_paraJ i₀ c hf₀ hf₁
  have hmp_split := measurePreserving_splitProd i₀
  rw [lintegral_lintegral_swap (hJ_meas.enorm.pow_const (2 : ℝ)).aemeasurable]
  have hsplit_inner2 : ∀ w' : Fin n → ℝ,
      (∫⁻ p : Point (n + 1) × ℝ, ‖paraJ i₀ c f₀ f₁ p w'‖ₑ ^ (2 : ℝ)) ≤
      ENNReal.ofReal ((2 * c)⁻¹) *
        ∫⁻ u' : Fin n → ℝ, ∫⁻ q : ℝ × ℝ, ‖paraG i₀ f₀ f₁ u' w' q.1 q.2‖ₑ ^ (2 : ℝ) := by
    intro w'
    have hJ_split_meas2 : Measurable (fun r : (Fin n → ℝ) × (ℝ × ℝ) =>
        ‖paraJ i₀ c f₀ f₁ ((splitProd i₀).symm r) w'‖ₑ ^ (2 : ℝ)) :=
      ((hJ_meas.comp ((splitProd i₀).symm.measurable.prodMk measurable_const)).enorm).pow_const (2 : ℝ)
    rw [← hmp_split.symm.lintegral_comp_emb (splitProd i₀).symm.measurableEmbedding,
      Measure.volume_eq_prod, lintegral_prod _ hJ_split_meas2.aemeasurable]
    have hstep : ∀ u' : Fin n → ℝ,
        (∫⁻ q : ℝ × ℝ, ‖paraJ i₀ c f₀ f₁ ((splitProd i₀).symm (u', q)) w'‖ₑ ^ (2 : ℝ)) ≤
        ENNReal.ofReal ((2 * c)⁻¹) * ∫⁻ q : ℝ × ℝ, ‖paraG i₀ f₀ f₁ u' w' q.1 q.2‖ₑ ^ (2 : ℝ) := by
      intro u'
      have hsimp : ∀ q : ℝ × ℝ,
          ‖paraJ i₀ c f₀ f₁ ((splitProd i₀).symm (u', q)) w'‖ₑ ^ (2 : ℝ) =
          ‖paraK i₀ c f₀ f₁ u' w' q.1 (q.2 - paraShift u' w')‖ₑ ^ (2 : ℝ) := by
        intro q
        simp only [paraJ, splitProd_symm_apply, removeNth_insCoord, insCoord_apply_same]
      simp_rw [hsimp]
      have hK_meas_q : Measurable (fun q : ℝ × ℝ =>
          ‖paraK i₀ c f₀ f₁ u' w' q.1 (q.2 - paraShift u' w')‖ₑ ^ (2 : ℝ)) :=
        (((measurable_paraK_ab i₀ c hf₀ hf₁ u' w').comp
          (measurable_fst.prodMk (measurable_snd.sub measurable_const))).enorm).pow_const (2 : ℝ)
      rw [Measure.volume_eq_prod, lintegral_prod _ hK_meas_q.aemeasurable]
      have hsh : ∀ u₀ : ℝ,
          (∫⁻ τ : ℝ, ‖paraK i₀ c f₀ f₁ u' w' u₀ (τ - paraShift u' w')‖ₑ ^ (2 : ℝ)) =
          ∫⁻ σ : ℝ, ‖paraK i₀ c f₀ f₁ u' w' u₀ σ‖ₑ ^ (2 : ℝ) :=
        fun u₀ => lintegral_sub_right_eq_self (μ := volume)
          (fun σ => ‖paraK i₀ c f₀ f₁ u' w' u₀ σ‖ₑ ^ (2 : ℝ)) (paraShift u' w')
      simp_rw [hsh]
      rw [← lintegral_prod _ ((measurable_paraK_ab i₀ c hf₀ hf₁ u' w').enorm.pow_const (2 : ℝ)).aemeasurable,
        ← Measure.volume_eq_prod]
      have hK_norm2 : ∀ q : ℝ × ℝ, ‖paraK i₀ c f₀ f₁ u' w' q.1 q.2‖ₑ ^ (2 : ℝ) =
          if c ^ 2 / 2 ≤ q.2 - q.1 ^ 2 / 2 then
            (ENNReal.ofReal ((4 * Real.sqrt ((q.2 - q.1 ^ 2 / 2) / 2))⁻¹) *
              ‖paraG i₀ f₀ f₁ u' w' (q.1 / 2 + Real.sqrt ((q.2 - q.1 ^ 2 / 2) / 2))
                (q.1 / 2 - Real.sqrt ((q.2 - q.1 ^ 2 / 2) / 2))‖ₑ) ^ (2 : ℝ)
          else 0 := by
        intro q
        dsimp only [paraK]
        split_ifs
        · rw [enorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        · simp
      simp_rw [hK_norm2]
      exact lintegral_parabola_2d_two hc (fun a b => ‖paraG i₀ f₀ f₁ u' w' a b‖ₑ)
        (measurable_paraG_ab i₀ hf₀ hf₁ u' w').enorm
        (fun a b hne => hsupp_ab u' w' a b (by intro hz; exact hne (by simp [hz])))
    refine (lintegral_mono hstep).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono hsplit_inner2).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have htail :
      (∫⁻ w' in W', ∫⁻ u' : Fin n → ℝ, ∫⁻ q : ℝ × ℝ, ‖paraG i₀ f₀ f₁ u' w' q.1 q.2‖ₑ ^ (2 : ℝ)) =
      ENNReal.ofReal ((2 : ℝ) ^ n) * ((∫⁻ ξ, ‖f₀ ξ‖ₑ ^ (2 : ℝ)) * (∫⁻ η, ‖f₁ η‖ₑ ^ (2 : ℝ))) := by
    have hmeas_Gint2 : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        ∫⁻ q : ℝ × ℝ, ‖paraG i₀ f₀ f₁ p.1 p.2 q.1 q.2‖ₑ ^ (2 : ℝ)) :=
      ((measurable_paraG_all i₀ hf₀ hf₁).enorm.pow_const (2 : ℝ)).lintegral_prod_right'
    have hmeas_Gint2_swap : AEMeasurable
        (Function.uncurry fun w' u' => ∫⁻ q : ℝ × ℝ, ‖paraG i₀ f₀ f₁ u' w' q.1 q.2‖ₑ ^ (2 : ℝ))
        ((volume.restrict W').prod volume) :=
      (hmeas_Gint2.comp measurable_swap).aemeasurable
    rw [lintegral_lintegral_swap hmeas_Gint2_swap]
    have hW'_drop2 : ∀ u' : Fin n → ℝ,
        (∫⁻ w' in W', ∫⁻ q : ℝ × ℝ, ‖paraG i₀ f₀ f₁ u' w' q.1 q.2‖ₑ ^ (2 : ℝ)) =
        ∫⁻ w' : Fin n → ℝ, ∫⁻ q : ℝ × ℝ, ‖paraG i₀ f₀ f₁ u' w' q.1 q.2‖ₑ ^ (2 : ℝ) := by
      intro u'
      have hW'_meas : MeasurableSet W' := measurableSet_closedBall
      rw [← lintegral_indicator hW'_meas]
      refine lintegral_congr fun w' => ?_
      by_cases hw' : w' ∈ W'
      · rw [Set.indicator_of_mem hw']
      · rw [Set.indicator_of_notMem hw']
        symm
        rw [lintegral_eq_zero_iff ((measurable_paraG_ab i₀ hf₀ hf₁ u' w').enorm.pow_const (2 : ℝ))]
        refine Filter.Eventually.of_forall fun q => ?_
        have hz : paraG i₀ f₀ f₁ u' w' q.1 q.2 = 0 := by
          by_contra hne
          exact hw' (hsupp_w' u' w' q.1 q.2 hne)
        simp [hz]
    simp_rw [hW'_drop2]
    rw [← lintegral_prod _ hmeas_Gint2.aemeasurable, ← Measure.volume_eq_prod]
    exact paraG_lint2 i₀ hf₀ hf₁
  rw [htail]

private lemma paraH_L2_sq {n : ℕ} (i₀ : Fin (n + 1)) {R c : ℝ} (hc : 0 < c)
    {f₀ f₁ : Point (n + 1) → ℂ} (hf₀ : Measurable f₀) (hf₁ : Measurable f₁)
    (hsupp_ab : ∀ u' w' a b, paraG i₀ f₀ f₁ u' w' a b ≠ 0 → c ≤ a - b)
    (hsupp_w' : ∀ u' w' a b, paraG i₀ f₀ f₁ u' w' a b ≠ 0 →
      w' ∈ Metric.closedBall (0 : Fin n → ℝ) (2 * R)) :
    ∫⁻ p : Point (n + 1) × ℝ, ‖paraH i₀ R c f₀ f₁ p‖ₑ ^ (2 : ℝ) ≤
    (ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹ * (2 * c)⁻¹) *
      volume (Metric.closedBall (0 : Fin n → ℝ) (2 * R))) *
      ((∫⁻ ξ, ‖f₀ ξ‖ₑ ^ (2 : ℝ)) * (∫⁻ η, ‖f₁ η‖ₑ ^ (2 : ℝ))) := by
  let W' : Set (Fin n → ℝ) := Metric.closedBall 0 (2 * R)
  have hW'_fin : volume W' < ⊤ := (isCompact_closedBall (0 : Fin n → ℝ) (2 * R)).measure_lt_top
  have hJ_meas := measurable_paraJ i₀ c hf₀ hf₁
  have hCS : ∀ p : Point (n + 1) × ℝ,
      ‖paraH i₀ R c f₀ f₁ p‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) ^ (2 : ℝ) * volume W' *
        ∫⁻ w' in W', ‖paraJ i₀ c f₀ f₁ p w'‖ₑ ^ (2 : ℝ) := by
    intro p
    have hscale : ‖paraH i₀ R c f₀ f₁ p‖ₑ =
        ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) * ‖∫ w' in W', paraJ i₀ c f₀ f₁ p w'‖ₑ := by
      dsimp only [paraH, W']
      rw [enorm_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    rw [hscale, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    have hJpw_meas : AEStronglyMeasurable (paraJ i₀ c f₀ f₁ p) (volume.restrict W') :=
      (hJ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have h12 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) hJpw_meas
    rw [eLpNorm_one_eq_lintegral_enorm,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
      Measure.restrict_apply_univ] at h12
    simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat, div_one] at h12
    have h12' : ‖∫ w' in W', paraJ i₀ c f₀ f₁ p w'‖ₑ ≤
        (∫⁻ w' in W', ‖paraJ i₀ c f₀ f₁ p w'‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * volume W' ^ (1 / 2 : ℝ) := by
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using h12
    have hsq_le : ‖∫ w' in W', paraJ i₀ c f₀ f₁ p w'‖ₑ ^ (2 : ℝ) ≤
        volume W' * ∫⁻ w' in W', ‖paraJ i₀ c f₀ f₁ p w'‖ₑ ^ (2 : ℝ) := by
      calc
        ‖∫ w' in W', paraJ i₀ c f₀ f₁ p w'‖ₑ ^ (2 : ℝ)
            ≤ ((∫⁻ w' in W', ‖paraJ i₀ c f₀ f₁ p w'‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
                volume W' ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := ENNReal.rpow_le_rpow h12' (by norm_num)
        _ = ((∫⁻ w' in W', ‖paraJ i₀ c f₀ f₁ p w'‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) *
              (volume W' ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        _ = (∫⁻ w' in W', ‖paraJ i₀ c f₀ f₁ p w'‖ₑ ^ (2 : ℝ)) * volume W' := by
            rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
            norm_num
        _ = volume W' * ∫⁻ w' in W', ‖paraJ i₀ c f₀ f₁ p w'‖ₑ ^ (2 : ℝ) := mul_comm _ _
    rw [mul_assoc]
    gcongr
  have hJ_lint2 := paraJ_lint2 i₀ hc hf₀ hf₁ hsupp_ab hsupp_w'
  calc
    ∫⁻ p : Point (n + 1) × ℝ, ‖paraH i₀ R c f₀ f₁ p‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ p : Point (n + 1) × ℝ,
            ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) ^ (2 : ℝ) * volume W' *
              ∫⁻ w' in W', ‖paraJ i₀ c f₀ f₁ p w'‖ₑ ^ (2 : ℝ) := lintegral_mono hCS
    _ = ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) ^ (2 : ℝ) * volume W' *
          ∫⁻ p : Point (n + 1) × ℝ, ∫⁻ w' in W', ‖paraJ i₀ c f₀ f₁ p w'‖ₑ ^ (2 : ℝ) := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top).ne hW'_fin.ne)]
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) ^ (2 : ℝ) * volume W' *
          (ENNReal.ofReal ((2 * c)⁻¹) *
            (ENNReal.ofReal ((2 : ℝ) ^ n) *
              ((∫⁻ ξ, ‖f₀ ξ‖ₑ ^ (2 : ℝ)) * (∫⁻ η, ‖f₁ η‖ₑ ^ (2 : ℝ))))) := by gcongr
    _ = (ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹ * (2 * c)⁻¹) * volume W') *
          ((∫⁻ ξ, ‖f₀ ξ‖ₑ ^ (2 : ℝ)) * (∫⁻ η, ‖f₁ η‖ₑ ^ (2 : ℝ))) := by
        have hpow2 : ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) ^ (2 : ℝ) =
            ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) * ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq]
        have hcancel : ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) * ENNReal.ofReal ((2 : ℝ) ^ n) = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
            ENNReal.ofReal_one]
        have hprod_c : ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) * ENNReal.ofReal ((2 * c)⁻¹) =
            ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹ * (2 * c)⁻¹) :=
          (ENNReal.ofReal_mul (by positivity)).symm
        rw [hpow2]
        calc
          ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) * ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) * volume W' *
              (ENNReal.ofReal ((2 * c)⁻¹) *
                (ENNReal.ofReal ((2 : ℝ) ^ n) *
                  ((∫⁻ ξ, ‖f₀ ξ‖ₑ ^ (2 : ℝ)) * (∫⁻ η, ‖f₁ η‖ₑ ^ (2 : ℝ)))))
              = (ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) * ENNReal.ofReal ((2 * c)⁻¹)) * volume W' *
                  (ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) * ENNReal.ofReal ((2 : ℝ) ^ n)) *
                  ((∫⁻ ξ, ‖f₀ ξ‖ₑ ^ (2 : ℝ)) * (∫⁻ η, ‖f₁ η‖ₑ ^ (2 : ℝ))) := by ring
          _ = ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹ * (2 * c)⁻¹) * volume W' *
                ((∫⁻ ξ, ‖f₀ ξ‖ₑ ^ (2 : ℝ)) * (∫⁻ η, ‖f₁ η‖ₑ ^ (2 : ℝ))) := by
              rw [hprod_c, hcancel, mul_one]

private lemma paraH_fourier_eq {n : ℕ} (i₀ : Fin (n + 1)) {R c : ℝ} (hc : 0 < c)
    {f₀ f₁ : Point (n + 1) → ℂ} (hf₀ : Measurable f₀) (hf₁ : Measurable f₁)
    (hf₀_int : Integrable f₀ volume) (hf₁_int : Integrable f₁ volume)
    (hsupp_ab : ∀ u' w' a b, paraG i₀ f₀ f₁ u' w' a b ≠ 0 → c ≤ a - b)
    (hsupp_w' : ∀ u' w' a b, paraG i₀ f₀ f₁ u' w' a b ≠ 0 →
      w' ∈ Metric.closedBall (0 : Fin n → ℝ) (2 * R))
    (x : Point (n + 1) × ℝ) :
    (∫ p : Point (n + 1) × ℝ,
      Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * p.1 j) + x.2 * p.2) : ℝ) * Complex.I) *
        paraH i₀ R c f₀ f₁ p) =
    (∫ ξ : Point (n + 1),
      Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * ξ j) + x.2 * (∑ j, (ξ j) ^ 2)) : ℝ) *
        Complex.I) * f₀ ξ) *
    (∫ η : Point (n + 1),
      Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * η j) + x.2 * (∑ j, (η j) ^ 2)) : ℝ) *
        Complex.I) * f₁ η) := by
  let W' : Set (Fin n → ℝ) := Metric.closedBall 0 (2 * R)
  let x₀ : ℝ := x.1 i₀
  let x' : Fin n → ℝ := i₀.removeNth x.1
  let t : ℝ := x.2
  have hJ_meas := measurable_paraJ i₀ c hf₀ hf₁
  have hmp_split := measurePreserving_splitProd i₀
  have hJ_int : Integrable (fun q : (Point (n + 1) × ℝ) × (Fin n → ℝ) => paraJ i₀ c f₀ f₁ q.1 q.2)
      (volume.prod (volume.restrict W')) := by
    refine ⟨hJ_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    dsimp only [W']
    rw [paraJ_lint1 i₀ hc hf₀ hf₁ hsupp_ab hsupp_w']
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top hf₀_int.hasFiniteIntegral hf₁_int.hasFiniteIntegral)
  have hphase_int : Integrable (fun q : (Point (n + 1) × ℝ) × (Fin n → ℝ) =>
      Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * q.1.1 j) + t * q.1.2) : ℝ) * Complex.I) *
        paraJ i₀ c f₀ f₁ q.1 q.2) (volume.prod (volume.restrict W')) := by
    refine hJ_int.norm.mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
    · exact ((by fun_prop : Continuous fun q : (Point (n + 1) × ℝ) × (Fin n → ℝ) =>
        Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * q.1.1 j) + t * q.1.2) : ℝ) *
          Complex.I)).aestronglyMeasurable).mul hJ_meas.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hrhs1 :
      (∫ p : Point (n + 1) × ℝ,
        Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * p.1 j) + t * p.2) : ℝ) * Complex.I) *
          paraH i₀ R c f₀ f₁ p) =
      (((2 : ℝ) ^ n)⁻¹ : ℝ) •
        ∫ w' in W', ∫ p : Point (n + 1) × ℝ,
          Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * p.1 j) + t * p.2) : ℝ) * Complex.I) *
            paraJ i₀ c f₀ f₁ p w' := by
    have hpull : ∀ p : Point (n + 1) × ℝ,
        Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * p.1 j) + t * p.2) : ℝ) * Complex.I) *
          paraH i₀ R c f₀ f₁ p =
        (((2 : ℝ) ^ n)⁻¹ : ℝ) •
          ∫ w' in W',
            Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * p.1 j) + t * p.2) : ℝ) * Complex.I) *
              paraJ i₀ c f₀ f₁ p w' := by
      intro p
      dsimp only [paraH, W']
      rw [mul_smul_comm, ← integral_const_mul]
    simp_rw [hpull]
    rw [integral_smul, integral_integral_swap hphase_int]
  have hG_int_all : Integrable (fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × (ℝ × ℝ) =>
      paraG i₀ f₀ f₁ q.1.1 q.1.2 q.2.1 q.2.2) volume := by
    refine ⟨(measurable_paraG_all i₀ hf₀ hf₁).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, Measure.volume_eq_prod,
      lintegral_prod _ (measurable_paraG_all i₀ hf₀ hf₁).enorm.aemeasurable,
      paraG_lint1 i₀ hf₀ hf₁]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top hf₀_int.hasFiniteIntegral hf₁_int.hasFiniteIntegral)
  have hG_int_ae : ∀ᵐ q' : (Fin n → ℝ) × (Fin n → ℝ) ∂volume,
      Integrable (Function.uncurry (paraG i₀ f₀ f₁ q'.1 q'.2)) volume :=
    (integrable_prod_iff hG_int_all.aestronglyMeasurable).mp hG_int_all |>.1
  have hw'_int_ae : ∀ᵐ w' ∂(volume.restrict W'),
      Integrable (fun p : Point (n + 1) × ℝ =>
        Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * p.1 j) + t * p.2) : ℝ) * Complex.I) *
          paraJ i₀ c f₀ f₁ p w') volume :=
    (integrable_prod_iff' hphase_int.aestronglyMeasurable).mp hphase_int |>.1
  let ΦK : (Fin n → ℝ) × (Fin n → ℝ) → ℂ := fun q' =>
    Complex.exp ((-2 * Real.pi * ((∑ k : Fin n, x' k * q'.1 k) + t * paraShift q'.1 q'.2) : ℝ) *
      Complex.I) *
    ∫ q : ℝ × ℝ,
      Complex.exp ((-2 * Real.pi * (x₀ * q.1 + t * q.2) : ℝ) * Complex.I) *
        paraK i₀ c f₀ f₁ q'.1 q'.2 q.1 q.2
  let ΦG : (Fin n → ℝ) × (Fin n → ℝ) → ℂ := fun q' =>
    Complex.exp ((-2 * Real.pi * ((∑ k : Fin n, x' k * q'.1 k) + t * paraShift q'.1 q'.2) : ℝ) *
      Complex.I) *
    ∫ q : ℝ × ℝ,
      Complex.exp ((-2 * Real.pi * (x₀ * (q.1 + q.2) + t * (q.1 ^ 2 + q.2 ^ 2)) : ℝ) *
        Complex.I) * paraG i₀ f₀ f₁ q'.1 q'.2 q.1 q.2
  have hinner_ae : ∀ᵐ w' ∂(volume.restrict W'),
      (∫ p : Point (n + 1) × ℝ,
        Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * p.1 j) + t * p.2) : ℝ) * Complex.I) *
          paraJ i₀ c f₀ f₁ p w') =
      ∫ u' : Fin n → ℝ, ΦK (u', w') := by
    filter_upwards [hw'_int_ae] with w' hw'_int
    rw [← hmp_split.symm.integral_comp' (g := fun p =>
      Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * p.1 j) + t * p.2) : ℝ) * Complex.I) *
        paraJ i₀ c f₀ f₁ p w')]
    have hw'_int' : Integrable (fun r : (Fin n → ℝ) × (ℝ × ℝ) =>
        Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * ((splitProd i₀).symm r).1 j) +
          t * ((splitProd i₀).symm r).2) : ℝ) * Complex.I) *
          paraJ i₀ c f₀ f₁ ((splitProd i₀).symm r) w') volume :=
      (hmp_split.symm.integrable_comp_emb (splitProd i₀).symm.measurableEmbedding).mpr hw'_int
    rw [Measure.volume_eq_prod, integral_prod _ hw'_int']
    refine integral_congr_ae (Filter.Eventually.of_forall fun u' => ?_)
    have hstep1 : ∀ q : ℝ × ℝ,
        Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * ((splitProd i₀).symm (u', q)).1 j) +
          t * ((splitProd i₀).symm (u', q)).2) : ℝ) * Complex.I) *
          paraJ i₀ c f₀ f₁ ((splitProd i₀).symm (u', q)) w' =
        Complex.exp ((-2 * Real.pi * ((∑ k : Fin n, x' k * u' k) + t * paraShift u' w') : ℝ) *
          Complex.I) *
        (Complex.exp ((-2 * Real.pi * (x₀ * q.1 + t * (q.2 - paraShift u' w')) : ℝ) * Complex.I) *
          paraK i₀ c f₀ f₁ u' w' q.1 (q.2 - paraShift u' w')) := by
      intro q
      simp only [paraJ, splitProd_symm_apply, removeNth_insCoord, insCoord_apply_same]
      have hsum : ∑ j : Fin (n + 1), x.1 j * insCoord i₀ q.1 u' j =
          x₀ * q.1 + ∑ k : Fin n, x' k * u' k := by
        rw [Fin.sum_univ_succAbove _ i₀]
        simp only [insCoord_apply_same, insCoord_apply_succAbove, x₀, x', Fin.removeNth]
      rw [hsum, ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [hstep1]
    rw [integral_const_mul]
    dsimp only [ΦK]
    congr 1
    let eShift : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
      (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.subRight (paraShift u' w'))
    have hmp_sub : MeasurePreserving (MeasurableEquiv.subRight (paraShift u' w')) volume volume :=
      measurePreserving_sub_right volume (paraShift u' w')
    have hmp_shift : MeasurePreserving eShift volume volume :=
      (MeasurePreserving.id volume).prod hmp_sub
    exact hmp_shift.integral_comp' (g := fun q : ℝ × ℝ =>
      Complex.exp ((-2 * Real.pi * (x₀ * q.1 + t * q.2) : ℝ) * Complex.I) *
        paraK i₀ c f₀ f₁ u' w' q.1 q.2)
  have hprod_res : (volume : Measure (Fin n → ℝ)).prod (volume.restrict W') =
      (volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))).restrict (Set.univ ×ˢ W') := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hΦK_int : Integrable ΦK (volume.prod (volume.restrict W')) := by
    have hΦK_smeas : StronglyMeasurable ΦK := by
      have hphase_c : Continuous (fun q' : (Fin n → ℝ) × (Fin n → ℝ) =>
          Complex.exp ((-2 * Real.pi * ((∑ k : Fin n, x' k * q'.1 k) +
            t * paraShift q'.1 q'.2) : ℝ) * Complex.I)) := by
        have h1 : Continuous (fun q' : (Fin n → ℝ) × (Fin n → ℝ) =>
            (∑ k : Fin n, x' k * q'.1 k) + t * paraShift q'.1 q'.2) :=
          (continuous_finsetSum _ fun k _ => continuous_const.mul ((continuous_apply k).comp continuous_fst)).add
            (continuous_const.mul continuous_paraShift)
        exact Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul h1)).mul continuous_const)
      have hK_phase_meas : Measurable (fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × (ℝ × ℝ) =>
          Complex.exp ((-2 * Real.pi * (x₀ * q.2.1 + t * q.2.2) : ℝ) * Complex.I) *
            paraK i₀ c f₀ f₁ q.1.1 q.1.2 q.2.1 q.2.2) :=
        (by fun_prop : Continuous fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × (ℝ × ℝ) =>
          Complex.exp ((-2 * Real.pi * (x₀ * q.2.1 + t * q.2.2) : ℝ) * Complex.I)).measurable.mul
          (measurable_paraK_all i₀ c hf₀ hf₁)
      exact hphase_c.stronglyMeasurable.mul hK_phase_meas.stronglyMeasurable.integral_prod_right'
    refine ⟨hΦK_smeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hbd : ∀ q' : (Fin n → ℝ) × (Fin n → ℝ),
        ‖ΦK q'‖ₑ ≤ ∫⁻ q : ℝ × ℝ, ‖paraG i₀ f₀ f₁ q'.1 q'.2 q.1 q.2‖ₑ := by
      intro q'
      dsimp only [ΦK]
      rw [enorm_mul, ← ofReal_norm, Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one, one_mul]
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      have hkn : ∀ q : ℝ × ℝ,
          ‖Complex.exp ((-2 * Real.pi * (x₀ * q.1 + t * q.2) : ℝ) * Complex.I) *
            paraK i₀ c f₀ f₁ q'.1 q'.2 q.1 q.2‖ₑ =
          if c ^ 2 / 2 ≤ q.2 - q.1 ^ 2 / 2 then
            ENNReal.ofReal ((4 * Real.sqrt ((q.2 - q.1 ^ 2 / 2) / 2))⁻¹) *
              ‖paraG i₀ f₀ f₁ q'.1 q'.2 (q.1 / 2 + Real.sqrt ((q.2 - q.1 ^ 2 / 2) / 2))
                (q.1 / 2 - Real.sqrt ((q.2 - q.1 ^ 2 / 2) / 2))‖ₑ
          else 0 := by
        intro q
        rw [enorm_mul, ← ofReal_norm, Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one, one_mul]
        dsimp only [paraK]
        split_ifs
        · rw [enorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        · simp
      simp_rw [hkn]
      exact lintegral_parabola_2d_one hc (fun a b => ‖paraG i₀ f₀ f₁ q'.1 q'.2 a b‖ₑ)
        (measurable_paraG_ab i₀ hf₀ hf₁ q'.1 q'.2).enorm
        (fun a b hne => hsupp_ab q'.1 q'.2 a b (by intro hz; exact hne (by simp [hz])))
    refine lt_of_le_of_lt (lintegral_mono hbd) ?_
    have hle_vol : (volume : Measure (Fin n → ℝ)).prod (volume.restrict W') ≤ volume := by
      rw [hprod_res]
      exact Measure.restrict_le_self
    refine lt_of_le_of_lt (lintegral_mono' hle_vol le_rfl) ?_
    rw [paraG_lint1 i₀ hf₀ hf₁]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top hf₀_int.hasFiniteIntegral hf₁_int.hasFiniteIntegral)
  have hΦK_eq_ΦG : ΦK =ᵐ[volume.prod (volume.restrict W')] ΦG := by
    have hres : ∀ᵐ q' ∂(volume.prod (volume.restrict W')),
        Integrable (Function.uncurry (paraG i₀ f₀ f₁ q'.1 q'.2)) volume := by
      rw [hprod_res]
      exact ae_restrict_of_ae hG_int_ae
    filter_upwards [hres] with q' hq'
    dsimp only [ΦK, ΦG]
    congr 1
    exact (integral_parabola_2d hc (paraG i₀ f₀ f₁ q'.1 q'.2)
      (measurable_paraG_ab i₀ hf₀ hf₁ q'.1 q'.2) hq' (hsupp_ab q'.1 q'.2) x₀ t).symm
  have hΦG_res : ∫ q', ΦG q' ∂(volume.prod (volume.restrict W')) = ∫ q', ΦG q' ∂volume := by
    have hUW'_meas : MeasurableSet ((Set.univ : Set (Fin n → ℝ)) ×ˢ W') :=
      MeasurableSet.univ.prod measurableSet_closedBall
    rw [hprod_res, ← integral_indicator hUW'_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q' => ?_)
    by_cases hw' : q'.2 ∈ W'
    · have hmem : q' ∈ Set.univ ×ˢ W' := ⟨trivial, hw'⟩
      rw [Set.indicator_of_mem hmem]
    · have hnmem : q' ∉ Set.univ ×ˢ W' := fun h => hw' h.2
      rw [Set.indicator_of_notMem hnmem]
      symm
      dsimp only [ΦG]
      have hz : ∀ q : ℝ × ℝ, paraG i₀ f₀ f₁ q'.1 q'.2 q.1 q.2 = 0 := fun q => by
        by_contra hne
        exact hw' (hsupp_w' q'.1 q'.2 q.1 q.2 hne)
      simp [hz]
  have hstep_comb :
      (∫ p : Point (n + 1) × ℝ,
        Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * p.1 j) + t * p.2) : ℝ) * Complex.I) *
          paraH i₀ R c f₀ f₁ p) =
      (((2 : ℝ) ^ n)⁻¹ : ℝ) • ∫ q' : (Fin n → ℝ) × (Fin n → ℝ), ΦG q' := by
    rw [hrhs1, integral_congr_ae hinner_ae, ← integral_prod_symm _ hΦK_int,
      integral_congr_ae hΦK_eq_ΦG, hΦG_res]
  have hhalf :
      (((2 : ℝ) ^ n)⁻¹ : ℝ) • ∫ q' : (Fin n → ℝ) × (Fin n → ℝ), ΦG q' =
      ∫ p' : (Fin n → ℝ) × (Fin n → ℝ), ΦG ((halfSumDiff n).symm p') := by
    have h1 := integral_comp_halfSumDiff (fun p' : (Fin n → ℝ) × (Fin n → ℝ) =>
      ΦG ((halfSumDiff n).symm p'))
    simp only [MeasurableEquiv.symm_apply_apply] at h1
    rw [h1, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  rw [hstep_comb, hhalf]
  have hfactor : ∀ p' : (Fin n → ℝ) × (Fin n → ℝ),
      ΦG ((halfSumDiff n).symm p') =
      (∫ a : ℝ,
        Complex.exp ((-2 * Real.pi * ((x₀ * a + ∑ k : Fin n, x' k * p'.1 k) +
          t * (a ^ 2 + ∑ k : Fin n, (p'.1 k) ^ 2)) : ℝ) * Complex.I) *
        f₀ (insCoord i₀ a p'.1)) *
      (∫ b : ℝ,
        Complex.exp ((-2 * Real.pi * ((x₀ * b + ∑ k : Fin n, x' k * p'.2 k) +
          t * (b ^ 2 + ∑ k : Fin n, (p'.2 k) ^ 2)) : ℝ) * Complex.I) *
        f₁ (insCoord i₀ b p'.2)) := by
    intro p'
    simp only [ΦG, halfSumDiff_symm_apply]
    rw [← integral_const_mul, Measure.volume_eq_prod, ← integral_prod_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    have hp1 : (2 : ℝ)⁻¹ • (p'.1 + p'.2 + (p'.1 - p'.2)) = p'.1 := by
      ext k; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hp2 : (2 : ℝ)⁻¹ • (p'.1 + p'.2 - (p'.1 - p'.2)) = p'.2 := by
      ext k; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
    dsimp only [paraG]
    rw [hp1, hp2]
    have hS_eq : paraShift (p'.1 + p'.2) (p'.1 - p'.2) =
        (∑ k : Fin n, (p'.1 k) ^ 2) + ∑ k : Fin n, (p'.2 k) ^ 2 := by
      dsimp only [paraShift]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    have hx_eq : ∑ k : Fin n, x' k * (p'.1 + p'.2) k =
        (∑ k : Fin n, x' k * p'.1 k) + ∑ k : Fin n, x' k * p'.2 k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.add_apply]
      ring
    have hexp_eq :
        Complex.exp ((-2 * Real.pi * ((∑ k : Fin n, x' k * (p'.1 + p'.2) k) +
          t * paraShift (p'.1 + p'.2) (p'.1 - p'.2)) : ℝ) * Complex.I) *
        Complex.exp ((-2 * Real.pi * (x₀ * (q.1 + q.2) + t * (q.1 ^ 2 + q.2 ^ 2)) : ℝ) *
          Complex.I) =
        Complex.exp ((-2 * Real.pi * ((x₀ * q.1 + ∑ k : Fin n, x' k * p'.1 k) +
          t * (q.1 ^ 2 + ∑ k : Fin n, (p'.1 k) ^ 2)) : ℝ) * Complex.I) *
        Complex.exp ((-2 * Real.pi * ((x₀ * q.2 + ∑ k : Fin n, x' k * p'.2 k) +
          t * (q.2 ^ 2 + ∑ k : Fin n, (p'.2 k) ^ 2)) : ℝ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add, hS_eq, hx_eq]
      congr 1
      push_cast
      ring
    calc
      Complex.exp ((-2 * Real.pi * ((∑ k : Fin n, x' k * (p'.1 + p'.2) k) +
          t * paraShift (p'.1 + p'.2) (p'.1 - p'.2)) : ℝ) * Complex.I) *
        (Complex.exp ((-2 * Real.pi * (x₀ * (q.1 + q.2) + t * (q.1 ^ 2 + q.2 ^ 2)) : ℝ) *
          Complex.I) * (f₀ (insCoord i₀ q.1 p'.1) * f₁ (insCoord i₀ q.2 p'.2)))
          = (Complex.exp ((-2 * Real.pi * ((∑ k : Fin n, x' k * (p'.1 + p'.2) k) +
              t * paraShift (p'.1 + p'.2) (p'.1 - p'.2)) : ℝ) * Complex.I) *
            Complex.exp ((-2 * Real.pi * (x₀ * (q.1 + q.2) + t * (q.1 ^ 2 + q.2 ^ 2)) : ℝ) *
              Complex.I)) * (f₀ (insCoord i₀ q.1 p'.1) * f₁ (insCoord i₀ q.2 p'.2)) := by ring
      _ = (Complex.exp ((-2 * Real.pi * ((x₀ * q.1 + ∑ k : Fin n, x' k * p'.1 k) +
              t * (q.1 ^ 2 + ∑ k : Fin n, (p'.1 k) ^ 2)) : ℝ) * Complex.I) *
            f₀ (insCoord i₀ q.1 p'.1)) *
          (Complex.exp ((-2 * Real.pi * ((x₀ * q.2 + ∑ k : Fin n, x' k * p'.2 k) +
              t * (q.2 ^ 2 + ∑ k : Fin n, (p'.2 k) ^ 2)) : ℝ) * Complex.I) *
            f₁ (insCoord i₀ q.2 p'.2)) := by
          rw [hexp_eq]; ring
  simp_rw [hfactor]
  rw [Measure.volume_eq_prod, integral_prod_mul
    (fun ξ' : Fin n → ℝ => ∫ a : ℝ,
      Complex.exp ((-2 * Real.pi * ((x₀ * a + ∑ k : Fin n, x' k * ξ' k) +
        t * (a ^ 2 + ∑ k : Fin n, (ξ' k) ^ 2)) : ℝ) * Complex.I) * f₀ (insCoord i₀ a ξ'))
    (fun η' : Fin n → ℝ => ∫ b : ℝ,
      Complex.exp ((-2 * Real.pi * ((x₀ * b + ∑ k : Fin n, x' k * η' k) +
        t * (b ^ 2 + ∑ k : Fin n, (η' k) ^ 2)) : ℝ) * Complex.I) * f₁ (insCoord i₀ b η'))]
  have hsplit_ext : ∀ (f : Point (n + 1) → ℂ), Integrable f volume →
      (∫ ξ' : Fin n → ℝ, ∫ a : ℝ,
        Complex.exp ((-2 * Real.pi * ((x₀ * a + ∑ k : Fin n, x' k * ξ' k) +
          t * (a ^ 2 + ∑ k : Fin n, (ξ' k) ^ 2)) : ℝ) * Complex.I) *
        f (insCoord i₀ a ξ')) =
      ∫ ξ : Point (n + 1),
        Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * ξ j) + t * (∑ j, (ξ j) ^ 2)) : ℝ) *
          Complex.I) * f ξ := by
    intro f hf
    have hint_f : Integrable (fun ξ : Point (n + 1) =>
        Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * ξ j) + t * (∑ j, (ξ j) ^ 2)) : ℝ) *
          Complex.I) * f ξ) volume := by
      refine hf.norm.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
      · exact ((by fun_prop : Continuous fun ξ : Point (n + 1) =>
          Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * ξ j) + t * (∑ j, (ξ j) ^ 2)) : ℝ) *
            Complex.I)).aestronglyMeasurable).mul hf.aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hmp_ins := (volume_preserving_piFinSuccAbove (fun _ => ℝ) i₀).symm
    rw [← hmp_ins.integral_comp' (g := fun ξ =>
      Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * ξ j) + t * (∑ j, (ξ j) ^ 2)) : ℝ) *
        Complex.I) * f ξ)]
    have hint_ins : Integrable (fun q : ℝ × (Fin n → ℝ) =>
        Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * insCoord i₀ q.1 q.2 j) +
          t * (∑ j, (insCoord i₀ q.1 q.2 j) ^ 2)) : ℝ) * Complex.I) *
        f (insCoord i₀ q.1 q.2)) volume :=
      (hmp_ins.integrable_comp_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i₀).symm.measurableEmbedding).mpr hint_f
    have hsymm : ∀ q : ℝ × (Fin n → ℝ),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i₀).symm q =
          insCoord i₀ q.1 q.2 := fun _ => rfl
    simp_rw [hsymm]
    rw [Measure.volume_eq_prod, integral_prod_symm _ hint_ins]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ' =>
      integral_congr_ae (Filter.Eventually.of_forall fun a => ?_))
    have h1 : ∑ j : Fin (n + 1), x.1 j * insCoord i₀ a ξ' j =
        x₀ * a + ∑ k : Fin n, x' k * ξ' k := by
      rw [Fin.sum_univ_succAbove _ i₀]
      simp only [insCoord_apply_same, insCoord_apply_succAbove, x₀, x', Fin.removeNth]
    have h2 : ∑ j : Fin (n + 1), (insCoord i₀ a ξ' j) ^ 2 =
        a ^ 2 + ∑ k : Fin n, (ξ' k) ^ 2 := by
      rw [Fin.sum_univ_succAbove _ i₀]
      simp only [insCoord_apply_same, insCoord_apply_succAbove]
    dsimp only
    rw [h1, h2]
  rw [hsplit_ext f₀ hf₀_int, hsplit_ext f₁ hf₁_int]

private lemma separated_bilinear_L2 {n : ℕ} (i₀ : Fin (n + 1))
    {A B : Set (Point (n + 1))} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {R c : ℝ} (hR : 0 ≤ R) (hc : 0 < c)
    (hA_bdd : ∀ ξ ∈ A, ‖ξ‖ ≤ R) (hB_bdd : ∀ η ∈ B, ‖η‖ ≤ R)
    (hsep : ∀ ξ ∈ A, ∀ η ∈ B, c ≤ ξ i₀ - η i₀) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ g₀ g₁ : Point (n + 1) → ℂ,
        MemLp g₀ 2 (volume.restrict A) → MemLp g₁ 2 (volume.restrict B) →
        eLpNorm (fun x => extendCap A g₀ x * extendCap B g₁ x) 2 volume ≤
          C * eLpNorm g₀ 2 (volume.restrict A) * eLpNorm g₁ 2 (volume.restrict B) := by
  let W' : Set (Fin n → ℝ) := Metric.closedBall 0 (2 * R)
  have hW'_fin : volume W' < ⊤ := (isCompact_closedBall (0 : Fin n → ℝ) (2 * R)).measure_lt_top
  let Csq : ℝ≥0∞ := ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹ * (2 * c)⁻¹) * volume W'
  have hCsq_lt : Csq < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW'_fin
  refine ⟨Csq ^ (1 / 2 : ℝ), ENNReal.rpow_lt_top_of_nonneg (by norm_num) hCsq_lt.ne, ?_⟩
  intro g₀ g₁ hg₀ hg₁
  have hA_fin : volume A < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (t := Metric.closedBall 0 R) fun ξ hξ => ?_)
      (isCompact_closedBall (0 : Point (n + 1)) R).measure_lt_top
    simpa [Metric.mem_closedBall, dist_zero_right] using hA_bdd ξ hξ
  have hB_fin : volume B < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (t := Metric.closedBall 0 R) fun η hη => ?_)
      (isCompact_closedBall (0 : Point (n + 1)) R).measure_lt_top
    simpa [Metric.mem_closedBall, dist_zero_right] using hB_bdd η hη
  have : IsFiniteMeasure (volume.restrict A) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have : IsFiniteMeasure (volume.restrict B) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  let f₀ : Point (n + 1) → ℂ := A.indicator (hg₀.aestronglyMeasurable.mk g₀)
  let f₁ : Point (n + 1) → ℂ := B.indicator (hg₁.aestronglyMeasurable.mk g₁)
  have hf₀_meas : Measurable f₀ :=
    (hg₀.aestronglyMeasurable.stronglyMeasurable_mk.measurable).indicator hA
  have hf₁_meas : Measurable f₁ :=
    (hg₁.aestronglyMeasurable.stronglyMeasurable_mk.measurable).indicator hB
  have hf₀_eLp : eLpNorm f₀ 2 volume = eLpNorm g₀ 2 (volume.restrict A) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hA]
    exact eLpNorm_congr_ae hg₀.aestronglyMeasurable.ae_eq_mk.symm
  have hf₁_eLp : eLpNorm f₁ 2 volume = eLpNorm g₁ 2 (volume.restrict B) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hB]
    exact eLpNorm_congr_ae hg₁.aestronglyMeasurable.ae_eq_mk.symm
  have hf₀_mem2 : MemLp f₀ 2 volume := ⟨hf₀_meas.aestronglyMeasurable, hf₀_eLp ▸ hg₀.eLpNorm_lt_top⟩
  have hf₁_mem2 : MemLp f₁ 2 volume := ⟨hf₁_meas.aestronglyMeasurable, hf₁_eLp ▸ hg₁.eLpNorm_lt_top⟩
  have hf₀_int : Integrable f₀ volume := by
    have h1 : Integrable (hg₀.aestronglyMeasurable.mk g₀) (volume.restrict A) :=
      (memLp_one_iff_integrable.mp (hg₀.mono_exponent (by norm_num))).congr
        hg₀.aestronglyMeasurable.ae_eq_mk
    exact (integrable_indicator_iff hA).mpr h1
  have hf₁_int : Integrable f₁ volume := by
    have h1 : Integrable (hg₁.aestronglyMeasurable.mk g₁) (volume.restrict B) :=
      (memLp_one_iff_integrable.mp (hg₁.mono_exponent (by norm_num))).congr
        hg₁.aestronglyMeasurable.ae_eq_mk
    exact (integrable_indicator_iff hB).mpr h1
  have hext₀ : ∀ x, extendCap A g₀ x =
      ∫ ξ, Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * ξ j) + x.2 * (∑ j, (ξ j) ^ 2)) : ℝ) *
        Complex.I) * f₀ ξ := by
    intro x
    unfold extendCap
    have hcongr : ∀ᵐ ξ ∂(volume.restrict A),
        g₀ ξ * Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * ξ j) + x.2 * (∑ j, (ξ j) ^ 2)) : ℝ) *
          Complex.I) =
        Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * ξ j) + x.2 * (∑ j, (ξ j) ^ 2)) : ℝ) *
          Complex.I) * (hg₀.aestronglyMeasurable.mk g₀) ξ := by
      filter_upwards [hg₀.aestronglyMeasurable.ae_eq_mk] with ξ hξ
      rw [hξ, mul_comm]
    rw [integral_congr_ae hcongr, ← integral_indicator hA]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    by_cases hξ : ξ ∈ A
    · simp [f₀, Set.indicator_of_mem hξ]
    · simp [f₀, Set.indicator_of_notMem hξ]
  have hext₁ : ∀ x, extendCap B g₁ x =
      ∫ η, Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * η j) + x.2 * (∑ j, (η j) ^ 2)) : ℝ) *
        Complex.I) * f₁ η := by
    intro x
    unfold extendCap
    have hcongr : ∀ᵐ η ∂(volume.restrict B),
        g₁ η * Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * η j) + x.2 * (∑ j, (η j) ^ 2)) : ℝ) *
          Complex.I) =
        Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * η j) + x.2 * (∑ j, (η j) ^ 2)) : ℝ) *
          Complex.I) * (hg₁.aestronglyMeasurable.mk g₁) η := by
      filter_upwards [hg₁.aestronglyMeasurable.ae_eq_mk] with η hη
      rw [hη, mul_comm]
    rw [integral_congr_ae hcongr, ← integral_indicator hB]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    by_cases hη : η ∈ B
    · simp [f₁, Set.indicator_of_mem hη]
    · simp [f₁, Set.indicator_of_notMem hη]
  have hsupp_ab : ∀ u' w' a b, paraG i₀ f₀ f₁ u' w' a b ≠ 0 → c ≤ a - b := by
    intro u' w' a b hne
    have h0 : f₀ (insCoord i₀ a ((2 : ℝ)⁻¹ • (u' + w'))) ≠ 0 := left_ne_zero_of_mul hne
    have h1 : f₁ (insCoord i₀ b ((2 : ℝ)⁻¹ • (u' - w'))) ≠ 0 := right_ne_zero_of_mul hne
    have hmemA : insCoord i₀ a ((2 : ℝ)⁻¹ • (u' + w')) ∈ A := by
      by_contra hn; exact h0 (Set.indicator_of_notMem hn _)
    have hmemB : insCoord i₀ b ((2 : ℝ)⁻¹ • (u' - w')) ∈ B := by
      by_contra hn; exact h1 (Set.indicator_of_notMem hn _)
    have h := hsep _ hmemA _ hmemB
    simpa only [insCoord_apply_same] using h
  have hsupp_w' : ∀ u' w' a b, paraG i₀ f₀ f₁ u' w' a b ≠ 0 → w' ∈ W' := by
    intro u' w' a b hne
    have h0 : f₀ (insCoord i₀ a ((2 : ℝ)⁻¹ • (u' + w'))) ≠ 0 := left_ne_zero_of_mul hne
    have h1 : f₁ (insCoord i₀ b ((2 : ℝ)⁻¹ • (u' - w'))) ≠ 0 := right_ne_zero_of_mul hne
    have hmemA : insCoord i₀ a ((2 : ℝ)⁻¹ • (u' + w')) ∈ A := by
      by_contra hn; exact h0 (Set.indicator_of_notMem hn _)
    have hmemB : insCoord i₀ b ((2 : ℝ)⁻¹ • (u' - w')) ∈ B := by
      by_contra hn; exact h1 (Set.indicator_of_notMem hn _)
    simp only [W', Metric.mem_closedBall, dist_zero_right]
    rw [pi_norm_le_iff_of_nonneg (by linarith)]
    intro k
    have hA_k : ‖insCoord i₀ a ((2 : ℝ)⁻¹ • (u' + w')) (i₀.succAbove k)‖ ≤ R :=
      (norm_le_pi_norm _ _).trans (hA_bdd _ hmemA)
    have hB_k : ‖insCoord i₀ b ((2 : ℝ)⁻¹ • (u' - w')) (i₀.succAbove k)‖ ≤ R :=
      (norm_le_pi_norm _ _).trans (hB_bdd _ hmemB)
    simp only [insCoord_apply_succAbove, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      smul_eq_mul, Real.norm_eq_abs] at hA_k hB_k ⊢
    have hsub : w' k = (2 : ℝ)⁻¹ * (u' k + w' k) - (2 : ℝ)⁻¹ * (u' k - w' k) := by ring
    rw [hsub]
    calc
      |(2 : ℝ)⁻¹ * (u' k + w' k) - (2 : ℝ)⁻¹ * (u' k - w' k)|
          ≤ |(2 : ℝ)⁻¹ * (u' k + w' k)| + |(2 : ℝ)⁻¹ * (u' k - w' k)| := abs_sub _ _
      _ ≤ R + R := add_le_add hA_k hB_k
      _ = 2 * R := by ring
  have hJ_int : Integrable (fun q : (Point (n + 1) × ℝ) × (Fin n → ℝ) => paraJ i₀ c f₀ f₁ q.1 q.2)
      (volume.prod (volume.restrict W')) := by
    refine ⟨(measurable_paraJ i₀ c hf₀_meas hf₁_meas).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    dsimp only [W']
    rw [paraJ_lint1 i₀ hc hf₀_meas hf₁_meas hsupp_ab hsupp_w']
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top hf₀_int.hasFiniteIntegral hf₁_int.hasFiniteIntegral)
  have hH_int : Integrable (paraH i₀ R c f₀ f₁) volume := by
    change Integrable ((((2 : ℝ) ^ n)⁻¹ : ℝ) • fun p => ∫ w' in W', paraJ i₀ c f₀ f₁ p w') volume
    exact hJ_int.integral_prod_left.smul (((2 : ℝ) ^ n)⁻¹ : ℝ)
  have hH_L2_sq := paraH_L2_sq i₀ hc hf₀_meas hf₁_meas hsupp_ab hsupp_w'
  have hH_eLp_le : eLpNorm (paraH i₀ R c f₀ f₁) 2 volume ≤
      Csq ^ (1 / 2 : ℝ) * eLpNorm f₀ 2 volume * eLpNorm f₁ 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    calc
      (∫⁻ p, ‖paraH i₀ R c f₀ f₁ p‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
          ≤ (Csq * ((∫⁻ ξ, ‖f₀ ξ‖ₑ ^ (2 : ℝ)) * (∫⁻ η, ‖f₁ η‖ₑ ^ (2 : ℝ)))) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hH_L2_sq (by norm_num)
      _ = Csq ^ (1 / 2 : ℝ) * ((∫⁻ ξ, ‖f₀ ξ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
            (∫⁻ η, ‖f₁ η‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) := by
            rw [ENNReal.mul_rpow_of_nonneg Csq _ (by norm_num),
              ENNReal.mul_rpow_of_nonneg (∫⁻ ξ, ‖f₀ ξ‖ₑ ^ (2 : ℝ)) _ (by norm_num)]
      _ = Csq ^ (1 / 2 : ℝ) * (∫⁻ ξ, ‖f₀ ξ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
            (∫⁻ η, ‖f₁ η‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by ring
  have hH_mem2 : MemLp (paraH i₀ R c f₀ f₁) 2 volume := by
    refine ⟨hH_int.aestronglyMeasurable, lt_of_le_of_lt hH_eLp_le ?_⟩
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hCsq_lt.ne)
        hf₀_mem2.eLpNorm_lt_top)
      hf₁_mem2.eLpNorm_lt_top
  have hFourier_eq : (fun x : Point (n + 1) × ℝ => extendCap A g₀ x * extendCap B g₁ x) =
      fun x : Point (n + 1) × ℝ =>
        ∫ p : Point (n + 1) × ℝ,
          Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * p.1 j) + x.2 * p.2) : ℝ) * Complex.I) *
            paraH i₀ R c f₀ f₁ p := by
    ext x
    rw [hext₀ x, hext₁ x, ← paraH_fourier_eq i₀ hc hf₀_meas hf₁_meas hf₀_int hf₁_int hsupp_ab hsupp_w' x]
  rw [hFourier_eq, eLpNorm_fourierProd_eq hH_int hH_mem2]
  simpa only [hf₀_eLp, hf₁_eLp] using hH_eLp_le

/-! ### Section 6: Finite disjoint cover for arbitrary compact disjoint caps -/

private lemma continuous_extendCap {d : ℕ} {U : Set (Point d)} (hU : volume U < ⊤)
    {g : Point d → ℂ} (hg : MemLp g 2 (volume.restrict U)) :
    Continuous (extendCap U g) := by
  have : IsFiniteMeasure (volume.restrict U) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hg1 : Integrable g (volume.restrict U) :=
    memLp_one_iff_integrable.mp (hg.mono_exponent (by norm_num))
  refine continuous_of_dominated (bound := fun ξ => ‖g ξ‖) ?_ ?_ hg1.norm ?_
  · intro x
    refine hg1.aestronglyMeasurable.mul ?_
    exact (by fun_prop : Continuous fun ξ : Point d =>
      Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * ξ j) + x.2 * (∑ j, (ξ j) ^ 2)) : ℝ) *
        Complex.I)).aestronglyMeasurable
  · intro x
    refine Filter.Eventually.of_forall fun ξ => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  · refine Filter.Eventually.of_forall fun ξ => ?_
    fun_prop

private lemma exists_disjoint_ball_partition {d : ℕ} {U : Set (Point d)} (hU : IsCompact U)
    {r : ℝ} (hr : 0 < r) :
    ∃ (m : ℕ) (center : Fin m → Point d) (A : Fin m → Set (Point d)),
      (∀ i, MeasurableSet (A i)) ∧
      (∀ i, A i ⊆ U) ∧
      (∀ i, A i ⊆ Metric.ball (center i) r) ∧
      Pairwise (Function.onFun Disjoint A) ∧
      (⋃ i, A i) = U := by
  obtain ⟨t, ht⟩ := hU.elim_finite_subcover (fun a : Point d => Metric.ball a r)
    (fun _ => Metric.isOpen_ball) (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩)
  let e : Fin t.card ≃ {a // a ∈ t} := t.equivFin.symm
  let center : Fin t.card → Point d := fun i => (e i).1
  let A : Fin t.card → Set (Point d) := fun i =>
    (U ∩ Metric.ball (center i) r) \
      ⋃ j : Fin t.card, ⋃ (_ : j < i), Metric.ball (center j) r
  refine ⟨t.card, center, A, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine (hU.measurableSet.inter Metric.isOpen_ball.measurableSet).diff ?_
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      Metric.isOpen_ball.measurableSet
  · intro i x hx
    exact hx.1.1
  · intro i x hx
    exact hx.1.2
  · intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    refine Set.disjoint_left.mpr fun x hxi hxj => ?_
    exact hxj.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hlt, hxi.1.2⟩⟩)
  · ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
      exact hi.1.1
    · intro hxU
      have hcov : ∃ i : Fin t.card, x ∈ Metric.ball (center i) r := by
        have hx' := ht hxU
        simp only [Set.mem_iUnion, exists_prop] at hx'
        obtain ⟨a, hat, hxa⟩ := hx'
        refine ⟨e.symm ⟨a, hat⟩, ?_⟩
        simpa [center] using hxa
      let P : ℕ → Prop := fun k => ∃ hk : k < t.card, x ∈ Metric.ball (center ⟨k, hk⟩) r
      have hP : ∃ k, P k := by
        obtain ⟨i, hi⟩ := hcov
        exact ⟨i.1, i.2, hi⟩
      classical
      let k₀ := Nat.find hP
      obtain ⟨hk₀, hball⟩ := Nat.find_spec hP
      refine Set.mem_iUnion.mpr ⟨⟨k₀, hk₀⟩, ⟨hxU, hball⟩, ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      intro j hjlt hjball
      exact Nat.find_min hP hjlt ⟨j.2, hjball⟩

private lemma compact_bilinear_L2 {n : ℕ} {U₀ U₁ : Set (Point (n + 1))}
    (hU₀ : IsCompact U₀) (hU₁ : IsCompact U₁) (hdisj : Disjoint U₀ U₁) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ g₀ g₁ : Point (n + 1) → ℂ,
        MemLp g₀ 2 (volume.restrict U₀) → MemLp g₁ 2 (volume.restrict U₁) →
        eLpNorm (fun x => extendCap U₀ g₀ x * extendCap U₁ g₁ x) 2 volume ≤
          C * eLpNorm g₀ 2 (volume.restrict U₀) * eLpNorm g₁ 2 (volume.restrict U₁) := by
  by_cases hemp : U₀ = ∅ ∨ U₁ = ∅
  · refine ⟨0, ENNReal.zero_lt_top, fun g₀ g₁ _ _ => ?_⟩
    rcases hemp with rfl | rfl <;> simp [extendCap]
  push Not at hemp
  have hne₀ : U₀.Nonempty := hemp.1
  have hne₁ : U₁.Nonempty := hemp.2
  have hprod_cpt : IsCompact (U₀ ×ˢ U₁) := hU₀.prod hU₁
  have hprod_ne : (U₀ ×ˢ U₁).Nonempty := hne₀.prod hne₁
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
    hprod_cpt.exists_isMinOn hprod_ne (continuous_fst.dist continuous_snd).continuousOn
  let δ : ℝ := dist p₀.1 p₀.2
  have hδ_pos : 0 < δ := by
    have hne : p₀.1 ≠ p₀.2 := fun h => Set.disjoint_left.mp hdisj hp₀_mem.1 (h ▸ hp₀_mem.2)
    exact dist_pos.mpr hne
  have hδ_le : ∀ ξ ∈ U₀, ∀ η ∈ U₁, δ ≤ dist ξ η := fun ξ hξ η hη =>
    hp₀_min (Set.mk_mem_prod hξ hη)
  obtain ⟨R₀, hR₀⟩ := hU₀.isBounded.subset_closedBall 0
  obtain ⟨R₁, hR₁⟩ := hU₁.isBounded.subset_closedBall 0
  let R : ℝ := max 0 (max R₀ R₁)
  have hR_nonneg : 0 ≤ R := le_max_left _ _
  have hU₀_bdd : ∀ ξ ∈ U₀, ‖ξ‖ ≤ R := fun ξ hξ => by
    have h := hR₀ hξ
    simp only [Metric.mem_closedBall, dist_zero_right] at h
    exact h.trans ((le_max_left R₀ R₁).trans (le_max_right 0 _))
  have hU₁_bdd : ∀ η ∈ U₁, ‖η‖ ≤ R := fun η hη => by
    have h := hR₁ hη
    simp only [Metric.mem_closedBall, dist_zero_right] at h
    exact h.trans ((le_max_right R₀ R₁).trans (le_max_right 0 _))
  obtain ⟨m, cA, A, hA_meas, hA_sub, hA_ball, hA_disj, hA_uni⟩ :=
    exists_disjoint_ball_partition hU₀ (by linarith : 0 < δ / 8)
  obtain ⟨l, cB, B, hB_meas, hB_sub, hB_ball, hB_disj, hB_uni⟩ :=
    exists_disjoint_ball_partition hU₁ (by linarith : 0 < δ / 8)
  have hpair : ∀ p : Fin m × Fin l,
      ∃ C : ℝ≥0∞, C < ⊤ ∧
        ∀ g₀ g₁ : Point (n + 1) → ℂ,
          MemLp g₀ 2 (volume.restrict (A p.1)) → MemLp g₁ 2 (volume.restrict (B p.2)) →
          eLpNorm (fun x => extendCap (A p.1) g₀ x * extendCap (B p.2) g₁ x) 2 volume ≤
            C * eLpNorm g₀ 2 (volume.restrict (A p.1)) * eLpNorm g₁ 2 (volume.restrict (B p.2)) := by
    rintro ⟨r, s⟩
    by_cases hne : (A r).Nonempty ∧ (B s).Nonempty
    · obtain ⟨⟨ξ₀, hξ₀⟩, ⟨η₀, hη₀⟩⟩ := hne
      have hdist : δ ≤ ‖ξ₀ - η₀‖ := by
        simpa only [dist_eq_norm] using hδ_le ξ₀ (hA_sub r hξ₀) η₀ (hB_sub s hη₀)
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i : Fin (n + 1) => ‖(ξ₀ - η₀) i‖₊)
      have hnorm_eq : ‖ξ₀ - η₀‖ = |ξ₀ i₀ - η₀ i₀| := by
        rw [Pi.norm_def, hi₀]
        simp [Real.norm_eq_abs]
      rw [hnorm_eq] at hdist
      have hξ_close : ∀ ξ ∈ A r, |ξ i₀ - ξ₀ i₀| < δ / 4 := fun ξ hξ => by
        have hd : dist ξ ξ₀ < δ / 4 := by
          calc
            dist ξ ξ₀ ≤ dist ξ (cA r) + dist (cA r) ξ₀ := dist_triangle _ _ _
            _ = dist ξ (cA r) + dist ξ₀ (cA r) := by rw [dist_comm (cA r) ξ₀]
            _ < δ / 8 + δ / 8 := add_lt_add (hA_ball r hξ) (hA_ball r hξ₀)
            _ = δ / 4 := by ring
        have hcoord : |ξ i₀ - ξ₀ i₀| ≤ dist ξ ξ₀ := by
          simpa only [dist_eq_norm, Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (ξ - ξ₀) i₀
        exact lt_of_le_of_lt hcoord hd
      have hη_close : ∀ η ∈ B s, |η i₀ - η₀ i₀| < δ / 4 := fun η hη => by
        have hd : dist η η₀ < δ / 4 := by
          calc
            dist η η₀ ≤ dist η (cB s) + dist (cB s) η₀ := dist_triangle _ _ _
            _ = dist η (cB s) + dist η₀ (cB s) := by rw [dist_comm (cB s) η₀]
            _ < δ / 8 + δ / 8 := add_lt_add (hB_ball s hη) (hB_ball s hη₀)
            _ = δ / 4 := by ring
        have hcoord : |η i₀ - η₀ i₀| ≤ dist η η₀ := by
          simpa only [dist_eq_norm, Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (η - η₀) i₀
        exact lt_of_le_of_lt hcoord hd
      rcases le_abs.mp hdist with hpos | hneg
      · refine separated_bilinear_L2 i₀ (hA_meas r) (hB_meas s) hR_nonneg (by linarith : 0 < δ / 2)
          (fun ξ hξ => hU₀_bdd ξ (hA_sub r hξ)) (fun η hη => hU₁_bdd η (hB_sub s hη)) ?_
        intro ξ hξ η hη
        have h1 := (abs_lt.mp (hξ_close ξ hξ)).1
        have h2 := (abs_lt.mp (hη_close η hη)).2
        linarith
      · have hsep_rev : ∀ η ∈ B s, ∀ ξ ∈ A r, δ / 2 ≤ η i₀ - ξ i₀ := by
          intro η hη ξ hξ
          have h1 := (abs_lt.mp (hξ_close ξ hξ)).2
          have h2 := (abs_lt.mp (hη_close η hη)).1
          linarith
        obtain ⟨C, hC_lt, hC_bd⟩ := separated_bilinear_L2 i₀ (hB_meas s) (hA_meas r) hR_nonneg
          (by linarith : 0 < δ / 2)
          (fun η hη => hU₁_bdd η (hB_sub s hη)) (fun ξ hξ => hU₀_bdd ξ (hA_sub r hξ)) hsep_rev
        refine ⟨C, hC_lt, fun g₀ g₁ hg₀ hg₁ => ?_⟩
        have hcomm : (fun x => extendCap (A r) g₀ x * extendCap (B s) g₁ x) =
            fun x => extendCap (B s) g₁ x * extendCap (A r) g₀ x := by
          ext x; exact mul_comm _ _
        rw [hcomm]
        have hb := hC_bd g₁ g₀ hg₁ hg₀
        simpa only [mul_assoc, mul_comm (eLpNorm g₁ 2 _)] using hb
    · refine ⟨0, ENNReal.zero_lt_top, fun g₀ g₁ _ _ => ?_⟩
      rw [not_and_or, Set.not_nonempty_iff_eq_empty, Set.not_nonempty_iff_eq_empty] at hne
      rcases hne with h0 | h1
      · simp [h0, extendCap]
      · simp [h1, extendCap]
  choose Cpair hCpair_lt hCpair_bd using hpair
  refine ⟨∑ p : Fin m × Fin l, Cpair p, ENNReal.sum_lt_top.mpr fun p _ => hCpair_lt p, ?_⟩
  intro g₀ g₁ hg₀ hg₁
  have : IsFiniteMeasure (volume.restrict U₀) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hU₀.measure_lt_top⟩
  have : IsFiniteMeasure (volume.restrict U₁) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hU₁.measure_lt_top⟩
  have hsum₀ : ∀ x, extendCap U₀ g₀ x = ∑ r : Fin m, extendCap (A r) g₀ x := by
    intro x
    unfold extendCap
    have hg₀_int : IntegrableOn (fun ξ => g₀ ξ * Complex.exp
        ((-2 * Real.pi * ((∑ j, x.1 j * ξ j) + x.2 * (∑ j, (ξ j) ^ 2)) : ℝ) * Complex.I)) U₀ volume := by
      have hg₀1 : Integrable g₀ (volume.restrict U₀) :=
        memLp_one_iff_integrable.mp (hg₀.mono_exponent (by norm_num))
      refine hg₀1.norm.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
      · exact hg₀1.aestronglyMeasurable.mul (by fun_prop : Continuous fun ξ : Point (n + 1) =>
          Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * ξ j) + x.2 * (∑ j, (ξ j) ^ 2)) : ℝ) *
            Complex.I)).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have huni : U₀ = ⋃ r ∈ (Finset.univ : Finset (Fin m)), A r := by
      simp [← hA_uni]
    rw [huni, integral_biUnion_finset Finset.univ (fun r _ => hA_meas r)
      (fun r _ s _ hrs => hA_disj hrs) (fun r _ => hg₀_int.mono_set (hA_sub r))]
  have hsum₁ : ∀ x, extendCap U₁ g₁ x = ∑ s : Fin l, extendCap (B s) g₁ x := by
    intro x
    unfold extendCap
    have hg₁_int : IntegrableOn (fun η => g₁ η * Complex.exp
        ((-2 * Real.pi * ((∑ j, x.1 j * η j) + x.2 * (∑ j, (η j) ^ 2)) : ℝ) * Complex.I)) U₁ volume := by
      have hg₁1 : Integrable g₁ (volume.restrict U₁) :=
        memLp_one_iff_integrable.mp (hg₁.mono_exponent (by norm_num))
      refine hg₁1.norm.mono' ?_ (Filter.Eventually.of_forall fun η => ?_)
      · exact hg₁1.aestronglyMeasurable.mul (by fun_prop : Continuous fun η : Point (n + 1) =>
          Complex.exp ((-2 * Real.pi * ((∑ j, x.1 j * η j) + x.2 * (∑ j, (η j) ^ 2)) : ℝ) *
            Complex.I)).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have huni : U₁ = ⋃ s ∈ (Finset.univ : Finset (Fin l)), B s := by
      simp [← hB_uni]
    rw [huni, integral_biUnion_finset Finset.univ (fun s _ => hB_meas s)
      (fun r _ s _ hrs => hB_disj hrs) (fun s _ => hg₁_int.mono_set (hB_sub s))]
  have hprod_sum : (fun x => extendCap U₀ g₀ x * extendCap U₁ g₁ x) =
      ∑ p : Fin m × Fin l, fun x => extendCap (A p.1) g₀ x * extendCap (B p.2) g₁ x := by
    ext x
    simp only [hsum₀ x, hsum₁ x, Finset.sum_apply, Finset.sum_mul_sum]
    rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [hprod_sum]
  have hterm_meas : ∀ p ∈ (Finset.univ : Finset (Fin m × Fin l)),
      AEStronglyMeasurable (fun x => extendCap (A p.1) g₀ x * extendCap (B p.2) g₁ x) volume := by
    intro p _
    have hA_fin : volume (A p.1) < ⊤ :=
      lt_of_le_of_lt (measure_mono (hA_sub p.1)) hU₀.measure_lt_top
    have hB_fin : volume (B p.2) < ⊤ :=
      lt_of_le_of_lt (measure_mono (hB_sub p.2)) hU₁.measure_lt_top
    have h0 := continuous_extendCap hA_fin (hg₀.mono_measure (Measure.restrict_mono (hA_sub p.1) le_rfl))
    have h1 := continuous_extendCap hB_fin (hg₁.mono_measure (Measure.restrict_mono (hB_sub p.2) le_rfl))
    exact (h0.mul h1).aestronglyMeasurable
  calc
    eLpNorm (∑ p : Fin m × Fin l, fun x => extendCap (A p.1) g₀ x * extendCap (B p.2) g₁ x) 2 volume
        ≤ ∑ p : Fin m × Fin l,
            eLpNorm (fun x => extendCap (A p.1) g₀ x * extendCap (B p.2) g₁ x) 2 volume :=
          eLpNorm_sum_le hterm_meas (by norm_num)
    _ ≤ ∑ p : Fin m × Fin l,
          Cpair p * eLpNorm g₀ 2 (volume.restrict (A p.1)) *
            eLpNorm g₁ 2 (volume.restrict (B p.2)) :=
        Finset.sum_le_sum fun p _ =>
          hCpair_bd p g₀ g₁
            (hg₀.mono_measure (Measure.restrict_mono (hA_sub p.1) le_rfl))
            (hg₁.mono_measure (Measure.restrict_mono (hB_sub p.2) le_rfl))
    _ ≤ ∑ p : Fin m × Fin l,
          Cpair p * eLpNorm g₀ 2 (volume.restrict U₀) * eLpNorm g₁ 2 (volume.restrict U₁) := by
        refine Finset.sum_le_sum fun p _ => ?_
        gcongr
        · exact hA_sub p.1
        · exact hB_sub p.2
    _ = (∑ p : Fin m × Fin l, Cpair p) *
          eLpNorm g₀ 2 (volume.restrict U₀) * eLpNorm g₁ 2 (volume.restrict U₁) := by
        simp only [Finset.sum_mul]

/-! ### Section 7: `L²`–`L^∞` interpolation and the multilinear theorem `H1` -/

private lemma enorm_extendCap_le_p {d : ℕ} {U : Set (Point d)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : Point d → ℂ} (hg : MemLp g p (volume.restrict U)) (x : Point d × ℝ) :
    ‖extendCap U g x‖ₑ ≤
      (volume U) ^ (1 - 1 / p.toReal) * eLpNorm g p (volume.restrict U) := by
  have h1 : ‖extendCap U g x‖ₑ ≤ ∫⁻ ξ in U, ‖g ξ‖ₑ := by
    unfold extendCap
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    refine lintegral_congr fun ξ => ?_
    have hexp : ‖Complex.exp
        ((-2 * Real.pi * ((∑ j, x.1 j * ξ j) + x.2 * (∑ j, (ξ j) ^ 2)) : ℝ) * Complex.I)‖ₑ = 1 := by
      rw [← ofReal_norm, Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one]
    rw [enorm_mul, hexp, mul_one]
  have h3 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hg.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm, Measure.restrict_apply_univ, ENNReal.toReal_one, div_one] at h3
  exact h1.trans (h3.trans (le_of_eq (mul_comm _ _)))

private lemma eLpNorm_le_of_L2_Ltop {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℂ} {r K₂ Kinf : ℝ≥0∞} (hr2 : 2 ≤ r) (hrtop : r ≠ ⊤) (hKinf : Kinf ≠ ⊤)
    (h2 : eLpNorm F 2 μ ≤ K₂) (hinf : ∀ x, ‖F x‖ₑ ≤ Kinf) :
    eLpNorm F r μ ≤ Kinf ^ (1 - 2 / r.toReal) * K₂ ^ (2 / r.toReal) := by
  have hr0 : r ≠ 0 := by
    intro h0; subst h0; norm_num at hr2
  have ht2 : (2 : ℝ) ≤ r.toReal := by
    have h := ENNReal.toReal_mono hrtop hr2
    simpa using h
  have ht0 : 0 < r.toReal := by linarith
  have ht_sub : 0 ≤ r.toReal - 2 := by linarith
  have hpt : ∀ x, ‖F x‖ₑ ^ r.toReal ≤ Kinf ^ (r.toReal - 2) * ‖F x‖ₑ ^ (2 : ℝ) := by
    intro x
    have hsplit : ‖F x‖ₑ ^ r.toReal = ‖F x‖ₑ ^ (r.toReal - 2) * ‖F x‖ₑ ^ (2 : ℝ) := by
      rw [← ENNReal.rpow_add_of_nonneg (r.toReal - 2) 2 ht_sub (by norm_num)]
      congr 1; ring
    rw [hsplit]
    have hle : ‖F x‖ₑ ^ (r.toReal - 2) ≤ Kinf ^ (r.toReal - 2) :=
      ENNReal.rpow_le_rpow (hinf x) ht_sub
    gcongr
  have hK_ne_top : Kinf ^ (r.toReal - 2) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg ht_sub hKinf).ne
  have hlint : ∫⁻ x, ‖F x‖ₑ ^ r.toReal ∂μ ≤ Kinf ^ (r.toReal - 2) * ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂μ := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ hK_ne_top]
  have h2_eq : ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂μ = eLpNorm F 2 μ ^ (2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_mul]
    norm_num
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hrtop]
  calc
    (∫⁻ x, ‖F x‖ₑ ^ r.toReal ∂μ) ^ (1 / r.toReal)
        ≤ (Kinf ^ (r.toReal - 2) * ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / r.toReal) :=
          ENNReal.rpow_le_rpow hlint (by positivity)
    _ = (Kinf ^ (r.toReal - 2)) ^ (1 / r.toReal) *
          (eLpNorm F 2 μ ^ (2 : ℝ)) ^ (1 / r.toReal) := by
          rw [h2_eq, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    _ = Kinf ^ (1 - 2 / r.toReal) * eLpNorm F 2 μ ^ (2 / r.toReal) := by
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          congr 2
          · field_simp [ht0.ne']
          · field_simp [ht0.ne']
    _ ≤ Kinf ^ (1 - 2 / r.toReal) * K₂ ^ (2 / r.toReal) := by gcongr

private lemma transversal_disjoint_zero_one {d k : ℕ} (hk : 2 ≤ k)
    {U : Fin k → Set (Point d)} (hT : Transversal U) (hne : ∀ j, (U j).Nonempty) :
    Disjoint (U ⟨0, by omega⟩) (U ⟨1, by omega⟩) := by
  let j₀ : Fin k := ⟨0, by omega⟩
  let j₁ : Fin k := ⟨1, by omega⟩
  have hjne : j₀ ≠ j₁ := by
    intro h; exact absurd (congrArg Fin.val h) (by norm_num)
  refine Set.disjoint_left.mpr fun ξ₀ h0 h1 => ?_
  choose η hη using hne
  let ξ : Fin k → Point d := fun i => if i = j₀ ∨ i = j₁ then ξ₀ else η i
  have hξ_mem : ∀ i, ξ i ∈ U i := fun i => by
    dsimp only [ξ]
    split_ifs with h
    · rcases h with rfl | rfl
      · exact h0
      · exact h1
    · exact hη i
  have hlin := hT ξ hξ_mem
  have heq : ((fun m => -2 * ξ j₀ m, (1 : ℝ)) : Point d × ℝ) =
      (fun m => -2 * ξ j₁ m, (1 : ℝ)) := by
    simp [ξ]
  exact hjne (hlin.injective heq)

private theorem solution_aux : OMA.R_arxiv_2110_12482_R1.H1 := by
  intro d k hk hkd U hU hT p q hp2 hq2k hqtop
  by_cases hemp : ∃ j : Fin k, U j = ∅
  · obtain ⟨j₀, hj₀⟩ := hemp
    refine ⟨0, ENNReal.zero_lt_top, fun g _ => ?_⟩
    have hzero : (fun x => ∏ j : Fin k, extendCap (U j) (g j) x) = 0 := by
      ext x
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀, extendCap])
    simp [hzero]
  push Not at hemp
  have hne : ∀ j, (U j).Nonempty := hemp
  have hd_pos : 1 ≤ d := by omega
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  let j₀ : Fin k := ⟨0, by omega⟩
  let j₁ : Fin k := ⟨1, by omega⟩
  have hjne : j₀ ≠ j₁ := by
    intro h; exact absurd (congrArg Fin.val h) (by norm_num)
  have hdisj : Disjoint (U j₀) (U j₁) := transversal_disjoint_zero_one hk hT hne
  obtain ⟨C₂, hC₂_lt, hC₂_bd⟩ := compact_bilinear_L2 (hU j₀) (hU j₁) hdisj
  have hp1 : (1 : ℝ≥0∞) ≤ p := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp2
  have hexp1_nn : 0 ≤ 1 - 1 / p.toReal := by
    by_cases hptop : p = ⊤
    · subst hptop; norm_num
    · have hp1' : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp1
      have : 1 / p.toReal ≤ 1 := (div_le_one (by linarith)).mpr hp1'
      linarith
  have hexp2_nn : 0 ≤ 1 / 2 - 1 / p.toReal := by
    by_cases hptop : p = ⊤
    · subst hptop; norm_num
    · have hp2' : (2 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp2
      have : 1 / p.toReal ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2'
      linarith
  let A : Fin k → ℝ≥0∞ := fun j => (volume (U j)) ^ (1 - 1 / p.toReal)
  let B : Fin k → ℝ≥0∞ := fun j => (volume (U j)) ^ (1 / 2 - 1 / p.toReal)
  have hA_lt : ∀ j, A j < ⊤ := fun j =>
    ENNReal.rpow_lt_top_of_nonneg hexp1_nn (hU j).measure_lt_top.ne
  have hB_lt : ∀ j, B j < ⊤ := fun j =>
    ENNReal.rpow_lt_top_of_nonneg hexp2_nn (hU j).measure_lt_top.ne
  let S : Finset (Fin k) := (Finset.univ.erase j₀).erase j₁
  let C_2tot : ℝ≥0∞ := C₂ * B j₀ * B j₁ * ∏ j ∈ S, A j
  let C_inftot : ℝ≥0∞ := ∏ j : Fin k, A j
  have hC_2tot_lt : C_2tot < ⊤ :=
    ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC₂_lt (hB_lt j₀)) (hB_lt j₁))
      (ENNReal.prod_lt_top fun j _ => hA_lt j)
  have hC_inftot_lt : C_inftot < ⊤ := ENNReal.prod_lt_top fun j _ => hA_lt j
  let r : ℝ≥0∞ := q / (k : ℝ≥0∞)
  have hk_ne_zero : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hk_ne_top : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
  have hr2 : 2 ≤ r := by
    dsimp only [r]
    rw [ENNReal.le_div_iff_mul_le (Or.inl hk_ne_zero) (Or.inl hk_ne_top)]
    exact hq2k
  have hrtop : r ≠ ⊤ := ENNReal.div_ne_top hqtop hk_ne_zero
  have ht2 : (2 : ℝ) ≤ r.toReal := by
    have h := ENNReal.toReal_mono hrtop hr2
    simpa using h
  have ht0 : 0 < r.toReal := by linarith
  have hα_nn : 0 ≤ 1 - 2 / r.toReal := by
    have : 2 / r.toReal ≤ 1 := (div_le_one ht0).mpr ht2
    linarith
  have hβ_nn : 0 ≤ 2 / r.toReal := by positivity
  let C : ℝ≥0∞ := C_inftot ^ (1 - 2 / r.toReal) * C_2tot ^ (2 / r.toReal)
  refine ⟨C, ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hα_nn hC_inftot_lt.ne)
    (ENNReal.rpow_lt_top_of_nonneg hβ_nn hC_2tot_lt.ne), ?_⟩
  intro g hg
  let M : ℝ≥0∞ := ∏ j : Fin k, eLpNorm (g j) p (volume.restrict (U j))
  have hS_split : ∀ (φ : Fin k → ℝ≥0∞),
      (∏ j : Fin k, φ j) = φ j₀ * φ j₁ * ∏ j ∈ S, φ j := by
    intro φ
    have h1 : j₁ ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase Finset.univ φ (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase (Finset.univ.erase j₀) φ h1, mul_assoc]
  have hS_split_C : ∀ (φ : Fin k → ℂ),
      (∏ j : Fin k, φ j) = (φ j₀ * φ j₁) * ∏ j ∈ S, φ j := by
    intro φ
    have h1 : j₁ ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase Finset.univ φ (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase (Finset.univ.erase j₀) φ h1, mul_assoc]
  have hinf_bd : ∀ x, ‖∏ j : Fin k, extendCap (U j) (g j) x‖ₑ ≤ C_inftot * M := by
    intro x
    calc
      ‖∏ j : Fin k, extendCap (U j) (g j) x‖ₑ
          = ENNReal.ofReal ‖∏ j : Fin k, extendCap (U j) (g j) x‖ := (ofReal_norm _).symm
      _ = ENNReal.ofReal (∏ j : Fin k, ‖extendCap (U j) (g j) x‖) := by rw [norm_prod]
      _ = ∏ j : Fin k, ‖extendCap (U j) (g j) x‖ₑ := by
            rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => norm_nonneg _)]
            simp_rw [ofReal_norm]
      _ ≤ ∏ j : Fin k, (A j * eLpNorm (g j) p (volume.restrict (U j))) :=
            Finset.prod_le_prod' fun j _ => enorm_extendCap_le_p hp1 (hg j) x
      _ = C_inftot * M := Finset.prod_mul_distrib
  have h2_bd : eLpNorm (fun x => ∏ j : Fin k, extendCap (U j) (g j) x) 2 volume ≤ C_2tot * M := by
    have : IsFiniteMeasure (volume.restrict (U j₀)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (hU j₀).measure_lt_top⟩
    have : IsFiniteMeasure (volume.restrict (U j₁)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (hU j₁).measure_lt_top⟩
    let M_S : ℝ≥0∞ := (∏ j ∈ S, A j) * ∏ j ∈ S, eLpNorm (g j) p (volume.restrict (U j))
    have hpt_S : ∀ x, ‖∏ j : Fin k, extendCap (U j) (g j) x‖ₑ ≤
        M_S * ‖extendCap (U j₀) (g j₀) x * extendCap (U j₁) (g j₁) x‖ₑ := by
      intro x
      rw [hS_split_C (fun j => extendCap (U j) (g j) x), enorm_mul, mul_comm]
      have htail : ‖∏ j ∈ S, extendCap (U j) (g j) x‖ₑ ≤ M_S := by
        calc
          ‖∏ j ∈ S, extendCap (U j) (g j) x‖ₑ
              = ENNReal.ofReal ‖∏ j ∈ S, extendCap (U j) (g j) x‖ := (ofReal_norm _).symm
          _ = ENNReal.ofReal (∏ j ∈ S, ‖extendCap (U j) (g j) x‖) := by rw [norm_prod]
          _ = ∏ j ∈ S, ‖extendCap (U j) (g j) x‖ₑ := by
                rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => norm_nonneg _)]
                simp_rw [ofReal_norm]
          _ ≤ ∏ j ∈ S, (A j * eLpNorm (g j) p (volume.restrict (U j))) :=
                Finset.prod_le_prod' fun j _ => enorm_extendCap_le_p hp1 (hg j) x
          _ = M_S := Finset.prod_mul_distrib
      gcongr
    have hMS_lt : M_S < ⊤ :=
      ENNReal.mul_lt_top (ENNReal.prod_lt_top fun j _ => hA_lt j)
        (ENNReal.prod_lt_top fun j _ => (hg j).eLpNorm_lt_top)
    have hmono_L2 : eLpNorm (fun x => ∏ j : Fin k, extendCap (U j) (g j) x) 2 volume ≤
        M_S * eLpNorm (fun x => extendCap (U j₀) (g j₀) x * extendCap (U j₁) (g j₁) x) 2 volume := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      calc
        (∫⁻ x, ‖∏ j : Fin k, extendCap (U j) (g j) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
            ≤ (∫⁻ x, (M_S * ‖extendCap (U j₀) (g j₀) x * extendCap (U j₁) (g j₁) x‖ₑ) ^ (2 : ℝ)) ^
                (1 / 2 : ℝ) :=
              ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt_S x) (by norm_num))
                (by norm_num)
        _ = (M_S ^ (2 : ℝ) *
              ∫⁻ x, ‖extendCap (U j₀) (g j₀) x * extendCap (U j₁) (g j₁) x‖ₑ ^ (2 : ℝ)) ^
                (1 / 2 : ℝ) := by
              congr 1
              simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
              rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hMS_lt.ne).ne]
        _ = M_S * (∫⁻ x, ‖extendCap (U j₀) (g j₀) x * extendCap (U j₁) (g j₁) x‖ₑ ^ (2 : ℝ)) ^
              (1 / 2 : ℝ) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
              norm_num
    have h2_j₀ : eLpNorm (g j₀) 2 (volume.restrict (U j₀)) ≤
        B j₀ * eLpNorm (g j₀) p (volume.restrict (U j₀)) := by
      have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp2 (hg j₀).aestronglyMeasurable
      rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat] at h
      exact h.trans (le_of_eq (mul_comm _ _))
    have h2_j₁ : eLpNorm (g j₁) 2 (volume.restrict (U j₁)) ≤
        B j₁ * eLpNorm (g j₁) p (volume.restrict (U j₁)) := by
      have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp2 (hg j₁).aestronglyMeasurable
      rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat] at h
      exact h.trans (le_of_eq (mul_comm _ _))
    have hg₀2 : MemLp (g j₀) 2 (volume.restrict (U j₀)) := (hg j₀).mono_exponent hp2
    have hg₁2 : MemLp (g j₁) 2 (volume.restrict (U j₁)) := (hg j₁).mono_exponent hp2
    have hbil := hC₂_bd (g j₀) (g j₁) hg₀2 hg₁2
    calc
      eLpNorm (fun x => ∏ j : Fin k, extendCap (U j) (g j) x) 2 volume
          ≤ M_S * eLpNorm (fun x => extendCap (U j₀) (g j₀) x * extendCap (U j₁) (g j₁) x) 2 volume :=
            hmono_L2
      _ ≤ M_S * (C₂ * eLpNorm (g j₀) 2 (volume.restrict (U j₀)) *
            eLpNorm (g j₁) 2 (volume.restrict (U j₁))) := by gcongr
      _ ≤ M_S * (C₂ * (B j₀ * eLpNorm (g j₀) p (volume.restrict (U j₀))) *
            (B j₁ * eLpNorm (g j₁) p (volume.restrict (U j₁)))) := by gcongr
      _ = C_2tot * M := by
            dsimp only [C_2tot, M_S, M]
            rw [hS_split (fun j => eLpNorm (g j) p (volume.restrict (U j)))]
            ring
  have hM_lt : M < ⊤ := ENNReal.prod_lt_top fun j _ => (hg j).eLpNorm_lt_top
  have hinterp := eLpNorm_le_of_L2_Ltop hr2 hrtop
    (ENNReal.mul_lt_top hC_inftot_lt hM_lt).ne h2_bd hinf_bd
  calc
    eLpNorm (fun x => ∏ j : Fin k, extendCap (U j) (g j) x) r volume
        ≤ (C_inftot * M) ^ (1 - 2 / r.toReal) * (C_2tot * M) ^ (2 / r.toReal) := hinterp
    _ = (C_inftot ^ (1 - 2 / r.toReal) * M ^ (1 - 2 / r.toReal)) *
          (C_2tot ^ (2 / r.toReal) * M ^ (2 / r.toReal)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hα_nn, ENNReal.mul_rpow_of_nonneg _ _ hβ_nn]
    _ = C * (M ^ (1 - 2 / r.toReal) * M ^ (2 / r.toReal)) := by
          dsimp only [C]; ring
    _ = C * M := by
          rw [← ENNReal.rpow_add_of_nonneg (1 - 2 / r.toReal) (2 / r.toReal) hα_nn hβ_nn]
          have h1 : (1 - 2 / r.toReal) + 2 / r.toReal = 1 := by ring
          rw [h1, ENNReal.rpow_one]

end OMA.P_arxiv_2110_12482_R1_H1

theorem OMA.solution : OMA.R_arxiv_2110_12482_R1.H1 :=
  OMA.P_arxiv_2110_12482_R1_H1.solution_aux

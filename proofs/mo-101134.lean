import OMAStatements.S_mo_101134

namespace OMA.Aux
open MeasureTheory
open scoped ContDiff

universe u v


theorem norm_iteratedFDeriv_conv_le
    {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    [FiniteDimensional ℝ G] {μ : Measure G} [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    [IsLocallyFiniteMeasure μ]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : G → E) (hf : LocallyIntegrable f μ) :
    ∀ (k : ℕ) {E' F : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (L : E →L[ℝ] E' →L[ℝ] F) (g : G → E'), HasCompactSupport g → ContDiff ℝ ∞ g → ∀ x,
      ‖iteratedFDeriv ℝ k (convolution f g L μ) x‖ ≤
        ‖L‖ * ∫ t, ‖f t‖ * ‖iteratedFDeriv ℝ k g (x - t)‖ ∂μ := by
  intro k
  induction k with
  | zero =>
    intro E' F _ _ _ _ _ L g hcg hg x
    simp only [norm_iteratedFDeriv_zero]
    have hint : Integrable (fun t => ‖f t‖ * ‖g (x - t)‖) μ := by
      have hfn : LocallyIntegrable (fun t => ‖f t‖) μ :=
        locallyIntegrableOn_univ.mp (locallyIntegrableOn_univ.mpr hf).norm
      have hgc : Continuous (fun t => ‖g (x - t)‖) := by fun_prop
      have hgs : HasCompactSupport (fun t => ‖g (x - t)‖) := by
        have : HasCompactSupport (fun t => g (x - t)) := by
          have := hcg.comp_homeomorph ((Homeomorph.neg G).trans (Homeomorph.addLeft x))
          simpa [Function.comp_def, sub_eq_add_neg] using this
        exact this.norm
      simpa [smul_eq_mul] using hfn.integrable_smul_right_of_hasCompactSupport hgc hgs
    rw [convolution_def, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hint.const_mul _) (Filter.Eventually.of_forall fun t => ?_)
    calc ‖L (f t) (g (x - t))‖ ≤ ‖L (f t)‖ * ‖g (x - t)‖ := (L (f t)).le_opNorm _
      _ ≤ ‖L‖ * ‖f t‖ * ‖g (x - t)‖ := by gcongr; exact L.le_opNorm _
      _ = _ := by ring
  | succ k ih =>
    intro E' F _ _ _ _ _ L g hcg hg x
    have hd : fderiv ℝ (convolution f g L μ) = convolution f (fderiv ℝ g) (L.precompR G) μ := by
      funext y
      exact (hcg.hasFDerivAt_convolution_right L hf (hg.of_le (by simp)) y).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hd]
    refine (ih (L.precompR G) (fderiv ℝ g) (hcg.fderiv (𝕜 := ℝ))
      (hg.fderiv_right (m := ∞) le_rfl) x).trans ?_
    simp_rw [norm_iteratedFDeriv_fderiv]
    gcongr
    · exact L.norm_precompR_le G

open OMA.S_mo_101134 in
theorem rescale_iteratedFDeriv_le {n : ℕ} (φ : E n → ℝ) (hφ : ContDiff ℝ ∞ φ) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (k : ℕ) (z : E n) :
    ‖iteratedFDeriv ℝ k (rescale φ ℓ) z‖ ≤
      (ℓ ^ n)⁻¹ * (ℓ⁻¹) ^ k * ‖iteratedFDeriv ℝ k φ (ℓ⁻¹ • z)‖ := by
  set A : E n →L[ℝ] E n := ℓ⁻¹ • ContinuousLinearMap.id ℝ (E n)
  have hres : rescale φ ℓ = fun x => (ℓ ^ n)⁻¹ • (φ ∘ A) x := by
    funext x; simp [rescale, A, smul_eq_mul]
  have hcomp : ContDiff ℝ ∞ (φ ∘ A) := hφ.comp A.contDiff
  rw [hres, iteratedFDeriv_const_smul_apply' (hcomp.contDiffAt.of_le (by exact_mod_cast le_top)),
    A.iteratedFDeriv_comp_right hφ z (by exact_mod_cast le_top), norm_smul]
  have hA : ‖A‖ ≤ ℓ⁻¹ := by
    simp only [A]
    calc ‖ℓ⁻¹ • ContinuousLinearMap.id ℝ (E n)‖ ≤ ‖ℓ⁻¹‖ * ‖ContinuousLinearMap.id ℝ (E n)‖ :=
          (norm_smul _ _).le
      _ ≤ ‖ℓ⁻¹‖ * 1 := by gcongr; exact ContinuousLinearMap.norm_id_le
      _ = ℓ⁻¹ := by rw [mul_one, Real.norm_of_nonneg (inv_nonneg.2 hℓ.le)]
  have hAz : A z = ℓ⁻¹ • z := by simp [A]
  rw [hAz, Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg hℓ.le _)), mul_assoc]
  gcongr
  calc ‖(iteratedFDeriv ℝ k φ (ℓ⁻¹ • z)).compContinuousLinearMap fun _ => A‖
      ≤ ‖iteratedFDeriv ℝ k φ (ℓ⁻¹ • z)‖ * ∏ _i : Fin k, ‖A‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ k φ (ℓ⁻¹ • z)‖ * ∏ _i : Fin k, ℓ⁻¹ := by
        gcongr with i
    _ = _ := by simp [mul_comm]


open OMA.S_mo_101134 in
theorem rescale_hasCompactSupport {n : ℕ} (φ : E n → ℝ) (hφ : IsStandardMollifier φ) {ℓ : ℝ}
    (hℓ : 0 < ℓ) : HasCompactSupport (rescale φ ℓ) := by
  have hc : HasCompactSupport φ :=
    (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport φ) hφ.2.2.2.1
  exact (hc.comp_smul (inv_ne_zero hℓ.ne')).mul_left


open OMA.S_mo_101134 in
theorem rescale_contDiff {n : ℕ} (φ : E n → ℝ) (hφ : ContDiff ℝ ∞ φ) (ℓ : ℝ) :
    ContDiff ℝ ∞ (rescale φ ℓ) := by
  unfold rescale
  exact contDiff_const.mul (hφ.comp (contDiff_const_smul _))

open OMA.S_mo_101134 Metric in
theorem conv_local_bound {n : ℕ} (φ : E n → ℝ) (hφ : IsStandardMollifier φ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ : ℝ, 0 < ℓ → ∀ h : E n → ℝ, LocallyIntegrable h volume →
      ∀ (y : E n) (ε : ℝ), (∀ t ∈ closedBall y ℓ, |h t| ≤ ε) →
      ‖iteratedFDeriv ℝ k (convolution h (rescale φ ℓ) (ContinuousLinearMap.lsmul ℝ ℝ) volume) y‖
        ≤ C * ε * (ℓ⁻¹) ^ k := by
  have hc : HasCompactSupport φ :=
    (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport φ) hφ.2.2.2.1
  obtain ⟨S, hS⟩ := (hφ.1.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).bounded_above_of_compact_support
    (hc.iteratedFDeriv (𝕜 := ℝ) k)
  set S' := max S 0
  set V := (volume (closedBall (0 : E n) 1)).toReal
  refine ⟨S' * V, by positivity, ?_⟩
  intro ℓ hℓ h hh y ε hε
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε y (mem_closedBall_self hℓ.le))
  have hA := norm_iteratedFDeriv_conv_le (μ := volume) h hh k (ContinuousLinearMap.lsmul ℝ ℝ)
    (rescale φ ℓ) (rescale_hasCompactSupport φ hφ hℓ) (rescale_contDiff φ hφ.1 ℓ) y
  refine hA.trans ?_
  set B : ℝ := ε * ((ℓ ^ n)⁻¹ * (ℓ⁻¹) ^ k * S')
  have hbound : ∀ t, ‖h t‖ * ‖iteratedFDeriv ℝ k (rescale φ ℓ) (y - t)‖ ≤
      (closedBall y ℓ).indicator (fun _ => B) t := by
    intro t
    by_cases ht : t ∈ closedBall y ℓ
    · rw [Set.indicator_of_mem ht]
      refine mul_le_mul (by simpa [Real.norm_eq_abs] using hε t ht) ?_ (norm_nonneg _) hε0
      refine (rescale_iteratedFDeriv_le φ hφ.1 hℓ k _).trans ?_
      gcongr
      exact (hS _).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem ht]
      have hz : iteratedFDeriv ℝ k φ (ℓ⁻¹ • (y - t)) = 0 := by
        by_contra hne
        have h1 := support_iteratedFDeriv_subset (𝕜 := ℝ) (f := φ) k hne
        have h2 := hφ.2.2.2.1 h1
        rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hℓ.le)] at h2
        apply ht
        rw [mem_closedBall, dist_comm, dist_eq_norm]
        have := (inv_mul_le_iff₀ hℓ).1 h2
        linarith
      have := rescale_iteratedFDeriv_le φ hφ.1 hℓ k (y - t)
      rw [hz, norm_zero, mul_zero] at this
      have h0 : ‖iteratedFDeriv ℝ k (rescale φ ℓ) (y - t)‖ = 0 :=
        le_antisymm this (norm_nonneg _)
      rw [h0, mul_zero]
  have hB0 : 0 ≤ B := by positivity
  have hint : Integrable ((closedBall y ℓ).indicator (fun _ => B)) volume :=
    (integrableOn_const (measure_closedBall_lt_top).ne).integrable_indicator measurableSet_closedBall
  calc ‖ContinuousLinearMap.lsmul ℝ ℝ‖ * ∫ t, ‖h t‖ * ‖iteratedFDeriv ℝ k (rescale φ ℓ) (y - t)‖
      ≤ 1 * ∫ t, (closedBall y ℓ).indicator (fun _ => B) t := by
        refine mul_le_mul ContinuousLinearMap.opNorm_lsmul_le ?_
          (integral_nonneg fun t => by positivity) zero_le_one
        exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => by positivity) hint
            (Filter.Eventually.of_forall hbound)
    _ = (volume (closedBall y ℓ)).toReal * B := by
        rw [one_mul, integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, measureReal_def]
    _ = ℓ ^ n * V * B := by
        rw [Measure.addHaar_closedBall' volume y hℓ.le, ENNReal.toReal_mul, finrank_euclideanSpace_fin,
          ENNReal.toReal_ofReal (by positivity)]
    _ = S' * V * ε * (ℓ⁻¹) ^ k := by
        simp only [B]
        field_simp


theorem taylor2_bound {G V : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (g : G → V) (hg : ContDiff ℝ 2 g) (M : ℝ)
    (hM : ∀ y, ‖iteratedFDeriv ℝ 2 g y‖ ≤ M) (x v : G) :
    ‖g (x + v) - g x - fderiv ℝ g x v‖ ≤ M * ‖v‖ ^ 2 := by
  have hd1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hdd : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hlip : ∀ y, ‖fderiv ℝ g y - fderiv ℝ g x‖ ≤ M * ‖y - x‖ := by
    intro y
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ) (fun z _ => hdd z)
      (fun z _ => ?_) convex_univ trivial trivial
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    exact hM z
  set D := fderiv ℝ g x
  let h : G → V := fun y => g y - D y
  have hh : ∀ y, HasFDerivAt h (fderiv ℝ g y - D) y := fun y =>
    (hd1 y).hasFDerivAt.sub D.hasFDerivAt
  have key : ‖h (x + v) - h x‖ ≤ (M * ‖v‖) * ‖(x + v) - x‖ := by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (s := segment ℝ x (x + v))
      (fun z _ => (hh z).differentiableAt) (fun z hz => ?_) (convex_segment _ _)
      (left_mem_segment _ _ _) (right_mem_segment _ _ _)
    rw [(hh z).fderiv]
    refine (hlip z).trans ?_
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
    gcongr
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := (segment_eq_image' ℝ x (x + v)) ▸ hz
    simp only [add_sub_cancel_left, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
    exact mul_le_of_le_one_left (norm_nonneg _) ht1
  have : h (x + v) - h x = g (x + v) - g x - D v := by
    simp only [h, map_add]; abel
  rw [this, add_sub_cancel_left] at key
  calc _ ≤ M * ‖v‖ * ‖v‖ := key
    _ = _ := by ring

open OMA.S_mo_101134 Metric in
theorem rescale_props {n : ℕ} (φ : E n → ℝ) (hφ : IsStandardMollifier φ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∀ t, 0 ≤ rescale φ ℓ t) ∧ (∀ t, rescale φ ℓ (-t) = rescale φ ℓ t) ∧
    (∫ t, rescale φ ℓ t = 1) ∧ (∀ t, ℓ < ‖t‖ → rescale φ ℓ t = 0) := by
  refine ⟨fun t => ?_, fun t => ?_, ?_, fun t ht => ?_⟩
  · unfold rescale; have := hφ.2.1 (ℓ⁻¹ • t); positivity
  · unfold rescale; rw [smul_neg, hφ.2.2.1]
  · unfold rescale
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume φ hℓ.le,
      finrank_euclideanSpace_fin, hφ.2.2.2.2, smul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (pow_ne_zero _ hℓ.ne')
  · unfold rescale
    have : φ (ℓ⁻¹ • t) = 0 := by
      by_contra hne
      have h2 := hφ.2.2.2.1 (subset_tsupport _ hne)
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hℓ.le)] at h2
      have := (inv_mul_le_iff₀ hℓ).1 h2
      linarith
    rw [this, mul_zero]


theorem lsmul_precompR_eq {G V : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).precompR G =
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (G →L[ℝ] V) →L[ℝ] (G →L[ℝ] V)) := by
  ext a φ
  simp [ContinuousLinearMap.precompR]

open OMA.S_mo_101134 Metric in
theorem moll_sub_bound {n : ℕ} (φ : E n → ℝ) (hφ : IsStandardMollifier φ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ (k : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (g : E n → V), HasCompactSupport g → ContDiff ℝ ∞ g → ∀ M : ℝ,
      (∀ y, ‖iteratedFDeriv ℝ (k + 2) g y‖ ≤ M) → ∀ x,
      ‖iteratedFDeriv ℝ k (fun y => convolution (rescale φ ℓ) g
          (ContinuousLinearMap.lsmul ℝ ℝ) volume y - g y) x‖ ≤ M * ℓ ^ 2 := by
  obtain ⟨hpos, heven, hint1, hsupp⟩ := rescale_props φ hφ hℓ
  have hκc : Continuous (rescale φ ℓ) := (rescale_contDiff φ hφ.1 ℓ).continuous
  have hκs : HasCompactSupport (rescale φ ℓ) := rescale_hasCompactSupport φ hφ hℓ
  have hκi : Integrable (rescale φ ℓ) volume := hκc.integrable_of_hasCompactSupport hκs
  intro k
  induction k with
  | zero =>
    intro V _ _ _ g hcg hg M hM x
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
    simp only [norm_iteratedFDeriv_zero]
    set κ := rescale φ ℓ
    set D := fderiv ℝ g x
    have hgc : Continuous g := hg.continuous
    obtain ⟨Bg, hBg⟩ := hgc.bounded_above_of_compact_support hcg
    have hI1 : Integrable (fun t => κ t • g (x - t)) volume := by
      have : Continuous (fun t => κ t • g (x - t)) := by fun_prop
      refine this.integrable_of_hasCompactSupport ?_
      exact hκs.smul_right
    have hI2 : Integrable (fun t => κ t • g x) volume := hκi.smul_const _
    have hI3 : Integrable (fun t => κ t • t) volume := by
      have : Continuous (fun t : E n => κ t • t) := by fun_prop
      exact this.integrable_of_hasCompactSupport hκs.smul_right
    have hI3' : Integrable (fun t => κ t • D t) volume := by
      have : Continuous (fun t : E n => κ t • D t) := by fun_prop
      exact this.integrable_of_hasCompactSupport hκs.smul_right
    have hodd : ∫ t, κ t • t = 0 := by
      have h1 : ∫ t, κ t • t = ∫ t, κ (-t) • (-t) :=
        (integral_neg_eq_self (fun t => κ t • t) volume).symm
      simp only [heven, smul_neg, integral_neg] at h1
      have : (2:ℝ) • ∫ t, κ t • t = 0 := by rw [two_smul]; nth_rewrite 2 [h1]; simp
      simpa using this
    have hD0 : ∫ t, κ t • D t = 0 := by
      have : (fun t => κ t • D t) = fun t => D (κ t • t) := by funext t; simp
      rw [this, D.integral_comp_comm hI3, hodd, map_zero]
    have hgx : ∫ t, κ t • g x = g x := by rw [integral_smul_const, hint1, one_smul]
    have hrepr : convolution κ g (ContinuousLinearMap.lsmul ℝ ℝ) volume x - g x =
        ∫ t, κ t • (g (x + -t) - g x - D (-t)) := by
      rw [convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply]
      have e1 : (fun t => κ t • (g (x + -t) - g x - D (-t))) =
          fun t => (κ t • g (x - t) - κ t • g x) + κ t • D t := by
        funext t; simp [sub_eq_add_neg, smul_add, smul_neg]
      have hadd := integral_add (hI1.sub hI2) hI3'
      simp only [Pi.sub_apply] at hadd
      rw [e1, hadd, integral_sub hI1 hI2, hD0, hgx, add_zero]
    rw [hrepr]
    have hbound : ∀ t, ‖κ t • (g (x + -t) - g x - D (-t))‖ ≤ κ t * (M * ℓ ^ 2) := by
      intro t
      rw [norm_smul, Real.norm_of_nonneg (hpos t)]
      by_cases ht : ‖t‖ ≤ ℓ
      · gcongr
        · exact hpos t
        refine (taylor2_bound g (hg.of_le (WithTop.coe_le_coe.mpr le_top)) M hM x (-t)).trans ?_
        rw [norm_neg]; gcongr
      · rw [hsupp t (lt_of_not_ge ht)]; simp
    refine (norm_integral_le_of_norm_le (hκi.mul_const _) (Filter.Eventually.of_forall hbound)).trans ?_
    rw [integral_mul_const, hint1, one_mul]
  | succ k ih =>
    intro V _ _ _ g hcg hg M hM x
    have hd : fderiv ℝ (fun y => convolution (rescale φ ℓ) g (ContinuousLinearMap.lsmul ℝ ℝ) volume y - g y)
        = fun y => convolution (rescale φ ℓ) (fderiv ℝ g) (ContinuousLinearMap.lsmul ℝ ℝ) volume y
            - fderiv ℝ g y := by
      funext y
      have h1 := hcg.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
        hκi.locallyIntegrable (hg.of_le (by exact_mod_cast le_top)) y
      rw [lsmul_precompR_eq] at h1
      exact (h1.sub ((hg.differentiable (by simp)) y).hasFDerivAt).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hd]
    exact ih (E n →L[ℝ] V) (fderiv ℝ g) (hcg.fderiv (𝕜 := ℝ)) (hg.fderiv_right (m := ∞) le_rfl) M
      (fun y => by rw [norm_iteratedFDeriv_fderiv]; exact hM y) x


theorem contDiff_of_zero_outside {G V : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : G → V} {U K : Set G} (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (h0 : ∀ x ∉ K, f x = 0) :
    ContDiff ℝ ∞ f := by
  refine contDiff_of_contDiffOn_union_of_isOpen hf ?_ ?_ hU hK.isOpen_compl
  · exact (contDiffOn_const (c := (0 : V))).congr fun x hx => h0 x hx
  · ext x; by_cases hx : x ∈ K
    · simp [hx, hKU hx]
    · simp [hx]

open OMA.S_mo_101134 Manifold in
theorem inChart_contDiff {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (w : M → ℝ)
    (hw : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ w e.source) (hwc : IsCompact (tsupport w))
    (hws : tsupport w ⊆ e.source) :
    ContDiff ℝ ∞ (inChart e w) ∧ (∀ x ∉ e '' tsupport w, inChart e w x = 0) ∧
      IsCompact (e '' tsupport w) ∧ e '' tsupport w ⊆ e.target := by
  have hKc : IsCompact (e '' tsupport w) := hwc.image_of_continuousOn (e.continuousOn.mono hws)
  have hKt : e '' tsupport w ⊆ e.target := by
    rintro _ ⟨q, hq, rfl⟩; exact e.map_source (hws hq)
  have h0 : ∀ x ∉ e '' tsupport w, inChart e w x = 0 := by
    intro x hx
    unfold inChart
    by_cases hxt : x ∈ e.target
    · rw [Set.indicator_of_mem hxt]
      by_contra hne
      exact hx ⟨e.symm x, subset_tsupport _ hne, e.right_inv hxt⟩
    · rw [Set.indicator_of_notMem hxt]
  refine ⟨?_, h0, hKc, hKt⟩
  refine contDiff_of_zero_outside e.open_target hKc.isClosed hKt ?_ h0
  have hcomp : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (w ∘ e.symm) e.target :=
    hw.comp (contMDiffOn_symm_of_mem_maximalAtlas he) (fun x hx => e.map_target hx)
  rw [contMDiffOn_iff_contDiffOn] at hcomp
  refine hcomp.congr fun x hx => ?_
  simp [inChart, Set.indicator_of_mem hx]


open OMA.S_mo_101134 Manifold in
theorem ofChart_contMDiff {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (v : E n → ℝ) (hv : ContDiff ℝ ∞ v)
    (S : Set (E n)) (hS : IsCompact S) (hSt : S ⊆ e.target) (hv0 : ∀ y ∉ S, v y = 0) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (ofChart e v) ∧ (∀ q ∉ e.symm '' S, ofChart e v q = 0) ∧
      IsCompact (e.symm '' S) ∧ e.symm '' S ⊆ e.source := by
  have hKc : IsCompact (e.symm '' S) := hS.image_of_continuousOn (e.continuousOn_symm.mono hSt)
  have hKs : e.symm '' S ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩; exact e.map_target (hSt hy)
  have h0 : ∀ q ∉ e.symm '' S, ofChart e v q = 0 := by
    intro q hq
    unfold ofChart
    by_cases hqs : q ∈ e.source
    · rw [Set.indicator_of_mem hqs]
      by_contra hne
      by_cases hy : e q ∈ S
      · exact hq ⟨e q, hy, e.left_inv hqs⟩
      · exact hne (hv0 _ hy)
    · rw [Set.indicator_of_notMem hqs]
  refine ⟨fun q => ?_, h0, hKc, hKs⟩
  by_cases hq : q ∈ e.source
  · have hon : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (v ∘ e) e.source :=
      (contMDiff_iff_contDiff.mpr hv).comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he)
    have hon' : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (ofChart e v) e.source :=
      hon.congr fun x hx => by simp [ofChart, Set.indicator_of_mem hx]
    exact hon'.contMDiffAt (e.open_source.mem_nhds hq)
  · have hq' : q ∉ e.symm '' S := fun h => hq (hKs h)
    have hev : ofChart e v =ᶠ[nhds q] fun _ => (0:ℝ) := by
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hq'] with x hx using h0 x hx
    exact contMDiffAt_const.congr_of_eventuallyEq hev

open OMA.S_mo_101134 Manifold in
theorem chart_comp_bound {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold (𝓡 n) ∞ M] (ei ej : OpenPartialHomeomorph M (E n))
    (hi : ei ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (hj : ej ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (Q : Set (E n)) (hQ : IsCompact Q) (hQO : Q ⊆ ei.target ∩ ei.symm ⁻¹' ej.source) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : E n → ℝ, ContDiff ℝ ∞ v → ∀ x0 ∈ Q, ∀ m ≤ r, ∀ B : ℝ,
      (∀ m' ≤ m, ‖iteratedFDeriv ℝ m' v (ej (ei.symm x0))‖ ≤ B) →
      ‖iteratedFDerivWithin ℝ m (fun x => v (ej (ei.symm x))) (ei.target ∩ ei.symm ⁻¹' ej.source) x0‖
        ≤ C * B := by
  set O := ei.target ∩ ei.symm ⁻¹' ej.source
  have hO : IsOpen O := ei.isOpen_inter_preimage_symm ej.open_source
  have hτ : ContDiffOn ℝ ∞ (fun x => ej (ei.symm x)) O := by
    have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (ej ∘ ei.symm) O :=
      (contMDiffOn_of_mem_maximalAtlas hj).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hi).mono Set.inter_subset_left)
        (fun x hx => hx.2)
    exact contMDiffOn_iff_contDiffOn.mp h1
  have hbd : ∀ i : ℕ, ∃ D : ℝ, ∀ x ∈ Q, ‖iteratedFDerivWithin ℝ i (fun x => ej (ei.symm x)) O x‖ ≤ D :=
    fun i => hQ.exists_bound_of_continuousOn ((hτ.continuousOn_iteratedFDerivWithin
      (by exact_mod_cast le_top) hO.uniqueDiffOn).mono hQO)
  choose D hD using hbd
  set D' : ℝ := 1 + ∑ i ∈ Finset.range (r + 1), max (D i) 0
  have hD'1 : 1 ≤ D' := by
    have : 0 ≤ ∑ i ∈ Finset.range (r + 1), max (D i) 0 :=
      Finset.sum_nonneg fun i _ => le_max_right _ _
    linarith
  refine ⟨r.factorial * D' ^ r, by positivity, ?_⟩
  intro v hv x0 hx0 m hm B hB
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  have key := norm_iteratedFDerivWithin_comp_le (g := v) (f := fun x => ej (ei.symm x))
    (s := O) (t := Set.univ) (x := x0) (N := ∞) (n := m) hv.contDiffOn hτ
    (by exact_mod_cast le_top) uniqueDiffOn_univ hO.uniqueDiffOn (Set.mapsTo_univ _ _) (hQO hx0)
    (C := B) (D := D')
    (fun i hi => by rw [iteratedFDerivWithin_univ]; exact hB i hi)
    (fun i hi1 hi2 => by
      refine (hD i x0 hx0).trans ?_
      calc D i ≤ max (D i) 0 := le_max_left _ _
        _ ≤ ∑ j ∈ Finset.range (r + 1), max (D j) 0 :=
            Finset.single_le_sum (f := fun j => max (D j) 0) (fun j _ => le_max_right _ _)
              (Finset.mem_range.2 (by omega))
        _ ≤ D' := by linarith
        _ ≤ D' ^ i := le_self_pow₀ hD'1 (by omega))
  refine (le_of_eq_of_le rfl key).trans ?_
  calc (m.factorial : ℝ) * B * D' ^ m ≤ r.factorial * B * D' ^ r := by
        gcongr
    _ = _ := by ring


section Good
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Scaled derivative bounds at a point, within an open set. -/
def Good (s : Set G) (x0 : G) (r : ℕ) (ℓ : ℝ) (u : G → ℝ) (C α : ℝ) : Prop :=
  ∀ m ≤ r, ‖iteratedFDerivWithin ℝ m u s x0‖ ≤ C * ℓ ^ (α - m)

variable {s : Set G} {x0 : G} {r : ℕ} {ℓ : ℝ}

theorem Good.nonneg {u : G → ℝ} {C α : ℝ} (h : Good s x0 r ℓ u C α) (hℓ : 0 < ℓ) : 0 ≤ C := by
  have := h 0 (Nat.zero_le _)
  have hp : 0 < ℓ ^ (α - ((0:ℕ):ℝ)) := Real.rpow_pos_of_pos hℓ _
  by_contra hneg
  push Not at hneg
  have : C * ℓ ^ (α - ((0:ℕ):ℝ)) < 0 := mul_neg_of_neg_of_pos hneg hp
  linarith [norm_nonneg (iteratedFDerivWithin ℝ 0 u s x0)]

theorem Good.mono {u : G → ℝ} {C C' α α' : ℝ} (h : Good s x0 r ℓ u C α) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hC : C ≤ C') (hα : α' ≤ α) : Good s x0 r ℓ u C' α' := by
  intro m hm
  refine (h m hm).trans ?_
  have hC0 : 0 ≤ C := h.nonneg hℓ
  have hp : ℓ ^ (α - m) ≤ ℓ ^ (α' - m) :=
    Real.rpow_le_rpow_of_exponent_ge hℓ hℓ1 (by linarith)
  calc C * ℓ ^ (α - m) ≤ C * ℓ ^ (α' - m) := mul_le_mul_of_nonneg_left hp hC0
    _ ≤ C' * ℓ ^ (α' - m) := mul_le_mul_of_nonneg_right hC (Real.rpow_pos_of_pos hℓ _).le

theorem Good.mul {u v : G → ℝ} {Cu Cv α β : ℝ} (hs : IsOpen s) (hx : x0 ∈ s)
    (hu' : ContDiffOn ℝ ∞ u s) (hv' : ContDiffOn ℝ ∞ v s) (hℓ : 0 < ℓ)
    (hu : Good s x0 r ℓ u Cu α) (hv : Good s x0 r ℓ v Cv β) :
    Good s x0 r ℓ (fun x => u x * v x) (2 ^ r * Cu * Cv) (α + β) := by
  intro m hm
  have hCu := hu.nonneg hℓ
  have hCv := hv.nonneg hℓ
  refine (norm_iteratedFDerivWithin_mul_le hu' hv' hs.uniqueDiffOn hx
    (by exact_mod_cast le_top)).trans ?_
  calc ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i u s x0‖ *
        ‖iteratedFDerivWithin ℝ (m - i) v s x0‖
      ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (Cu * ℓ ^ (α - i)) *
          (Cv * ℓ ^ (β - ((m - i : ℕ) : ℝ))) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        gcongr
        · exact hu i (hi'.trans hm)
        · exact hv (m - i) ((Nat.sub_le _ _).trans hm)
    _ = ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (Cu * Cv * ℓ ^ (α + β - m)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Nat.cast_sub hi']
        have : ℓ ^ (α - i) * ℓ ^ (β - ((m:ℝ) - i)) = ℓ ^ (α + β - m) := by
          rw [← Real.rpow_add hℓ]; ring_nf
        rw [← this]; ring
    _ = 2 ^ m * (Cu * Cv * ℓ ^ (α + β - m)) := by
        rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose m
    _ ≤ 2 ^ r * Cu * Cv * ℓ ^ (α + β - m) := by
        rw [← mul_assoc, ← mul_assoc]
        gcongr
        exact one_le_two

theorem Good.add {u v : G → ℝ} {Cu Cv α : ℝ} (hs : IsOpen s) (hx : x0 ∈ s)
    (hu' : ContDiffOn ℝ ∞ u s) (hv' : ContDiffOn ℝ ∞ v s)
    (hu : Good s x0 r ℓ u Cu α) (hv : Good s x0 r ℓ v Cv α) :
    Good s x0 r ℓ (fun x => u x + v x) (Cu + Cv) α := by
  intro m hm
  have := iteratedFDerivWithin_add_apply (i := m)
    (hu'.contDiffWithinAt hx |>.of_le (by exact_mod_cast le_top))
    (hv'.contDiffWithinAt hx |>.of_le (by exact_mod_cast le_top)) hs.uniqueDiffOn hx
  rw [show (fun x => u x + v x) = u + v from rfl, this]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]; exact add_le_add (hu m hm) (hv m hm)

theorem Good.sub {u v : G → ℝ} {Cu Cv α : ℝ} (hs : IsOpen s) (hx : x0 ∈ s)
    (hu' : ContDiffOn ℝ ∞ u s) (hv' : ContDiffOn ℝ ∞ v s)
    (hu : Good s x0 r ℓ u Cu α) (hv : Good s x0 r ℓ v Cv α) :
    Good s x0 r ℓ (fun x => u x - v x) (Cu + Cv) α := by
  intro m hm
  have := iteratedFDerivWithin_sub_apply (i := m)
    (hu'.contDiffWithinAt hx |>.of_le (by exact_mod_cast le_top))
    (hv'.contDiffWithinAt hx |>.of_le (by exact_mod_cast le_top)) hs.uniqueDiffOn hx
  rw [show (fun x => u x - v x) = u - v from rfl, this]
  refine (norm_sub_le _ _).trans ?_
  rw [add_mul]; exact add_le_add (hu m hm) (hv m hm)

theorem Good.const_mul {u : G → ℝ} {C α : ℝ} (c : ℝ) (hs : IsOpen s) (hx : x0 ∈ s)
    (hu' : ContDiffOn ℝ ∞ u s) (hu : Good s x0 r ℓ u C α) :
    Good s x0 r ℓ (fun x => c * u x) (|c| * C) α := by
  intro m hm
  have := iteratedFDerivWithin_const_smul_apply (i := m) (a := c)
    (hu'.contDiffWithinAt hx |>.of_le (by exact_mod_cast le_top)) hs.uniqueDiffOn hx
  rw [show (fun x => c * u x) = c • u from rfl, this, norm_smul, Real.norm_eq_abs, mul_assoc]
  gcongr
  exact hu m hm

theorem Good.one (hℓ : 0 < ℓ) :
    Good s x0 r ℓ (fun _ => (1:ℝ)) 1 0 := by
  intro m hm
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  · rw [iteratedFDerivWithin_const_of_ne hm0.ne' (1:ℝ) s]
    simp only [Pi.zero_apply, norm_zero, one_mul]
    exact (Real.rpow_pos_of_pos hℓ _).le

end Good


open OMA.S_mo_101134 in
theorem holder_data {n : ℕ} {a : NNReal} (ha : 0 < a) (h : E n → ℝ) (H : ENNReal)
    (hH : holderNorm a h ≤ H) (hHt : H ≠ ⊤) :
    (∀ x, |h x| ≤ H.toReal) ∧ (∀ x y, |h x - h y| ≤ H.toReal * dist x y ^ (a:ℝ)) ∧
      Continuous h := by
  have h1 : (⨆ x, ‖h x‖ₑ) ≤ H := le_trans le_self_add hH
  have h2 : eHolderNorm a h ≤ H := le_trans le_add_self hH
  have hmem : MemHolder a h := eHolderNorm_lt_top.mp (lt_of_le_of_lt h2 hHt.lt_top)
  have hw := hmem.holderWith
  have hC : (nnHolderNorm a h : ℝ) ≤ H.toReal := by
    have := hmem.coe_nnHolderNorm_eq_eHolderNorm ▸ h2
    exact (ENNReal.toReal_le_toReal ENNReal.coe_ne_top hHt).2 this |>.trans_eq' (by simp)
  refine ⟨fun x => ?_, fun x y => ?_, hw.continuous ha⟩
  · have : ‖h x‖ₑ ≤ H := le_trans (le_iSup (fun x => ‖h x‖ₑ) x) h1
    have h3 := (ENNReal.toReal_le_toReal enorm_ne_top hHt).2 this
    simpa [Real.norm_eq_abs] using h3
  · have := hw.dist_le x y
    rw [Real.dist_eq] at this
    refine this.trans ?_
    gcongr

open OMA.S_mo_101134 Manifold Metric in
theorem holder_transfer {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] (ej em : OpenPartialHomeomorph M (E n))
    (hj : ej ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (hm : em ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (Kψ : Set M) (hKψ : IsCompact Kψ) (hKψs : Kψ ⊆ em.source)
    (W : Set (E n)) (hW : IsCompact W) (hWt : W ⊆ ej.target) (a : NNReal) :
    ∃ ρ > 0, ∃ L ≥ 0, ∀ (h : E n → ℝ) (H : ℝ), 0 ≤ H →
      (∀ x y, |h x - h y| ≤ H * dist x y ^ (a:ℝ)) → ∀ w : M → ℝ, (∀ q ∉ Kψ, w q = 0) →
      (∀ q ∈ em.source, w q = h (em q)) → ∀ y ∈ W, ∀ y' ∈ W, dist y y' ≤ ρ →
      |w (ej.symm y) - w (ej.symm y')| ≤ H * L * dist y y' ^ (a:ℝ) := by
  set O := ej.target ∩ ej.symm ⁻¹' em.source
  have hO : IsOpen O := ej.isOpen_inter_preimage_symm em.open_source
  have hτ : ContDiffOn ℝ ∞ (fun x => em (ej.symm x)) O := by
    have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (em ∘ ej.symm) O :=
      (contMDiffOn_of_mem_maximalAtlas hm).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hj).mono Set.inter_subset_left)
        (fun x hx => hx.2)
    exact contMDiffOn_iff_contDiffOn.mp h1
  set S := W ∩ ej.symm ⁻¹' Kψ
  have hS : IsCompact S := hW.of_isClosed_subset
    ((ej.continuousOn_symm.mono hWt).preimage_isClosed_of_isClosed hW.isClosed hKψ.isClosed)
    Set.inter_subset_left
  have hSO : S ⊆ O := fun y hy => ⟨hWt hy.1, hKψs hy.2⟩
  obtain ⟨ρ, hρ, hρO⟩ := hS.exists_cthickening_subset_open hO hSO
  obtain ⟨L0, hL0⟩ := (hS.cthickening (r := ρ)).exists_bound_of_continuousOn
    ((hτ.continuousOn_fderiv_of_isOpen hO (by exact_mod_cast le_top)).mono hρO)
  set L1 := max L0 0
  refine ⟨ρ, hρ, L1 ^ (a:ℝ), Real.rpow_nonneg (le_max_right _ _) _, ?_⟩
  intro h H hH hh w hw0 hwh
  -- main case: the first point lies in S
  have main : ∀ y ∈ W, ∀ y' ∈ W, dist y y' ≤ ρ → ej.symm y ∈ Kψ →
      |w (ej.symm y) - w (ej.symm y')| ≤ H * L1 ^ (a:ℝ) * dist y y' ^ (a:ℝ) := by
    intro y hy y' hy' hd hyK
    have hyS : y ∈ S := ⟨hy, hyK⟩
    have hball : closedBall y ρ ⊆ O := (closedBall_subset_cthickening hyS ρ).trans hρO
    have hy'b : y' ∈ closedBall y ρ := by rw [mem_closedBall, dist_comm]; exact hd
    have hlip : ‖em (ej.symm y') - em (ej.symm y)‖ ≤ L1 * ‖y' - y‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (s := closedBall y ρ)
        (fun z hz => (hτ.differentiableOn (by simp) z (hball hz)).differentiableAt
          (hO.mem_nhds (hball hz)))
        (fun z hz => (hL0 z ((closedBall_subset_cthickening hyS ρ) hz)).trans (le_max_left _ _))
        (convex_closedBall _ _) (mem_closedBall_self hρ.le) hy'b
    rw [hwh _ (hball (mem_closedBall_self hρ.le)).2, hwh _ (hball hy'b).2]
    refine (hh _ _).trans ?_
    have hlip' : dist (em (ej.symm y)) (em (ej.symm y')) ≤ L1 * dist y y' := by
      rw [dist_eq_norm, norm_sub_rev, dist_eq_norm, norm_sub_rev y]; exact hlip
    calc H * dist (em (ej.symm y)) (em (ej.symm y')) ^ (a:ℝ)
        ≤ H * (L1 * dist y y') ^ (a:ℝ) := by gcongr
      _ = H * L1 ^ (a:ℝ) * dist y y' ^ (a:ℝ) := by
          rw [Real.mul_rpow (le_max_right _ _) dist_nonneg]; ring
  intro y hy y' hy' hd
  by_cases hyK : ej.symm y ∈ Kψ
  · exact main y hy y' hy' hd hyK
  by_cases hy'K : ej.symm y' ∈ Kψ
  · rw [abs_sub_comm, dist_comm]
    exact main y' hy' y hy (by rwa [dist_comm]) hy'K
  rw [hw0 _ hyK, hw0 _ hy'K, sub_zero, abs_zero]
  have : 0 ≤ L1 ^ (a:ℝ) := Real.rpow_nonneg (le_max_right _ _) _
  positivity

section Good2
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {s : Set G} {x0 : G} {r : ℕ} {ℓ : ℝ}

theorem Good.zero {α : ℝ} : Good s x0 r ℓ (fun _ => (0:ℝ)) 0 α := by
  intro m hm; rw [iteratedFDerivWithin_fun_zero]; simp

theorem Good.sum {ι : Type*} (S : Finset ι) {u : ι → G → ℝ} {C : ι → ℝ} {α : ℝ} (hs : IsOpen s)
    (hx : x0 ∈ s) (hu' : ∀ i ∈ S, ContDiffOn ℝ ∞ (u i) s)
    (hu : ∀ i ∈ S, Good s x0 r ℓ (u i) (C i) α) :
    Good s x0 r ℓ (fun x => ∑ i ∈ S, u i x) (∑ i ∈ S, C i) α := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Good.zero (s := s) (x0 := x0) (r := r) (ℓ := ℓ) (α := α))
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact Good.add hs hx (hu' j (by simp))
      (ContDiffOn.sum fun i hi => hu' i (by simp [hi])) (hu j (by simp))
      (ih (fun i hi => hu' i (by simp [hi])) (fun i hi => hu i (by simp [hi])))

end Good2

open OMA.S_mo_101134 Manifold Metric in
theorem term_bound {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] (em ei : OpenPartialHomeomorph M (E n))
    (hm : em ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (hi : ei ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (K : Set (E n)) (hK : IsCompact K) (hKt : K ⊆ em.target)
    (W : Set (E n)) (hW : IsCompact W) (hWt : W ⊆ ei.target) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : E n → ℝ, ContDiff ℝ ∞ v → (∀ y ∉ W, v y = 0) →
      ∀ x0 ∈ K, ∀ k ≤ r, ∀ B : ℝ, 0 ≤ B →
      (em.symm x0 ∈ ei.source → ∀ k' ≤ k, ‖iteratedFDeriv ℝ k' v (ei (em.symm x0))‖ ≤ B) →
      ‖iteratedFDerivWithin ℝ k (fun x => ofChart ei v (em.symm x)) em.target x0‖ ≤ C * B := by
  set Q := K ∩ em.symm ⁻¹' (ei.symm '' W)
  have hWc : IsCompact (ei.symm '' W) := hW.image_of_continuousOn (ei.continuousOn_symm.mono hWt)
  have hWs : ei.symm '' W ⊆ ei.source := by rintro _ ⟨y, hy, rfl⟩; exact ei.map_target (hWt hy)
  have hQ : IsCompact Q := hK.of_isClosed_subset
    ((em.continuousOn_symm.mono hKt).preimage_isClosed_of_isClosed hK.isClosed hWc.isClosed)
    Set.inter_subset_left
  have hQO : Q ⊆ em.target ∩ em.symm ⁻¹' ei.source := fun x hx => ⟨hKt hx.1, hWs hx.2⟩
  obtain ⟨C, hC0, hC⟩ := chart_comp_bound em ei hm hi Q hQ hQO r
  refine ⟨C, hC0, ?_⟩
  intro v hv hv0 x0 hx0 k hk B hB0 hBv
  set O := em.target ∩ em.symm ⁻¹' ei.source
  have hO : IsOpen O := em.isOpen_inter_preimage_symm ei.open_source
  by_cases hxQ : x0 ∈ Q
  · have hxO := hQO hxQ
    rw [iteratedFDerivWithin_of_isOpen k em.open_target (hKt hx0),
      ← iteratedFDerivWithin_of_isOpen k hO hxO,
      iteratedFDerivWithin_congr (f := fun x => v (ei (em.symm x))) (fun x hx => ?_) hxO]
    · exact hC v hv x0 hxQ k hk B (hBv hxO.2)
    · exact Set.indicator_of_mem (s := ei.source) (f := v ∘ ei) hx.2
  · set U := em.target ∩ em.symm ⁻¹' (ei.symm '' W)ᶜ
    have hU : IsOpen U := em.isOpen_inter_preimage_symm hWc.isClosed.isOpen_compl
    have hxU : x0 ∈ U := ⟨hKt hx0, fun h => hxQ ⟨hx0, h⟩⟩
    have hz := (ofChart_contMDiff ei hi v hv W hW hWt hv0).2.1
    have hev : (fun x => ofChart ei v (em.symm x)) =ᶠ[nhdsWithin x0 em.target] fun _ => (0:ℝ) := by
      apply mem_nhdsWithin_of_mem_nhds
      filter_upwards [hU.mem_nhds hxU] with x hx using hz _ hx.2
    rw [hev.iteratedFDerivWithin_eq (hz _ hxU.2) k, iteratedFDerivWithin_fun_zero]
    simp only [Pi.zero_apply, norm_zero]
    positivity

open OMA.S_mo_101134 Metric in
theorem conv_zero_of {n : ℕ} (φ : E n → ℝ) (hφ : IsStandardMollifier φ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : E n → ℝ) (x : E n) (hx : ∀ t, ‖x - t‖ ≤ ℓ → h t = 0) :
    convolution h (rescale φ ℓ) (ContinuousLinearMap.lsmul ℝ ℝ) volume x = 0 := by
  rw [convolution_def]
  have : (fun t => (ContinuousLinearMap.lsmul ℝ ℝ) (h t) (rescale φ ℓ (x - t))) = fun _ => 0 := by
    funext t
    by_cases ht : ‖x - t‖ ≤ ℓ
    · simp [hx t ht]
    · simp [(rescale_props φ hφ hℓ).2.2.2 _ (lt_of_not_ge ht)]
  rw [this, integral_zero]

open OMA.S_mo_101134 Metric in
theorem conv_zero_outside {n : ℕ} (φ : E n → ℝ) (hφ : IsStandardMollifier φ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : E n → ℝ) (K : Set (E n)) (hK : ∀ t ∉ K, h t = 0) :
    ∀ x ∉ cthickening ℓ K, convolution h (rescale φ ℓ) (ContinuousLinearMap.lsmul ℝ ℝ) volume x = 0 := by
  intro x hx
  refine conv_zero_of φ hφ hℓ h x fun t ht => hK t fun htK => hx ?_
  exact mem_cthickening_of_dist_le x t ℓ K htK (by rw [dist_eq_norm]; exact ht)

open OMA.S_mo_101134 in
theorem conv_contDiff {n : ℕ} (φ : E n → ℝ) (hφ : IsStandardMollifier φ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : E n → ℝ) (hh : Continuous h) :
    ContDiff ℝ ∞ (convolution h (rescale φ ℓ) (ContinuousLinearMap.lsmul ℝ ℝ) volume) :=
  HasCompactSupport.contDiff_convolution_right (n := ⊤) (ContinuousLinearMap.lsmul ℝ ℝ)
    (rescale_hasCompactSupport φ hφ hℓ) hh.locallyIntegrable (rescale_contDiff φ hφ.1 ℓ)

open OMA.S_mo_101134 in
theorem inChart_continuous {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    [T2Space M] (e : OpenPartialHomeomorph M (E n)) (w : M → ℝ) (hw : Continuous w)
    (hwc : IsCompact (tsupport w)) (hws : tsupport w ⊆ e.source) :
    Continuous (inChart e w) ∧ (∀ x ∉ e '' tsupport w, inChart e w x = 0) := by
  have hKc : IsCompact (e '' tsupport w) := hwc.image_of_continuousOn (e.continuousOn.mono hws)
  have hKt : e '' tsupport w ⊆ e.target := by
    rintro _ ⟨q, hq, rfl⟩; exact e.map_source (hws hq)
  have h0 : ∀ x ∉ e '' tsupport w, inChart e w x = 0 := by
    intro x hx
    unfold inChart
    by_cases hxt : x ∈ e.target
    · rw [Set.indicator_of_mem hxt]
      by_contra hne
      exact hx ⟨e.symm x, subset_tsupport _ hne, e.right_inv hxt⟩
    · rw [Set.indicator_of_notMem hxt]
  refine ⟨continuous_iff_continuousAt.2 fun x => ?_, h0⟩
  by_cases hxt : x ∈ e.target
  · have hon : ContinuousOn (inChart e w) e.target :=
      (hw.comp_continuousOn e.continuousOn_symm).congr fun y hy => by
        simp [inChart, Set.indicator_of_mem hy]
    exact hon.continuousAt (e.open_target.mem_nhds hxt)
  · have hx' : x ∉ e '' tsupport w := fun h => hxt (hKt h)
    have hev : inChart e w =ᶠ[nhds x] fun _ => (0:ℝ) := by
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hx'] with y hy using h0 y hy
    exact continuousAt_const.congr hev.symm

open OMA.S_mo_101134 in
theorem ofChart_continuous {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    [T2Space M] (e : OpenPartialHomeomorph M (E n)) (v : E n → ℝ) (hv : Continuous v)
    (S : Set (E n)) (hS : IsCompact S) (hSt : S ⊆ e.target) (hv0 : ∀ y ∉ S, v y = 0) :
    Continuous (ofChart e v) := by
  have hKc : IsCompact (e.symm '' S) := hS.image_of_continuousOn (e.continuousOn_symm.mono hSt)
  have hKs : e.symm '' S ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩; exact e.map_target (hSt hy)
  have h0 : ∀ q ∉ e.symm '' S, ofChart e v q = 0 := by
    intro q hq
    unfold ofChart
    by_cases hqs : q ∈ e.source
    · rw [Set.indicator_of_mem hqs]
      by_contra hne
      by_cases hy : e q ∈ S
      · exact hq ⟨e q, hy, e.left_inv hqs⟩
      · exact hne (hv0 _ hy)
    · rw [Set.indicator_of_notMem hqs]
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : q ∈ e.source
  · have hon : ContinuousOn (ofChart e v) e.source :=
      (hv.comp_continuousOn e.continuousOn).congr fun y hy => by
        simp [ofChart, Set.indicator_of_mem hy]
    exact hon.continuousAt (e.open_source.mem_nhds hq)
  · have hq' : q ∉ e.symm '' S := fun h => hq (hKs h)
    have hev : ofChart e v =ᶠ[nhds q] fun _ => (0:ℝ) := by
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hq'] with y hy using h0 y hy
    exact continuousAt_const.congr hev.symm

section Moll
open OMA.S_mo_101134 Manifold
variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  {ι : Type} [Fintype ι] (e : ι → OpenPartialHomeomorph M (E n))
  (ψ : SmoothPartitionOfUnity ι (𝓡 n) M) (φ : E n → ℝ)

theorem mollify_add (hφ : IsStandardMollifier φ) {ℓ : ℝ} (hℓ : 0 < ℓ) (u v : M → ℝ)
    (hu : ∀ i, Continuous (localPiece e ψ i u)) (hv : ∀ i, Continuous (localPiece e ψ i v)) :
    mollify e ψ φ ℓ (fun p => u p + v p) = fun p => mollify e ψ φ ℓ u p + mollify e ψ φ ℓ v p := by
  funext p
  unfold mollify
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hl : localPiece e ψ i (fun p => u p + v p) = localPiece e ψ i u + localPiece e ψ i v := by
    funext x
    simp only [localPiece, inChart, Pi.add_apply]
    by_cases hx : x ∈ (e i).target <;> simp [hx] <;> ring
  have hκ := rescale_hasCompactSupport φ hφ hℓ
  have hκc := (rescale_contDiff φ hφ.1 ℓ).continuous
  rw [hl, ConvolutionExists.add_distrib (HasCompactSupport.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hκ (hu i).locallyIntegrable hκc)
    (HasCompactSupport.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hκ (hv i).locallyIntegrable hκc)]
  simp only [ofChart, Pi.add_apply]
  by_cases hx : p ∈ (e i).source <;> simp [Set.indicator_apply, hx]

theorem mollify_const_mul {ℓ : ℝ} (c : ℝ) (u : M → ℝ) :
    mollify e ψ φ ℓ (fun p => c * u p) = fun p => c * mollify e ψ φ ℓ u p := by
  funext p
  unfold mollify
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hl : localPiece e ψ i (fun p => c * u p) = c • localPiece e ψ i u := by
    funext x
    simp only [localPiece, inChart, Pi.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ (e i).target <;> simp [hx] <;> ring
  rw [hl, smul_convolution]
  simp only [ofChart, Pi.smul_apply, smul_eq_mul]
  by_cases hx : p ∈ (e i).source <;> simp [Set.indicator_apply, hx]

end Moll

section LP
open OMA.S_mo_101134 Manifold
variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  {ι : Type} [Fintype ι] (e : ι → OpenPartialHomeomorph M (E n))
  (ψ : SmoothPartitionOfUnity ι (𝓡 n) M)

theorem lp_zero (i : ι) (u : M → ℝ) :
    ∀ x ∉ e i '' tsupport (ψ i), localPiece e ψ i u x = 0 := by
  intro x hx
  unfold localPiece inChart
  by_cases hxt : x ∈ (e i).target
  · rw [Set.indicator_of_mem hxt]
    by_contra hne
    have : ψ i ((e i).symm x) ≠ 0 := fun h => hne (by simp [h])
    exact hx ⟨(e i).symm x, subset_tsupport _ this, (e i).right_inv hxt⟩
  · rw [Set.indicator_of_notMem hxt]

theorem lp_eval (i : ι) (u : M → ℝ) {q : M} (hq : q ∈ (e i).source) :
    localPiece e ψ i u (e i q) = ψ i q * u q := by
  unfold localPiece inChart
  rw [Set.indicator_of_mem ((e i).map_source hq)]
  simp [(e i).left_inv hq]

theorem of_lp (hsub : ψ.IsSubordinate (fun i => (e i).source)) (i : ι) (u : M → ℝ) (q : M) :
    ofChart (e i) (localPiece e ψ i u) q = ψ i q * u q := by
  unfold ofChart
  by_cases hq : q ∈ (e i).source
  · rw [Set.indicator_of_mem hq]; exact lp_eval e ψ i u hq
  · rw [Set.indicator_of_notMem hq]
    have : q ∉ tsupport (ψ i) := fun h => hq (hsub i h)
    rw [image_eq_zero_of_notMem_tsupport this, zero_mul]

theorem lp_bound (i : ι) (u : M → ℝ) (x : E n) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ q ∈ tsupport (ψ i), e i q = x → |u q| ≤ B) : |localPiece e ψ i u x| ≤ B := by
  unfold localPiece inChart
  by_cases hxt : x ∈ (e i).target
  · rw [Set.indicator_of_mem hxt]
    simp only [Function.comp_apply]
    by_cases hz : ψ i ((e i).symm x) = 0
    · simp [hz, hB]
    · have h1 := h _ (subset_tsupport _ hz) ((e i).right_inv hxt)
      rw [abs_mul, abs_of_nonneg (ψ.nonneg i _)]
      calc ψ i ((e i).symm x) * |u ((e i).symm x)| ≤ 1 * B := by
            gcongr
            · exact ψ.le_one i _
        _ = B := one_mul B
  · rw [Set.indicator_of_notMem hxt]; simp [hB]

theorem lp_cont [T2Space M] [CompactSpace M] (hsub : ψ.IsSubordinate (fun i => (e i).source))
    (i : ι) (u : M → ℝ) (hu : Continuous u) : Continuous (localPiece e ψ i u) := by
  have hc : Continuous (fun p => ψ i p * u p) := (ContMDiffMap.contMDiff (ψ i)).continuous.mul hu
  have hts : tsupport (fun p => ψ i p * u p) ⊆ tsupport (ψ i) := tsupport_mul_subset_left
  exact (inChart_continuous (e i) _ hc (isClosed_tsupport _).isCompact
    (hts.trans (hsub i))).1

end LP

open OMA.S_mo_101134 Manifold Metric in
theorem sum_good {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {ι : Type} [Fintype ι]
    (em : OpenPartialHomeomorph M (E n)) (e : ι → OpenPartialHomeomorph M (E n))
    (hm : em ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (K : Set (E n)) (hK : IsCompact K) (hKt : K ⊆ em.target)
    (W : ι → Set (E n)) (hW : ∀ i, IsCompact (W i)) (hWt : ∀ i, W i ⊆ (e i).target) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → ∀ (α E0 : ℝ), 0 ≤ E0 → ∀ v : ι → E n → ℝ,
      (∀ i, ContDiff ℝ ∞ (v i)) → (∀ i, ∀ y ∉ W i, v i y = 0) → ∀ x0 ∈ K,
      (∀ i, em.symm x0 ∈ (e i).source → ∀ k ≤ r,
          ‖iteratedFDeriv ℝ k (v i) ((e i) (em.symm x0))‖ ≤ E0 * ℓ ^ α * (ℓ⁻¹) ^ k) →
      Good em.target x0 r ℓ (fun x => ∑ i, ofChart (e i) (v i) (em.symm x)) (C * E0) α := by
  choose Ct hCt0 hCt using fun i => term_bound em (e i) hm (he i) K hK hKt (W i) (hW i) (hWt i) r
  refine ⟨∑ i, Ct i, Finset.sum_nonneg fun i _ => hCt0 i, ?_⟩
  intro ℓ hℓ hℓ1 α E0 hE0 v hv hv0 x0 hx0 hbd
  have hcd : ∀ i, ContDiffOn ℝ ∞ (fun x => ofChart (e i) (v i) (em.symm x)) em.target := fun i => by
    have h1 := (ofChart_contMDiff (e i) (he i) (v i) (hv i) (W i) (hW i) (hWt i) (hv0 i)).1
    have h2 : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (ofChart (e i) (v i) ∘ em.symm) em.target :=
      h1.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hm)
    exact contMDiffOn_iff_contDiffOn.mp h2
  have hl1 : 1 ≤ ℓ⁻¹ := (one_le_inv₀ hℓ).2 hℓ1
  have := Good.sum Finset.univ em.open_target (hKt hx0) (fun i _ => hcd i)
    (C := fun i => Ct i * E0) (α := α) (r := r) (ℓ := ℓ) (fun i _ => by
      intro k hk
      have h := hCt i (v i) (hv i) (hv0 i) x0 hx0 k hk (E0 * ℓ ^ α * (ℓ⁻¹) ^ k) (by positivity)
        (fun hs k' hk' => (hbd i hs k' (hk'.trans hk)).trans (by
          gcongr))
      refine h.trans (le_of_eq ?_)
      rw [Real.rpow_sub hℓ, Real.rpow_natCast, div_eq_mul_inv, inv_pow]; ring)
  rw [← Finset.sum_mul] at this
  exact this

open OMA.S_mo_101134 Manifold Metric in
theorem fdata {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] {ι : Type} [Fintype ι]
    (e : ι → OpenPartialHomeomorph M (E n)) (ψ : SmoothPartitionOfUnity ι (𝓡 n) M)
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (hsub : ψ.IsSubordinate (fun i => (e i).source))
    (W : ι → Set (E n)) (hW : ∀ i, IsCompact (W i)) (hWt : ∀ i, W i ⊆ (e i).target)
    (a : NNReal) (ha : 0 < a) :
    ∃ ρ > 0, ∃ cH ≥ 0, ∀ f : M → ℝ, holderNormM e ψ a f ≠ ⊤ →
      Continuous f ∧ (∀ q, |f q| ≤ Fintype.card ι * (holderNormM e ψ a f).toReal) ∧
      (∀ i, ∀ y ∈ W i, ∀ y' ∈ W i, dist y y' ≤ ρ →
        |f ((e i).symm y) - f ((e i).symm y')| ≤
          (holderNormM e ψ a f).toReal * cH * dist y y' ^ (a:ℝ)) := by
  have hKc : ∀ i, IsCompact (tsupport (ψ i)) := fun i => (isClosed_tsupport _).isCompact
  choose ρ hρ L hL hT using fun i k => holder_transfer (e i) (e k) (he i) (he k)
    (tsupport (ψ k)) (hKc k) (hsub k) (W i) (hW i) (hWt i) a
  have hev : ∀ᶠ d in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < d ∧ ∀ i k, d ≤ ρ i k := by
    refine Filter.Eventually.and self_mem_nhdsWithin ?_
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro k
    filter_upwards [Ioo_mem_nhdsGT (hρ i k)] with d hd using hd.2.le
  obtain ⟨ρ0, hρ0, hρ0le⟩ := hev.exists
  refine ⟨ρ0, hρ0, ∑ i, ∑ k, L i k,
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hL i k, ?_⟩
  intro f hf
  set H := (holderNormM e ψ a f).toReal
  have hH0 : 0 ≤ H := ENNReal.toReal_nonneg
  have hpiece : ∀ k, holderNorm a (localPiece e ψ k f) ≤ holderNormM e ψ a f := fun k =>
    Finset.single_le_sum (f := fun j => holderNorm a (localPiece e ψ j f))
      (fun j _ => bot_le) (Finset.mem_univ k)
  have hd := fun k => holder_data ha (localPiece e ψ k f) _ (hpiece k) hf
  have hsum : ∀ q, f q = ∑ k, ofChart (e k) (localPiece e ψ k f) q := by
    intro q
    simp only [of_lp e ψ hsub]
    rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype, ψ.sum_eq_one (Set.mem_univ q), one_mul]
  refine ⟨?_, fun q => ?_, fun i y hy y' hy' hyy => ?_⟩
  · have : f = fun q => ∑ k, ofChart (e k) (localPiece e ψ k f) q := funext hsum
    rw [this]
    refine continuous_finsetSum _ fun k _ => ofChart_continuous (e k) _ (hd k).2.2
      (e k '' tsupport (ψ k)) ((hKc k).image_of_continuousOn ((e k).continuousOn.mono (hsub k)))
      (by rintro _ ⟨q, hq, rfl⟩; exact (e k).map_source (hsub k hq)) (lp_zero e ψ k f)
  · rw [hsum q]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k, |ofChart (e k) (localPiece e ψ k f) q| ≤ ∑ _k : ι, H := by
          refine Finset.sum_le_sum fun k _ => ?_
          unfold ofChart
          by_cases hq : q ∈ (e k).source
          · rw [Set.indicator_of_mem hq]; exact (hd k).1 _
          · rw [Set.indicator_of_notMem hq]; simpa using hH0
      _ = _ := by simp
  · rw [hsum, hsum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hdpow : 0 ≤ dist y y' ^ (a:ℝ) := Real.rpow_nonneg dist_nonneg _
    calc ∑ k, |ofChart (e k) (localPiece e ψ k f) ((e i).symm y) -
          ofChart (e k) (localPiece e ψ k f) ((e i).symm y')|
        ≤ ∑ k, H * L i k * dist y y' ^ (a:ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          simp only [of_lp e ψ hsub]
          exact hT i k (localPiece e ψ k f) H hH0 (hd k).2.1 (fun q => ψ k q * f q)
            (fun q hq => by simp [image_eq_zero_of_notMem_tsupport hq])
            (fun q hq => (lp_eval e ψ k f hq).symm) y hy y' hy' (hyy.trans (hρ0le i k))
      _ = H * (∑ k, L i k) * dist y y' ^ (a:ℝ) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ H * (∑ i, ∑ k, L i k) * dist y y' ^ (a:ℝ) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hH0) hdpow
          exact Finset.single_le_sum (f := fun i => ∑ k, L i k)
            (fun j _ => Finset.sum_nonneg fun k _ => hL j k) (Finset.mem_univ i)

theorem Good.congr {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {s : Set G} {x0 : G}
    {r : ℕ} {ℓ : ℝ} {u v : G → ℝ} {C α : ℝ} (h : Set.EqOn u v s) (hx : x0 ∈ s)
    (hu : Good s x0 r ℓ u C α) : Good s x0 r ℓ v C α := by
  intro m hm; rw [← iteratedFDerivWithin_congr h hx m]; exact hu m hm

open OMA.S_mo_101134 Manifold in
theorem sum_cd {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {ι : Type} [Fintype ι]
    (em : OpenPartialHomeomorph M (E n)) (e : ι → OpenPartialHomeomorph M (E n))
    (hm : em ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (W : ι → Set (E n)) (hW : ∀ i, IsCompact (W i)) (hWt : ∀ i, W i ⊆ (e i).target)
    (v : ι → E n → ℝ) (hv : ∀ i, ContDiff ℝ ∞ (v i)) (hv0 : ∀ i, ∀ y ∉ W i, v i y = 0) :
    ContDiffOn ℝ ∞ (fun x => ∑ i, ofChart (e i) (v i) (em.symm x)) em.target := by
  refine ContDiffOn.sum fun i _ => ?_
  have h1 := (ofChart_contMDiff (e i) (he i) (v i) (hv i) (W i) (hW i) (hWt i) (hv0 i)).1
  have h2 : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (ofChart (e i) (v i) ∘ em.symm) em.target :=
    h1.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hm)
  exact contMDiffOn_iff_contDiffOn.mp h2

open OMA.S_mo_101134 Manifold in
theorem mollify_add_mul {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    [T2Space M] [CompactSpace M] {ι : Type} [Fintype ι] (e : ι → OpenPartialHomeomorph M (E n))
    (ψ : SmoothPartitionOfUnity ι (𝓡 n) M) (hsub : ψ.IsSubordinate (fun i => (e i).source))
    (φ : E n → ℝ) (hφ : IsStandardMollifier φ) {ℓ : ℝ} (hℓ : 0 < ℓ) (u v : M → ℝ)
    (hu : Continuous u) (hv : Continuous v) (c : ℝ) (q : M) :
    mollify e ψ φ ℓ (fun p => u p + c * v p) q = mollify e ψ φ ℓ u q + c * mollify e ψ φ ℓ v q := by
  have hcv : Continuous (fun p => c * v p) := continuous_const.mul hv
  rw [mollify_add e ψ φ hφ hℓ u (fun p => c * v p) (fun i => lp_cont e ψ hsub i u hu)
    (fun i => lp_cont e ψ hsub i _ hcv), mollify_const_mul]

theorem lsmul_flip_eq :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = ContinuousLinearMap.lsmul ℝ ℝ := by
  ext a b; simp [mul_comm]

end OMA.Aux

open OMA.S_mo_101134 Manifold Metric OMA.Aux ContDiff MeasureTheory in
theorem OMA.Aux.hmain_core {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    [T2Space M] [CompactSpace M] {ι : Type} [Fintype ι] (e : ι → OpenPartialHomeomorph M (E n))
    (ψ : SmoothPartitionOfUnity ι (𝓡 n) M) (hsub : ψ.IsSubordinate (fun i => (e i).source))
    (φ : E n → ℝ) (hφ : IsStandardMollifier φ) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (a : NNReal) (ha1' : (a:ℝ) ≤ 1) (r : ℕ) (K : ι → Set (E n))
    (hKt : ∀ i, K i ⊆ (e i).target)
    (Ct Cv cH Mψ N : ℝ) (hCt0 : 0 ≤ Ct) (hCv0 : 0 ≤ Cv) (hcH : 0 ≤ cH) (hMψ0 : 0 ≤ Mψ)
    (hN0 : 0 ≤ N)
    (hΨcd : ∀ i, ContDiff ℝ ∞ (inChart (e i) (ψ i)))
    (hMψ : ∀ i, ∀ j ≤ r + 2, ∀ x, ‖iteratedFDeriv ℝ j (inChart (e i) (ψ i)) x‖ ≤ Mψ)
    (Tcd : ∀ m (u : M → ℝ), Continuous u →
      ContDiffOn ℝ ∞ (fun x => mollify e ψ φ ℓ u ((e m).symm x)) (e m).target)
    (Tgood : ∀ m, ∀ x0 ∈ K m, ∀ u : M → ℝ, Continuous u → ∀ (α ε0 : ℝ), 0 ≤ ε0 →
      (∀ i, (e m).symm x0 ∈ (e i).source → ∀ t ∈ closedBall (e i ((e m).symm x0)) ℓ,
        |localPiece e ψ i u t| ≤ ε0 * ℓ ^ α) → ∀ C', Ct * Cv * ε0 ≤ C' →
      Good (e m).target x0 r ℓ (fun x => mollify e ψ φ ℓ u ((e m).symm x)) C' α)
    (hA1 : ∀ m, ∀ x0 ∈ K m, Good (e m).target x0 r ℓ
      (fun x => mollify e ψ φ ℓ (fun _ => 1) ((e m).symm x) - 1) (Ct * Mψ) 2)
    (f g : M → ℝ) (Hf Hg : ℝ) (hHf0 : 0 ≤ Hf) (hHg0 : 0 ≤ Hg)
    (hfc : Continuous f) (hgc : Continuous g)
    (hfb : ∀ q, |f q| ≤ N * Hf) (hgb : ∀ q, |g q| ≤ N * Hg)
    (hsf : ∀ m, ∀ x0 ∈ K m, ∀ i, (e m).symm x0 ∈ (e i).source →
      ∀ t ∈ closedBall (e i ((e m).symm x0)) ℓ, ∀ q ∈ tsupport (ψ i), e i q = t →
        |f q - f ((e m).symm x0)| ≤ Hf * cH * ℓ ^ (a:ℝ))
    (hsg : ∀ m, ∀ x0 ∈ K m, ∀ i, (e m).symm x0 ∈ (e i).source →
      ∀ t ∈ closedBall (e i ((e m).symm x0)) ℓ, ∀ q ∈ tsupport (ψ i), e i q = t →
        |g q - g ((e m).symm x0)| ≤ Hg * cH * ℓ ^ (a:ℝ)) :
    ∀ m, ∀ x0 ∈ K m, ∀ k ≤ r,
      ‖iteratedFDeriv ℝ k (localPiece e ψ m (fun p => mollify e ψ φ ℓ (fun q => f q * g q) p -
          mollify e ψ φ ℓ f p * mollify e ψ φ ℓ g p)) x0‖ ≤
        (2 ^ r * Mψ * ((Ct * Cv * cH) * cH + 2 ^ r * (Ct * Cv * cH) * (Ct * Cv * cH) +
          2 ^ r * (Ct * Mψ) * (2 * N * (Ct * Cv * cH) + N ^ 2 * (Ct * Mψ + 1)))) *
          Hf * Hg * ℓ ^ (2 * (a:ℝ) - k) := by
  set c1 : ℝ := Ct * Cv * cH with hc1d
  set c2 : ℝ := Ct * Mψ with hc2d
  set cX : ℝ := c1 * cH + 2 ^ r * c1 * c1 with hcXd
  set cY : ℝ := 2 * N * c1 + N ^ 2 * (c2 + 1) with hcYd
  set cZ : ℝ := 2 ^ r * c2 * cY with hcZd
  set cF : ℝ := 2 ^ r * Mψ * (cX + cZ) with hcFd
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  have hcY : 0 ≤ cY := by positivity
  have hcX : 0 ≤ cX := by positivity
  have hcZ : 0 ≤ cZ := by positivity
  have hcF : 0 ≤ cF := by positivity
  have ha0' : (0:ℝ) ≤ a := a.2
  have hl1 : 1 ≤ ℓ⁻¹ := (one_le_inv₀ hℓ).2 hℓ1
  intro m x0 hx0
  have hxs : x0 ∈ (e m).target := hKt m hx0
  set p0 := (e m).symm x0 with hp0
  set f0 := f p0 with hf0
  set g0 := g p0 with hg0
  set F : M → ℝ := fun q => f q - f0 with hFdef
  set G : M → ℝ := fun q => g q - g0 with hGdef
  set FG : M → ℝ := fun q => F q * G q with hFGdef
  have hFc : Continuous F := hfc.sub continuous_const
  have hGc : Continuous G := hgc.sub continuous_const
  have hFGc : Continuous FG := hFc.mul hGc
  have h1c : Continuous (fun _ : M => (1:ℝ)) := continuous_const
  have eT1 : ∀ q, mollify e ψ φ ℓ f q =
      mollify e ψ φ ℓ F q + f0 * mollify e ψ φ ℓ (fun _ => 1) q := by
    intro q
    rw [← mollify_add_mul e ψ hsub φ hφ hℓ F (fun _ => 1) hFc h1c f0 q]
    congr 1; funext q; simp [F]
  have eT2 : ∀ q, mollify e ψ φ ℓ g q =
      mollify e ψ φ ℓ G q + g0 * mollify e ψ φ ℓ (fun _ => 1) q := by
    intro q
    rw [← mollify_add_mul e ψ hsub φ hφ hℓ G (fun _ => 1) hGc h1c g0 q]
    congr 1; funext q; simp [G]
  have eT3 : ∀ q, mollify e ψ φ ℓ (fun q => f q * g q) q =
      mollify e ψ φ ℓ FG q + f0 * mollify e ψ φ ℓ G q + g0 * mollify e ψ φ ℓ F q +
        f0 * g0 * mollify e ψ φ ℓ (fun _ => 1) q := by
    intro q
    have hu2 : Continuous (fun p => FG p + f0 * G p) := hFGc.add (continuous_const.mul hGc)
    have hu3 : Continuous (fun p => FG p + f0 * G p + g0 * F p) :=
      hu2.add (continuous_const.mul hFc)
    have := mollify_add_mul e ψ hsub φ hφ hℓ (fun p => FG p + f0 * G p + g0 * F p)
      (fun _ => 1) hu3 h1c (f0 * g0) q
    rw [mollify_add_mul e ψ hsub φ hφ hℓ (fun p => FG p + f0 * G p) F hu2 hFc g0 q,
      mollify_add_mul e ψ hsub φ hφ hℓ FG G hFGc hGc f0 q] at this
    rw [← this]; congr 1; funext q; simp only [FG, F, G]; ring
  have key : ∀ q, mollify e ψ φ ℓ (fun q => f q * g q) q -
      mollify e ψ φ ℓ f q * mollify e ψ φ ℓ g q =
      (mollify e ψ φ ℓ FG q - mollify e ψ φ ℓ F q * mollify e ψ φ ℓ G q) -
        (mollify e ψ φ ℓ (fun _ => 1) q - 1) * (f0 * mollify e ψ φ ℓ G q +
          g0 * mollify e ψ φ ℓ F q + f0 * g0 * mollify e ψ φ ℓ (fun _ => 1) q) := by
    intro q; rw [eT3, eT1, eT2]; ring
  have locF : ∀ i, p0 ∈ (e i).source → ∀ t ∈ closedBall (e i p0) ℓ,
      |localPiece e ψ i F t| ≤ (Hf * cH) * ℓ ^ (a:ℝ) := by
    intro i hs t ht
    refine lp_bound e ψ i F t _ (by positivity) fun q hq hqt => ?_
    have := hsf m x0 hx0 i hs t ht q hq hqt
    simpa [F, mul_assoc] using this
  have locG : ∀ i, p0 ∈ (e i).source → ∀ t ∈ closedBall (e i p0) ℓ,
      |localPiece e ψ i G t| ≤ (Hg * cH) * ℓ ^ (a:ℝ) := by
    intro i hs t ht
    refine lp_bound e ψ i G t _ (by positivity) fun q hq hqt => ?_
    have := hsg m x0 hx0 i hs t ht q hq hqt
    simpa [G, mul_assoc] using this
  have locFG : ∀ i, p0 ∈ (e i).source → ∀ t ∈ closedBall (e i p0) ℓ,
      |localPiece e ψ i FG t| ≤ (Hf * Hg * cH ^ 2) * ℓ ^ (2 * (a:ℝ)) := by
    intro i hs t ht
    refine lp_bound e ψ i FG t _ (by positivity) fun q hq hqt => ?_
    have h1 := hsf m x0 hx0 i hs t ht q hq hqt
    have h2 := hsg m x0 hx0 i hs t ht q hq hqt
    simp only [FG, F, G, abs_mul]
    rw [show 2 * (a:ℝ) = a + a by ring, Real.rpow_add hℓ]
    calc |f q - f0| * |g q - g0| ≤ (Hf * cH * ℓ ^ (a:ℝ)) * (Hg * cH * ℓ ^ (a:ℝ)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hs := (e m).open_target
  have cdF := Tcd m F hFc
  have cdG := Tcd m G hGc
  have cdFG := Tcd m FG hFGc
  have cd1 := Tcd m _ h1c
  have cdA1 : ContDiffOn ℝ ∞ (fun x => mollify e ψ φ ℓ (fun _ => 1) ((e m).symm x) - 1)
      (e m).target := cd1.sub contDiffOn_const
  have gF := Tgood m x0 hx0 F hFc a (Hf * cH) (by positivity) locF (c1 * Hf) (le_of_eq (by ring))
  have gG := Tgood m x0 hx0 G hGc a (Hg * cH) (by positivity) locG (c1 * Hg) (le_of_eq (by ring))
  have gFG := Tgood m x0 hx0 FG hFGc (2 * a) (Hf * Hg * cH ^ 2) (by positivity) locFG
    (c1 * cH * Hf * Hg) (le_of_eq (by ring))
  have gA1 := hA1 m x0 hx0
  have gA : Good (e m).target x0 r ℓ (fun x => mollify e ψ φ ℓ (fun _ => 1) ((e m).symm x))
      (c2 + 1) 0 :=
    (Good.add hs hxs cdA1 contDiffOn_const (gA1.mono hℓ hℓ1 le_rfl (by norm_num))
      (Good.one hℓ)).congr (fun x _ => sub_add_cancel _ _) hxs
  have gX := (gFG.sub hs hxs cdFG (cdF.mul cdG)
    ((gF.mul hs hxs cdF cdG hℓ gG).mono hℓ hℓ1 le_rfl (le_of_eq (by ring)))).mono hℓ hℓ1
      (C' := cX * Hf * Hg) (le_of_eq (by ring)) le_rfl
  have hf0b : |f0| ≤ N * Hf := hfb p0
  have hg0b : |g0| ≤ N * Hg := hgb p0
  have gY1 := (Good.const_mul f0 hs hxs cdG gG).mono hℓ hℓ1 (C' := N * Hf * (c1 * Hg)) (α' := 0)
    (mul_le_mul_of_nonneg_right hf0b (by positivity)) ha0'
  have gY2 := (Good.const_mul g0 hs hxs cdF gF).mono hℓ hℓ1 (C' := N * Hg * (c1 * Hf)) (α' := 0)
    (mul_le_mul_of_nonneg_right hg0b (by positivity)) ha0'
  have gY3 := (Good.const_mul (f0 * g0) hs hxs cd1 gA).mono hℓ hℓ1
    (C' := N * Hf * (N * Hg) * (c2 + 1)) (α' := 0)
    (by rw [abs_mul]; gcongr) le_rfl
  have gY := ((Good.add hs hxs (contDiffOn_const.mul cdG) (contDiffOn_const.mul cdF) gY1 gY2).add
    hs hxs ((contDiffOn_const.mul cdG).add (contDiffOn_const.mul cdF))
    (contDiffOn_const.mul cd1) gY3).mono hℓ hℓ1 (C' := cY * Hf * Hg) (le_of_eq (by ring)) le_rfl
  have cdY : ContDiffOn ℝ ∞ (fun x => f0 * mollify e ψ φ ℓ G ((e m).symm x) +
      g0 * mollify e ψ φ ℓ F ((e m).symm x) +
      f0 * g0 * mollify e ψ φ ℓ (fun _ => 1) ((e m).symm x)) (e m).target :=
    ((contDiffOn_const.mul cdG).add (contDiffOn_const.mul cdF)).add (contDiffOn_const.mul cd1)
  have gZ := (Good.mul hs hxs cdA1 cdY hℓ gA1 gY).mono hℓ hℓ1 (C' := cZ * Hf * Hg)
    (α' := 2 * a) (le_of_eq (by ring)) (by linarith)
  have cdX : ContDiffOn ℝ ∞ (fun x => mollify e ψ φ ℓ FG ((e m).symm x) -
      mollify e ψ φ ℓ F ((e m).symm x) * mollify e ψ φ ℓ G ((e m).symm x)) (e m).target :=
    cdFG.sub (cdF.mul cdG)
  have gD := Good.sub hs hxs cdX (cdA1.mul cdY) gX gZ
  have cdΨ : ContDiffOn ℝ ∞ (inChart (e m) (ψ m)) (e m).target := (hΨcd m).contDiffOn
  have gΨ : Good (e m).target x0 r ℓ (inChart (e m) (ψ m)) Mψ 0 := by
    intro k hk
    rw [iteratedFDerivWithin_of_isOpen k hs hxs]
    refine (hMψ m k (by omega) x0).trans (le_mul_of_one_le_right hMψ0
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hℓ hℓ1 ?_))
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have gP := Good.mul hs hxs cdΨ (cdX.sub (cdA1.mul cdY)) hℓ gΨ gD
  intro k hk
  rw [← iteratedFDerivWithin_of_isOpen k hs hxs]
  rw [iteratedFDerivWithin_congr (f := fun x => inChart (e m) (ψ m) x *
    ((mollify e ψ φ ℓ FG ((e m).symm x) -
      mollify e ψ φ ℓ F ((e m).symm x) * mollify e ψ φ ℓ G ((e m).symm x)) -
    (mollify e ψ φ ℓ (fun _ => 1) ((e m).symm x) - 1) *
      (f0 * mollify e ψ φ ℓ G ((e m).symm x) + g0 * mollify e ψ φ ℓ F ((e m).symm x) +
        f0 * g0 * mollify e ψ φ ℓ (fun _ => 1) ((e m).symm x)))) ?_ hxs]
  · refine (gP k hk).trans (le_of_eq ?_)
    rw [zero_add]; ring
  · intro x hx
    simp only [localPiece, inChart, Set.indicator_of_mem hx, Function.comp_apply]
    rw [key]


open OMA.S_mo_101134 Manifold in
theorem OMA.Aux.assemble {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    {ι : Type} [Fintype ι] (e : ι → OpenPartialHomeomorph M (E n))
    (ψ : SmoothPartitionOfUnity ι (𝓡 n) M) (r : ℕ) (K : ι → Set (E n))
    (hKc : ∀ i, IsClosed (K i)) (D : M → ℝ)
    (hD0 : ∀ m, ∀ y ∉ K m, localPiece e ψ m D y = 0) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (α B : ℝ) (hB : 0 ≤ B)
    (h : ∀ m, ∀ x0 ∈ K m, ∀ k ≤ r, ‖iteratedFDeriv ℝ k (localPiece e ψ m D) x0‖ ≤
      B * ℓ ^ (α - k)) :
    crNormM e ψ r D ≤ ENNReal.ofReal (Fintype.card ι * B * ℓ ^ (α - r)) := by
  have hp : 0 ≤ B * ℓ ^ (α - r) := by positivity
  have each : ∀ m, crNorm r (localPiece e ψ m D) ≤ ENNReal.ofReal (B * ℓ ^ (α - r)) := by
    intro m
    unfold crNorm
    refine iSup_le fun k => iSup_le fun hk => iSup_le fun x => ?_
    by_cases hx : x ∈ K m
    · rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((h m x hx k hk).trans ?_)
      have hkr : (k:ℝ) ≤ r := by exact_mod_cast hk
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hℓ hℓ1 (by linarith)) hB
    · have hts : tsupport (localPiece e ψ m D) ⊆ K m :=
        closure_minimal (fun y hy => by
          by_contra hyK; exact hy (hD0 m y hyK)) (hKc m)
      have : iteratedFDeriv ℝ k (localPiece e ψ m D) x = 0 := by
        by_contra hne
        exact hx (hts (support_iteratedFDeriv_subset k hne))
      rw [this, enorm_zero]; exact zero_le
  unfold crNormM
  calc ∑ i, crNorm r (localPiece e ψ i D) ≤ ∑ _i : ι, ENNReal.ofReal (B * ℓ ^ (α - r)) :=
        Finset.sum_le_sum fun i _ => each i
    _ = ENNReal.ofReal (Fintype.card ι * B * ℓ ^ (α - r)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hp), Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_assoc]

open OMA.S_mo_101134 Manifold Metric OMA.Aux ContDiff MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_101134.main := by
  intro n M _ _ _ _ _ ι _ e ψ he hsub φ hφ a ha0 ha1 r
  classical
  have hKψc : ∀ i, IsCompact (tsupport (ψ i)) := fun i => (isClosed_tsupport _).isCompact
  set K : ι → Set (E n) := fun i => e i '' tsupport (ψ i) with hKdef
  have hKc : ∀ i, IsCompact (K i) := fun i =>
    (hKψc i).image_of_continuousOn ((e i).continuousOn.mono (hsub i))
  have hKt : ∀ i, K i ⊆ (e i).target := fun i => by
    rintro _ ⟨q, hq, rfl⟩; exact (e i).map_source (hsub i hq)
  choose δ hδ hδt using fun i => (hKc i).exists_cthickening_subset_open (e i).open_target (hKt i)
  have hev : ∀ᶠ d in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < d ∧ ∀ i, d ≤ δ i := by
    refine Filter.Eventually.and self_mem_nhdsWithin ?_
    rw [Filter.eventually_all]; intro i
    filter_upwards [Ioo_mem_nhdsGT (hδ i)] with d hd using hd.2.le
  obtain ⟨δ0, hδ0, hδ0le⟩ := hev.exists
  set W : ι → Set (E n) := fun i => cthickening δ0 (K i) with hWdef
  have hWc : ∀ i, IsCompact (W i) := fun i => (hKc i).cthickening
  have hWt : ∀ i, W i ⊆ (e i).target := fun i => (cthickening_mono (hδ0le i) _).trans (hδt i)
  have hKW : ∀ i, K i ⊆ W i := fun i => self_subset_cthickening _
  obtain ⟨ρ, hρ, cH, hcH, hF⟩ := fdata e ψ he hsub W hWc hWt a ha0
  choose Cs hCs0 hCs using fun m => sum_good (e m) e (he m) he (K m) (hKc m) (hKt m) W hWc hWt r
  choose Cc hCc0 hCc using conv_local_bound φ hφ
  have hΨ : ∀ i, ContDiff ℝ ∞ (inChart (e i) (ψ i)) ∧
      (∀ x ∉ K i, inChart (e i) (ψ i) x = 0) := fun i => by
    have h := inChart_contDiff (e i) (he i) (ψ i) (ContMDiffMap.contMDiff (ψ i)).contMDiffOn
      (hKψc i) (hsub i)
    exact ⟨h.1, h.2.1⟩
  have hΨcs : ∀ i, HasCompactSupport (inChart (e i) (ψ i)) := fun i =>
    HasCompactSupport.intro (hKc i) (hΨ i).2
  have hΨb : ∀ i k, ∃ D, ∀ x, ‖iteratedFDeriv ℝ k (inChart (e i) (ψ i)) x‖ ≤ D := fun i k =>
    ((hΨ i).1.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      ((hΨcs i).iteratedFDeriv k)
  choose Dψ hDψ using hΨb
  set Mψ : ℝ := ∑ i, ∑ j ∈ Finset.range (r+3), max (Dψ i j) 0 with hMψdef
  have hMψ : ∀ i, ∀ j ≤ r + 2, ∀ x, ‖iteratedFDeriv ℝ j (inChart (e i) (ψ i)) x‖ ≤ Mψ := by
    intro i j hj x
    calc _ ≤ max (Dψ i j) 0 := (hDψ i j x).trans (le_max_left _ _)
      _ ≤ ∑ j ∈ Finset.range (r+3), max (Dψ i j) 0 :=
          Finset.single_le_sum (f := fun j => max (Dψ i j) 0) (fun _ _ => le_max_right _ _)
            (Finset.mem_range.2 (by omega))
      _ ≤ Mψ := Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range (r+3), max (Dψ i j) 0)
            (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _) (Finset.mem_univ i)
  have hMψ0 : 0 ≤ Mψ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set Ct : ℝ := ∑ m, Cs m with hCtdef
  have hCt0 : 0 ≤ Ct := Finset.sum_nonneg fun m _ => hCs0 m
  have hCsCt : ∀ m, Cs m ≤ Ct := fun m =>
    Finset.single_le_sum (f := Cs) (fun j _ => hCs0 j) (Finset.mem_univ m)
  set Cv : ℝ := ∑ k ∈ Finset.range (r+1), Cc k with hCvdef
  have hCv0 : 0 ≤ Cv := Finset.sum_nonneg fun k _ => hCc0 k
  have hCcCv : ∀ k ≤ r, Cc k ≤ Cv := fun k hk =>
    Finset.single_le_sum (f := Cc) (fun j _ => hCc0 j) (Finset.mem_range.2 (by omega))
  obtain ⟨cF, hcFdef⟩ : ∃ c : ℝ, c = 2 ^ r * Mψ * ((Ct * Cv * cH) * cH + 2 ^ r * (Ct * Cv * cH) * (Ct * Cv * cH) +
      2 ^ r * (Ct * Mψ) * (2 * N * (Ct * Cv * cH) + N ^ 2 * (Ct * Mψ + 1))) := ⟨_, rfl⟩
  refine ⟨min δ0 (min ρ 1), lt_min hδ0 (lt_min hρ one_pos), N * cF, ?_⟩
  intro ℓ hℓ hℓ0 f g hf hg
  have hℓδ : ℓ ≤ δ0 := hℓ0.trans (min_le_left _ _)
  have hℓρ : ℓ ≤ ρ := hℓ0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hℓ1 : ℓ ≤ 1 := hℓ0.trans ((min_le_right _ _).trans (min_le_right _ _))
  set Hf := (holderNormM e ψ a f).toReal with hHf
  set Hg := (holderNormM e ψ a g).toReal with hHg
  have hHf0 : 0 ≤ Hf := ENNReal.toReal_nonneg
  have hHg0 : 0 ≤ Hg := ENNReal.toReal_nonneg
  obtain ⟨hfc, hfb, hfh⟩ := hF f hf
  obtain ⟨hgc, hgb, hgh⟩ := hF g hg
  have hl1 : 1 ≤ ℓ⁻¹ := (one_le_inv₀ hℓ).2 hℓ1
  have Tcd : ∀ m (u : M → ℝ), Continuous u →
      ContDiffOn ℝ ∞ (fun x => mollify e ψ φ ℓ u ((e m).symm x)) (e m).target := fun m u hu =>
    sum_cd (e m) e (he m) he W hWc hWt _
      (fun i => conv_contDiff φ hφ hℓ _ (lp_cont e ψ hsub i u hu))
      (fun i y hy => conv_zero_outside φ hφ hℓ _ (K i) (lp_zero e ψ i u) y
        (fun h => hy (cthickening_mono hℓδ _ h)))
  have Tgood : ∀ m, ∀ x0 ∈ K m, ∀ u : M → ℝ, Continuous u → ∀ (α ε0 : ℝ), 0 ≤ ε0 →
      (∀ i, (e m).symm x0 ∈ (e i).source → ∀ t ∈ closedBall (e i ((e m).symm x0)) ℓ,
        |localPiece e ψ i u t| ≤ ε0 * ℓ ^ α) → ∀ C', Ct * Cv * ε0 ≤ C' →
      Good (e m).target x0 r ℓ (fun x => mollify e ψ φ ℓ u ((e m).symm x)) C' α := by
    intro m x0 hx0 u hu α ε0 hε0 hloc C' hC'
    have h := hCs m ℓ hℓ hℓ1 α (Cv * ε0) (by positivity)
      (fun i => convolution (localPiece e ψ i u) (rescale φ ℓ) (ContinuousLinearMap.lsmul ℝ ℝ) volume)
      (fun i => conv_contDiff φ hφ hℓ _ (lp_cont e ψ hsub i u hu))
      (fun i y hy => conv_zero_outside φ hφ hℓ _ (K i) (lp_zero e ψ i u) y
        (fun h => hy (cthickening_mono hℓδ _ h))) x0 hx0 (fun i hs k hk => by
          have := hCc k ℓ hℓ (localPiece e ψ i u) (lp_cont e ψ hsub i u hu).locallyIntegrable
            (e i ((e m).symm x0)) (ε0 * ℓ ^ α) (hloc i hs)
          refine this.trans ?_
          have hX : 0 ≤ ε0 * ℓ ^ α * (ℓ⁻¹) ^ k := by positivity
          calc Cc k * (ε0 * ℓ ^ α) * (ℓ⁻¹) ^ k = Cc k * (ε0 * ℓ ^ α * (ℓ⁻¹) ^ k) := by ring
            _ ≤ Cv * (ε0 * ℓ ^ α * (ℓ⁻¹) ^ k) := mul_le_mul_of_nonneg_right (hCcCv k hk) hX
            _ = Cv * ε0 * ℓ ^ α * ℓ⁻¹ ^ k := by ring)
    exact h.mono hℓ hℓ1 ((mul_le_mul_of_nonneg_right (hCsCt m) (by positivity)).trans
      (by rw [← mul_assoc]; exact hC')) le_rfl
  have hA1 : ∀ m, ∀ x0 ∈ K m, Good (e m).target x0 r ℓ
      (fun x => mollify e ψ φ ℓ (fun _ => 1) ((e m).symm x) - 1) (Ct * Mψ) 2 := by
    intro m x0 hx0
    set gψ : ι → E n → ℝ := fun i => inChart (e i) (ψ i) with hgψ
    have hlp1 : ∀ i, localPiece e ψ i (fun _ => (1:ℝ)) = gψ i := fun i => by
      funext x; simp [localPiece, gψ]
    have hflip : ∀ i, convolution (gψ i) (rescale φ ℓ) (ContinuousLinearMap.lsmul ℝ ℝ) volume =
        convolution (rescale φ ℓ) (gψ i) (ContinuousLinearMap.lsmul ℝ ℝ) volume := fun i => by
      simpa [lsmul_flip_eq] using (convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ)
        (μ := volume) (f := gψ i) (g := rescale φ ℓ)).symm
    set v : ι → E n → ℝ := fun i y =>
      convolution (rescale φ ℓ) (gψ i) (ContinuousLinearMap.lsmul ℝ ℝ) volume y - gψ i y with hv
    have hid : ∀ q, mollify e ψ φ ℓ (fun _ => 1) q - 1 = ∑ i, ofChart (e i) (v i) q := by
      intro q
      have h1 : (1:ℝ) = ∑ i, ofChart (e i) (gψ i) q := by
        simp only [← hlp1, of_lp e ψ hsub, mul_one]
        rw [← finsum_eq_sum_of_fintype, ψ.sum_eq_one (Set.mem_univ q)]
      have h2 : ∀ i, ofChart (e i) (v i) q = ofChart (e i) (convolution (gψ i) (rescale φ ℓ)
          (ContinuousLinearMap.lsmul ℝ ℝ) volume) q - ofChart (e i) (gψ i) q := by
        intro i; rw [hflip i]; by_cases hq : q ∈ (e i).source <;> simp [ofChart, hq, v]
      calc mollify e ψ φ ℓ (fun _ => 1) q - 1 = (∑ i, ofChart (e i) (convolution (gψ i)
            (rescale φ ℓ) (ContinuousLinearMap.lsmul ℝ ℝ) volume) q) -
            ∑ i, ofChart (e i) (gψ i) q := by
            rw [← h1]; simp only [mollify, hlp1]
        _ = ∑ i, ofChart (e i) (v i) q := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => (h2 i).symm
    have h := hCs m ℓ hℓ hℓ1 2 Mψ hMψ0 v
      (fun i => by
        show ContDiff ℝ ∞ (fun y => convolution (rescale φ ℓ) (gψ i)
          (ContinuousLinearMap.lsmul ℝ ℝ) volume y - gψ i y)
        rw [← hflip i]; exact (conv_contDiff φ hφ hℓ _ (hΨ i).1.continuous).sub (hΨ i).1)
      (fun i y hy => by
        show convolution (rescale φ ℓ) (gψ i) (ContinuousLinearMap.lsmul ℝ ℝ) volume y - gψ i y = 0
        rw [← hflip i, conv_zero_outside φ hφ hℓ _ (K i) (hΨ i).2 y
          (fun h => hy (cthickening_mono hℓδ _ h)), show gψ i y = 0 from (hΨ i).2 y (fun h => hy (hKW i h)), sub_zero])
      x0 hx0 (fun i _ k hk => by
        have := moll_sub_bound φ hφ hℓ k ℝ (gψ i) (hΨcs i) (hΨ i).1 Mψ (hMψ i (k+2) (by omega))
          (e i ((e m).symm x0))
        refine this.trans ?_
        rw [Real.rpow_two]
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl1))
    exact (h.mono hℓ hℓ1 (mul_le_mul_of_nonneg_right (hCsCt m) hMψ0) le_rfl).congr
      (fun x _ => (hid _).symm) ((hKt m) hx0)
  have hcF : 0 ≤ cF := by rw [hcFdef]; positivity
  have ha1' : (a:ℝ) ≤ 1 := by exact_mod_cast ha1
  have ha0' : (0:ℝ) ≤ a := a.2
  have hsmall : ∀ m, ∀ x0 ∈ K m, ∀ (h : M → ℝ) (Hh : ℝ), 0 ≤ Hh →
      (∀ i, ∀ y ∈ W i, ∀ y' ∈ W i, dist y y' ≤ ρ →
        |h ((e i).symm y) - h ((e i).symm y')| ≤ Hh * cH * dist y y' ^ (a:ℝ)) →
      ∀ i, (e m).symm x0 ∈ (e i).source → ∀ t ∈ closedBall (e i ((e m).symm x0)) ℓ,
        ∀ q ∈ tsupport (ψ i), e i q = t → |h q - h ((e m).symm x0)| ≤ Hh * cH * ℓ ^ (a:ℝ) := by
    intro m x0 hx0 h Hh hHh hh i hs t ht q hq hqt
    have hqs := hsub i hq
    have htK : t ∈ K i := ⟨q, hq, hqt⟩
    have hd : dist t (e i ((e m).symm x0)) ≤ ℓ := ht
    have hy : e i ((e m).symm x0) ∈ W i :=
      mem_cthickening_of_dist_le _ t δ0 (K i) htK (by rw [dist_comm]; exact hd.trans hℓδ)
    have := hh i t (hKW i htK) _ hy (hd.trans hℓρ)
    have hfq : h ((e i).symm t) = h q := by rw [← hqt, (e i).left_inv hqs]
    rw [hfq, (e i).left_inv hs] at this
    refine this.trans ?_
    gcongr
  have hmain := hmain_core e ψ hsub φ hφ hℓ hℓ1 a ha1' r K hKt Ct Cv cH Mψ N hCt0 hCv0 hcH hMψ0
    hN0 (fun i => (hΨ i).1) hMψ Tcd Tgood hA1 f g Hf Hg hHf0 hHg0 hfc hgc hfb hgb
    (fun m x0 hx0 => hsmall m x0 hx0 f Hf hHf0 hfh) (fun m x0 hx0 => hsmall m x0 hx0 g Hg hHg0 hgh)
  rw [← hcFdef] at hmain
  have hA := assemble e ψ r K (fun i => (hKc i).isClosed) _ (fun m => lp_zero e ψ m _) hℓ hℓ1
    (2 * (a:ℝ)) (cF * Hf * Hg) (by positivity) (fun m x0 hx0 k hk => hmain m x0 hx0 k hk)
  refine hA.trans (le_of_eq ?_)
  have e1 : holderNormM e ψ a f = ENNReal.ofReal Hf := (ENNReal.ofReal_toReal hf).symm
  have e2 : holderNormM e ψ a g = ENNReal.ofReal Hg := (ENNReal.ofReal_toReal hg).symm
  rw [e1, e2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

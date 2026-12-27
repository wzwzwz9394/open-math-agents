import OMAReductions.R_hartree_fock_binds_a_negative_atomic_ion_R1_H3_R1

namespace HFH3Proof

open MeasureTheory Set Filter Topology
open scoped Convolution
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

-- =========================================================================
-- Section 1: Basic L² and IsH1 helpers
-- =========================================================================

lemma memLp_two_integrable_norm_sq {f : E3 → ℂ} (hf : MemLp f 2) :
    Integrable (fun x => ‖f x‖ ^ 2) :=
  hf.norm.integrable_sq

lemma memLp_two_integrable_mul {f g : E3 → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    Integrable (fun x => f x * g x) := by
  exact hf.integrable_mul hg

lemma memLp_two_conj {f : E3 → ℂ} (hf : MemLp f 2) :
    MemLp (fun x => starRingEnd ℂ (f x)) 2 := by
  have h1 : AEStronglyMeasurable (fun x => starRingEnd ℂ (f x)) volume :=
    Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable
  refine ⟨h1, ?_⟩
  have h2 : eLpNorm (fun x => starRingEnd ℂ (f x)) 2 volume = eLpNorm f 2 volume := by
    refine eLpNorm_congr_norm_ae (Eventually.of_forall fun x => ?_)
    simp
  rw [h2]
  exact hf.eLpNorm_lt_top

lemma memLp_two_integrable_conj_mul {f g : E3 → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    Integrable (fun x => starRingEnd ℂ (f x) * g x) :=
  (memLp_two_conj hf).integrable_mul hg

lemma memLp_two_integrable_norm_mul {f g : E3 → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    Integrable (fun x => ‖f x‖ * ‖g x‖) := by
  simpa [norm_mul] using (hf.integrable_mul hg).norm

lemma isH1_const_mul {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (hf : IsH1 f g) (c : ℂ) :
    IsH1 (fun x => c * f x) (fun α x => c * g α x) := by
  refine ⟨hf.1.const_mul c, fun α => (hf.2.1 α).const_mul c, ?_⟩
  intro ψ hψ1 hψ2 α
  have h := hf.2.2 ψ hψ1 hψ2 α
  have h1 : (∫ x, (c * f x) * fderiv ℝ ψ x (EuclideanSpace.single α 1)) =
      c * ∫ x, f x * fderiv ℝ ψ x (EuclideanSpace.single α 1) := by
    simp_rw [mul_assoc, integral_const_mul]
  have h2 : (∫ x, (c * g α x) * ψ x) = c * ∫ x, g α x * ψ x := by
    simp_rw [mul_assoc, integral_const_mul]
  rw [h1, h2, h, mul_neg]

lemma isH1_add {f₁ f₂ : E3 → ℂ} {g₁ g₂ : Fin 3 → E3 → ℂ}
    (h₁ : IsH1 f₁ g₁) (h₂ : IsH1 f₂ g₂) :
    IsH1 (fun x => f₁ x + f₂ x) (fun α x => g₁ α x + g₂ α x) := by
  refine ⟨h₁.1.add h₂.1, fun α => (h₁.2.1 α).add (h₂.2.1 α), ?_⟩
  intro ψ hψ1 hψ2 α
  have hψ_cont : Continuous ψ := hψ1.continuous
  have hd_cont : Continuous (fun x => fderiv ℝ ψ x (EuclideanSpace.single α 1)) :=
    (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hd_supp : HasCompactSupport (fun x => fderiv ℝ ψ x (EuclideanSpace.single α 1)) :=
    (hψ2.fderiv ℝ).comp_left (g := fun L : E3 →L[ℝ] ℂ => L (EuclideanSpace.single α 1)) (by simp)
  have hψ_L2 : MemLp ψ 2 := hψ_cont.memLp_of_hasCompactSupport hψ2
  have hd_L2 : MemLp (fun x => fderiv ℝ ψ x (EuclideanSpace.single α 1)) 2 :=
    hd_cont.memLp_of_hasCompactSupport hd_supp
  have hl1 := h₁.1.integrable_mul hd_L2
  have hl2 := h₂.1.integrable_mul hd_L2
  have hr1 := (h₁.2.1 α).integrable_mul hψ_L2
  have hr2 := (h₂.2.1 α).integrable_mul hψ_L2
  have lhs : (∫ x, (f₁ x + f₂ x) * fderiv ℝ ψ x (EuclideanSpace.single α 1)) =
      (∫ x, f₁ x * fderiv ℝ ψ x (EuclideanSpace.single α 1)) +
      (∫ x, f₂ x * fderiv ℝ ψ x (EuclideanSpace.single α 1)) := by
    simp_rw [add_mul]
    exact integral_add hl1 hl2
  have rhs : (∫ x, (g₁ α x + g₂ α x) * ψ x) =
      (∫ x, g₁ α x * ψ x) + (∫ x, g₂ α x * ψ x) := by
    simp_rw [add_mul]
    exact integral_add hr1 hr2
  rw [lhs, rhs, h₁.2.2 ψ hψ1 hψ2 α, h₂.2.2 ψ hψ1 hψ2 α]
  ring

lemma isH1_zero : IsH1 (fun _ => (0 : ℂ)) (fun _ _ => (0 : ℂ)) := by
  refine ⟨MemLp.zero, fun _ => MemLp.zero, ?_⟩
  intro ψ _ _ α
  simp

lemma isH1_sub {f₁ f₂ : E3 → ℂ} {g₁ g₂ : Fin 3 → E3 → ℂ}
    (h₁ : IsH1 f₁ g₁) (h₂ : IsH1 f₂ g₂) :
    IsH1 (fun x => f₁ x - f₂ x) (fun α x => g₁ α x - g₂ α x) := by
  have h := isH1_add h₁ (isH1_const_mul h₂ (-1))
  simpa [sub_eq_add_neg] using h

lemma isH1_sum {ι : Type*} (s : Finset ι) (f : ι → E3 → ℂ) (g : ι → Fin 3 → E3 → ℂ)
    (h : ∀ i ∈ s, IsH1 (f i) (g i)) :
    IsH1 (fun x => ∑ i ∈ s, f i x) (fun α x => ∑ i ∈ s, g i α x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isH1_zero
  | insert a s ha ih =>
    have ha' : IsH1 (f a) (g a) := h a (Finset.mem_insert_self a s)
    have hs' : IsH1 (fun x => ∑ i ∈ s, f i x) (fun α x => ∑ i ∈ s, g i α x) :=
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hsum := isH1_add ha' hs'
    simpa [Finset.sum_insert ha] using hsum

-- =========================================================================
-- Section 2: Sharp Coulomb-Gradient Inequality
-- =========================================================================

-- Step 2.1: Coordinate-line integration by parts on E3 using integral_eq_zero_of_hasDerivAt_of_integrable
lemma integral_eq_zero_of_partial_hasDerivAt (α : Fin 3) {F dF : E3 → ℝ}
    (hF : Integrable F) (hdF : Integrable dF)
    (hderiv : ∀ x : E3, HasDerivAt (fun t : ℝ => F (x + t • EuclideanSpace.single α (1 : ℝ))) (dF x) 0) :
    ∫ x : E3, dF x = 0 := by
  let toE3 : (ℝ × (Fin 2 → ℝ)) ≃ᵐ E3 :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) α).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have hmp : MeasurePreserving toE3 volume volume := by
    refine (PiLp.volume_preserving_toLp (Fin 3)).comp ?_
    exact (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) α).symm
  have hF' : Integrable (F ∘ toE3) := hmp.integrable_comp_emb toE3.measurableEmbedding |>.2 hF
  have hdF' : Integrable (dF ∘ toE3) := hmp.integrable_comp_emb toE3.measurableEmbedding |>.2 hdF
  have hswap : MeasurePreserving Prod.swap (volume.prod volume : Measure ((Fin 2 → ℝ) × ℝ))
      (volume.prod volume : Measure (ℝ × (Fin 2 → ℝ))) := Measure.measurePreserving_swap
  have hF_prod : Integrable (fun p : (Fin 2 → ℝ) × ℝ => F (toE3 (p.2, p.1))) :=
    (hswap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).2 hF'
  have hdF_prod : Integrable (fun p : (Fin 2 → ℝ) × ℝ => dF (toE3 (p.2, p.1))) :=
    (hswap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).2 hdF'
  have hF_ae : ∀ᵐ y : Fin 2 → ℝ, Integrable (fun t : ℝ => F (toE3 (t, y))) :=
    (integrable_prod_iff hF_prod.aestronglyMeasurable).1 hF_prod |>.1
  have hdF_ae : ∀ᵐ y : Fin 2 → ℝ, Integrable (fun t : ℝ => dF (toE3 (t, y))) :=
    (integrable_prod_iff hdF_prod.aestronglyMeasurable).1 hdF_prod |>.1
  have hline : ∀ (y : Fin 2 → ℝ) (t s : ℝ),
      toE3 (t + s, y) = toE3 (t, y) + s • EuclideanSpace.single α (1 : ℝ) := by
    intro y t s
    ext β
    simp only [toE3, MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_apply,
      MeasurableEquiv.piFinSuccAbove_symm_apply, PiLp.add_apply, PiLp.smul_apply,
      EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
    by_cases hβα : β = α
    · subst hβα
      simp [Fin.insertNth_apply_same]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hβα
      simp [Fin.insertNth_apply_succAbove, (Fin.succAbove_ne α j)]
  have hzero_ae : ∀ᵐ y : Fin 2 → ℝ, ∫ t : ℝ, dF (toE3 (t, y)) = 0 := by
    filter_upwards [hF_ae, hdF_ae] with y hFy hdFy
    refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun t => F (toE3 (t, y)))
      (f' := fun t => dF (toE3 (t, y))) ?_ hdFy hFy
    intro t
    have h1 := hderiv (toE3 (t, y))
    have h2 : (fun s : ℝ => F (toE3 (t + s, y))) =
        (fun s : ℝ => F (toE3 (t, y) + s • EuclideanSpace.single α (1 : ℝ))) := by
      ext s; rw [hline y t s]
    have h3 : HasDerivAt (fun s : ℝ => F (toE3 (t + s, y))) (dF (toE3 (t, y))) ((fun u : ℝ => u - t) t) := by
      simp only [sub_self]; rw [h2]; exact h1
    have h4 : HasDerivAt (fun u : ℝ => u - t) 1 t := (hasDerivAt_id t).sub_const t
    have h5 := h3.comp (h := fun u : ℝ => u - t) t h4
    simpa [Function.comp_def, mul_one, add_sub_cancel] using h5
  calc ∫ x : E3, dF x
      = ∫ p : ℝ × (Fin 2 → ℝ), dF (toE3 p) := (hmp.integral_comp toE3.measurableEmbedding dF).symm
    _ = ∫ p : (Fin 2 → ℝ) × ℝ, dF (toE3 (p.2, p.1)) :=
        (hswap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding (dF ∘ toE3)).symm
    _ = ∫ y : Fin 2 → ℝ, ∫ t : ℝ, dF (toE3 (t, y)) := integral_prod _ hdF_prod
    _ = ∫ _ : Fin 2 → ℝ, (0 : ℝ) := integral_congr_ae hzero_ae
    _ = 0 := integral_zero _ _

-- Step 2.2: L² contraction of convolution with a normalized nonnegative bump function
lemma bump_conv_memLp_and_norm_sq_le (b : ContDiffBump (0 : E3)) {h : E3 → ℂ} (hh : MemLp h 2) :
    let η : E3 → ℝ := b.normed volume
    let w : E3 → ℂ := η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h
    MemLp w 2 ∧ (∫ x, ‖w x‖ ^ 2) ≤ ∫ x, ‖h x‖ ^ 2 := by
  intro η w
  have hη_nonneg : ∀ t, 0 ≤ η t := b.nonneg_normed
  have hη_int : Integrable η := b.integrable_normed
  have hη_one : ∫ t, η t = 1 := b.integral_normed
  have hη_cont : Continuous η := b.continuous_normed
  have hη_supp : HasCompactSupport η := b.hasCompactSupport_normed
  have hη_L2 : MemLp η 2 := hη_cont.memLp_of_hasCompactSupport hη_supp
  -- Continuity of w
  have hw_cont : Continuous w :=
    hη_supp.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hη_cont
      (hh.locallyIntegrable (by norm_num))
  -- Pointwise Jensen bound: ‖w x‖² ≤ ∫ t, η t * ‖h (x - t)‖²
  have hη_bdd : ∃ C : ℝ, ∀ t : E3, η t ≤ C := by
    obtain ⟨C, hC⟩ := hη_cont.bounded_above_of_compact_support hη_supp
    exact ⟨C, fun t => by rw [← Real.norm_of_nonneg (hη_nonneg t)]; exact hC t⟩
  obtain ⟨Cη, hCη⟩ := hη_bdd
  have h_pt : ∀ x : E3, ‖w x‖ ^ 2 ≤ ∫ t, η t * ‖h (x - t)‖ ^ 2 := by
    intro x
    have hshift : MemLp (fun t => h (x - t)) 2 :=
      hh.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
    have h_int_prod : Integrable (fun t => η t * ‖h (x - t)‖) :=
      hη_L2.integrable_mul hshift.norm
    have h_int_sq : Integrable (fun t => η t * ‖h (x - t)‖ ^ 2) := by
      refine (hshift.norm.integrable_sq.const_mul Cη).mono'
        (hη_cont.aestronglyMeasurable.mul hshift.norm.integrable_sq.aestronglyMeasurable)
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hη_nonneg t) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hCη t) (sq_nonneg _)
    have h_norm_le : ‖w x‖ ≤ ∫ t, η t * ‖h (x - t)‖ := by
      change ‖∫ t, η t • h (x - t)‖ ≤ ∫ t, η t * ‖h (x - t)‖
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [norm_smul, Real.norm_of_nonneg (hη_nonneg t)]
    set c : ℝ := ∫ t, η t * ‖h (x - t)‖
    have h_sq_nonneg : 0 ≤ ∫ t, η t * (‖h (x - t)‖ - c) ^ 2 :=
      integral_nonneg fun t => mul_nonneg (hη_nonneg t) (sq_nonneg _)
    have h_expand : (∫ t, η t * (‖h (x - t)‖ - c) ^ 2) =
        (∫ t, η t * ‖h (x - t)‖ ^ 2) - 2 * c * (∫ t, η t * ‖h (x - t)‖) + c ^ 2 * (∫ t, η t) := by
      have h1 : (fun t => η t * (‖h (x - t)‖ - c) ^ 2) =
          (fun t => (η t * ‖h (x - t)‖ ^ 2 - 2 * c * (η t * ‖h (x - t)‖)) + c ^ 2 * η t) := by
        ext t; ring
      rw [h1]
      have hA : Integrable (fun t => η t * ‖h (x - t)‖ ^ 2 - 2 * c * (η t * ‖h (x - t)‖)) :=
        h_int_sq.sub (h_int_prod.const_mul (2 * c))
      have hB : Integrable (fun t => c ^ 2 * η t) := hη_int.const_mul (c ^ 2)
      rw [integral_add hA hB, integral_sub h_int_sq (h_int_prod.const_mul (2 * c)),
        integral_const_mul, integral_const_mul]
    rw [h_expand, hη_one] at h_sq_nonneg
    have hc_sq : c ^ 2 ≤ ∫ t, η t * ‖h (x - t)‖ ^ 2 := by nlinarith
    exact (pow_le_pow_left₀ (norm_nonneg _) h_norm_le 2).trans hc_sq
  -- Tonelli in ENNReal to prove both integrability of ‖w x‖² and the L² bound
  have h_meas_pair : AEMeasurable (fun p : E3 × E3 => ENNReal.ofReal (η p.2 * ‖h (p.1 - p.2)‖ ^ 2))
      (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : E3 × E3 => η p.2) (volume.prod volume) :=
      (hη_cont.comp continuous_snd).aestronglyMeasurable
    have hqmp : Measure.QuasiMeasurePreserving (fun p : E3 × E3 => p.1 - p.2)
        (volume.prod volume) volume :=
      Measure.quasiMeasurePreserving_fst.comp
        (measurePreserving_sub_prod (volume : Measure E3) (volume : Measure E3)).quasiMeasurePreserving
    have h2 : AEStronglyMeasurable (fun p : E3 × E3 => ‖h (p.1 - p.2)‖ ^ 2) (volume.prod volume) :=
      hh.norm.integrable_sq.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
    exact (h1.mul h2).aemeasurable.ennreal_ofReal
  have h_lint : (∫⁻ x, ENNReal.ofReal (‖w x‖ ^ 2)) ≤ ENNReal.ofReal (∫ x, ‖h x‖ ^ 2) := by
    calc (∫⁻ x, ENNReal.ofReal (‖w x‖ ^ 2))
        ≤ ∫⁻ x, ENNReal.ofReal (∫ t, η t * ‖h (x - t)‖ ^ 2) :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (h_pt x)
      _ = ∫⁻ x, ∫⁻ t, ENNReal.ofReal (η t * ‖h (x - t)‖ ^ 2) := by
          refine lintegral_congr fun x => ?_
          have hshift : MemLp (fun t => h (x - t)) 2 :=
            hh.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
          have h_int_sq : Integrable (fun t => η t * ‖h (x - t)‖ ^ 2) := by
            refine (hshift.norm.integrable_sq.const_mul Cη).mono'
              (hη_cont.aestronglyMeasurable.mul hshift.norm.integrable_sq.aestronglyMeasurable)
              (Eventually.of_forall fun t => ?_)
            rw [Real.norm_of_nonneg (mul_nonneg (hη_nonneg t) (sq_nonneg _))]
            exact mul_le_mul_of_nonneg_right (hCη t) (sq_nonneg _)
          exact ofReal_integral_eq_lintegral_ofReal h_int_sq
            (Eventually.of_forall fun t => mul_nonneg (hη_nonneg t) (sq_nonneg _))
      _ = ∫⁻ t, ∫⁻ x, ENNReal.ofReal (η t * ‖h (x - t)‖ ^ 2) := by
          rw [← lintegral_prod _ h_meas_pair, lintegral_prod_symm _ h_meas_pair]
      _ = ∫⁻ t, ENNReal.ofReal (η t) * ∫⁻ x, ENNReal.ofReal (‖h (x - t)‖ ^ 2) := by
          refine lintegral_congr fun t => ?_
          simp_rw [ENNReal.ofReal_mul (hη_nonneg t)]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ∫⁻ t, ENNReal.ofReal (η t) * ∫⁻ x, ENNReal.ofReal (‖h x‖ ^ 2) := by
          refine lintegral_congr fun t => ?_
          congr 1
          exact (measurePreserving_sub_right volume t).lintegral_comp_emb
            (MeasurableEquiv.subRight t).measurableEmbedding (fun x => ENNReal.ofReal (‖h x‖ ^ 2))
      _ = (∫⁻ t, ENNReal.ofReal (η t)) * (∫⁻ x, ENNReal.ofReal (‖h x‖ ^ 2)) := by
          exact lintegral_mul_const' _ _ (by
            rw [← ofReal_integral_eq_lintegral_ofReal hh.norm.integrable_sq
              (Eventually.of_forall fun _ => sq_nonneg _)]
            exact ENNReal.ofReal_ne_top)
      _ = ENNReal.ofReal (∫ t, η t) * ENNReal.ofReal (∫ x, ‖h x‖ ^ 2) := by
          rw [ofReal_integral_eq_lintegral_ofReal hη_int (Eventually.of_forall hη_nonneg),
            ofReal_integral_eq_lintegral_ofReal hh.norm.integrable_sq
              (Eventually.of_forall fun _ => sq_nonneg _)]
      _ = ENNReal.ofReal (∫ x, ‖h x‖ ^ 2) := by
          rw [hη_one, ENNReal.ofReal_one, one_mul]
  have hw_sq_int : Integrable (fun x => ‖w x‖ ^ 2) := by
    refine ⟨(hw_cont.norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
    exact lt_of_le_of_lt h_lint ENNReal.ofReal_lt_top
  have hw_memLp : MemLp w 2 := by
    rw [memLp_two_iff_integrable_sq_norm hw_cont.aestronglyMeasurable]
    exact hw_sq_int
  have hw_le : (∫ x, ‖w x‖ ^ 2) ≤ ∫ x, ‖h x‖ ^ 2 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hw_sq_int
      (Eventually.of_forall fun _ => sq_nonneg _)
    rw [← h1] at h_lint
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).1 h_lint
  exact ⟨hw_memLp, hw_le⟩

-- Step 2.3: Derivative of mollified IsH1 function equals mollified weak gradient
lemma bump_conv_hasDerivAt_coord (b : ContDiffBump (0 : E3)) {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ}
    (hf : IsH1 f g) (α : Fin 3) (x : E3) :
    let η : E3 → ℝ := b.normed volume
    HasDerivAt
      (fun t : ℝ => (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) (x + t • EuclideanSpace.single α (1 : ℝ)))
      ((η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g α) x) 0 := by
  intro η
  have hη_supp : HasCompactSupport η := b.hasCompactSupport_normed
  have hη_cd : ContDiff ℝ 1 η := b.contDiff_normed
  have hfd := hη_supp.hasFDerivAt_convolution_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) hη_cd
    (hf.1.locallyIntegrable (by norm_num)) x
  have hline : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single α (1 : ℝ))
      (EuclideanSpace.single α (1 : ℝ)) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single α (1 : ℝ))).const_add x
    simpa using h1
  have hfd0 : HasFDerivAt (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)
      ((fderiv ℝ η ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL E3, volume] f) x)
      ((fun t : ℝ => x + t • EuclideanSpace.single α (1 : ℝ)) 0) := by
    simpa only [zero_smul, add_zero] using hfd
  have hcomp := hfd0.comp_hasDerivAt 0 hline
  -- Identify the derivative value using IsWeakGradient
  suffices hval :
      ((fderiv ℝ η ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL E3, volume] f) x)
        (EuclideanSpace.single α (1 : ℝ)) =
      (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g α) x by
    exact hcomp.congr_deriv hval
  simp only [convolution_def]
  have hint := (hη_supp.fderiv ℝ).convolutionExists_left
    ((ContinuousLinearMap.lsmul ℝ ℝ).precompL E3)
    (hη_cd.continuous_fderiv one_ne_zero) (hf.1.locallyIntegrable (by norm_num)) x
  rw [ContinuousLinearMap.integral_apply hint]
  simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply,
    Complex.real_smul]
  -- Change variable t ↦ x - t on both sides
  have hsub : (∫ t : E3, ((fderiv ℝ η t (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) * f (x - t)) =
      ∫ y : E3, ((fderiv ℝ η (x - y) (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) * f y := by
    exact (Measure.measurePreserving_sub_left volume x).integral_comp
      (MeasurableEquiv.subLeft x).measurableEmbedding
      (fun y => ((fderiv ℝ η (x - y) (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) * f y) |>
      fun h => by simpa [sub_sub_cancel] using h
  have hsubR : (∫ t : E3, (η t : ℂ) * g α (x - t)) =
      ∫ y : E3, (η (x - y) : ℂ) * g α y := by
    exact (Measure.measurePreserving_sub_left volume x).integral_comp
      (MeasurableEquiv.subLeft x).measurableEmbedding
      (fun y => (η (x - y) : ℂ) * g α y) |>
      fun h => by simpa [sub_sub_cancel] using h
  rw [hsub, hsubR]
  -- Define test function ψ y = (η (x - y) : ℂ)
  let ψ : E3 → ℂ := fun y => (η (x - y) : ℂ)
  have hψ_cd : ContDiff ℝ 1 ψ :=
    Complex.ofRealCLM.contDiff.comp (b.contDiff_normed.comp (contDiff_const.sub contDiff_id))
  have hψ_supp : HasCompactSupport ψ := by
    have h1 : HasCompactSupport (fun y : E3 => η (x - y)) :=
      b.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)
    exact h1.comp_left Complex.ofReal_zero
  have hψ_fderiv : ∀ y : E3, fderiv ℝ ψ y (EuclideanSpace.single α (1 : ℝ)) =
      -(((fderiv ℝ η (x - y) (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ)) := by
    intro y
    have h1 : HasFDerivAt (fun y : E3 => x - y) (-(ContinuousLinearMap.id ℝ E3)) y :=
      (hasFDerivAt_id y).const_sub x
    have h2 : HasFDerivAt η (fderiv ℝ η (x - y)) (x - y) :=
      (b.contDiff_normed.differentiable one_ne_zero (x - y)).hasFDerivAt
    have h3 : HasFDerivAt ψ (Complex.ofRealCLM.comp ((fderiv ℝ η (x - y)).comp (-(ContinuousLinearMap.id ℝ E3)))) y :=
      Complex.ofRealCLM.hasFDerivAt.comp y (h2.comp y h1)
    rw [h3.fderiv]
    simp
  have hwk := hf.2.2 ψ hψ_cd hψ_supp α
  simp_rw [hψ_fderiv, mul_neg, integral_neg, neg_inj] at hwk
  have hcomm1 : (∫ y : E3, ((fderiv ℝ η (x - y) (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) * f y) =
      ∫ y : E3, f y * ((fderiv ℝ η (x - y) (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) := by
    congr 1; ext y; ring
  have hcomm2 : (∫ y : E3, (η (x - y) : ℂ) * g α y) = ∫ y : E3, g α y * ψ y := by
    congr 1; ext y; simp [ψ, mul_comm]
  rw [hcomm1, hwk, ← hcomm2]

-- Step 2.4: Regularized Coulomb-gradient inequality for any mollification and δ > 0, c > 0
lemma regularized_coulomb_bound (b : ContDiffBump (0 : E3)) {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ}
    (hf : IsH1 f g) (a : E3) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    let η : E3 → ℝ := b.normed volume
    let u : E3 → ℂ := η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
    (∫ x, ‖u x‖ ^ 2 / Real.sqrt (‖x - a‖ ^ 2 + δ ^ 2)) ≤
      (c / 2) * (∫ x, ‖f x‖ ^ 2) + (1 / (2 * c)) * (∑ α : Fin 3, ∫ x, ‖g α x‖ ^ 2) := by
  intro η u
  let v : Fin 3 → E3 → ℂ := fun α => η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g α
  obtain ⟨hu_L2, hu_le⟩ := bump_conv_memLp_and_norm_sq_le b hf.1
  have hv_L2 : ∀ α, MemLp (v α) 2 := fun α => (bump_conv_memLp_and_norm_sq_le b (hf.2.1 α)).1
  have hv_le : ∀ α, (∫ x, ‖v α x‖ ^ 2) ≤ ∫ x, ‖g α x‖ ^ 2 :=
    fun α => (bump_conv_memLp_and_norm_sq_le b (hf.2.1 α)).2
  let r : E3 → ℝ := fun x => Real.sqrt (‖x - a‖ ^ 2 + δ ^ 2)
  have hr_pos : ∀ x, 0 < r x := fun x => Real.sqrt_pos.2 (by positivity)
  have hr_ge : ∀ x, δ ≤ r x := fun x => by
    rw [← Real.sqrt_sq hδ.le]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x - a‖])
  have hr_sq : ∀ x, (r x) ^ 2 = ‖x - a‖ ^ 2 + δ ^ 2 := fun x => Real.sq_sqrt (by positivity)
  have hr_cont : Continuous r :=
    Real.continuous_sqrt.comp (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const)
  let V : Fin 3 → E3 → ℝ := fun α x => (x α - a α) / r x
  let dV : Fin 3 → E3 → ℝ := fun α x => 1 / r x - (x α - a α) ^ 2 / (r x) ^ 3
  have hV_sq_sum : ∀ x, ∑ α : Fin 3, (V α x) ^ 2 = ‖x - a‖ ^ 2 / (r x) ^ 2 := by
    intro x
    have hnorm : ‖x - a‖ ^ 2 = ∑ α : Fin 3, (x α - a α) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp [Real.norm_eq_abs, sq_abs]
    simp only [V, div_pow, ← Finset.sum_div, hnorm]
  have hV_sq_le_one : ∀ x, ∑ α : Fin 3, (V α x) ^ 2 ≤ 1 := by
    intro x
    rw [hV_sq_sum, div_le_one (pow_pos (hr_pos x) 2), hr_sq]
    linarith [sq_nonneg δ]
  have hV_abs_le : ∀ α x, |V α x| ≤ 1 := by
    intro α x
    have h1 : (V α x) ^ 2 ≤ ∑ β : Fin 3, (V β x) ^ 2 :=
      Finset.single_le_sum (fun β _ => sq_nonneg (V β x)) (Finset.mem_univ α)
    have h2 : (V α x) ^ 2 ≤ 1 := h1.trans (hV_sq_le_one x)
    nlinarith [sq_abs (V α x)]
  have hdV_bounds : ∀ α x, 0 ≤ dV α x ∧ dV α x ≤ 1 / δ := by
    intro α x
    have hrx := hr_pos x
    have hxa : (x α - a α) ^ 2 ≤ (r x) ^ 2 := by
      have h1 : (x α - a α) ^ 2 ≤ ∑ β : Fin 3, (x β - a β) ^ 2 :=
        Finset.single_le_sum (f := fun β : Fin 3 => (x β - a β) ^ 2)
          (fun β _ => sq_nonneg _) (Finset.mem_univ α)
      have hnorm : ‖x - a‖ ^ 2 = ∑ β : Fin 3, (x β - a β) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun β _ => by simp [Real.norm_eq_abs, sq_abs]
      rw [hr_sq, hnorm]
      linarith [sq_nonneg δ]
    constructor
    · simp only [dV]
      rw [sub_nonneg, div_le_div_iff₀ (pow_pos hrx 3) hrx]
      nlinarith
    · simp only [dV]
      have hsub : 1 / r x - (x α - a α) ^ 2 / (r x) ^ 3 ≤ 1 / r x :=
        sub_le_self _ (div_nonneg (sq_nonneg _) (pow_nonneg hrx.le 3))
      exact hsub.trans (one_div_le_one_div_of_le hδ (hr_ge x))
  have hV_cont_all : ∀ α : Fin 3, Continuous (V α) := fun α =>
    ((EuclideanSpace.proj α).continuous.sub continuous_const).div hr_cont (fun x => (hr_pos x).ne')
  have hdV_cont_all : ∀ α : Fin 3, Continuous (dV α) := fun α =>
    (continuous_const.div hr_cont fun x => (hr_pos x).ne').sub
      ((((EuclideanSpace.proj α).continuous.sub continuous_const).pow 2).div
        (hr_cont.pow 3) fun x => (pow_pos (hr_pos x) 3).ne')
  -- Integration by parts for each α : Fin 3
  have hibp : ∀ α : Fin 3,
      (∫ x, (dV α x * ‖u x‖ ^ 2 + V α x * (2 * (starRingEnd ℂ (u x) * v α x).re))) = 0 := by
    intro α
    let F : E3 → ℝ := fun x => V α x * ‖u x‖ ^ 2
    let dF : E3 → ℝ := fun x => dV α x * ‖u x‖ ^ 2 + V α x * (2 * (starRingEnd ℂ (u x) * v α x).re)
    have hV_cont : Continuous (V α) := hV_cont_all α
    have hdV_cont : Continuous (dV α) := hdV_cont_all α
    have hF_int : Integrable F := by
      refine hu_L2.norm.integrable_sq.mono' (hV_cont.aestronglyMeasurable.mul hu_L2.norm.integrable_sq.aestronglyMeasurable) ?_
      refine Eventually.of_forall fun x => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_left (sq_nonneg _) (hV_abs_le α x)
    have hdF1_int : Integrable (fun x => dV α x * ‖u x‖ ^ 2) := by
      refine (hu_L2.norm.integrable_sq.const_mul (1 / δ)).mono'
        (hdV_cont.aestronglyMeasurable.mul hu_L2.norm.integrable_sq.aestronglyMeasurable) ?_
      refine Eventually.of_forall fun x => ?_
      rw [norm_mul, Real.norm_of_nonneg (hdV_bounds α x).1, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hdV_bounds α x).2 (sq_nonneg _)
    have hdF2_int : Integrable (fun x => V α x * (2 * (starRingEnd ℂ (u x) * v α x).re)) := by
      have hprod := (memLp_two_integrable_norm_mul hu_L2 (hv_L2 α)).const_mul 2
      have hmeas : AEStronglyMeasurable (fun x => V α x * (2 * (starRingEnd ℂ (u x) * v α x).re)) volume :=
        hV_cont.aestronglyMeasurable.mul
          (Complex.reCLM.continuous.comp_aestronglyMeasurable
            (memLp_two_integrable_conj_mul hu_L2 (hv_L2 α)).aestronglyMeasurable |>.const_mul 2)
      refine hprod.mono' hmeas ?_
      refine Eventually.of_forall fun x => ?_
      rw [norm_mul, Real.norm_eq_abs, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hre : ‖(starRingEnd ℂ (u x) * v α x).re‖ ≤ ‖u x‖ * ‖v α x‖ := by
        calc ‖(starRingEnd ℂ (u x) * v α x).re‖
            ≤ ‖starRingEnd ℂ (u x) * v α x‖ := Complex.abs_re_le_norm _
          _ = ‖u x‖ * ‖v α x‖ := by simp
      calc |V α x| * (2 * ‖(starRingEnd ℂ (u x) * v α x).re‖)
          ≤ 1 * (2 * (‖u x‖ * ‖v α x‖)) :=
            mul_le_mul (hV_abs_le α x) (mul_le_mul_of_nonneg_left hre (by norm_num))
              (by positivity) (by norm_num)
        _ = 2 * (‖u x‖ * ‖v α x‖) := one_mul _
    refine integral_eq_zero_of_partial_hasDerivAt α hF_int (hdF1_int.add hdF2_int) ?_
    intro x
    -- Derivative of t ↦ V α (x + t • e_α) at 0
    have hV_deriv : HasDerivAt (fun t : ℝ => V α (x + t • EuclideanSpace.single α (1 : ℝ))) (dV α x) 0 := by
      have hcoord : ∀ t : ℝ, (x + t • EuclideanSpace.single α (1 : ℝ)) α - a α = (x α - a α) + t := by
        intro t; simp; ring
      have hnorm_sq : ∀ t : ℝ, ‖(x + t • EuclideanSpace.single α (1 : ℝ)) - a‖ ^ 2 =
          ‖x - a‖ ^ 2 + 2 * (x α - a α) * t + t ^ 2 := by
        intro t
        have heq : (x + t • EuclideanSpace.single α (1 : ℝ)) - a =
            (x - a) + t • EuclideanSpace.single α (1 : ℝ) := by abel
        rw [heq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have h1 : ∀ β : Fin 3, ‖((x - a) + t • EuclideanSpace.single α (1 : ℝ)) β‖ ^ 2 =
            ‖(x - a) β‖ ^ 2 + (if β = α then 2 * (x α - a α) * t + t ^ 2 else 0) := by
          intro β
          by_cases hβα : β = α
          · subst hβα
            simp [Real.norm_eq_abs, sq_abs]
            ring
          · simp [hβα]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      have hfn : (fun t : ℝ => V α (x + t • EuclideanSpace.single α (1 : ℝ))) =
          (fun t : ℝ => ((x α - a α) + t) / Real.sqrt (‖x - a‖ ^ 2 + 2 * (x α - a α) * t + t ^ 2 + δ ^ 2)) := by
        ext t; simp only [V, r, hcoord t, hnorm_sq t]
      rw [hfn]
      have hnum : HasDerivAt (fun t : ℝ => (x α - a α) + t) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (x α - a α)
      have hpoly : HasDerivAt (fun t : ℝ => ‖x - a‖ ^ 2 + 2 * (x α - a α) * t + t ^ 2 + δ ^ 2)
          (2 * (x α - a α)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => ‖x - a‖ ^ 2 + 2 * (x α - a α) * t)
            (2 * (x α - a α) * 1) 0 :=
          ((hasDerivAt_id (0 : ℝ)).const_mul (2 * (x α - a α))).const_add (‖x - a‖ ^ 2)
        have h2 : HasDerivAt (fun t : ℝ => t ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 :=
          hasDerivAt_pow 2 (0 : ℝ)
        have h3 := (h1.add h2).add_const (δ ^ 2)
        exact h3.congr_deriv (by simp)
      have hpos0 : ‖x - a‖ ^ 2 + 2 * (x α - a α) * 0 + (0 : ℝ) ^ 2 + δ ^ 2 ≠ 0 := by
        simp; positivity
      have hden := hpoly.sqrt hpos0
      have hdiv := hnum.div hden (by
        have hpos' : 0 < ‖x - a‖ ^ 2 + 2 * (x α - a α) * 0 + (0 : ℝ) ^ 2 + δ ^ 2 := by
          simp; positivity
        exact (Real.sqrt_pos.2 hpos').ne')
      refine hdiv.congr_deriv ?_
      have hrx : 0 < r x := hr_pos x
      have hsq : Real.sqrt (‖x - a‖ ^ 2 + 2 * (x α - a α) * 0 + (0 : ℝ) ^ 2 + δ ^ 2) = r x := by
        simp [r]
      rw [hsq]
      simp only [dV, add_zero, one_mul]
      field_simp [hrx.ne']
    -- Derivative of t ↦ ‖u (x + t • e_α)‖² at 0
    have hu_deriv : HasDerivAt (fun t : ℝ => ‖u (x + t • EuclideanSpace.single α (1 : ℝ))‖ ^ 2)
        (2 * (starRingEnd ℂ (u x) * v α x).re) 0 := by
      have h1 := bump_conv_hasDerivAt_coord b hf α x
      have hre : HasDerivAt (fun t : ℝ => (u (x + t • EuclideanSpace.single α (1 : ℝ))).re) (v α x).re 0 :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h1
      have him : HasDerivAt (fun t : ℝ => (u (x + t • EuclideanSpace.single α (1 : ℝ))).im) (v α x).im 0 :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h1
      have hsq : (fun t : ℝ => ‖u (x + t • EuclideanSpace.single α (1 : ℝ))‖ ^ 2) =
          (fun t : ℝ => (u (x + t • EuclideanSpace.single α (1 : ℝ))).re ^ 2 +
            (u (x + t • EuclideanSpace.single α (1 : ℝ))).im ^ 2) := by
        ext t
        rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      rw [hsq]
      have h2 := (hre.pow 2).add (him.pow 2)
      refine h2.congr_deriv ?_
      simp only [zero_smul, add_zero, Nat.cast_ofNat, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]
      ring
    have hmul := hV_deriv.mul hu_deriv
    refine hmul.congr_deriv ?_
    simp only [zero_smul, add_zero]
  -- Sum hibp over α and apply pointwise inequalities
  have hint_each : ∀ α : Fin 3, Integrable (fun x => dV α x * ‖u x‖ ^ 2 + V α x * (2 * (starRingEnd ℂ (u x) * v α x).re)) := by
    intro α
    have hV_cont : Continuous (V α) := hV_cont_all α
    have hdV_cont : Continuous (dV α) := hdV_cont_all α
    refine Integrable.add ?_ ?_
    · refine (hu_L2.norm.integrable_sq.const_mul (1 / δ)).mono'
        (hdV_cont.aestronglyMeasurable.mul hu_L2.norm.integrable_sq.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hdV_bounds α x).1, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hdV_bounds α x).2 (sq_nonneg _)
    · refine ((memLp_two_integrable_norm_mul hu_L2 (hv_L2 α)).const_mul 2).mono'
        (hV_cont.aestronglyMeasurable.mul
          ((Complex.reCLM.continuous.comp_aestronglyMeasurable
            (memLp_two_integrable_conj_mul hu_L2 (hv_L2 α)).aestronglyMeasurable).const_mul 2))
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_eq_abs, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hre : ‖(starRingEnd ℂ (u x) * v α x).re‖ ≤ ‖u x‖ * ‖v α x‖ :=
        (Complex.abs_re_le_norm _).trans_eq (by simp)
      calc |V α x| * (2 * ‖(starRingEnd ℂ (u x) * v α x).re‖)
          ≤ 1 * (2 * (‖u x‖ * ‖v α x‖)) :=
            mul_le_mul (hV_abs_le α x) (mul_le_mul_of_nonneg_left hre (by norm_num))
              (by positivity) (by norm_num)
        _ = 2 * (‖u x‖ * ‖v α x‖) := one_mul _
  have hsum_zero : (∫ x, ∑ α : Fin 3, (dV α x * ‖u x‖ ^ 2 + V α x * (2 * (starRingEnd ℂ (u x) * v α x).re))) = 0 := by
    rw [integral_finsetSum Finset.univ (fun α _ => hint_each α)]
    exact Finset.sum_eq_zero fun α _ => hibp α
  -- Pointwise lower bound on the integrand
  have hpt_ineq : ∀ x : E3,
      2 * (‖u x‖ ^ 2 / r x) - c * ‖u x‖ ^ 2 - (1 / c) * (∑ α : Fin 3, ‖v α x‖ ^ 2) ≤
      ∑ α : Fin 3, (dV α x * ‖u x‖ ^ 2 + V α x * (2 * (starRingEnd ℂ (u x) * v α x).re)) := by
    intro x
    have hdiv_ge : 2 / r x ≤ ∑ α : Fin 3, dV α x := by
      have hnorm : ‖x - a‖ ^ 2 = ∑ α : Fin 3, (x α - a α) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun α _ => by simp [Real.norm_eq_abs, sq_abs]
      have hsum : ∑ α : Fin 3, dV α x = 3 / r x - ‖x - a‖ ^ 2 / (r x) ^ 3 := by
        simp only [dV, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_ofNat, ← Finset.sum_div, hnorm]
        ring
      rw [hsum]
      have hrx := hr_pos x
      have hsq := hr_sq x
      have h1 : ‖x - a‖ ^ 2 / (r x) ^ 3 ≤ 1 / r x := by
        rw [div_le_div_iff₀ (pow_pos hrx 3) hrx]
        nlinarith [sq_nonneg δ]
      have h32 : 3 / r x - 2 / r x = 1 / r x := by ring
      linarith
    have hcross : ∀ α : Fin 3,
        -(c * (V α x) ^ 2 * ‖u x‖ ^ 2 + (1 / c) * ‖v α x‖ ^ 2) ≤
        V α x * (2 * (starRingEnd ℂ (u x) * v α x).re) := by
      intro α
      have hre : |(starRingEnd ℂ (u x) * v α x).re| ≤ ‖u x‖ * ‖v α x‖ := by
        simpa [Real.norm_eq_abs, norm_mul] using Complex.abs_re_le_norm (starRingEnd ℂ (u x) * v α x)
      have habs : |V α x * (2 * (starRingEnd ℂ (u x) * v α x).re)| ≤
          2 * (|V α x| * ‖u x‖) * ‖v α x‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have := mul_le_mul_of_nonneg_left hre (by positivity : 0 ≤ |V α x| * 2)
        linarith
      have hamgm : 2 * (|V α x| * ‖u x‖) * ‖v α x‖ ≤
          c * (V α x) ^ 2 * ‖u x‖ ^ 2 + (1 / c) * ‖v α x‖ ^ 2 := by
        have hsq : 0 ≤ (c * (|V α x| * ‖u x‖) - ‖v α x‖) ^ 2 := sq_nonneg _
        have h1 : c * (2 * (|V α x| * ‖u x‖) * ‖v α x‖) ≤
            c * (c * (V α x) ^ 2 * ‖u x‖ ^ 2 + (1 / c) * ‖v α x‖ ^ 2) := by
          have hc1 : c * (1 / c) = 1 := by field_simp [hc.ne']
          have hv2 : |V α x| ^ 2 = (V α x) ^ 2 := sq_abs _
          have hmul_eq : c * (c * (V α x) ^ 2 * ‖u x‖ ^ 2 + (1 / c) * ‖v α x‖ ^ 2) =
              c ^ 2 * (|V α x| ^ 2 * ‖u x‖ ^ 2) + ‖v α x‖ ^ 2 := by
            rw [mul_add, ← mul_assoc c (1 / c), hc1, one_mul, hv2]; ring
          rw [hmul_eq]
          nlinarith
        exact le_of_mul_le_mul_left h1 hc
      linarith [neg_abs_le (V α x * (2 * (starRingEnd ℂ (u x) * v α x).re))]
    have hsum1 : 2 * (‖u x‖ ^ 2 / r x) ≤ ∑ α : Fin 3, dV α x * ‖u x‖ ^ 2 := by
      rw [← Finset.sum_mul]
      have hmul := mul_le_mul_of_nonneg_right hdiv_ge (sq_nonneg ‖u x‖)
      have heq : 2 * (‖u x‖ ^ 2 / r x) = 2 / r x * ‖u x‖ ^ 2 := by ring
      linarith
    have hsum2 : -(c * ‖u x‖ ^ 2 + (1 / c) * ∑ α : Fin 3, ‖v α x‖ ^ 2) ≤
        ∑ α : Fin 3, V α x * (2 * (starRingEnd ℂ (u x) * v α x).re) := by
      calc -(c * ‖u x‖ ^ 2 + (1 / c) * ∑ α : Fin 3, ‖v α x‖ ^ 2)
          ≤ -(c * (∑ α : Fin 3, (V α x) ^ 2) * ‖u x‖ ^ 2 + (1 / c) * ∑ α : Fin 3, ‖v α x‖ ^ 2) := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hV_sq_le_one x) hc.le)
              (sq_nonneg ‖u x‖)
            linarith
        _ = ∑ α : Fin 3, -(c * (V α x) ^ 2 * ‖u x‖ ^ 2 + (1 / c) * ‖v α x‖ ^ 2) := by
            simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.sum_mul]
        _ ≤ ∑ α : Fin 3, V α x * (2 * (starRingEnd ℂ (u x) * v α x).re) :=
            Finset.sum_le_sum fun α _ => hcross α
    rw [Finset.sum_add_distrib]
    linarith
  -- Integrate hpt_ineq
  have h_ur_int : Integrable (fun x => ‖u x‖ ^ 2 / r x) := by
    have hmeas : AEStronglyMeasurable (fun x : E3 => ‖u x‖ ^ 2 / r x) volume := by
      simp_rw [div_eq_mul_inv]
      exact hu_L2.norm.integrable_sq.aestronglyMeasurable.mul
        (hr_cont.inv₀ fun x => (hr_pos x).ne').aestronglyMeasurable
    refine (hu_L2.norm.integrable_sq.const_mul (1 / δ)).mono' hmeas
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hr_pos x).le), div_eq_mul_inv, mul_comm,
      one_div]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hr_ge x)) (sq_nonneg _)
  have h_vsum_int : Integrable (fun x => ∑ α : Fin 3, ‖v α x‖ ^ 2) :=
    integrable_finsetSum Finset.univ fun α _ => (hv_L2 α).norm.integrable_sq
  have h_lhs1_int : Integrable (fun x => 2 * (‖u x‖ ^ 2 / r x) - c * ‖u x‖ ^ 2) :=
    (h_ur_int.const_mul 2).sub (hu_L2.norm.integrable_sq.const_mul c)
  have h_lhs_int : Integrable (fun x => (2 * (‖u x‖ ^ 2 / r x) - c * ‖u x‖ ^ 2) -
      (1 / c) * (∑ α : Fin 3, ‖v α x‖ ^ 2)) :=
    h_lhs1_int.sub (h_vsum_int.const_mul (1 / c))
  have h_rhs_int : Integrable (fun x => ∑ α : Fin 3,
      (dV α x * ‖u x‖ ^ 2 + V α x * (2 * (starRingEnd ℂ (u x) * v α x).re))) :=
    integrable_finsetSum Finset.univ fun α _ => hint_each α
  have h_int_le := integral_mono h_lhs_int h_rhs_int hpt_ineq
  rw [hsum_zero, integral_sub h_lhs1_int (h_vsum_int.const_mul (1 / c)),
    integral_sub (h_ur_int.const_mul 2) (hu_L2.norm.integrable_sq.const_mul c),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ (fun α _ => (hv_L2 α).norm.integrable_sq)] at h_int_le
  have hv_sum_le : (∑ α : Fin 3, ∫ x, ‖v α x‖ ^ 2) ≤ ∑ α : Fin 3, ∫ x, ‖g α x‖ ^ 2 :=
    Finset.sum_le_sum fun α _ => hv_le α
  have h1 : 2 * (∫ x, ‖u x‖ ^ 2 / r x) ≤
      c * (∫ x, ‖f x‖ ^ 2) + (1 / c) * (∑ α : Fin 3, ∫ x, ‖g α x‖ ^ 2) := by
    have hmul1 : c * (∫ x, ‖u x‖ ^ 2) ≤ c * (∫ x, ‖f x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hu_le hc.le
    have hmul2 : (1 / c) * (∑ α : Fin 3, ∫ x, ‖v α x‖ ^ 2) ≤
        (1 / c) * (∑ α : Fin 3, ∫ x, ‖g α x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hv_sum_le (by positivity)
    linarith
  have hdiv2 : (c / 2) * (∫ x, ‖f x‖ ^ 2) + (1 / (2 * c)) * (∑ α : Fin 3, ∫ x, ‖g α x‖ ^ 2) =
      (c * (∫ x, ‖f x‖ ^ 2) + (1 / c) * (∑ α : Fin 3, ∫ x, ‖g α x‖ ^ 2)) / 2 := by
    ring
  rw [hdiv2]
  linarith

-- Step 2.5: Pass to the limit via Fatou's lemma
lemma coulomb_grad_bound_param {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (hf : IsH1 f g) (a : E3)
    {c : ℝ} (hc : 0 < c) :
    Integrable (fun x => ‖f x‖ ^ 2 / ‖x - a‖) ∧
    (∫ x, ‖f x‖ ^ 2 / ‖x - a‖) ≤
      (c / 2) * (∫ x, ‖f x‖ ^ 2) + (1 / (2 * c)) * (∑ α : Fin 3, ∫ x, ‖g α x‖ ^ 2) := by
  let b : ℕ → ContDiffBump (0 : E3) := fun n =>
    { rIn := 1 / (2 * ((n : ℝ) + 1))
      rOut := 1 / ((n : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hn]
        linarith }
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δ n := fun n => by positivity
  let u : ℕ → E3 → ℂ := fun n => (b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have h_rOut_tendsto : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h_ratio : ∀ᶠ n in atTop, (b n).rOut ≤ 2 * (b n).rIn := by
    refine Eventually.of_forall fun n => ?_
    simp only [b]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp [hn.ne']
    linarith
  have h_ae_tendsto : ∀ᵐ x : E3, Tendsto (fun n => u n x) atTop (𝓝 (f x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (μ := volume) (φ := b) (K := 2) h_rOut_tendsto h_ratio (hf.1.locallyIntegrable (by norm_num))
  have h_ae_ne : ∀ᵐ x : E3, x ≠ a := by
    rw [ae_iff]
    have : {x : E3 | ¬ x ≠ a} = {a} := by ext x; simp
    rw [this]
    exact measure_singleton a
  let B : ℝ := (c / 2) * (∫ x, ‖f x‖ ^ 2) + (1 / (2 * c)) * (∑ α : Fin 3, ∫ x, ‖g α x‖ ^ 2)
  have hB_nonneg : 0 ≤ B := by
    have h1 : 0 ≤ ∫ x, ‖f x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have h2 : 0 ≤ ∑ α : Fin 3, ∫ x, ‖g α x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    positivity
  let F : ℕ → E3 → ENNReal := fun n x =>
    ENNReal.ofReal (‖u n x‖ ^ 2 / Real.sqrt (‖x - a‖ ^ 2 + (δ n) ^ 2))
  have hF_meas : ∀ n, AEMeasurable (F n) volume := by
    intro n
    have hu_cont : Continuous (u n) :=
      (b n).hasCompactSupport_normed.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (b n).continuous_normed (hf.1.locallyIntegrable (by norm_num))
    have hr_cont : Continuous (fun x : E3 => Real.sqrt (‖x - a‖ ^ 2 + (δ n) ^ 2)) :=
      Real.continuous_sqrt.comp (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const)
    exact ((hu_cont.norm.pow 2).div hr_cont fun x =>
      (Real.sqrt_pos.2 (by positivity)).ne').measurable.ennreal_ofReal.aemeasurable
  have hF_bound : ∀ n, (∫⁻ x, F n x) ≤ ENNReal.ofReal B := by
    intro n
    have hreg := regularized_coulomb_bound (b n) hf a (hδ_pos n) hc
    have hu_L2 : MemLp (u n) 2 := (bump_conv_memLp_and_norm_sq_le (b n) hf.1).1
    have h_int : Integrable (fun x => ‖u n x‖ ^ 2 / Real.sqrt (‖x - a‖ ^ 2 + (δ n) ^ 2)) := by
      have hr_cont : Continuous (fun x : E3 => Real.sqrt (‖x - a‖ ^ 2 + (δ n) ^ 2)) :=
        Real.continuous_sqrt.comp (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const)
      have hmeas : AEStronglyMeasurable (fun x : E3 => ‖u n x‖ ^ 2 / Real.sqrt (‖x - a‖ ^ 2 + (δ n) ^ 2)) volume := by
        simp_rw [div_eq_mul_inv]
        exact hu_L2.norm.integrable_sq.aestronglyMeasurable.mul
          (hr_cont.inv₀ fun x => (Real.sqrt_pos.2 (by positivity)).ne').aestronglyMeasurable
      refine (hu_L2.norm.integrable_sq.const_mul (1 / δ n)).mono' hmeas
        (Eventually.of_forall fun x => ?_)
      have hr_ge : δ n ≤ Real.sqrt (‖x - a‖ ^ 2 + (δ n) ^ 2) := by
        conv_lhs => rw [← Real.sqrt_sq (hδ_pos n).le]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x - a‖])
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)), div_eq_mul_inv,
        mul_comm, one_div]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (hδ_pos n) hr_ge) (sq_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal h_int (Eventually.of_forall fun _ =>
      div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hreg
  have h_lim : ∀ᵐ x : E3, Tendsto (fun n => F n x) atTop (𝓝 (ENNReal.ofReal (‖f x‖ ^ 2 / ‖x - a‖))) := by
    filter_upwards [h_ae_tendsto, h_ae_ne] with x hux hxa
    have hpos : 0 < ‖x - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hxa)
    have hnum : Tendsto (fun n => ‖u n x‖ ^ 2) atTop (𝓝 (‖f x‖ ^ 2)) :=
      (hux.norm).pow 2
    have hden : Tendsto (fun n => Real.sqrt (‖x - a‖ ^ 2 + (δ n) ^ 2)) atTop (𝓝 ‖x - a‖) := by
      have h1 : Tendsto (fun n => ‖x - a‖ ^ 2 + (δ n) ^ 2) atTop (𝓝 (‖x - a‖ ^ 2 + 0 ^ 2)) :=
        tendsto_const_nhds.add (h_rOut_tendsto.pow 2)
      rw [zero_pow two_ne_zero, add_zero] at h1
      simpa [Real.sqrt_sq (norm_nonneg _)] using h1.sqrt
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hnum.div hden hpos.ne')
  have h_fatou : (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 / ‖x - a‖)) ≤ ENNReal.ofReal B := by
    calc (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 / ‖x - a‖))
        = ∫⁻ x, liminf (fun n => F n x) atTop := by
          refine lintegral_congr_ae ?_
          filter_upwards [h_lim] with x hx
          exact hx.liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, F n x) atTop := lintegral_liminf_le' hF_meas
      _ ≤ ENNReal.ofReal B := by
          exact liminf_le_of_frequently_le' (Eventually.of_forall hF_bound).frequently
  have h_int : Integrable (fun x => ‖f x‖ ^ 2 / ‖x - a‖) := by
    have hmeas : AEStronglyMeasurable (fun x : E3 => ‖f x‖ ^ 2 / ‖x - a‖) volume := by
      simp_rw [div_eq_mul_inv]
      exact hf.1.norm.integrable_sq.aestronglyMeasurable.mul
        ((measurable_inv.comp (continuous_id.sub continuous_const).norm.measurable).aestronglyMeasurable)
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (norm_nonneg _))]
    exact lt_of_le_of_lt h_fatou ENNReal.ofReal_lt_top
  refine ⟨h_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h_int
    (Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (norm_nonneg _))] at h_fatou
  exact (ENNReal.ofReal_le_ofReal_iff hB_nonneg).1 h_fatou

lemma coulomb_grad_bound {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (hf : IsH1 f g) (a : E3) :
    Integrable (fun x => ‖f x‖ ^ 2 / ‖x - a‖) ∧
    (∫ x, ‖f x‖ ^ 2 / ‖x - a‖) ≤
      Real.sqrt (∑ α : Fin 3, ∫ x, ‖g α x‖ ^ 2) * Real.sqrt (∫ x, ‖f x‖ ^ 2) := by
  have h1 := coulomb_grad_bound_param hf a one_pos
  refine ⟨h1.1, ?_⟩
  set A : ℝ := ∫ x, ‖f x‖ ^ 2
  set B : ℝ := ∑ α : Fin 3, ∫ x, ‖g α x‖ ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  by_cases hA0 : A = 0
  · -- If A = 0, then f = 0 a.e., or simply let c → ∞
    have hle : ∀ c : ℝ, 0 < c → (∫ x, ‖f x‖ ^ 2 / ‖x - a‖) ≤ (1 / (2 * c)) * B := by
      intro c hc
      have := (coulomb_grad_bound_param hf a hc).2
      simpa [A, B, hA0] using this
    have hnonpos : (∫ x, ‖f x‖ ^ 2 / ‖x - a‖) ≤ 0 := by
      by_contra hpos
      push Not at hpos
      set I := ∫ x, ‖f x‖ ^ 2 / ‖x - a‖
      have hc : 0 < (B + 1) / I := by positivity
      have := hle ((B + 1) / I) hc
      have : (1 / (2 * ((B + 1) / I))) * B = I * (B / (2 * (B + 1))) := by
        field_simp [hpos.ne', (by linarith : B + 1 ≠ 0)]
      have hlt : B / (2 * (B + 1)) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      nlinarith
    simpa [A, hA0] using hnonpos
  · by_cases hB0 : B = 0
    · have hle : ∀ c : ℝ, 0 < c → (∫ x, ‖f x‖ ^ 2 / ‖x - a‖) ≤ (c / 2) * A := by
        intro c hc
        have := (coulomb_grad_bound_param hf a hc).2
        simpa [A, B, hB0] using this
      have hnonpos : (∫ x, ‖f x‖ ^ 2 / ‖x - a‖) ≤ 0 := by
        by_contra hpos
        push Not at hpos
        set I := ∫ x, ‖f x‖ ^ 2 / ‖x - a‖
        have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
        have hc : 0 < I / A := by positivity
        have := hle (I / A) hc
        have : (I / A) / 2 * A = I / 2 := by field_simp [hApos.ne']
        linarith
      simpa [B, hB0] using hnonpos
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      let c := Real.sqrt B / Real.sqrt A
      have hc : 0 < c := by positivity
      have h := (coulomb_grad_bound_param hf a hc).2
      have heq : (c / 2) * A + (1 / (2 * c)) * B = Real.sqrt B * Real.sqrt A := by
        have hAsq : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA
        have hBsq : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB
        have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.2 hApos).ne'
        have hsB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.2 hBpos).ne'
        simp only [c]
        field_simp [hsA, hsB]
        nlinarith [hAsq, hBsq]
      linarith

-- =========================================================================
-- Section 3: Coulomb Integrability and Positive Definiteness
-- =========================================================================

lemma isH1_conj {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (hf : IsH1 f g) :
    IsH1 (fun x => starRingEnd ℂ (f x)) (fun α x => starRingEnd ℂ (g α x)) := by
  refine ⟨memLp_two_conj hf.1, fun α => memLp_two_conj (hf.2.1 α), ?_⟩
  intro ψ hψ1 hψ2 α
  let ψ' : E3 → ℂ := fun x => starRingEnd ℂ (ψ x)
  have hψ'1 : ContDiff ℝ 1 ψ' := Complex.conjCLE.contDiff.comp hψ1
  have hψ'2 : HasCompactSupport ψ' := hψ2.comp_left (map_zero (starRingEnd ℂ))
  have hfd : ∀ x : E3,
      fderiv ℝ ψ' x (EuclideanSpace.single α (1 : ℝ)) =
      starRingEnd ℂ (fderiv ℝ ψ x (EuclideanSpace.single α (1 : ℝ))) := by
    intro x
    have h1 : HasFDerivAt ψ (fderiv ℝ ψ x) x := (hψ1.differentiable one_ne_zero x).hasFDerivAt
    have h2 : HasFDerivAt ψ' (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ ψ x)) x :=
      Complex.conjCLE.hasFDerivAt.comp x h1
    rw [h2.fderiv]
    rfl
  have hwk := hf.2.2 ψ' hψ'1 hψ'2 α
  have hcon := congrArg (starRingEnd ℂ) hwk
  rw [map_neg, ← integral_conj, ← integral_conj] at hcon
  simpa [ψ', hfd, map_mul] using hcon

lemma coulomb_norm_mul_integrable {f₁ f₂ : E3 → ℂ} {g₁ g₂ : Fin 3 → E3 → ℂ}
    (h₁ : IsH1 f₁ g₁) (h₂ : IsH1 f₂ g₂) (a : E3) :
    Integrable (fun x => ‖f₁ x‖ * ‖f₂ x‖ / ‖x - a‖) := by
  have hi₁ := (coulomb_grad_bound h₁ a).1
  have hi₂ := (coulomb_grad_bound h₂ a).1
  have hdom : Integrable (fun x => (‖f₁ x‖ ^ 2 / ‖x - a‖ + ‖f₂ x‖ ^ 2 / ‖x - a‖) / 2) :=
    (hi₁.add hi₂).div_const 2
  have hmeas : AEStronglyMeasurable (fun x : E3 => ‖f₁ x‖ * ‖f₂ x‖ / ‖x - a‖) volume := by
    simp_rw [div_eq_mul_inv]
    exact (h₁.1.norm.aestronglyMeasurable.mul h₂.1.norm.aestronglyMeasurable).mul
      (measurable_inv.comp (continuous_id.sub continuous_const).norm.measurable).aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))]
  have hsq : ‖f₁ x‖ * ‖f₂ x‖ ≤ (‖f₁ x‖ ^ 2 + ‖f₂ x‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖f₁ x‖ - ‖f₂ x‖)]
  have hdiv := div_le_div_of_nonneg_right hsq (norm_nonneg (x - a))
  simpa [add_div, div_div, mul_comm] using hdiv

lemma coulomb_mul_integrable {f₁ f₂ : E3 → ℂ} {g₁ g₂ : Fin 3 → E3 → ℂ}
    (h₁ : IsH1 f₁ g₁) (h₂ : IsH1 f₂ g₂) (a : E3) :
    Integrable (fun x => f₁ x * f₂ x / (‖x - a‖ : ℂ)) := by
  have hdom := coulomb_norm_mul_integrable h₁ h₂ a
  have hmeas : AEStronglyMeasurable (fun x : E3 => f₁ x * f₂ x / (‖x - a‖ : ℂ)) volume := by
    simp_rw [div_eq_mul_inv]
    exact (h₁.1.aestronglyMeasurable.mul h₂.1.aestronglyMeasurable).mul
      (measurable_inv.comp (Complex.continuous_ofReal.comp
        (continuous_id.sub continuous_const).norm).measurable).aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun x => ?_)
  simp [Complex.norm_real]

lemma coulomb_prod_integrable_sq {u v : E3 → ℂ} {gv : Fin 3 → E3 → ℂ}
    (hu : MemLp u 2) (hv : IsH1 v gv) :
    Integrable (fun p : E3 × E3 => ‖u p.1‖ ^ 2 * ‖v p.2‖ ^ 2 / dist p.1 p.2)
      (volume.prod volume) := by
  let C : ℝ := Real.sqrt (∑ α : Fin 3, ∫ y, ‖gv α y‖ ^ 2) * Real.sqrt (∫ y, ‖v y‖ ^ 2)
  have hmeas : AEStronglyMeasurable
      (fun p : E3 × E3 => ‖u p.1‖ ^ 2 * ‖v p.2‖ ^ 2 / dist p.1 p.2) (volume.prod volume) := by
    simp_rw [div_eq_mul_inv]
    have h1 : AEStronglyMeasurable (fun p : E3 × E3 => ‖u p.1‖ ^ 2) (volume.prod volume) :=
      hu.norm.integrable_sq.aestronglyMeasurable.comp_fst
    have h2 : AEStronglyMeasurable (fun p : E3 × E3 => ‖v p.2‖ ^ 2) (volume.prod volume) :=
      hv.1.norm.integrable_sq.aestronglyMeasurable.comp_snd
    have h3 : AEStronglyMeasurable (fun p : E3 × E3 => (dist p.1 p.2)⁻¹) (volume.prod volume) :=
      (measurable_inv.comp continuous_dist.measurable).aestronglyMeasurable
    exact (h1.mul h2).mul h3
  rw [integrable_prod_iff hmeas]
  constructor
  · refine Eventually.of_forall fun x => ?_
    have hi := (coulomb_grad_bound hv x).1.const_mul (‖u x‖ ^ 2)
    refine hi.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [dist_comm, dist_eq_norm, mul_div_assoc]
  · have hmeas_int : AEStronglyMeasurable
        (fun x : E3 => ∫ y : E3, ‖‖u x‖ ^ 2 * ‖v y‖ ^ 2 / dist x y‖) volume :=
      hmeas.norm.integral_prod_right'
    refine (hu.norm.integrable_sq.const_mul C).mono' hmeas_int (Eventually.of_forall fun x => ?_)
    have hnn : ∀ y : E3, 0 ≤ ‖u x‖ ^ 2 * ‖v y‖ ^ 2 / dist x y :=
      fun y => div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) dist_nonneg
    rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
    have heq : (∫ y : E3, ‖‖u x‖ ^ 2 * ‖v y‖ ^ 2 / dist x y‖) =
        ‖u x‖ ^ 2 * ∫ y : E3, ‖v y‖ ^ 2 / ‖y - x‖ := by
      trans ∫ y : E3, ‖u x‖ ^ 2 * (‖v y‖ ^ 2 / ‖y - x‖)
      · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [Real.norm_of_nonneg (hnn y), dist_comm, dist_eq_norm, mul_div_assoc]
      · exact integral_const_mul _ _
    rw [heq, mul_comm C]
    exact mul_le_mul_of_nonneg_left (coulomb_grad_bound hv x).2 (sq_nonneg _)

lemma coulomb_prod_integrable_four_norm {u₁ u₂ v₁ v₂ : E3 → ℂ} {gu₁ gu₂ gv₁ gv₂ : Fin 3 → E3 → ℂ}
    (hu₁ : IsH1 u₁ gu₁) (hu₂ : IsH1 u₂ gu₂) (hv₁ : IsH1 v₁ gv₁) (hv₂ : IsH1 v₂ gv₂) :
    Integrable (fun p : E3 × E3 => ‖u₁ p.1‖ * ‖u₂ p.1‖ * ‖v₁ p.2‖ * ‖v₂ p.2‖ / dist p.1 p.2)
      (volume.prod volume) := by
  have h11 := coulomb_prod_integrable_sq hu₁.1 hv₁
  have h12 := coulomb_prod_integrable_sq hu₁.1 hv₂
  have h21 := coulomb_prod_integrable_sq hu₂.1 hv₁
  have h22 := coulomb_prod_integrable_sq hu₂.1 hv₂
  have hdom : Integrable (fun p : E3 × E3 =>
      (‖u₁ p.1‖ ^ 2 * ‖v₁ p.2‖ ^ 2 / dist p.1 p.2 +
       ‖u₁ p.1‖ ^ 2 * ‖v₂ p.2‖ ^ 2 / dist p.1 p.2 +
       ‖u₂ p.1‖ ^ 2 * ‖v₁ p.2‖ ^ 2 / dist p.1 p.2 +
       ‖u₂ p.1‖ ^ 2 * ‖v₂ p.2‖ ^ 2 / dist p.1 p.2) / 4) (volume.prod volume) :=
    (((h11.add h12).add h21).add h22).div_const 4
  have hmeas : AEStronglyMeasurable
      (fun p : E3 × E3 => ‖u₁ p.1‖ * ‖u₂ p.1‖ * ‖v₁ p.2‖ * ‖v₂ p.2‖ / dist p.1 p.2)
      (volume.prod volume) := by
    simp_rw [div_eq_mul_inv]
    exact ((((hu₁.1.norm.aestronglyMeasurable.comp_fst.mul
      hu₂.1.norm.aestronglyMeasurable.comp_fst).mul
      hv₁.1.norm.aestronglyMeasurable.comp_snd).mul
      hv₂.1.norm.aestronglyMeasurable.comp_snd).mul
      (measurable_inv.comp continuous_dist.measurable).aestronglyMeasurable)
  refine hdom.mono' hmeas (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hu : ‖u₁ p.1‖ * ‖u₂ p.1‖ ≤ (‖u₁ p.1‖ ^ 2 + ‖u₂ p.1‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖u₁ p.1‖ - ‖u₂ p.1‖)]
  have hv : ‖v₁ p.2‖ * ‖v₂ p.2‖ ≤ (‖v₁ p.2‖ ^ 2 + ‖v₂ p.2‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖v₁ p.2‖ - ‖v₂ p.2‖)]
  have hmul : ‖u₁ p.1‖ * ‖u₂ p.1‖ * ‖v₁ p.2‖ * ‖v₂ p.2‖ ≤
      ((‖u₁ p.1‖ ^ 2 + ‖u₂ p.1‖ ^ 2) * (‖v₁ p.2‖ ^ 2 + ‖v₂ p.2‖ ^ 2)) / 4 := by
    have := mul_le_mul hu hv (by positivity) (by positivity)
    linarith
  have hdiv := div_le_div_of_nonneg_right hmul (dist_nonneg (x := p.1) (y := p.2))
  have hrhs : ((‖u₁ p.1‖ ^ 2 + ‖u₂ p.1‖ ^ 2) * (‖v₁ p.2‖ ^ 2 + ‖v₂ p.2‖ ^ 2)) / 4 / dist p.1 p.2 =
      (‖u₁ p.1‖ ^ 2 * ‖v₁ p.2‖ ^ 2 / dist p.1 p.2 +
       ‖u₁ p.1‖ ^ 2 * ‖v₂ p.2‖ ^ 2 / dist p.1 p.2 +
       ‖u₂ p.1‖ ^ 2 * ‖v₁ p.2‖ ^ 2 / dist p.1 p.2 +
       ‖u₂ p.1‖ ^ 2 * ‖v₂ p.2‖ ^ 2 / dist p.1 p.2) / 4 := by
    ring
  linarith

lemma coulomb_prod_integrable_four {u₁ u₂ v₁ v₂ : E3 → ℂ} {gu₁ gu₂ gv₁ gv₂ : Fin 3 → E3 → ℂ}
    (hu₁ : IsH1 u₁ gu₁) (hu₂ : IsH1 u₂ gu₂) (hv₁ : IsH1 v₁ gv₁) (hv₂ : IsH1 v₂ gv₂) :
    Integrable (fun p : E3 × E3 => (u₁ p.1 * u₂ p.1 * v₁ p.2 * v₂ p.2) / (dist p.1 p.2 : ℂ))
      (volume.prod volume) := by
  have hdom := coulomb_prod_integrable_four_norm hu₁ hu₂ hv₁ hv₂
  have hmeas : AEStronglyMeasurable
      (fun p : E3 × E3 => (u₁ p.1 * u₂ p.1 * v₁ p.2 * v₂ p.2) / (dist p.1 p.2 : ℂ))
      (volume.prod volume) := by
    simp_rw [div_eq_mul_inv]
    exact ((((hu₁.1.aestronglyMeasurable.comp_fst.mul
      hu₂.1.aestronglyMeasurable.comp_fst).mul
      hv₁.1.aestronglyMeasurable.comp_snd).mul
      hv₂.1.aestronglyMeasurable.comp_snd).mul
      (measurable_inv.comp (Complex.continuous_ofReal.comp continuous_dist).measurable).aestronglyMeasurable)
  refine hdom.mono' hmeas (Eventually.of_forall fun p => ?_)
  simp [Complex.norm_real, Real.norm_of_nonneg dist_nonneg]

lemma integral_gaussian_E3 {a : ℝ} (c : E3) :
    ∫ z : E3, Real.exp (-a * ‖z - c‖ ^ 2) = (Real.sqrt (Real.pi / a)) ^ 3 := by
  rw [integral_sub_right_eq_self (fun z : E3 => Real.exp (-a * ‖z‖ ^ 2)) c]
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  have heq : (fun x : Fin 3 → ℝ => Real.exp (-a * ‖MeasurableEquiv.toLp 2 (Fin 3 → ℝ) x‖ ^ 2)) =
      (fun x : Fin 3 → ℝ => ∏ i : Fin 3, Real.exp (-a * (x i) ^ 2)) := by
    ext x
    rw [← Real.exp_sum, ← Finset.mul_sum]
    congr 2
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [heq, integral_fintype_prod_volume_eq_pow (fun r : ℝ => Real.exp (-a * r ^ 2)),
    Fintype.card_fin, integral_gaussian]

lemma parallelogram_E3 (x y z : E3) :
    ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2 =
      2 * ‖z - ((1 / 2 : ℝ) • (x + y))‖ ^ 2 + (1 / 2) * dist x y ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  ring

lemma gaussian_conv_identity {t : ℝ} (ht : t ≠ 0) (x y : E3) :
    Real.exp (-(t ^ 2) * dist x y ^ 2) =
      (Real.sqrt (Real.pi / (4 * t ^ 2)))⁻¹ ^ 3 *
        ∫ z : E3, Real.exp (-2 * t ^ 2 * ‖x - z‖ ^ 2) * Real.exp (-2 * t ^ 2 * ‖y - z‖ ^ 2) := by
  have hpt : ∀ z : E3,
      Real.exp (-2 * t ^ 2 * ‖x - z‖ ^ 2) * Real.exp (-2 * t ^ 2 * ‖y - z‖ ^ 2) =
      Real.exp (-(t ^ 2) * dist x y ^ 2) *
        Real.exp (-(4 * t ^ 2) * ‖z - ((1 / 2 : ℝ) • (x + y))‖ ^ 2) := by
    intro z
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hp := parallelogram_E3 x y z
    nlinarith
  simp_rw [hpt, integral_const_mul, integral_gaussian_E3]
  have hpos : 0 < Real.sqrt (Real.pi / (4 * t ^ 2)) :=
    Real.sqrt_pos.2 (div_pos Real.pi_pos (by positivity))
  field_simp [hpos.ne']

lemma gaussian_kernel_pos {t : ℝ} (ht : t ≠ 0) {f : E3 → ℂ} (hf1 : Integrable f) :
    0 ≤ (∫ x : E3, ∫ y : E3,
      f x * starRingEnd ℂ (f y) * (Real.exp (-(t ^ 2) * dist x y ^ 2) : ℂ)).re := by
  let C : ℝ := (Real.sqrt (Real.pi / (4 * t ^ 2)))⁻¹ ^ 3
  have hC : 0 < C := by
    have hpos : 0 < Real.sqrt (Real.pi / (4 * t ^ 2)) :=
      Real.sqrt_pos.2 (div_pos Real.pi_pos (by positivity))
    positivity
  let G : (E3 × E3) × E3 → ℂ := fun q =>
    f q.1.1 * starRingEnd ℂ (f q.1.2) *
      (Real.exp (-2 * t ^ 2 * ‖q.1.1 - q.2‖ ^ 2) : ℂ) *
      (Real.exp (-2 * t ^ 2 * ‖q.1.2 - q.2‖ ^ 2) : ℂ)
  have hG_meas : AEStronglyMeasurable G ((volume.prod volume).prod volume) := by
    have h1 : AEStronglyMeasurable (fun q : (E3 × E3) × E3 => f q.1.1)
        ((volume.prod volume).prod volume) :=
      (hf1.aestronglyMeasurable.comp_fst).comp_fst
    have h2 : AEStronglyMeasurable (fun q : (E3 × E3) × E3 => starRingEnd ℂ (f q.1.2))
        ((volume.prod volume).prod volume) :=
      ((Complex.continuous_conj.comp_aestronglyMeasurable hf1.aestronglyMeasurable).comp_snd).comp_fst
    have h3 : Continuous (fun q : (E3 × E3) × E3 =>
        (Real.exp (-2 * t ^ 2 * ‖q.1.1 - q.2‖ ^ 2) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (((continuous_fst.comp continuous_fst).sub continuous_snd).norm.pow 2)))
    have h4 : Continuous (fun q : (E3 × E3) × E3 =>
        (Real.exp (-2 * t ^ 2 * ‖q.1.2 - q.2‖ ^ 2) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (((continuous_snd.comp continuous_fst).sub continuous_snd).norm.pow 2)))
    exact ((h1.mul h2).mul h3.aestronglyMeasurable).mul h4.aestronglyMeasurable
  have h_inner_int : ∀ p : E3 × E3,
      Integrable (fun z : E3 => Real.exp (-2 * t ^ 2 * ‖p.1 - z‖ ^ 2) *
        Real.exp (-2 * t ^ 2 * ‖p.2 - z‖ ^ 2)) := by
    intro p
    have hpt : (fun z : E3 => Real.exp (-2 * t ^ 2 * ‖p.1 - z‖ ^ 2) *
        Real.exp (-2 * t ^ 2 * ‖p.2 - z‖ ^ 2)) =
        (fun z : E3 => Real.exp (-(t ^ 2) * dist p.1 p.2 ^ 2) *
          Real.exp (-(4 * t ^ 2) * ‖z - ((1 / 2 : ℝ) • (p.1 + p.2))‖ ^ 2)) := by
      ext z; rw [← Real.exp_add, ← Real.exp_add]; congr 1
      have hp := parallelogram_E3 p.1 p.2 z; nlinarith
    rw [hpt]
    refine Integrable.const_mul ?_ _
    have h1 : Integrable (fun z : E3 => Real.exp (-(4 * t ^ 2) * ‖z‖ ^ 2)) := by
      have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume volume :=
        PiLp.volume_preserving_toLp (Fin 3)
      rw [← hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
      have heq : ((fun z : E3 => Real.exp (-(4 * t ^ 2) * ‖z‖ ^ 2)) ∘
          MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) =
          (fun x : Fin 3 → ℝ => ∏ i : Fin 3, Real.exp (-(4 * t ^ 2) * (x i) ^ 2)) := by
        ext x
        simp only [Function.comp_apply]
        rw [← Real.exp_sum, ← Finset.mul_sum]
        congr 2
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact Integrable.fintype_prod (f := fun (_ : Fin 3) (r : ℝ) => Real.exp (-(4 * t ^ 2) * r ^ 2))
        (fun _ => integrable_exp_neg_mul_sq (by positivity))
    exact h1.comp_sub_right ((1 / 2 : ℝ) • (p.1 + p.2))
  have hG_int : Integrable G ((volume.prod volume).prod volume) := by
    rw [integrable_prod_iff hG_meas]
    constructor
    · refine Eventually.of_forall fun p => ?_
      have h1 := ((h_inner_int p).ofReal).const_mul (f p.1 * starRingEnd ℂ (f p.2))
      refine h1.congr (Eventually.of_forall fun z => ?_)
      simp [G, mul_assoc]
    · have hmeas_n : AEStronglyMeasurable (fun p : E3 × E3 => ∫ z : E3, ‖G (p, z)‖)
          (volume.prod volume) := hG_meas.norm.integral_prod_right'
      have hff : Integrable (fun p : E3 × E3 => ‖f p.1‖ * ‖f p.2‖) (volume.prod volume) :=
        hf1.norm.mul_prod hf1.norm
      refine (hff.const_mul C⁻¹).mono' hmeas_n (Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have heq : (∫ z : E3, ‖G (p, z)‖) =
          ‖f p.1‖ * ‖f p.2‖ * ∫ z : E3, Real.exp (-2 * t ^ 2 * ‖p.1 - z‖ ^ 2) *
            Real.exp (-2 * t ^ 2 * ‖p.2 - z‖ ^ 2) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [G, norm_mul, Complex.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
      rw [heq]
      have hconv := gaussian_conv_identity ht p.1 p.2
      have hval : (∫ z : E3, Real.exp (-2 * t ^ 2 * ‖p.1 - z‖ ^ 2) *
          Real.exp (-2 * t ^ 2 * ‖p.2 - z‖ ^ 2)) =
          C⁻¹ * Real.exp (-(t ^ 2) * dist p.1 p.2 ^ 2) := by
        have hCne : C ≠ 0 := hC.ne'
        have : C * (∫ z : E3, Real.exp (-2 * t ^ 2 * ‖p.1 - z‖ ^ 2) *
            Real.exp (-2 * t ^ 2 * ‖p.2 - z‖ ^ 2)) = Real.exp (-(t ^ 2) * dist p.1 p.2 ^ 2) :=
          hconv.symm
        calc (∫ z : E3, Real.exp (-2 * t ^ 2 * ‖p.1 - z‖ ^ 2) *
              Real.exp (-2 * t ^ 2 * ‖p.2 - z‖ ^ 2))
            = C⁻¹ * (C * ∫ z : E3, Real.exp (-2 * t ^ 2 * ‖p.1 - z‖ ^ 2) *
                Real.exp (-2 * t ^ 2 * ‖p.2 - z‖ ^ 2)) := by field_simp [hCne]
          _ = C⁻¹ * Real.exp (-(t ^ 2) * dist p.1 p.2 ^ 2) := by rw [this]
      rw [hval]
      have hexp_le : Real.exp (-(t ^ 2) * dist p.1 p.2 ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t, sq_nonneg (dist p.1 p.2)])
      have h1 : C⁻¹ * Real.exp (-(t ^ 2) * dist p.1 p.2 ^ 2) ≤ C⁻¹ := by
        nlinarith [inv_pos.2 hC]
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg (f p.1)) (norm_nonneg (f p.2)))
      linarith
  -- Compute LHS via Fubini
  have h_lhs_prod : Integrable (fun p : E3 × E3 =>
      f p.1 * starRingEnd ℂ (f p.2) * (Real.exp (-(t ^ 2) * dist p.1 p.2 ^ 2) : ℂ))
      (volume.prod volume) := by
    have hff : Integrable (fun p : E3 × E3 => ‖f p.1‖ * ‖f p.2‖) (volume.prod volume) :=
      hf1.norm.mul_prod hf1.norm
    have hmeas : AEStronglyMeasurable (fun p : E3 × E3 =>
        f p.1 * starRingEnd ℂ (f p.2) * (Real.exp (-(t ^ 2) * dist p.1 p.2 ^ 2) : ℂ))
        (volume.prod volume) :=
      (hf1.aestronglyMeasurable.comp_fst.mul
        (Complex.continuous_conj.comp_aestronglyMeasurable hf1.aestronglyMeasurable).comp_snd).mul
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (continuous_dist.pow 2)))).aestronglyMeasurable
    refine hff.mono' hmeas (Eventually.of_forall fun p => ?_)
    simp only [norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp_le : Real.exp (-(t ^ 2) * dist p.1 p.2 ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t, sq_nonneg (dist p.1 p.2)])
    exact mul_le_of_le_one_right (by positivity) hexp_le
  have heq1 : (∫ x : E3, ∫ y : E3,
      f x * starRingEnd ℂ (f y) * (Real.exp (-(t ^ 2) * dist x y ^ 2) : ℂ)) =
      (C : ℂ) * ∫ z : E3, ∫ p : E3 × E3, G (p, z) ∂(volume.prod volume) := by
    rw [← integral_prod _ h_lhs_prod]
    have hsub : (∫ p : E3 × E3,
        f p.1 * starRingEnd ℂ (f p.2) * (Real.exp (-(t ^ 2) * dist p.1 p.2 ^ 2) : ℂ)
        ∂(volume.prod volume)) =
        (C : ℂ) * ∫ p : E3 × E3, (∫ z : E3, G (p, z)) ∂(volume.prod volume) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      have hconv : Real.exp (-(t ^ 2) * dist p.1 p.2 ^ 2) =
          C * ∫ z : E3, Real.exp (-2 * t ^ 2 * ‖p.1 - z‖ ^ 2) *
            Real.exp (-2 * t ^ 2 * ‖p.2 - z‖ ^ 2) :=
        gaussian_conv_identity ht p.1 p.2
      rw [hconv, Complex.ofReal_mul]
      have hof : ((∫ z : E3, Real.exp (-2 * t ^ 2 * ‖p.1 - z‖ ^ 2) *
          Real.exp (-2 * t ^ 2 * ‖p.2 - z‖ ^ 2) : ℝ) : ℂ) =
          ∫ z : E3, ((Real.exp (-2 * t ^ 2 * ‖p.1 - z‖ ^ 2) *
            Real.exp (-2 * t ^ 2 * ‖p.2 - z‖ ^ 2) : ℝ) : ℂ) :=
        (Complex.ofRealCLM.integral_comp_comm (h_inner_int p)).symm
      rw [hof, mul_left_comm (f p.1 * starRingEnd ℂ (f p.2)) (C : ℂ)]
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [G]; push_cast; ring
    rw [hsub]
    congr 1
    rw [← integral_prod _ hG_int, integral_prod_symm _ hG_int]
  rw [heq1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine mul_nonneg hC.le ?_
  have hint_z : Integrable (fun z : E3 => ∫ p : E3 × E3, G (p, z) ∂(volume.prod volume)) volume :=
    hG_int.swap.integral_prod_left
  change 0 ≤ Complex.reCLM (∫ z : E3, ∫ p : E3 × E3, G (p, z) ∂(volume.prod volume))
  rw [← Complex.reCLM.integral_comp_comm hint_z]
  refine integral_nonneg fun z => ?_
  have hfac : (∫ p : E3 × E3, G (p, z) ∂(volume.prod volume)) =
      (∫ x : E3, f x * (Real.exp (-2 * t ^ 2 * ‖x - z‖ ^ 2) : ℂ)) *
      starRingEnd ℂ (∫ y : E3, f y * (Real.exp (-2 * t ^ 2 * ‖y - z‖ ^ 2) : ℂ)) := by
    have hmul : (fun p : E3 × E3 => G (p, z)) =
        (fun p : E3 × E3 => (f p.1 * (Real.exp (-2 * t ^ 2 * ‖p.1 - z‖ ^ 2) : ℂ)) *
          (starRingEnd ℂ (f p.2 * (Real.exp (-2 * t ^ 2 * ‖p.2 - z‖ ^ 2) : ℂ)))) := by
      ext p
      simp only [G, map_mul, Complex.conj_ofReal]
      ring
    rw [hmul]
    exact (integral_prod_mul
      (fun x : E3 => f x * (Real.exp (-2 * t ^ 2 * ‖x - z‖ ^ 2) : ℂ))
      (fun y : E3 => starRingEnd ℂ (f y * (Real.exp (-2 * t ^ 2 * ‖y - z‖ ^ 2) : ℂ)))).trans
      (by rw [integral_conj])
  change ((∫ p : E3 × E3, G (p, z) ∂(volume.prod volume)).re) ≥ 0
  rw [hfac]
  set w : ℂ := ∫ x : E3, f x * (Real.exp (-2 * t ^ 2 * ‖x - z‖ ^ 2) : ℂ)
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg w.re, sq_nonneg w.im]

lemma coulomb_kernel_pos {f : E3 → ℂ} (hf1 : Integrable f)
    (hf2 : Integrable (fun p : E3 × E3 => ‖f p.1‖ * ‖f p.2‖ / dist p.1 p.2)
      (volume.prod volume)) :
    0 ≤ (∫ x : E3, ∫ y : E3, f x * starRingEnd ℂ (f y) / (dist x y : ℂ)).re := by
  -- Diagonal has measure zero in E3 × E3
  have hae_ne : ∀ᵐ p : E3 × E3 ∂(volume.prod volume), p.1 ≠ p.2 := by
    rw [ae_iff]
    have hmeas_diag : MeasurableSet {p : E3 × E3 | ¬ p.1 ≠ p.2} := by
      have : {p : E3 × E3 | ¬ p.1 ≠ p.2} = {p : E3 × E3 | p.1 = p.2} := by ext p; simp
      rw [this]
      exact isClosed_diagonal.measurableSet
    rw [Measure.prod_apply hmeas_diag]
    have h0 : ∀ x : E3, volume (Prod.mk x ⁻¹' {p : E3 × E3 | ¬ p.1 ≠ p.2}) = 0 := by
      intro x
      have : Prod.mk x ⁻¹' {p : E3 × E3 | ¬ p.1 ≠ p.2} = {x} := by ext y; simp [eq_comm]
      rw [this]
      exact measure_singleton x
    simp only [h0, lintegral_zero]
  -- Joint integrability of H(p, t) = f(p.1) * conj(f(p.2)) * exp(-t² * dist(p.1,p.2)²)
  let H : (E3 × E3) × ℝ → ℂ := fun q =>
    f q.1.1 * starRingEnd ℂ (f q.1.2) * (Real.exp (-(q.2 ^ 2) * dist q.1.1 q.1.2 ^ 2) : ℂ)
  have hH_meas : AEStronglyMeasurable H ((volume.prod volume).prod volume) := by
    have h1 : AEStronglyMeasurable (fun q : (E3 × E3) × ℝ => f q.1.1)
        ((volume.prod volume).prod volume) := (hf1.aestronglyMeasurable.comp_fst).comp_fst
    have h2 : AEStronglyMeasurable (fun q : (E3 × E3) × ℝ => starRingEnd ℂ (f q.1.2))
        ((volume.prod volume).prod volume) :=
      ((Complex.continuous_conj.comp_aestronglyMeasurable hf1.aestronglyMeasurable).comp_snd).comp_fst
    have h3 : Continuous (fun q : (E3 × E3) × ℝ =>
        (Real.exp (-(q.2 ^ 2) * dist q.1.1 q.1.2 ^ 2) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        ((continuous_snd.pow 2).neg.mul ((continuous_dist.comp continuous_fst).pow 2)))
    exact (h1.mul h2).mul h3.aestronglyMeasurable
  have hH_int : Integrable H ((volume.prod volume).prod volume) := by
    rw [integrable_prod_iff hH_meas]
    constructor
    · filter_upwards [hae_ne] with p hp
      have hpos : 0 < dist p.1 p.2 ^ 2 := sq_pos_of_pos (dist_pos.2 hp)
      have hg : Integrable (fun t : ℝ => Real.exp (-(dist p.1 p.2 ^ 2) * t ^ 2)) :=
        integrable_exp_neg_mul_sq hpos
      have h1 := (hg.ofReal).const_mul (f p.1 * starRingEnd ℂ (f p.2))
      refine h1.congr (Eventually.of_forall fun t => ?_)
      dsimp only [H]
      rw [show -(dist p.1 p.2 ^ 2) * t ^ 2 = -(t ^ 2) * dist p.1 p.2 ^ 2 by ring]
      rfl
    · have hmeas_n : AEStronglyMeasurable (fun p : E3 × E3 => ∫ t : ℝ, ‖H (p, t)‖)
          (volume.prod volume) := hH_meas.norm.integral_prod_right'
      refine (hf2.const_mul (Real.sqrt Real.pi)).mono' hmeas_n ?_
      filter_upwards [hae_ne] with p hp
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hpos : 0 < dist p.1 p.2 := dist_pos.2 hp
      have heq : (∫ t : ℝ, ‖H (p, t)‖) =
          ‖f p.1‖ * ‖f p.2‖ * ∫ t : ℝ, Real.exp (-(dist p.1 p.2 ^ 2) * t ^ 2) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [H, norm_mul, Complex.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        congr 2; ring
      rw [heq, integral_gaussian (dist p.1 p.2 ^ 2), Real.sqrt_div Real.pi_pos.le,
        Real.sqrt_sq hpos.le]
      have : ‖f p.1‖ * ‖f p.2‖ * (Real.sqrt Real.pi / dist p.1 p.2) =
          Real.sqrt Real.pi * (‖f p.1‖ * ‖f p.2‖ / dist p.1 p.2) := by ring
      linarith
  have h_prod_int : Integrable (fun p : E3 × E3 =>
      f p.1 * starRingEnd ℂ (f p.2) / (dist p.1 p.2 : ℂ)) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : E3 × E3 =>
        f p.1 * starRingEnd ℂ (f p.2) / (dist p.1 p.2 : ℂ)) (volume.prod volume) := by
      simp_rw [div_eq_mul_inv]
      exact (hf1.aestronglyMeasurable.comp_fst.mul
        (Complex.continuous_conj.comp_aestronglyMeasurable hf1.aestronglyMeasurable).comp_snd).mul
        (measurable_inv.comp (Complex.continuous_ofReal.comp continuous_dist).measurable).aestronglyMeasurable
    refine hf2.mono' hmeas (Eventually.of_forall fun p => ?_)
    simp [Complex.norm_real, Real.norm_of_nonneg dist_nonneg]
  have heq : (Real.sqrt Real.pi : ℂ) * (∫ x : E3, ∫ y : E3,
      f x * starRingEnd ℂ (f y) / (dist x y : ℂ)) =
      ∫ t : ℝ, ∫ p : E3 × E3, H (p, t) ∂(volume.prod volume) := by
    rw [← integral_prod _ h_prod_int, ← integral_const_mul]
    have h1 : (∫ p : E3 × E3,
        (Real.sqrt Real.pi : ℂ) * (f p.1 * starRingEnd ℂ (f p.2) / (dist p.1 p.2 : ℂ))
        ∂(volume.prod volume)) =
        ∫ p : E3 × E3, (∫ t : ℝ, H (p, t)) ∂(volume.prod volume) := by
      refine integral_congr_ae ?_
      filter_upwards [hae_ne] with p hp
      have hpos : 0 < dist p.1 p.2 := dist_pos.2 hp
      have hg : Integrable (fun t : ℝ => Real.exp (-(dist p.1 p.2 ^ 2) * t ^ 2)) :=
        integrable_exp_neg_mul_sq (sq_pos_of_pos hpos)
      have h2 : (∫ t : ℝ, H (p, t)) =
          f p.1 * starRingEnd ℂ (f p.2) *
            ((∫ t : ℝ, Real.exp (-(dist p.1 p.2 ^ 2) * t ^ 2) : ℝ) : ℂ) := by
        have hof : ((∫ t : ℝ, Real.exp (-(dist p.1 p.2 ^ 2) * t ^ 2) : ℝ) : ℂ) =
            ∫ t : ℝ, (Real.exp (-(dist p.1 p.2 ^ 2) * t ^ 2) : ℂ) :=
          (Complex.ofRealCLM.integral_comp_comm hg).symm
        rw [hof, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only [H]
        rw [show -(t ^ 2) * dist p.1 p.2 ^ 2 = -(dist p.1 p.2 ^ 2) * t ^ 2 by ring]
      rw [h2, integral_gaussian (dist p.1 p.2 ^ 2), Real.sqrt_div Real.pi_pos.le,
        Real.sqrt_sq hpos.le]
      push_cast; ring
    rw [h1, ← integral_prod _ hH_int, integral_prod_symm _ hH_int]
  have hre : Real.sqrt Real.pi * (∫ x : E3, ∫ y : E3,
      f x * starRingEnd ℂ (f y) / (dist x y : ℂ)).re =
      ∫ t : ℝ, (∫ p : E3 × E3, H (p, t) ∂(volume.prod volume)).re := by
    have h1 := congrArg Complex.re heq
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h1
    rw [h1]
    have hint_t : Integrable (fun t : ℝ => ∫ p : E3 × E3, H (p, t) ∂(volume.prod volume)) volume :=
      hH_int.swap.integral_prod_left
    exact (Complex.reCLM.integral_comp_comm hint_t).symm
  have hnonneg : 0 ≤ ∫ t : ℝ, (∫ p : E3 × E3, H (p, t) ∂(volume.prod volume)).re := by
    refine integral_nonneg_of_ae ?_
    have hae_t : ∀ᵐ t : ℝ, t ≠ 0 := by
      rw [ae_iff]
      have : {t : ℝ | ¬ t ≠ 0} = {0} := by ext t; simp
      rw [this]; exact measure_singleton 0
    filter_upwards [hae_t] with t ht
    have hprod_t : Integrable (fun p : E3 × E3 => H (p, t)) (volume.prod volume) := by
      have hff : Integrable (fun p : E3 × E3 => ‖f p.1‖ * ‖f p.2‖) (volume.prod volume) :=
        hf1.norm.mul_prod hf1.norm
      have hexp_cont : Continuous (fun p : E3 × E3 => (Real.exp (-(t ^ 2) * dist p.1 p.2 ^ 2) : ℂ)) :=
        Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (continuous_dist.pow 2)))
      have hmeas : AEStronglyMeasurable (fun p : E3 × E3 => H (p, t)) (volume.prod volume) :=
        (hf1.aestronglyMeasurable.comp_fst.mul
          (Complex.continuous_conj.comp_aestronglyMeasurable hf1.aestronglyMeasurable).comp_snd).mul
          hexp_cont.aestronglyMeasurable
      refine hff.mono' hmeas (Eventually.of_forall fun p => ?_)
      simp only [H, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t, sq_nonneg (dist p.1 p.2)]))
    change 0 ≤ (∫ p : E3 × E3, H (p, t) ∂(volume.prod volume)).re
    rw [integral_prod _ hprod_t]
    exact gaussian_kernel_pos ht hf1
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  nlinarith

-- =========================================================================
-- Section 4: Virial Theorem and Kinetic Bound (K_φ ≤ 729)
-- =========================================================================

lemma finrank_E3 : Module.finrank ℝ E3 = 3 := by
  simp [E3]

lemma memLp_two_dilate {f : E3 → ℂ} (hf : MemLp f 2) {lam : ℝ} (hlam : 0 < lam) :
    MemLp (fun x : E3 => ((lam * Real.sqrt lam : ℝ) : ℂ) * f (lam • x)) 2 := by
  have hmeas : AEStronglyMeasurable
      (fun x : E3 => ((lam * Real.sqrt lam : ℝ) : ℂ) * f (lam • x)) volume := by
    have h1 : Integrable (fun x : E3 => ‖f (lam • x)‖ ^ 2) :=
      hf.norm.integrable_sq.comp_smul hlam.ne'
    have h2 : AEStronglyMeasurable (fun x : E3 => f (lam • x)) volume := by
      let e : E3 ≃ᵐ E3 := (Homeomorph.smul (Units.mk0 lam hlam.ne')).toMeasurableEquiv
      have hqmp : Measure.QuasiMeasurePreserving e volume volume := by
        refine ⟨e.measurable, ?_⟩
        change Measure.map (fun x : E3 => lam • x) volume ≪ volume
        rw [Measure.map_addHaar_smul volume hlam.ne']
        exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
      exact hf.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
    exact h2.const_mul _
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hsq : Integrable (fun x : E3 => ‖f (lam • x)‖ ^ 2) :=
    hf.norm.integrable_sq.comp_smul hlam.ne'
  refine (hsq.const_mul (lam ^ 3)).congr (Eventually.of_forall fun x => ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ lam * Real.sqrt lam)]
  rw [mul_pow, mul_pow, Real.sq_sqrt hlam.le]
  ring

lemma isH1_dilate {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (hf : IsH1 f g) {lam : ℝ} (hlam : 0 < lam) :
    IsH1 (fun x : E3 => ((lam * Real.sqrt lam : ℝ) : ℂ) * f (lam • x))
      (fun α x => ((lam ^ 2 * Real.sqrt lam : ℝ) : ℂ) * g α (lam • x)) := by
  refine ⟨memLp_two_dilate hf.1 hlam, fun α => ?_, ?_⟩
  · have h1 := (memLp_two_dilate (hf.2.1 α) hlam).const_mul (lam : ℂ)
    have heq : (fun x : E3 => (lam : ℂ) * (((lam * Real.sqrt lam : ℝ) : ℂ) * g α (lam • x))) =
        (fun x : E3 => ((lam ^ 2 * Real.sqrt lam : ℝ) : ℂ) * g α (lam • x)) := by
      ext x; push_cast; ring
    dsimp only
    rwa [← heq]
  · intro ψ hψ1 hψ2 α
    let ψ' : E3 → ℂ := fun y => ψ (lam⁻¹ • y)
    have hψ'1 : ContDiff ℝ 1 ψ' := hψ1.comp (contDiff_id.const_smul lam⁻¹)
    have hψ'2 : HasCompactSupport ψ' :=
      hψ2.comp_homeomorph (Homeomorph.smul (Units.mk0 lam⁻¹ (inv_ne_zero hlam.ne')))
    have hfd : ∀ y : E3,
        fderiv ℝ ψ' y (EuclideanSpace.single α (1 : ℝ)) =
        (lam⁻¹ : ℝ) • fderiv ℝ ψ (lam⁻¹ • y) (EuclideanSpace.single α (1 : ℝ)) := by
      intro y
      have h1 : HasFDerivAt (fun y : E3 => lam⁻¹ • y)
          (lam⁻¹ • ContinuousLinearMap.id ℝ E3) y := (hasFDerivAt_id y).const_smul lam⁻¹
      have h2 : HasFDerivAt ψ (fderiv ℝ ψ (lam⁻¹ • y)) (lam⁻¹ • y) :=
        (hψ1.differentiable one_ne_zero (lam⁻¹ • y)).hasFDerivAt
      have h3 : HasFDerivAt ψ' ((fderiv ℝ ψ (lam⁻¹ • y)).comp (lam⁻¹ • ContinuousLinearMap.id ℝ E3)) y :=
        h2.comp y h1
      rw [h3.fderiv]
      simp
    have hwk := hf.2.2 ψ' hψ'1 hψ'2 α
    -- Change of variable x ↦ lam • x on both sides of goal
    have h_lhs : (∫ x : E3, (((lam * Real.sqrt lam : ℝ) : ℂ) * f (lam • x)) *
          fderiv ℝ ψ x (EuclideanSpace.single α (1 : ℝ))) =
        ((lam ^ 2 * Real.sqrt lam : ℝ) : ℂ) *
          (lam ^ 3)⁻¹ • ∫ y : E3, f y * fderiv ℝ ψ' y (EuclideanSpace.single α (1 : ℝ)) := by
      have h1 : (fun x : E3 => (((lam * Real.sqrt lam : ℝ) : ℂ) * f (lam • x)) *
          fderiv ℝ ψ x (EuclideanSpace.single α (1 : ℝ))) =
          (fun x : E3 => ((lam ^ 2 * Real.sqrt lam : ℝ) : ℂ) *
            (f (lam • x) * fderiv ℝ ψ' (lam • x) (EuclideanSpace.single α (1 : ℝ)))) := by
        ext x
        rw [hfd (lam • x), inv_smul_smul₀ hlam.ne', Complex.real_smul]
        push_cast
        have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlam.ne'
        field_simp [hlam_ne]
      rw [h1, integral_const_mul,
        Measure.integral_comp_smul_of_nonneg volume
          (fun y : E3 => f y * fderiv ℝ ψ' y (EuclideanSpace.single α (1 : ℝ))) lam (hR := hlam.le),
        finrank_E3]
    have h_rhs : (∫ x : E3, (((lam ^ 2 * Real.sqrt lam : ℝ) : ℂ) * g α (lam • x)) * ψ x) =
        ((lam ^ 2 * Real.sqrt lam : ℝ) : ℂ) *
          (lam ^ 3)⁻¹ • ∫ y : E3, g α y * ψ' y := by
      have h1 : (fun x : E3 => (((lam ^ 2 * Real.sqrt lam : ℝ) : ℂ) * g α (lam • x)) * ψ x) =
          (fun x : E3 => ((lam ^ 2 * Real.sqrt lam : ℝ) : ℂ) * (g α (lam • x) * ψ' (lam • x))) := by
        ext x; simp only [ψ', inv_smul_smul₀ hlam.ne']; ring
      rw [h1, integral_const_mul,
        Measure.integral_comp_smul_of_nonneg volume (fun y : E3 => g α y * ψ' y) lam (hR := hlam.le),
        finrank_E3]
    rw [h_lhs, h_rhs, hwk, smul_neg, mul_neg]

lemma isAdmissible_dilate {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ}
    (hφ : IsAdmissible φ g) {lam : ℝ} (hlam : 0 < lam) :
    IsAdmissible
      (fun i x σ => ((lam * Real.sqrt lam : ℝ) : ℂ) * φ i (lam • x) σ)
      (fun i σ α x => ((lam ^ 2 * Real.sqrt lam : ℝ) : ℂ) * g i σ α (lam • x)) := by
  refine ⟨fun i σ => isH1_dilate (hφ.1 i σ) hlam, fun i j => ?_⟩
  have hterm : ∀ σ : Fin 2,
      (∫ x : E3, starRingEnd ℂ (((lam * Real.sqrt lam : ℝ) : ℂ) * φ i (lam • x) σ) *
        (((lam * Real.sqrt lam : ℝ) : ℂ) * φ j (lam • x) σ)) =
      ∫ y : E3, starRingEnd ℂ (φ i y σ) * φ j y σ := by
    intro σ
    have heq : (fun x : E3 => starRingEnd ℂ (((lam * Real.sqrt lam : ℝ) : ℂ) * φ i (lam • x) σ) *
          (((lam * Real.sqrt lam : ℝ) : ℂ) * φ j (lam • x) σ)) =
        (fun x : E3 => ((lam ^ 3 : ℝ) : ℂ) * (starRingEnd ℂ (φ i (lam • x) σ) * φ j (lam • x) σ)) := by
      ext x
      rw [map_mul, Complex.conj_ofReal]
      have hsq : (lam * Real.sqrt lam) * (lam * Real.sqrt lam) = lam ^ 3 := by
        have := Real.mul_self_sqrt hlam.le; nlinarith
      calc ((lam * Real.sqrt lam : ℝ) : ℂ) * starRingEnd ℂ (φ i (lam • x) σ) *
              (((lam * Real.sqrt lam : ℝ) : ℂ) * φ j (lam • x) σ)
          = (((lam * Real.sqrt lam) * (lam * Real.sqrt lam) : ℝ) : ℂ) *
              (starRingEnd ℂ (φ i (lam • x) σ) * φ j (lam • x) σ) := by push_cast; ring
        _ = ((lam ^ 3 : ℝ) : ℂ) * (starRingEnd ℂ (φ i (lam • x) σ) * φ j (lam • x) σ) := by
            rw [hsq]
    rw [heq, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg volume (fun y : E3 => starRingEnd ℂ (φ i y σ) * φ j y σ)
        lam (hR := hlam.le), finrank_E3, Complex.real_smul]
    have hne : (lam : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (Complex.ofReal_ne_zero.2 hlam.ne')
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  simp_rw [hterm]
  exact hφ.2 i j

lemma exchange_le_direct_pointwise {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) (x y : E3) :
    (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix φ x σ y τ‖ ^ 2) ≤ density φ x * density φ y := by
  have h1 : ∀ σ τ : Fin 2, ‖densityMatrix φ x σ y τ‖ ^ 2 ≤
      (∑ i : Fin N, ‖φ i x σ‖ ^ 2) * (∑ j : Fin N, ‖φ j y τ‖ ^ 2) := by
    intro σ τ
    have htri : ‖densityMatrix φ x σ y τ‖ ≤ ∑ i : Fin N, ‖φ i x σ‖ * ‖φ i y τ‖ := by
      calc ‖∑ i : Fin N, φ i x σ * starRingEnd ℂ (φ i y τ)‖
          ≤ ∑ i : Fin N, ‖φ i x σ * starRingEnd ℂ (φ i y τ)‖ := norm_sum_le _ _
        _ = ∑ i : Fin N, ‖φ i x σ‖ * ‖φ i y τ‖ := by
            refine Finset.sum_congr rfl fun i _ => by simp
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => ‖φ i x σ‖) (fun i => ‖φ i y τ‖))
  calc (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix φ x σ y τ‖ ^ 2)
      ≤ ∑ σ : Fin 2, ∑ τ : Fin 2, (∑ i : Fin N, ‖φ i x σ‖ ^ 2) * (∑ j : Fin N, ‖φ j y τ‖ ^ 2) :=
        Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => h1 σ τ
    _ = (∑ σ : Fin 2, ∑ i : Fin N, ‖φ i x σ‖ ^ 2) * (∑ τ : Fin 2, ∑ j : Fin N, ‖φ j y τ‖ ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = density φ x * density φ y := by
        simp only [density]
        rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun τ j => ‖φ j y τ‖ ^ 2)]

lemma hfEnergy_dilate {N : ℕ} (Z : ℝ) {φ : Fin N → E3 → Fin 2 → ℂ}
    {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (hφ : IsAdmissible φ g) {lam : ℝ} (hlam : 0 < lam) :
    let φ' := fun i x σ => ((lam * Real.sqrt lam : ℝ) : ℂ) * φ i (lam • x) σ
    let g' := fun i σ α x => ((lam ^ 2 * Real.sqrt lam : ℝ) : ℂ) * g i σ α (lam • x)
    let T := (∑ i, ∑ σ, (∑ α, ∫ x, ‖g i σ α x‖ ^ 2) / 2)
    let V := -(Z * ∑ i, ∑ σ, ∫ x, ‖φ i x σ‖ ^ 2 / ‖x‖)
    let W := (1 / 2) * (∫ x, ∫ y,
      (density φ x * density φ y - (∑ σ, ∑ τ, ‖densityMatrix φ x σ y τ‖ ^ 2)) / dist x y)
    hfEnergy Z φ' g' = lam ^ 2 * T + lam * (V + W) := by
  intro φ' g' T V W
  have h1body : (∑ i : Fin N, ∑ σ : Fin 2,
      ∫ x : E3, ((∑ α : Fin 3, ‖g' i σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖φ' i x σ‖ ^ 2)) =
      lam ^ 2 * T + lam * V := by
    have heach : ∀ i σ,
        (∫ x : E3, ((∑ α : Fin 3, ‖g' i σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖φ' i x σ‖ ^ 2)) =
        lam ^ 2 * ((∑ α : Fin 3, ∫ x : E3, ‖g i σ α x‖ ^ 2) / 2) -
        lam * (Z * ∫ x : E3, ‖φ i x σ‖ ^ 2 / ‖x‖) := by
      intro i σ
      have hφ'1 : IsH1 (fun x => φ' i x σ) (g' i σ) := isH1_dilate (hφ.1 i σ) hlam
      have hint_g : Integrable (fun x : E3 => (∑ α : Fin 3, ‖g' i σ α x‖ ^ 2) / 2) :=
        (integrable_finsetSum Finset.univ fun α _ => (hφ'1.2.1 α).norm.integrable_sq).div_const 2
      have hint_v : Integrable (fun x : E3 => Z / ‖x‖ * ‖φ' i x σ‖ ^ 2) := by
        have h0 := (coulomb_grad_bound hφ'1 0).1.const_mul Z
        refine h0.congr (Eventually.of_forall fun x => ?_)
        simp [div_eq_mul_inv]; ring
      rw [integral_sub hint_g hint_v, integral_div,
        integral_finsetSum Finset.univ (fun α _ => (hφ'1.2.1 α).norm.integrable_sq)]
      have hg_eq : ∀ α : Fin 3, (∫ x : E3, ‖g' i σ α x‖ ^ 2) = lam ^ 2 * ∫ x : E3, ‖g i σ α x‖ ^ 2 := by
        intro α
        have hpt : (fun x : E3 => ‖g' i σ α x‖ ^ 2) =
            (fun x : E3 => lam ^ 5 * ‖g i σ α (lam • x)‖ ^ 2) := by
          ext x
          simp only [g', norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : 0 ≤ lam ^ 2 * Real.sqrt lam)]
          rw [mul_pow, mul_pow, Real.sq_sqrt hlam.le]
          ring
        rw [hpt, integral_const_mul,
          Measure.integral_comp_smul_of_nonneg volume (fun y : E3 => ‖g i σ α y‖ ^ 2) lam (hR := hlam.le),
          finrank_E3, smul_eq_mul]
        field_simp [hlam.ne']
      have hv_eq : (∫ x : E3, Z / ‖x‖ * ‖φ' i x σ‖ ^ 2) =
          lam * (Z * ∫ x : E3, ‖φ i x σ‖ ^ 2 / ‖x‖) := by
        have hpt : (fun x : E3 => Z / ‖x‖ * ‖φ' i x σ‖ ^ 2) =
            (fun x : E3 => (Z * lam ^ 4) * (‖φ i (lam • x) σ‖ ^ 2 / ‖lam • x‖)) := by
          ext x
          simp only [φ', norm_mul, norm_smul, Real.norm_of_nonneg hlam.le, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : 0 ≤ lam * Real.sqrt lam)]
          rw [mul_pow, mul_pow, Real.sq_sqrt hlam.le]
          by_cases hx : ‖x‖ = 0
          · simp [hx]
          · field_simp [hlam.ne', hx]
        rw [hpt, integral_const_mul,
          Measure.integral_comp_smul_of_nonneg volume (fun y : E3 => ‖φ i y σ‖ ^ 2 / ‖y‖) lam (hR := hlam.le),
          finrank_E3, smul_eq_mul]
        field_simp [hlam.ne']
      simp_rw [hg_eq, ← Finset.mul_sum, hv_eq]
      ring
    simp_rw [heach, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [T, V]
    ring
  have h2body : (1 / 2) * (∫ x : E3, ∫ y : E3,
      (density φ' x * density φ' y - (∑ σ, ∑ τ, ‖densityMatrix φ' x σ y τ‖ ^ 2)) / dist x y) =
      lam * W := by
    have hpt : ∀ x y : E3,
        (density φ' x * density φ' y - (∑ σ, ∑ τ, ‖densityMatrix φ' x σ y τ‖ ^ 2)) / dist x y =
        lam ^ 7 * ((density φ (lam • x) * density φ (lam • y) -
          (∑ σ, ∑ τ, ‖densityMatrix φ (lam • x) σ (lam • y) τ‖ ^ 2)) / dist (lam • x) (lam • y)) := by
      intro x y
      have hρ : ∀ z : E3, density φ' z = lam ^ 3 * density φ (lam • z) := by
        intro z
        simp only [density, φ', Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
        simp only [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ lam * Real.sqrt lam)]
        rw [mul_pow, mul_pow, Real.sq_sqrt hlam.le]; ring
      have hγ : ∀ σ τ : Fin 2, ‖densityMatrix φ' x σ y τ‖ ^ 2 =
          lam ^ 6 * ‖densityMatrix φ (lam • x) σ (lam • y) τ‖ ^ 2 := by
        intro σ τ
        have hdm : densityMatrix φ' x σ y τ =
            ((lam ^ 3 : ℝ) : ℂ) * densityMatrix φ (lam • x) σ (lam • y) τ := by
          simp only [densityMatrix, φ', Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, Complex.conj_ofReal]
          have hsq : (lam * Real.sqrt lam) * (lam * Real.sqrt lam) = lam ^ 3 := by
            have := Real.mul_self_sqrt hlam.le; nlinarith
          calc ((lam * Real.sqrt lam : ℝ) : ℂ) * φ i (lam • x) σ *
                (((lam * Real.sqrt lam : ℝ) : ℂ) * starRingEnd ℂ (φ i (lam • y) τ))
              = (((lam * Real.sqrt lam) * (lam * Real.sqrt lam) : ℝ) : ℂ) *
                (φ i (lam • x) σ * starRingEnd ℂ (φ i (lam • y) τ)) := by push_cast; ring
            _ = ((lam ^ 3 : ℝ) : ℂ) * (φ i (lam • x) σ * starRingEnd ℂ (φ i (lam • y) τ)) := by
                rw [hsq]
        rw [hdm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hlam.le 3), mul_pow]
        ring
      have hdist : dist (lam • x) (lam • y) = lam * dist x y := by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hlam.le]
      rw [hρ x, hρ y, hdist]
      simp_rw [hγ, ← Finset.mul_sum]
      by_cases hd : dist x y = 0
      · simp [hd]
      · field_simp [hlam.ne', hd]
    simp_rw [hpt, integral_const_mul]
    have hinner : ∀ x : E3,
        (∫ y : E3, (density φ (lam • x) * density φ (lam • y) -
            (∑ σ, ∑ τ, ‖densityMatrix φ (lam • x) σ (lam • y) τ‖ ^ 2)) / dist (lam • x) (lam • y)) =
        (lam ^ 3)⁻¹ * ∫ y : E3, (density φ (lam • x) * density φ y -
            (∑ σ, ∑ τ, ‖densityMatrix φ (lam • x) σ y τ‖ ^ 2)) / dist (lam • x) y := by
      intro x
      rw [Measure.integral_comp_smul_of_nonneg volume
        (fun y : E3 => (density φ (lam • x) * density φ y -
          (∑ σ, ∑ τ, ‖densityMatrix φ (lam • x) σ y τ‖ ^ 2)) / dist (lam • x) y)
        lam (hR := hlam.le), finrank_E3, smul_eq_mul]
    simp_rw [hinner, integral_const_mul]
    rw [Measure.integral_comp_smul_of_nonneg volume
      (fun x : E3 => ∫ y : E3, (density φ x * density φ y -
        (∑ σ, ∑ τ, ‖densityMatrix φ x σ y τ‖ ^ 2)) / dist x y)
      lam (hR := hlam.le), finrank_E3, smul_eq_mul]
    simp only [W]
    field_simp [hlam.ne']
  unfold hfEnergy
  rw [h1body, h2body]
  ring

lemma sum_norm_sq_eq_card {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ}
    (hφ : IsAdmissible φ g) :
    (∑ i : Fin N, ∑ σ : Fin 2, ∫ x : E3, ‖φ i x σ‖ ^ 2) = (N : ℝ) := by
  have heach : ∀ i : Fin N, (∑ σ : Fin 2, ∫ x : E3, ‖φ i x σ‖ ^ 2) = 1 := by
    intro i
    have hi := hφ.2 i i
    simp only [ite_true] at hi
    have hre := congrArg Complex.re hi
    rw [Complex.one_re, Complex.re_sum] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hint := memLp_two_integrable_conj_mul (hφ.1 i σ).1 (hφ.1 i σ).1
    change (∫ x : E3, ‖φ i x σ‖ ^ 2) = Complex.reCLM (∫ x : E3, starRingEnd ℂ (φ i x σ) * φ i x σ)
    rw [← Complex.reCLM.integral_comp_comm hint]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ‖φ i x σ‖ ^ 2 = (starRingEnd ℂ (φ i x σ) * φ i x σ).re
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
    ring
  simp [heach]

lemma density_coulomb_bound {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ}
    {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (hφ : IsAdmissible φ g) (x : E3) :
    Integrable (fun y : E3 => density φ y / dist x y) ∧
    (∫ y : E3, density φ y / dist x y) ≤
      Real.sqrt (N : ℝ) * Real.sqrt (∑ i : Fin N, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ y : E3, ‖g i σ α y‖ ^ 2) := by
  have hi_each : ∀ (i : Fin N) (σ : Fin 2), Integrable (fun y : E3 => ‖φ i y σ‖ ^ 2 / dist x y) := by
    intro i σ
    refine (coulomb_grad_bound (hφ.1 i σ) x).1.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [dist_comm, dist_eq_norm]
  have hint : Integrable (fun y : E3 => density φ y / dist x y) := by
    have heq : (fun y : E3 => density φ y / dist x y) =
        (fun y : E3 => ∑ i : Fin N, ∑ σ : Fin 2, ‖φ i y σ‖ ^ 2 / dist x y) := by
      ext y; simp only [density, Finset.sum_div]
    rw [heq]
    exact integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun σ _ => hi_each i σ
  refine ⟨hint, ?_⟩
  have hsum : (∫ y : E3, density φ y / dist x y) =
      ∑ i : Fin N, ∑ σ : Fin 2, ∫ y : E3, ‖φ i y σ‖ ^ 2 / ‖y - x‖ := by
    have heq : (fun y : E3 => density φ y / dist x y) =
        (fun y : E3 => ∑ i : Fin N, ∑ σ : Fin 2, ‖φ i y σ‖ ^ 2 / ‖y - x‖) := by
      ext y
      simp only [density, Finset.sum_div, dist_eq_norm, norm_sub_rev x y]
    rw [heq, integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun σ _ => (coulomb_grad_bound (hφ.1 i σ) x).1]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_finsetSum Finset.univ fun σ _ => (coulomb_grad_bound (hφ.1 i σ) x).1
  rw [hsum]
  let A : Fin N × Fin 2 → ℝ := fun p => ∫ y : E3, ‖φ p.1 y p.2‖ ^ 2
  let B : Fin N × Fin 2 → ℝ := fun p => ∑ α : Fin 3, ∫ y : E3, ‖g p.1 p.2 α y‖ ^ 2
  have hA_nn : ∀ p, 0 ≤ A p := fun p => integral_nonneg fun _ => sq_nonneg _
  have hB_nn : ∀ p, 0 ≤ B p := fun p => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hle1 : (∑ i : Fin N, ∑ σ : Fin 2, ∫ y : E3, ‖φ i y σ‖ ^ 2 / ‖y - x‖) ≤
      ∑ p : Fin N × Fin 2, Real.sqrt (A p) * Real.sqrt (B p) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun σ _ => ?_
    have hcb := (coulomb_grad_bound (hφ.1 i σ) x).2
    linarith [mul_comm (Real.sqrt (A (i, σ))) (Real.sqrt (B (i, σ)))]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin 2))
    (fun p => Real.sqrt (A p)) (fun p => Real.sqrt (B p))
  simp_rw [Real.sq_sqrt (hA_nn _), Real.sq_sqrt (hB_nn _)] at hcs
  have hsumA : ∑ p : Fin N × Fin 2, A p = (N : ℝ) := by
    rw [Fintype.sum_prod_type]; exact sum_norm_sq_eq_card hφ
  have hsumB : ∑ p : Fin N × Fin 2, B p =
      ∑ i : Fin N, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ y : E3, ‖g i σ α y‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
  rw [hsumA, hsumB] at hcs
  have hnn : 0 ≤ ∑ p : Fin N × Fin 2, Real.sqrt (A p) * Real.sqrt (B p) :=
    Finset.sum_nonneg fun p _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hle2 : (∑ p : Fin N × Fin 2, Real.sqrt (A p) * Real.sqrt (B p)) ≤
      Real.sqrt (N : ℝ) * Real.sqrt (∑ i : Fin N, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ y : E3, ‖g i σ α y‖ ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg N)]
    exact Real.le_sqrt_of_sq_le hcs
  exact hle1.trans hle2

lemma minimizer_kinetic_bound {φ : Fin 9 → E3 → Fin 2 → ℂ}
    {g : Fin 9 → Fin 2 → Fin 3 → E3 → ℂ}
    (hφ : IsAdmissible φ g)
    (hmin : ∀ (χ : Fin 9 → E3 → Fin 2 → ℂ) (k : Fin 9 → Fin 2 → Fin 3 → E3 → ℂ),
      IsAdmissible χ k → hfEnergy 9 φ g ≤ hfEnergy 9 χ k) :
    (∑ i : Fin 9, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖g i σ α x‖ ^ 2) ≤ 729 := by
  set K : ℝ := ∑ i : Fin 9, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖g i σ α x‖ ^ 2
  set T : ℝ := ∑ i : Fin 9, ∑ σ : Fin 2, (∑ α : Fin 3, ∫ x : E3, ‖g i σ α x‖ ^ 2) / 2
  set V : ℝ := -(9 * ∑ i : Fin 9, ∑ σ : Fin 2, ∫ x : E3, ‖φ i x σ‖ ^ 2 / ‖x‖)
  set W : ℝ := (1 / 2) * (∫ x : E3, ∫ y : E3,
    (density φ x * density φ y - (∑ σ, ∑ τ, ‖densityMatrix φ x σ y τ‖ ^ 2)) / dist x y)
  have hKT : K = 2 * T := by
    simp only [K, T, ← Finset.sum_div]; ring
  have hK_nn : 0 ≤ K :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hT_nn : 0 ≤ T := by linarith
  have hW_nn : 0 ≤ W := by
    refine mul_nonneg (by norm_num) (integral_nonneg fun x => integral_nonneg fun y => ?_)
    exact div_nonneg (sub_nonneg.2 (exchange_le_direct_pointwise φ x y)) dist_nonneg
  -- From hfEnergy 9 φ g ≤ hfEnergy 9 φ_lam g_lam for all lam > 0, deduce 2 * T ≤ -(V + W)
  have h_dil : ∀ lam : ℝ, 0 < lam → T + (V + W) ≤ lam ^ 2 * T + lam * (V + W) := by
    intro lam hlam
    have h1 := hfEnergy_dilate 9 hφ one_pos
    have h1' : hfEnergy 9 φ g = T + (V + W) := by
      have hφ1 : (fun i x σ => (((1 : ℝ) * Real.sqrt 1 : ℝ) : ℂ) * φ i ((1 : ℝ) • x) σ) = φ := by
        ext i x σ; simp
      have hg1 : (fun i σ α x => (((1 : ℝ) ^ 2 * Real.sqrt 1 : ℝ) : ℂ) * g i σ α ((1 : ℝ) • x)) = g := by
        ext i σ α x; simp
      dsimp only at h1
      rw [hφ1, hg1] at h1
      change hfEnergy 9 φ g = 1 ^ 2 * T + 1 * (V + W) at h1
      linarith
    have h2 := hfEnergy_dilate 9 hφ hlam
    have hm := hmin _ _ (isAdmissible_dilate hφ hlam)
    dsimp only at h2
    change hfEnergy 9 _ _ = lam ^ 2 * T + lam * (V + W) at h2
    linarith
  have h_virial : 2 * T ≤ -(V + W) := by
    set P : ℝ := -(V + W)
    by_contra hlt
    push Not at hlt
    have hT_pos : 0 < T := by
      by_contra hT0
      have hTeq : T = 0 := le_antisymm (not_lt.1 hT0) hT_nn
      have h2 := h_dil (1 / 2) (by norm_num)
      have hPneg : P < 0 := by linarith
      linarith
    by_cases hP_le : P ≤ 0
    · have h2 := h_dil (1 / 2) (by norm_num)
      linarith
    · push Not at hP_le
      have hlam_pos : 0 < P / (2 * T) := by positivity
      have h2 := h_dil (P / (2 * T)) hlam_pos
      have halg : (P / (2 * T)) ^ 2 * T - (P / (2 * T)) * P - (T - P) =
          -((2 * T - P) ^ 2 / (4 * T)) := by
        field_simp [hT_pos.ne']; ring
      have hneg : -((2 * T - P) ^ 2 / (4 * T)) < 0 := by
        have hsq : 0 < (2 * T - P) ^ 2 := sq_pos_of_pos (by linarith)
        have : 0 < (2 * T - P) ^ 2 / (4 * T) := div_pos hsq (by positivity)
        linarith
      linarith
  -- Now K = 2 * T ≤ -V = 9 * ∫ density φ y / dist 0 y ≤ 9 * √9 * √K = 27 * √K
  have hV_eq : -V = 9 * ∫ y : E3, density φ y / dist (0 : E3) y := by
    simp only [V, neg_neg]
    congr 1
    have heq : (fun y : E3 => density φ y / dist (0 : E3) y) =
        (fun y : E3 => ∑ i : Fin 9, ∑ σ : Fin 2, ‖φ i y σ‖ ^ 2 / ‖y‖) := by
      ext y; simp only [density, Finset.sum_div, dist_zero_left]
    rw [heq, integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun σ _ => by
        simpa using (coulomb_grad_bound (hφ.1 i σ) 0).1]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (integral_finsetSum Finset.univ fun σ _ => by
      simpa using (coulomb_grad_bound (hφ.1 i σ) 0).1).symm
  have hcb0 := (density_coulomb_bound hφ 0).2
  have hsqrt9 : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [show ((9 : ℕ) : ℝ) = 9 by norm_num, hsqrt9] at hcb0
  have hK_le : K ≤ 27 * Real.sqrt K := by
    have h1 : K ≤ -V := by linarith
    have h2 : -V ≤ 9 * (3 * Real.sqrt K) := by
      rw [hV_eq]; exact mul_le_mul_of_nonneg_left hcb0 (by norm_num)
    linarith
  have hsqrt_le : Real.sqrt K ≤ 27 := by
    by_cases hK0 : K = 0
    · simp [hK0]
    · have hK_pos : 0 < K := lt_of_le_of_ne hK_nn (Ne.symm hK0)
      have hs_pos : 0 < Real.sqrt K := Real.sqrt_pos.2 hK_pos
      have hsq : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt hK_nn
      nlinarith
  have hsq2 : K = Real.sqrt K ^ 2 := (Real.sq_sqrt hK_nn).symm
  nlinarith [Real.sqrt_nonneg K]

-- =========================================================================
-- Section 5: Fock Sesquilinear Form, Bounds, and Exact Energy Expansion
-- =========================================================================

lemma integrable_re {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : Integrable f μ) : Integrable (fun x => (f x).re) μ :=
  Complex.reCLM.integrable_comp hf

lemma integral_re_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : Integrable f μ) : (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ :=
  (Complex.reCLM.integral_comp_comm hf).symm

lemma integrable_sum_univ_real {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
    (f : ι → α → ℝ) (hf : ∀ i : ι, Integrable (f i) μ) :
    Integrable (fun x => ∑ i : ι, f i x) μ :=
  integrable_finsetSum Finset.univ (fun i _ => hf i)

lemma integrable_sum_univ_complex {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
    (f : ι → α → ℂ) (hf : ∀ i : ι, Integrable (f i) μ) :
    Integrable (fun x => ∑ i : ι, f i x) μ :=
  integrable_finsetSum Finset.univ (fun i _ => hf i)

lemma integral_sum_univ_real {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
    (f : ι → α → ℝ) (hf : ∀ i : ι, Integrable (f i) μ) :
    (∫ x, (∑ i : ι, f i x) ∂μ) = ∑ i : ι, ∫ x, f i x ∂μ :=
  integral_finsetSum Finset.univ (fun i _ => hf i)

lemma integral_sum_univ_complex {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
    (f : ι → α → ℂ) (hf : ∀ i : ι, Integrable (f i) μ) :
    (∫ x, (∑ i : ι, f i x) ∂μ) = ∑ i : ι, ∫ x, f i x ∂μ :=
  integral_finsetSum Finset.univ (fun i _ => hf i)

noncomputable def fockKin (gu gv : Fin 2 → Fin 3 → E3 → ℂ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, starRingEnd ℂ (gu σ α x) * gv σ α x

noncomputable def fockNuc (u v : E3 → Fin 2 → ℂ) : ℂ :=
  (9 : ℂ) * ∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (u x σ) * v x σ / (‖x‖ : ℂ)

noncomputable def fockDir {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) (u v : E3 → Fin 2 → ℂ) : ℂ :=
  ∑ σ : Fin 2, ∫ x : E3, ∫ y : E3,
    starRingEnd ℂ (u x σ) * v x σ * (density φ y : ℂ) / (dist x y : ℂ)

noncomputable def fockEx {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) (u v : E3 → Fin 2 → ℂ) : ℂ :=
  ∑ σ : Fin 2, ∑ τ : Fin 2, ∫ x : E3, ∫ y : E3,
    starRingEnd ℂ (u x σ) * densityMatrix φ x σ y τ * v y τ / (dist x y : ℂ)

noncomputable def fockForm {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ)
    (u : E3 → Fin 2 → ℂ) (gu : Fin 2 → Fin 3 → E3 → ℂ)
    (v : E3 → Fin 2 → ℂ) (gv : Fin 2 → Fin 3 → E3 → ℂ) : ℂ :=
  fockKin gu gv - fockNuc u v + fockDir φ u v - fockEx φ u v

lemma norm_sq_ofReal_eq_conj_mul (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ z * z := by
  rw [Complex.conj_mul', Complex.ofReal_pow]

lemma density_ofReal_eq {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) (y : E3) :
    (density φ y : ℂ) = ∑ j : Fin N, ∑ τ : Fin 2, starRingEnd ℂ (φ j y τ) * φ j y τ := by
  simp only [density, Complex.ofReal_sum, norm_sq_ofReal_eq_conj_mul]

lemma fockDir_prod_integrable {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ}
    {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (hφ : ∀ i σ, IsH1 (fun x => φ i x σ) (g i σ))
    {u v : E3 → Fin 2 → ℂ} {gu gv : Fin 2 → Fin 3 → E3 → ℂ}
    (hu : ∀ σ, IsH1 (fun x => u x σ) (gu σ)) (hv : ∀ σ, IsH1 (fun x => v x σ) (gv σ))
    (σ : Fin 2) :
    Integrable (fun p : E3 × E3 =>
      starRingEnd ℂ (u p.1 σ) * v p.1 σ * (density φ p.2 : ℂ) / (dist p.1 p.2 : ℂ))
      (volume.prod volume) := by
  have heq : (fun p : E3 × E3 =>
      starRingEnd ℂ (u p.1 σ) * v p.1 σ * (density φ p.2 : ℂ) / (dist p.1 p.2 : ℂ)) =
      (fun p : E3 × E3 => ∑ j : Fin N, ∑ τ : Fin 2,
        (starRingEnd ℂ (u p.1 σ) * v p.1 σ * starRingEnd ℂ (φ j p.2 τ) * φ j p.2 τ) /
          (dist p.1 p.2 : ℂ)) := by
    ext p
    rw [density_ofReal_eq, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun τ _ => by ring
  rw [heq]
  refine integrable_sum_univ_complex _ fun j => integrable_sum_univ_complex _ fun τ => ?_
  have h1 := coulomb_prod_integrable_four (isH1_conj (hu σ)) (hv σ) (isH1_conj (hφ j τ)) (hφ j τ)
  exact h1

lemma fockEx_prod_integrable {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ}
    {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (hφ : ∀ i σ, IsH1 (fun x => φ i x σ) (g i σ))
    {u v : E3 → Fin 2 → ℂ} {gu gv : Fin 2 → Fin 3 → E3 → ℂ}
    (hu : ∀ σ, IsH1 (fun x => u x σ) (gu σ)) (hv : ∀ σ, IsH1 (fun x => v x σ) (gv σ))
    (σ τ : Fin 2) :
    Integrable (fun p : E3 × E3 =>
      starRingEnd ℂ (u p.1 σ) * densityMatrix φ p.1 σ p.2 τ * v p.2 τ / (dist p.1 p.2 : ℂ))
      (volume.prod volume) := by
  have heq : (fun p : E3 × E3 =>
      starRingEnd ℂ (u p.1 σ) * densityMatrix φ p.1 σ p.2 τ * v p.2 τ / (dist p.1 p.2 : ℂ)) =
      (fun p : E3 × E3 => ∑ j : Fin N,
        (starRingEnd ℂ (u p.1 σ) * φ j p.1 σ * starRingEnd ℂ (φ j p.2 τ) * v p.2 τ) /
          (dist p.1 p.2 : ℂ)) := by
    ext p
    simp only [densityMatrix, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [heq]
  refine integrable_sum_univ_complex _ fun j => ?_
  have h1 := coulomb_prod_integrable_four (isH1_conj (hu σ)) (hφ j σ) (isH1_conj (hφ j τ)) (hv τ)
  exact h1

lemma density_prod_integrable {N M : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ}
    {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (hφ : ∀ i σ, IsH1 (fun x => φ i x σ) (g i σ))
    {ψ : Fin M → E3 → Fin 2 → ℂ} {h : Fin M → Fin 2 → Fin 3 → E3 → ℂ}
    (hψ : ∀ i σ, IsH1 (fun x => ψ i x σ) (h i σ)) :
    Integrable (fun p : E3 × E3 => density φ p.1 * density ψ p.2 / dist p.1 p.2)
      (volume.prod volume) := by
  have heq : (fun p : E3 × E3 => density φ p.1 * density ψ p.2 / dist p.1 p.2) =
      (fun p : E3 × E3 => ∑ i : Fin N, ∑ σ : Fin 2, ∑ j : Fin M, ∑ τ : Fin 2,
        ‖φ i p.1 σ‖ ^ 2 * ‖ψ j p.2 τ‖ ^ 2 / dist p.1 p.2) := by
    ext p
    simp only [density]
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
  rw [heq]
  refine integrable_sum_univ_real _ fun i => integrable_sum_univ_real _ fun σ =>
    integrable_sum_univ_real _ fun j => integrable_sum_univ_real _ fun τ => ?_
  have h1 := coulomb_prod_integrable_sq (hφ i σ).1 (hψ j τ)
  exact h1

lemma densityMatrix_mul_prod_integrable {N M : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ}
    {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (hφ : ∀ i σ, IsH1 (fun x => φ i x σ) (g i σ))
    {ψ : Fin M → E3 → Fin 2 → ℂ} {h : Fin M → Fin 2 → Fin 3 → E3 → ℂ}
    (hψ : ∀ i σ, IsH1 (fun x => ψ i x σ) (h i σ)) (σ τ : Fin 2) :
    Integrable (fun p : E3 × E3 =>
      starRingEnd ℂ (densityMatrix φ p.1 σ p.2 τ) * densityMatrix ψ p.1 σ p.2 τ / (dist p.1 p.2 : ℂ))
      (volume.prod volume) := by
  have heq : (fun p : E3 × E3 =>
      starRingEnd ℂ (densityMatrix φ p.1 σ p.2 τ) * densityMatrix ψ p.1 σ p.2 τ / (dist p.1 p.2 : ℂ)) =
      (fun p : E3 × E3 => ∑ i : Fin N, ∑ j : Fin M,
        (starRingEnd ℂ (φ i p.1 σ) * ψ j p.1 σ * φ i p.2 τ * starRingEnd ℂ (ψ j p.2 τ)) /
          (dist p.1 p.2 : ℂ)) := by
    ext p
    simp only [densityMatrix, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [heq]
  refine integrable_sum_univ_complex _ fun i => integrable_sum_univ_complex _ fun j => ?_
  have h1 := coulomb_prod_integrable_four (isH1_conj (hφ i σ)) (hψ j σ) (hφ i τ) (isH1_conj (hψ j τ))
  exact h1

lemma densityMatrix_norm_sq_prod_integrable {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ}
    {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (hφ : ∀ i σ, IsH1 (fun x => φ i x σ) (g i σ))
    (σ τ : Fin 2) :
    Integrable (fun p : E3 × E3 => ‖densityMatrix φ p.1 σ p.2 τ‖ ^ 2 / dist p.1 p.2)
      (volume.prod volume) := by
  refine (integrable_re (densityMatrix_mul_prod_integrable hφ hφ σ τ)).congr
    (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [← norm_sq_ofReal_eq_conj_mul, ← Complex.ofReal_div, Complex.ofReal_re]

lemma densityMatrix_conj_symm {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) (x y : E3) (σ τ : Fin 2) :
    starRingEnd ℂ (densityMatrix φ x σ y τ) = densityMatrix φ y τ x σ := by
  simp only [densityMatrix, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma fockForm_conj_symm {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ}
    {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (hφ : ∀ i σ, IsH1 (fun x => φ i x σ) (g i σ))
    {u v : E3 → Fin 2 → ℂ} {gu gv : Fin 2 → Fin 3 → E3 → ℂ}
    (hu : ∀ σ, IsH1 (fun x => u x σ) (gu σ)) (hv : ∀ σ, IsH1 (fun x => v x σ) (gv σ)) :
    fockForm φ v gv u gu = starRingEnd ℂ (fockForm φ u gu v gv) := by
  have hkin : fockKin gv gu = starRingEnd ℂ (fockKin gu gv) := by
    simp only [fockKin, map_mul, Complex.conj_ofReal, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ => ?_
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [mul_comm]
  have hnuc : fockNuc v u = starRingEnd ℂ (fockNuc u v) := by
    simp only [fockNuc, map_mul, map_ofNat, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [map_div₀, map_mul, Complex.conj_ofReal, mul_comm]
  have hdir : fockDir φ v u = starRingEnd ℂ (fockDir φ u v) := by
    simp only [fockDir, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [map_div₀, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hex : fockEx φ v u = starRingEnd ℂ (fockEx φ u v) := by
    simp only [fockEx, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    have hint_vu := fockEx_prod_integrable hφ hv hu τ σ
    have hint_uv := fockEx_prod_integrable hφ hu hv σ τ
    have hint_uv_conj : Integrable (fun p : E3 × E3 =>
        starRingEnd ℂ (starRingEnd ℂ (u p.1 σ) * densityMatrix φ p.1 σ p.2 τ * v p.2 τ /
          (dist p.1 p.2 : ℂ))) (volume.prod volume) :=
      hint_uv.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable
        hint_uv.aestronglyMeasurable) (Eventually.of_forall fun p => by simp)
    rw [← integral_prod _ hint_vu, integral_prod_symm _ hint_vu, ← integral_prod _ hint_uv,
      ← integral_conj, integral_prod _ hint_uv_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [map_div₀, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply,
      densityMatrix_conj_symm, dist_comm y x]
    ring
  simp only [fockForm, map_sub, map_add, hkin, hnuc, hdir, hex]

lemma fockForm_add_right {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ}
    {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (hφ : ∀ i σ, IsH1 (fun x => φ i x σ) (g i σ))
    {u v₁ v₂ : E3 → Fin 2 → ℂ} {gu gv₁ gv₂ : Fin 2 → Fin 3 → E3 → ℂ}
    (hu : ∀ σ, IsH1 (fun x => u x σ) (gu σ))
    (hv₁ : ∀ σ, IsH1 (fun x => v₁ x σ) (gv₁ σ))
    (hv₂ : ∀ σ, IsH1 (fun x => v₂ x σ) (gv₂ σ)) :
    fockForm φ u gu (fun x σ => v₁ x σ + v₂ x σ) (fun σ α x => gv₁ σ α x + gv₂ σ α x) =
      fockForm φ u gu v₁ gv₁ + fockForm φ u gu v₂ gv₂ := by
  have hkin : fockKin gu (fun σ α x => gv₁ σ α x + gv₂ σ α x) = fockKin gu gv₁ + fockKin gu gv₂ := by
    simp only [fockKin, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ => ?_
    simp_rw [mul_add]
    exact integral_add (memLp_two_integrable_conj_mul ((hu σ).2.1 α) ((hv₁ σ).2.1 α))
      (memLp_two_integrable_conj_mul ((hu σ).2.1 α) ((hv₂ σ).2.1 α))
  have hnuc : fockNuc u (fun x σ => v₁ x σ + v₂ x σ) = fockNuc u v₁ + fockNuc u v₂ := by
    simp only [fockNuc, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hi1 : Integrable (fun x : E3 => starRingEnd ℂ (u x σ) * v₁ x σ / (‖x‖ : ℂ)) := by
      simpa using coulomb_mul_integrable (isH1_conj (hu σ)) (hv₁ σ) 0
    have hi2 : Integrable (fun x : E3 => starRingEnd ℂ (u x σ) * v₂ x σ / (‖x‖ : ℂ)) := by
      simpa using coulomb_mul_integrable (isH1_conj (hu σ)) (hv₂ σ) 0
    have hpt : (fun x : E3 => starRingEnd ℂ (u x σ) * (v₁ x σ + v₂ x σ) / (‖x‖ : ℂ)) =
        (fun x : E3 => starRingEnd ℂ (u x σ) * v₁ x σ / (‖x‖ : ℂ) +
          starRingEnd ℂ (u x σ) * v₂ x σ / (‖x‖ : ℂ)) := by ext x; ring
    rw [hpt, integral_add hi1 hi2]
  have hdir : fockDir φ u (fun x σ => v₁ x σ + v₂ x σ) = fockDir φ u v₁ + fockDir φ u v₂ := by
    simp only [fockDir, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hi1 := fockDir_prod_integrable hφ hu hv₁ σ
    have hi2 := fockDir_prod_integrable hφ hu hv₂ σ
    have h12 : Integrable (fun p : E3 × E3 => starRingEnd ℂ (u p.1 σ) * (v₁ p.1 σ + v₂ p.1 σ) *
        (density φ p.2 : ℂ) / (dist p.1 p.2 : ℂ)) (volume.prod volume) :=
      (hi1.add hi2).congr (Eventually.of_forall fun p => by simp only [Pi.add_apply]; ring)
    rw [← integral_prod _ h12, ← integral_prod _ hi1, ← integral_prod _ hi2, ← integral_add hi1 hi2]
    exact integral_congr_ae (Eventually.of_forall fun p => by ring)
  have hex : fockEx φ u (fun x σ => v₁ x σ + v₂ x σ) = fockEx φ u v₁ + fockEx φ u v₂ := by
    simp only [fockEx, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    have hi1 := fockEx_prod_integrable hφ hu hv₁ σ τ
    have hi2 := fockEx_prod_integrable hφ hu hv₂ σ τ
    have h12 : Integrable (fun p : E3 × E3 => starRingEnd ℂ (u p.1 σ) *
        densityMatrix φ p.1 σ p.2 τ * (v₁ p.2 τ + v₂ p.2 τ) / (dist p.1 p.2 : ℂ))
        (volume.prod volume) :=
      (hi1.add hi2).congr (Eventually.of_forall fun p => by simp only [Pi.add_apply]; ring)
    rw [← integral_prod _ h12, ← integral_prod _ hi1, ← integral_prod _ hi2, ← integral_add hi1 hi2]
    exact integral_congr_ae (Eventually.of_forall fun p => by ring)
  simp only [fockForm, hkin, hnuc, hdir, hex]
  ring

lemma fockForm_smul_right {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ)
    (u v : E3 → Fin 2 → ℂ) (gu gv : Fin 2 → Fin 3 → E3 → ℂ) (c : ℂ) :
    fockForm φ u gu (fun x σ => c * v x σ) (fun σ α x => c * gv σ α x) =
      c * fockForm φ u gu v gv := by
  have hkin : fockKin gu (fun σ α x => c * gv σ α x) = c * fockKin gu gv := by
    unfold fockKin
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← integral_const_mul]
    congr 1; ext x; ring
  have hnuc : fockNuc u (fun x σ => c * v x σ) = c * fockNuc u v := by
    unfold fockNuc
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← integral_const_mul]
    congr 1; ext x; ring
  have hdir : fockDir φ u (fun x σ => c * v x σ) = c * fockDir φ u v := by
    unfold fockDir
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← integral_const_mul]
    congr 1; ext y; ring
  have hex : fockEx φ u (fun x σ => c * v x σ) = c * fockEx φ u v := by
    unfold fockEx
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← integral_const_mul]
    congr 1; ext y; ring
  simp only [fockForm, hkin, hnuc, hdir, hex]
  ring

lemma fockForm_zero_right {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ)
    (u : E3 → Fin 2 → ℂ) (gu : Fin 2 → Fin 3 → E3 → ℂ) :
    fockForm φ u gu (fun _ _ => 0) (fun _ _ _ => 0) = 0 := by
  have h := fockForm_smul_right φ u (fun _ _ => 0) gu (fun _ _ _ => 0) 0
  simpa using h

lemma fockForm_sum_right {N : ℕ} {ι : Type*} (s : Finset ι)
    {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ}
    (hφ : ∀ i σ, IsH1 (fun x => φ i x σ) (g i σ))
    {u : E3 → Fin 2 → ℂ} {gu : Fin 2 → Fin 3 → E3 → ℂ}
    (hu : ∀ σ, IsH1 (fun x => u x σ) (gu σ))
    (v : ι → E3 → Fin 2 → ℂ) (gv : ι → Fin 2 → Fin 3 → E3 → ℂ)
    (hv : ∀ k ∈ s, ∀ σ, IsH1 (fun x => v k x σ) (gv k σ)) :
    fockForm φ u gu (fun x σ => ∑ k ∈ s, v k x σ) (fun σ α x => ∑ k ∈ s, gv k σ α x) =
      ∑ k ∈ s, fockForm φ u gu (v k) (gv k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using fockForm_zero_right φ u gu
  | insert a s ha ih =>
    have ha' : ∀ σ, IsH1 (fun x => v a x σ) (gv a σ) := hv a (Finset.mem_insert_self a s)
    have hs' : ∀ σ, IsH1 (fun x => ∑ k ∈ s, v k x σ) (fun α x => ∑ k ∈ s, gv k σ α x) :=
      fun σ => isH1_sum s (fun k x => v k x σ) (fun k α x => gv k σ α x)
        (fun k hk => hv k (Finset.mem_insert_of_mem hk) σ)
    have hadd := fockForm_add_right hφ hu ha' hs'
    simp_rw [Finset.sum_insert ha]
    rw [hadd, ih (fun k hk => hv k (Finset.mem_insert_of_mem hk))]

lemma fockKin_diag_re {u : E3 → Fin 2 → ℂ} {gu : Fin 2 → Fin 3 → E3 → ℂ}
    (hu : ∀ σ, IsH1 (fun x => u x σ) (gu σ)) :
    (fockKin gu gu).re = (1 / 2 : ℝ) * ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖gu σ α x‖ ^ 2 := by
  simp only [fockKin, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ => ?_
  have hint := memLp_two_integrable_conj_mul ((hu σ).2.1 α) ((hu σ).2.1 α)
  rw [integral_re_eq hint]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← norm_sq_ofReal_eq_conj_mul, Complex.ofReal_re]

lemma fockNuc_diag_re {u : E3 → Fin 2 → ℂ} {gu : Fin 2 → Fin 3 → E3 → ℂ}
    (hu : ∀ σ, IsH1 (fun x => u x σ) (gu σ)) :
    (fockNuc u u).re = 9 * ∑ σ : Fin 2, ∫ x : E3, ‖u x σ‖ ^ 2 / ‖x‖ := by
  have h9 : (9 : ℂ) = ((9 : ℝ) : ℂ) := by norm_num
  simp only [fockNuc, h9, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hint : Integrable (fun x : E3 => starRingEnd ℂ (u x σ) * u x σ / (‖x‖ : ℂ)) := by
    simpa using coulomb_mul_integrable (isH1_conj (hu σ)) (hu σ) 0
  rw [integral_re_eq hint]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← norm_sq_ofReal_eq_conj_mul, ← Complex.ofReal_div, Complex.ofReal_re]

lemma fockDir_diag_re {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ}
    {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (hφ : ∀ i σ, IsH1 (fun x => φ i x σ) (g i σ))
    {u : E3 → Fin 2 → ℂ} {gu : Fin 2 → Fin 3 → E3 → ℂ}
    (hu : ∀ σ, IsH1 (fun x => u x σ) (gu σ)) :
    (fockDir φ u u).re = ∑ σ : Fin 2, ∫ x : E3, ‖u x σ‖ ^ 2 * ∫ y : E3, density φ y / dist x y := by
  simp only [fockDir, Complex.re_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hint := fockDir_prod_integrable hφ hu hu σ
  rw [← integral_prod _ hint, integral_re_eq hint]
  have hreal_int : Integrable (fun p : E3 × E3 => ‖u p.1 σ‖ ^ 2 * density φ p.2 / dist p.1 p.2)
      (volume.prod volume) := by
    refine (integrable_re hint).congr (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [← norm_sq_ofReal_eq_conj_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  have hcongr : (∫ p : E3 × E3,
      (starRingEnd ℂ (u p.1 σ) * u p.1 σ * (density φ p.2 : ℂ) / (dist p.1 p.2 : ℂ)).re
      ∂(volume.prod volume)) =
      ∫ p : E3 × E3, ‖u p.1 σ‖ ^ 2 * density φ p.2 / dist p.1 p.2 ∂(volume.prod volume) := by
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [← norm_sq_ofReal_eq_conj_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hcongr, integral_prod _ hreal_int]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_const_mul]
  congr 1; ext y; ring

lemma fockEx_diag_nonneg {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ}
    {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (hφ : ∀ i σ, IsH1 (fun x => φ i x σ) (g i σ))
    {u : E3 → Fin 2 → ℂ} {gu : Fin 2 → Fin 3 → E3 → ℂ}
    (hu : ∀ σ, IsH1 (fun x => u x σ) (gu σ)) :
    0 ≤ (fockEx φ u u).re := by
  let F : Fin N → E3 → ℂ := fun j x => ∑ σ : Fin 2, starRingEnd ℂ (u x σ) * φ j x σ
  have hF_int : ∀ j : Fin N, Integrable (F j) := fun j =>
    integrable_sum_univ_complex _ fun σ => memLp_two_integrable_conj_mul (hu σ).1 (hφ j σ).1
  have hF_prod : ∀ j : Fin N,
      Integrable (fun p : E3 × E3 => ‖F j p.1‖ * ‖F j p.2‖ / dist p.1 p.2) (volume.prod volume) := by
    intro j
    have hdom : Integrable (fun p : E3 × E3 => ∑ σ : Fin 2, ∑ τ : Fin 2,
        ‖u p.1 σ‖ * ‖φ j p.1 σ‖ * ‖u p.2 τ‖ * ‖φ j p.2 τ‖ / dist p.1 p.2) (volume.prod volume) := by
      refine integrable_sum_univ_real _ fun σ => integrable_sum_univ_real _ fun τ => ?_
      have h1 := coulomb_prod_integrable_four_norm (hu σ) (hφ j σ) (hu τ) (hφ j τ)
      exact h1
    have hmeas : AEStronglyMeasurable (fun p : E3 × E3 => ‖F j p.1‖ * ‖F j p.2‖ / dist p.1 p.2)
        (volume.prod volume) := by
      simp_rw [div_eq_mul_inv]
      exact (((hF_int j).norm.aestronglyMeasurable.comp_fst).mul
        ((hF_int j).norm.aestronglyMeasurable.comp_snd)).mul
        (measurable_inv.comp continuous_dist.measurable).aestronglyMeasurable
    refine hdom.mono' hmeas (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : ‖F j p.1‖ ≤ ∑ σ : Fin 2, ‖u p.1 σ‖ * ‖φ j p.1 σ‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun σ _ => by simp)
    have h2 : ‖F j p.2‖ ≤ ∑ τ : Fin 2, ‖u p.2 τ‖ * ‖φ j p.2 τ‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun τ _ => by simp)
    have hmul := mul_le_mul h1 h2 (norm_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
    have hdiv := div_le_div_of_nonneg_right hmul (dist_nonneg (x := p.1) (y := p.2))
    have heq : (∑ σ : Fin 2, ‖u p.1 σ‖ * ‖φ j p.1 σ‖) * (∑ τ : Fin 2, ‖u p.2 τ‖ * ‖φ j p.2 τ‖) /
        dist p.1 p.2 = ∑ σ : Fin 2, ∑ τ : Fin 2,
          ‖u p.1 σ‖ * ‖φ j p.1 σ‖ * ‖u p.2 τ‖ * ‖φ j p.2 τ‖ / dist p.1 p.2 := by
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun τ _ => by ring
    linarith
  have hF_cprod : ∀ j : Fin N,
      Integrable (fun p : E3 × E3 => F j p.1 * starRingEnd ℂ (F j p.2) / (dist p.1 p.2 : ℂ))
        (volume.prod volume) := by
    intro j
    have hmeas : AEStronglyMeasurable
        (fun p : E3 × E3 => F j p.1 * starRingEnd ℂ (F j p.2) / (dist p.1 p.2 : ℂ))
        (volume.prod volume) := by
      simp_rw [div_eq_mul_inv]
      exact (((hF_int j).aestronglyMeasurable.comp_fst).mul
        ((Complex.continuous_conj.comp_aestronglyMeasurable (hF_int j).aestronglyMeasurable).comp_snd)).mul
        (measurable_inv.comp (Complex.continuous_ofReal.comp continuous_dist).measurable).aestronglyMeasurable
    refine (hF_prod j).mono' hmeas (Eventually.of_forall fun p => ?_)
    simp [Complex.norm_real, Real.norm_of_nonneg dist_nonneg]
  have heq : fockEx φ u u = ∑ j : Fin N, ∫ x : E3, ∫ y : E3,
      F j x * starRingEnd ℂ (F j y) / (dist x y : ℂ) := by
    have hL : fockEx φ u u = ∫ p : E3 × E3, ∑ σ : Fin 2, ∑ τ : Fin 2,
        starRingEnd ℂ (u p.1 σ) * densityMatrix φ p.1 σ p.2 τ * u p.2 τ / (dist p.1 p.2 : ℂ)
        ∂(volume.prod volume) := by
      rw [integral_sum_univ_complex _ fun σ => integrable_sum_univ_complex _ fun τ => fockEx_prod_integrable hφ hu hu σ τ]
      unfold fockEx
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [integral_sum_univ_complex _ fun τ => fockEx_prod_integrable hφ hu hu σ τ]
      refine Finset.sum_congr rfl fun τ _ =>
        (integral_prod _ (fockEx_prod_integrable hφ hu hu σ τ)).symm
    have hR : (∑ j : Fin N, ∫ x : E3, ∫ y : E3, F j x * starRingEnd ℂ (F j y) / (dist x y : ℂ)) =
        ∫ p : E3 × E3, ∑ j : Fin N, F j p.1 * starRingEnd ℂ (F j p.2) / (dist p.1 p.2 : ℂ)
        ∂(volume.prod volume) := by
      rw [integral_sum_univ_complex _ hF_cprod]
      refine Finset.sum_congr rfl fun j _ => (integral_prod _ (hF_cprod j)).symm
    rw [hL, hR]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [← Finset.sum_div]
    congr 1
    have h1 : (∑ σ : Fin 2, ∑ τ : Fin 2,
        starRingEnd ℂ (u p.1 σ) * densityMatrix φ p.1 σ p.2 τ * u p.2 τ) =
        ∑ σ : Fin 2, ∑ τ : Fin 2, ∑ j : Fin N,
          starRingEnd ℂ (u p.1 σ) * φ j p.1 σ * (u p.2 τ * starRingEnd ℂ (φ j p.2 τ)) := by
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
      simp only [densityMatrix, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : (∑ j : Fin N, F j p.1 * starRingEnd ℂ (F j p.2)) =
        ∑ j : Fin N, ∑ σ : Fin 2, ∑ τ : Fin 2,
          starRingEnd ℂ (u p.1 σ) * φ j p.1 σ * (u p.2 τ * starRingEnd ℂ (φ j p.2 τ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [F, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
    rw [h1, h2]
    trans ∑ σ : Fin 2, ∑ j : Fin N, ∑ τ : Fin 2,
        starRingEnd ℂ (u p.1 σ) * φ j p.1 σ * (u p.2 τ * starRingEnd ℂ (φ j p.2 τ))
    · refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm
    · exact Finset.sum_comm
  rw [heq, Complex.re_sum]
  exact Finset.sum_nonneg fun j _ => coulomb_kernel_pos (hF_int j) (hF_prod j)

lemma fockEx_le_fockDir_diag {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ}
    {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (hφ : ∀ i σ, IsH1 (fun x => φ i x σ) (g i σ))
    {u : E3 → Fin 2 → ℂ} {gu : Fin 2 → Fin 3 → E3 → ℂ}
    (hu : ∀ σ, IsH1 (fun x => u x σ) (gu σ)) :
    (fockEx φ u u).re ≤ (fockDir φ u u).re := by
  have hint_ex : Integrable (fun p : E3 × E3 => ∑ σ : Fin 2, ∑ τ : Fin 2,
      (starRingEnd ℂ (u p.1 σ) * densityMatrix φ p.1 σ p.2 τ * u p.2 τ / (dist p.1 p.2 : ℂ)).re)
      (volume.prod volume) :=
    integrable_sum_univ_real _ fun σ => integrable_sum_univ_real _ fun τ =>
      integrable_re (fockEx_prod_integrable hφ hu hu σ τ)
  have hint_dir1 : Integrable (fun p : E3 × E3 =>
      (∑ σ : Fin 2, ‖u p.1 σ‖ ^ 2) * density φ p.2 / dist p.1 p.2) (volume.prod volume) := by
    have heq : (fun p : E3 × E3 => (∑ σ : Fin 2, ‖u p.1 σ‖ ^ 2) * density φ p.2 / dist p.1 p.2) =
        (fun p : E3 × E3 => ∑ σ : Fin 2, ∑ j : Fin N, ∑ τ : Fin 2,
          ‖u p.1 σ‖ ^ 2 * ‖φ j p.2 τ‖ ^ 2 / dist p.1 p.2) := by
      ext p
      simp only [density]
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
    rw [heq]
    refine integrable_sum_univ_real _ fun σ => integrable_sum_univ_real _ fun j =>
      integrable_sum_univ_real _ fun τ => ?_
    have h1 := coulomb_prod_integrable_sq (hu σ).1 (hφ j τ)
    exact h1
  have hint_dir2 : Integrable (fun p : E3 × E3 =>
      density φ p.1 * (∑ τ : Fin 2, ‖u p.2 τ‖ ^ 2) / dist p.1 p.2) (volume.prod volume) := by
    refine hint_dir1.swap.congr (Eventually.of_forall fun p => ?_)
    dsimp only [Function.comp_apply, Prod.swap]
    rw [dist_comm p.2 p.1, mul_comm]
  have hEx_eq : (fockEx φ u u).re = ∫ p : E3 × E3, ∑ σ : Fin 2, ∑ τ : Fin 2,
      (starRingEnd ℂ (u p.1 σ) * densityMatrix φ p.1 σ p.2 τ * u p.2 τ / (dist p.1 p.2 : ℂ)).re
      ∂(volume.prod volume) := by
    rw [integral_sum_univ_real _ fun σ => integrable_sum_univ_real _ fun τ =>
      integrable_re (fockEx_prod_integrable hφ hu hu σ τ)]
    simp only [fockEx, Complex.re_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_sum_univ_real _ fun τ => integrable_re (fockEx_prod_integrable hφ hu hu σ τ)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hi := fockEx_prod_integrable hφ hu hu σ τ
    rw [← integral_prod _ hi, integral_re_eq hi]
  have hDir_eq : (fockDir φ u u).re = ∫ p : E3 × E3,
      (∑ σ : Fin 2, ‖u p.1 σ‖ ^ 2) * density φ p.2 / dist p.1 p.2 ∂(volume.prod volume) := by
    rw [fockDir_diag_re hφ hu, integral_prod _ hint_dir1]
    have h_int_σ : ∀ σ : Fin 2, Integrable (fun x : E3 => ‖u x σ‖ ^ 2 * ∫ y : E3, density φ y / dist x y) := by
      intro σ
      have hi : Integrable (fun p : E3 × E3 => ‖u p.1 σ‖ ^ 2 * density φ p.2 / dist p.1 p.2)
          (volume.prod volume) := by
        have h1 : (fun p : E3 × E3 => ‖u p.1 σ‖ ^ 2 * density φ p.2 / dist p.1 p.2) =
            (fun p : E3 × E3 => ∑ j : Fin N, ∑ τ : Fin 2,
              ‖u p.1 σ‖ ^ 2 * ‖φ j p.2 τ‖ ^ 2 / dist p.1 p.2) := by
          ext p
          simp only [density]
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_div]
        rw [h1]
        refine integrable_sum_univ_real _ fun j => integrable_sum_univ_real _ fun τ => ?_
        have h2 := coulomb_prod_integrable_sq (hu σ).1 (hφ j τ)
        exact h2
      refine hi.integral_prod_left.congr (Eventually.of_forall fun x => ?_)
      dsimp only; rw [← integral_const_mul]; congr 1; ext y; ring
    rw [← integral_sum_univ_real _ h_int_σ]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← Finset.sum_mul, ← integral_const_mul]
    congr 1; ext y; ring
  have hDir_symm : (∫ p : E3 × E3,
      density φ p.1 * (∑ τ : Fin 2, ‖u p.2 τ‖ ^ 2) / dist p.1 p.2 ∂(volume.prod volume)) =
      ∫ p : E3 × E3, (∑ σ : Fin 2, ‖u p.1 σ‖ ^ 2) * density φ p.2 / dist p.1 p.2
        ∂(volume.prod volume) := by
    rw [integral_prod_symm _ hint_dir2, integral_prod _ hint_dir1]
    refine integral_congr_ae (Eventually.of_forall fun y => integral_congr_ae (Eventually.of_forall fun x => ?_))
    dsimp only; rw [dist_comm x y, mul_comm]
  have hpt : ∀ p : E3 × E3,
      (∑ σ : Fin 2, ∑ τ : Fin 2,
        (starRingEnd ℂ (u p.1 σ) * densityMatrix φ p.1 σ p.2 τ * u p.2 τ / (dist p.1 p.2 : ℂ)).re) ≤
      ((∑ σ : Fin 2, ‖u p.1 σ‖ ^ 2) * density φ p.2 / dist p.1 p.2 +
        density φ p.1 * (∑ τ : Fin 2, ‖u p.2 τ‖ ^ 2) / dist p.1 p.2) / 2 := by
    intro p
    have hre_div : ∀ z : ℂ, (z / (dist p.1 p.2 : ℂ)).re = z.re / dist p.1 p.2 := by
      intro z
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
    simp_rw [hre_div, ← Finset.sum_div]
    have hnum : (∑ σ : Fin 2, ∑ τ : Fin 2,
        (starRingEnd ℂ (u p.1 σ) * densityMatrix φ p.1 σ p.2 τ * u p.2 τ).re) ≤
        ((∑ σ : Fin 2, ‖u p.1 σ‖ ^ 2) * density φ p.2 +
          density φ p.1 * (∑ τ : Fin 2, ‖u p.2 τ‖ ^ 2)) / 2 := by
      have hexp : (∑ σ : Fin 2, ∑ τ : Fin 2,
          (starRingEnd ℂ (u p.1 σ) * densityMatrix φ p.1 σ p.2 τ * u p.2 τ).re) =
          ∑ j : Fin N, ((∑ σ : Fin 2, starRingEnd ℂ (u p.1 σ) * φ j p.1 σ) *
            (∑ τ : Fin 2, starRingEnd ℂ (φ j p.2 τ) * u p.2 τ)).re := by
        simp only [← Complex.re_sum]
        congr 1
        have hL : (∑ σ : Fin 2, ∑ τ : Fin 2,
            starRingEnd ℂ (u p.1 σ) * densityMatrix φ p.1 σ p.2 τ * u p.2 τ) =
            ∑ σ : Fin 2, ∑ τ : Fin 2, ∑ j : Fin N,
              starRingEnd ℂ (u p.1 σ) * φ j p.1 σ * (starRingEnd ℂ (φ j p.2 τ) * u p.2 τ) := by
          refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
          simp only [densityMatrix, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hR : (∑ j : Fin N, (∑ σ : Fin 2, starRingEnd ℂ (u p.1 σ) * φ j p.1 σ) *
            (∑ τ : Fin 2, starRingEnd ℂ (φ j p.2 τ) * u p.2 τ)) =
            ∑ j : Fin N, ∑ σ : Fin 2, ∑ τ : Fin 2,
              starRingEnd ℂ (u p.1 σ) * φ j p.1 σ * (starRingEnd ℂ (φ j p.2 τ) * u p.2 τ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => Finset.mul_sum _ _ _
        rw [hL, hR]
        trans ∑ σ : Fin 2, ∑ j : Fin N, ∑ τ : Fin 2,
            starRingEnd ℂ (u p.1 σ) * φ j p.1 σ * (starRingEnd ℂ (φ j p.2 τ) * u p.2 τ)
        · refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm
        · exact Finset.sum_comm
      rw [hexp]
      have h_each : ∀ j : Fin N,
          ((∑ σ : Fin 2, starRingEnd ℂ (u p.1 σ) * φ j p.1 σ) *
            (∑ τ : Fin 2, starRingEnd ℂ (φ j p.2 τ) * u p.2 τ)).re ≤
          ((∑ σ : Fin 2, ‖u p.1 σ‖ ^ 2) * (∑ τ : Fin 2, ‖φ j p.2 τ‖ ^ 2) +
            (∑ σ : Fin 2, ‖φ j p.1 σ‖ ^ 2) * (∑ τ : Fin 2, ‖u p.2 τ‖ ^ 2)) / 2 := by
        intro j
        have h1 : ((∑ σ : Fin 2, starRingEnd ℂ (u p.1 σ) * φ j p.1 σ) *
            (∑ τ : Fin 2, starRingEnd ℂ (φ j p.2 τ) * u p.2 τ)).re ≤
            ‖∑ σ : Fin 2, starRingEnd ℂ (u p.1 σ) * φ j p.1 σ‖ *
            ‖∑ τ : Fin 2, starRingEnd ℂ (φ j p.2 τ) * u p.2 τ‖ :=
          (Complex.re_le_norm _).trans_eq (norm_mul _ _)
        have hcs1 : ‖∑ σ : Fin 2, starRingEnd ℂ (u p.1 σ) * φ j p.1 σ‖ ^ 2 ≤
            (∑ σ : Fin 2, ‖u p.1 σ‖ ^ 2) * (∑ σ : Fin 2, ‖φ j p.1 σ‖ ^ 2) := by
          have ht : ‖∑ σ : Fin 2, starRingEnd ℂ (u p.1 σ) * φ j p.1 σ‖ ≤
              ∑ σ : Fin 2, ‖u p.1 σ‖ * ‖φ j p.1 σ‖ :=
            (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun σ _ => by simp)
          exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
            (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun σ => ‖u p.1 σ‖) (fun σ => ‖φ j p.1 σ‖))
        have hcs2 : ‖∑ τ : Fin 2, starRingEnd ℂ (φ j p.2 τ) * u p.2 τ‖ ^ 2 ≤
            (∑ τ : Fin 2, ‖φ j p.2 τ‖ ^ 2) * (∑ τ : Fin 2, ‖u p.2 τ‖ ^ 2) := by
          have ht : ‖∑ τ : Fin 2, starRingEnd ℂ (φ j p.2 τ) * u p.2 τ‖ ≤
              ∑ τ : Fin 2, ‖φ j p.2 τ‖ * ‖u p.2 τ‖ :=
            (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun τ _ => by simp)
          exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
            (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun τ => ‖φ j p.2 τ‖) (fun τ => ‖u p.2 τ‖))
        set A := (∑ σ : Fin 2, ‖u p.1 σ‖ ^ 2) * (∑ τ : Fin 2, ‖φ j p.2 τ‖ ^ 2)
        set B := (∑ σ : Fin 2, ‖φ j p.1 σ‖ ^ 2) * (∑ τ : Fin 2, ‖u p.2 τ‖ ^ 2)
        set X := ‖∑ σ : Fin 2, starRingEnd ℂ (u p.1 σ) * φ j p.1 σ‖
        set Y := ‖∑ τ : Fin 2, starRingEnd ℂ (φ j p.2 τ) * u p.2 τ‖
        have hXY2 : (X * Y) ^ 2 ≤ A * B := by
          have hmul := mul_le_mul hcs1 hcs2 (sq_nonneg _) (by positivity)
          have hAB : (∑ σ : Fin 2, ‖u p.1 σ‖ ^ 2) * (∑ σ : Fin 2, ‖φ j p.1 σ‖ ^ 2) *
              ((∑ τ : Fin 2, ‖φ j p.2 τ‖ ^ 2) * (∑ τ : Fin 2, ‖u p.2 τ‖ ^ 2)) = A * B := by
            simp only [A, B]; ring
          rw [mul_pow]; linarith
        have hAB_amgm : A * B ≤ ((A + B) / 2) ^ 2 := by nlinarith [sq_nonneg (A - B)]
        have hXY_le : X * Y ≤ (A + B) / 2 := by
          have hA : 0 ≤ A := by positivity
          have hB : 0 ≤ B := by positivity
          have hXY_nn : 0 ≤ X * Y := mul_nonneg (norm_nonneg _) (norm_nonneg _)
          nlinarith [sq_nonneg (X * Y - (A + B) / 2)]
        linarith
      calc (∑ j : Fin N, ((∑ σ : Fin 2, starRingEnd ℂ (u p.1 σ) * φ j p.1 σ) *
            (∑ τ : Fin 2, starRingEnd ℂ (φ j p.2 τ) * u p.2 τ)).re)
          ≤ ∑ j : Fin N, ((∑ σ : Fin 2, ‖u p.1 σ‖ ^ 2) * (∑ τ : Fin 2, ‖φ j p.2 τ‖ ^ 2) +
              (∑ σ : Fin 2, ‖φ j p.1 σ‖ ^ 2) * (∑ τ : Fin 2, ‖u p.2 τ‖ ^ 2)) / 2 :=
            Finset.sum_le_sum fun j _ => h_each j
        _ = ((∑ σ : Fin 2, ‖u p.1 σ‖ ^ 2) * density φ p.2 +
              density φ p.1 * (∑ τ : Fin 2, ‖u p.2 τ‖ ^ 2)) / 2 := by
            simp only [density, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.sum_mul]
    have hdiv := div_le_div_of_nonneg_right hnum (dist_nonneg (x := p.1) (y := p.2))
    have heq : ((∑ σ : Fin 2, ‖u p.1 σ‖ ^ 2) * density φ p.2 +
        density φ p.1 * (∑ τ : Fin 2, ‖u p.2 τ‖ ^ 2)) / 2 / dist p.1 p.2 =
        ((∑ σ : Fin 2, ‖u p.1 σ‖ ^ 2) * density φ p.2 / dist p.1 p.2 +
          density φ p.1 * (∑ τ : Fin 2, ‖u p.2 τ‖ ^ 2) / dist p.1 p.2) / 2 := by ring
    linarith
  rw [hEx_eq, hDir_eq]
  have hint_add : Integrable (fun p : E3 × E3 =>
      (∑ σ : Fin 2, ‖u p.1 σ‖ ^ 2) * density φ p.2 / dist p.1 p.2 +
      density φ p.1 * (∑ τ : Fin 2, ‖u p.2 τ‖ ^ 2) / dist p.1 p.2) (volume.prod volume) :=
    hint_dir1.add hint_dir2
  have hmono := integral_mono hint_ex (hint_add.div_const 2) hpt
  rw [integral_div, integral_add hint_dir1 hint_dir2, hDir_symm] at hmono
  linarith

lemma fockForm_diag_lower_bound {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ}
    {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (hφ : ∀ i σ, IsH1 (fun x => φ i x σ) (g i σ))
    {u : E3 → Fin 2 → ℂ} {gu : Fin 2 → Fin 3 → E3 → ℂ}
    (hu : ∀ σ, IsH1 (fun x => u x σ) (gu σ)) :
    -(81 / 2 : ℝ) * (∑ σ : Fin 2, ∫ x : E3, ‖u x σ‖ ^ 2) ≤ (fockForm φ u gu u gu).re := by
  have hre : (fockForm φ u gu u gu).re =
      (fockKin gu gu).re - (fockNuc u u).re + ((fockDir φ u u).re - (fockEx φ u u).re) := by
    simp only [fockForm, Complex.sub_re, Complex.add_re]; ring
  rw [hre, fockKin_diag_re hu, fockNuc_diag_re hu]
  have hJK := fockEx_le_fockDir_diag hφ hu
  have hcb : ∑ σ : Fin 2, ∫ x : E3, ‖u x σ‖ ^ 2 / ‖x‖ ≤
      (9 / 2 : ℝ) * (∑ σ : Fin 2, ∫ x : E3, ‖u x σ‖ ^ 2) +
      (1 / 18 : ℝ) * (∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖gu σ α x‖ ^ 2) := by
    calc (∑ σ : Fin 2, ∫ x : E3, ‖u x σ‖ ^ 2 / ‖x‖)
        ≤ ∑ σ : Fin 2, ((9 / 2 : ℝ) * (∫ x : E3, ‖u x σ‖ ^ 2) +
            (1 / (2 * 9) : ℝ) * (∑ α : Fin 3, ∫ x : E3, ‖gu σ α x‖ ^ 2)) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          simpa using (coulomb_grad_bound_param (hu σ) 0 (by norm_num : (0 : ℝ) < 9)).2
      _ = (9 / 2 : ℝ) * (∑ σ : Fin 2, ∫ x : E3, ‖u x σ‖ ^ 2) +
            (1 / 18 : ℝ) * (∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖gu σ α x‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; norm_num
  linarith

lemma fockForm_diag_upper_bound {φ : Fin 9 → E3 → Fin 2 → ℂ}
    {g : Fin 9 → Fin 2 → Fin 3 → E3 → ℂ} (hφ : IsAdmissible φ g)
    (hK : (∑ i : Fin 9, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖g i σ α x‖ ^ 2) ≤ 729)
    {u : E3 → Fin 2 → ℂ} {gu : Fin 2 → Fin 3 → E3 → ℂ}
    (hu : ∀ σ, IsH1 (fun x => u x σ) (gu σ)) :
    (fockForm φ u gu u gu).re ≤
      (1 / 2 : ℝ) * (∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖gu σ α x‖ ^ 2) +
      81 * (∑ σ : Fin 2, ∫ x : E3, ‖u x σ‖ ^ 2) := by
  have hre : (fockForm φ u gu u gu).re =
      (fockKin gu gu).re - (fockNuc u u).re + (fockDir φ u u).re - (fockEx φ u u).re := by
    simp only [fockForm, Complex.sub_re, Complex.add_re]
  rw [hre, fockKin_diag_re hu, fockNuc_diag_re hu, fockDir_diag_re hφ.1 hu]
  have hEx_nn := fockEx_diag_nonneg hφ.1 hu
  have hNuc_nn : 0 ≤ 9 * ∑ σ : Fin 2, ∫ x : E3, ‖u x σ‖ ^ 2 / ‖x‖ :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun σ _ => integral_nonneg fun x => by positivity)
  have hV_le : ∀ x : E3, ∫ y : E3, density φ y / dist x y ≤ 81 := by
    intro x
    have hcb := (density_coulomb_bound hφ x).2
    have hsqrt9 : Real.sqrt ((9 : ℕ) : ℝ) = 3 := by
      rw [show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrtK : Real.sqrt (∑ i : Fin 9, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ y : E3, ‖g i σ α y‖ ^ 2) ≤ 27 := by
      rw [show (27 : ℝ) = Real.sqrt 729 by rw [show (729 : ℝ) = 27 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hK
    rw [hsqrt9] at hcb
    linarith
  have hDir_le : (∑ σ : Fin 2, ∫ x : E3, ‖u x σ‖ ^ 2 * ∫ y : E3, density φ y / dist x y) ≤
      81 * ∑ σ : Fin 2, ∫ x : E3, ‖u x σ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    have hi : Integrable (fun x : E3 => ‖u x σ‖ ^ 2 * ∫ y : E3, density φ y / dist x y) := by
      have hp : Integrable (fun p : E3 × E3 => ‖u p.1 σ‖ ^ 2 * density φ p.2 / dist p.1 p.2)
          (volume.prod volume) := by
        have h1 : (fun p : E3 × E3 => ‖u p.1 σ‖ ^ 2 * density φ p.2 / dist p.1 p.2) =
            (fun p : E3 × E3 => ∑ j : Fin 9, ∑ τ : Fin 2,
              ‖u p.1 σ‖ ^ 2 * ‖φ j p.2 τ‖ ^ 2 / dist p.1 p.2) := by
          ext p
          simp only [density]
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_div]
        rw [h1]
        refine integrable_sum_univ_real _ fun j => integrable_sum_univ_real _ fun τ => ?_
        have h2 := coulomb_prod_integrable_sq (hu σ).1 (hφ.1 j τ)
        exact h2
      refine hp.integral_prod_left.congr (Eventually.of_forall fun x => ?_)
      dsimp only; rw [← integral_const_mul]; congr 1; ext y; ring
    rw [← integral_const_mul]
    refine integral_mono hi ((hu σ).1.norm.integrable_sq.const_mul 81) fun x => ?_
    have := mul_le_mul_of_nonneg_left (hV_le x) (sq_nonneg ‖u x σ‖)
    linarith
  linarith

-- Exact Energy Expansion: hfEnergy 9 ψ h - hfEnergy 9 φ g
lemma hfEnergy_diff_expansion {φ ψ : Fin 9 → E3 → Fin 2 → ℂ}
    {g h : Fin 9 → Fin 2 → Fin 3 → E3 → ℂ}
    (hφ : ∀ i σ, IsH1 (fun x => φ i x σ) (g i σ))
    (hψ : ∀ i σ, IsH1 (fun x => ψ i x σ) (h i σ)) :
    let δ : Fin 9 → E3 → Fin 2 → ℂ := fun i x σ => ψ i x σ - φ i x σ
    let dg : Fin 9 → Fin 2 → Fin 3 → E3 → ℂ := fun i σ α x => h i σ α x - g i σ α x
    hfEnergy 9 ψ h - hfEnergy 9 φ g =
      2 * (∑ i : Fin 9, fockForm φ (φ i) (g i) (δ i) (dg i)).re +
      (∑ i : Fin 9, fockForm φ (δ i) (dg i) (δ i) (dg i)).re +
      (1 / 2 : ℝ) * (∫ x : E3, ∫ y : E3,
        (density ψ x - density φ x) * (density ψ y - density φ y) / dist x y) -
      (1 / 2 : ℝ) * (∫ x : E3, ∫ y : E3,
        (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix ψ x σ y τ - densityMatrix φ x σ y τ‖ ^ 2) / dist x y) := by
  intro δ dg
  have hδ : ∀ i σ, IsH1 (fun x => δ i x σ) (dg i σ) :=
    fun i σ => isH1_sub (hψ i σ) (hφ i σ)
  have hnorm_diff : ∀ a b : ℂ, ‖b‖ ^ 2 - ‖a‖ ^ 2 =
      2 * (starRingEnd ℂ a * (b - a)).re + ‖b - a‖ ^ 2 := by
    intro a b
    have h1 : ‖b‖ ^ 2 = (starRingEnd ℂ b * b).re := by
      rw [← norm_sq_ofReal_eq_conj_mul, Complex.ofReal_re]
    have h2 : ‖a‖ ^ 2 = (starRingEnd ℂ a * a).re := by
      rw [← norm_sq_ofReal_eq_conj_mul, Complex.ofReal_re]
    have h3 : ‖b - a‖ ^ 2 = (starRingEnd ℂ (b - a) * (b - a)).re := by
      rw [← norm_sq_ofReal_eq_conj_mul, Complex.ofReal_re]
    rw [h1, h2, h3]
    simp only [map_sub, sub_mul, mul_sub, Complex.sub_re, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  -- Part 1: One-body difference
  have h1body :
      (∑ i : Fin 9, ∑ σ : Fin 2, ∫ x : E3, ((∑ α : Fin 3, ‖h i σ α x‖ ^ 2) / 2 - 9 / ‖x‖ * ‖ψ i x σ‖ ^ 2)) -
      (∑ i : Fin 9, ∑ σ : Fin 2, ∫ x : E3, ((∑ α : Fin 3, ‖g i σ α x‖ ^ 2) / 2 - 9 / ‖x‖ * ‖φ i x σ‖ ^ 2)) =
      2 * (∑ i : Fin 9, (fockKin (g i) (dg i) - fockNuc (φ i) (δ i))).re +
      (∑ i : Fin 9, (fockKin (dg i) (dg i) - fockNuc (δ i) (δ i))).re := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    have heach : ∀ i : Fin 9,
        (∑ σ : Fin 2, ((∫ x : E3, ((∑ α : Fin 3, ‖h i σ α x‖ ^ 2) / 2 - 9 / ‖x‖ * ‖ψ i x σ‖ ^ 2)) -
          (∫ x : E3, ((∑ α : Fin 3, ‖g i σ α x‖ ^ 2) / 2 - 9 / ‖x‖ * ‖φ i x σ‖ ^ 2)))) =
        2 * (fockKin (g i) (dg i) - fockNuc (φ i) (δ i)).re +
        (fockKin (dg i) (dg i) - fockNuc (δ i) (δ i)).re := by
      intro i
      have hsub_σ : ∀ σ : Fin 2,
          (∫ x : E3, ((∑ α : Fin 3, ‖h i σ α x‖ ^ 2) / 2 - 9 / ‖x‖ * ‖ψ i x σ‖ ^ 2)) -
          (∫ x : E3, ((∑ α : Fin 3, ‖g i σ α x‖ ^ 2) / 2 - 9 / ‖x‖ * ‖φ i x σ‖ ^ 2)) =
          ((∑ α : Fin 3, (2 * (∫ x : E3, starRingEnd ℂ (g i σ α x) * dg i σ α x).re +
            ∫ x : E3, ‖dg i σ α x‖ ^ 2)) / 2) -
          9 * (2 * (∫ x : E3, starRingEnd ℂ (φ i x σ) * δ i x σ / (‖x‖ : ℂ)).re +
            ∫ x : E3, ‖δ i x σ‖ ^ 2 / ‖x‖) := by
        intro σ
        have hg_h : Integrable (fun x : E3 => (∑ α : Fin 3, ‖h i σ α x‖ ^ 2) / 2) :=
          (integrable_sum_univ_real _ fun α => ((hψ i σ).2.1 α).norm.integrable_sq).div_const 2
        have hv_h : Integrable (fun x : E3 => 9 / ‖x‖ * ‖ψ i x σ‖ ^ 2) := by
          refine ((coulomb_grad_bound (hψ i σ) 0).1.const_mul 9).congr (Eventually.of_forall fun x => ?_)
          dsimp only; simp [div_eq_mul_inv]; ring
        have hg_g : Integrable (fun x : E3 => (∑ α : Fin 3, ‖g i σ α x‖ ^ 2) / 2) :=
          (integrable_sum_univ_real _ fun α => ((hφ i σ).2.1 α).norm.integrable_sq).div_const 2
        have hv_g : Integrable (fun x : E3 => 9 / ‖x‖ * ‖φ i x σ‖ ^ 2) := by
          refine ((coulomb_grad_bound (hφ i σ) 0).1.const_mul 9).congr (Eventually.of_forall fun x => ?_)
          dsimp only; simp [div_eq_mul_inv]; ring
        rw [integral_sub hg_h hv_h, integral_sub hg_g hv_g, integral_div, integral_div,
          integral_sum_univ_real _ (fun α => ((hψ i σ).2.1 α).norm.integrable_sq),
          integral_sum_univ_real _ (fun α => ((hφ i σ).2.1 α).norm.integrable_sq)]
        have hkin_α : ∀ α : Fin 3,
            (∫ x : E3, ‖h i σ α x‖ ^ 2) - (∫ x : E3, ‖g i σ α x‖ ^ 2) =
            2 * (∫ x : E3, starRingEnd ℂ (g i σ α x) * dg i σ α x).re +
            ∫ x : E3, ‖dg i σ α x‖ ^ 2 := by
          intro α
          rw [← integral_sub ((hψ i σ).2.1 α).norm.integrable_sq ((hφ i σ).2.1 α).norm.integrable_sq]
          have hc := memLp_two_integrable_conj_mul ((hφ i σ).2.1 α) ((hδ i σ).2.1 α)
          have hd := ((hδ i σ).2.1 α).norm.integrable_sq
          rw [integral_re_eq hc, ← integral_const_mul,
            ← integral_add ((integrable_re hc).const_mul 2) hd]
          refine integral_congr_ae (Eventually.of_forall fun x => hnorm_diff (g i σ α x) (h i σ α x))
        have hnuc_eq : (∫ x : E3, 9 / ‖x‖ * ‖ψ i x σ‖ ^ 2) - (∫ x : E3, 9 / ‖x‖ * ‖φ i x σ‖ ^ 2) =
            9 * (2 * (∫ x : E3, starRingEnd ℂ (φ i x σ) * δ i x σ / (‖x‖ : ℂ)).re +
              ∫ x : E3, ‖δ i x σ‖ ^ 2 / ‖x‖) := by
          rw [← integral_sub hv_h hv_g]
          have hc : Integrable (fun x : E3 => starRingEnd ℂ (φ i x σ) * δ i x σ / (‖x‖ : ℂ)) := by
            simpa using coulomb_mul_integrable (isH1_conj (hφ i σ)) (hδ i σ) 0
          have hd : Integrable (fun x : E3 => ‖δ i x σ‖ ^ 2 / ‖x‖) := by
            simpa using (coulomb_grad_bound (hδ i σ) 0).1
          rw [integral_re_eq hc, ← integral_const_mul,
            ← integral_add ((integrable_re hc).const_mul 2) hd, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only
          have hdiv_re : (starRingEnd ℂ (φ i x σ) * δ i x σ / (‖x‖ : ℂ)).re =
              (starRingEnd ℂ (φ i x σ) * δ i x σ).re / ‖x‖ := by
            rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
          rw [hdiv_re]
          have hnd := hnorm_diff (φ i x σ) (ψ i x σ)
          have h1 : 9 / ‖x‖ * ‖ψ i x σ‖ ^ 2 - 9 / ‖x‖ * ‖φ i x σ‖ ^ 2 =
              9 * ((‖ψ i x σ‖ ^ 2 - ‖φ i x σ‖ ^ 2) / ‖x‖) := by ring
          rw [h1, hnd]; ring
        have hkin_sum : (∑ α : Fin 3, ∫ x : E3, ‖h i σ α x‖ ^ 2) / 2 -
            (∑ α : Fin 3, ∫ x : E3, ‖g i σ α x‖ ^ 2) / 2 =
            (∑ α : Fin 3, (2 * (∫ x : E3, starRingEnd ℂ (g i σ α x) * dg i σ α x).re +
              ∫ x : E3, ‖dg i σ α x‖ ^ 2)) / 2 := by
          rw [← sub_div, ← Finset.sum_sub_distrib]
          congr 1
          exact Finset.sum_congr rfl fun α _ => hkin_α α
        linarith
      simp_rw [hsub_σ]
      rw [Complex.sub_re, Complex.sub_re, fockKin_diag_re (hδ i), fockNuc_diag_re (hδ i)]
      have h9 : (9 : ℂ) = ((9 : ℝ) : ℂ) := by norm_num
      simp only [fockKin, fockNuc, h9, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.re_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_div, ← Finset.mul_sum]
      ring
    simp_rw [heach, Finset.sum_add_distrib, ← Finset.mul_sum, Complex.re_sum]
  -- Part 2: Two-body direct difference
  have hdir_diff :
      (1 / 2 : ℝ) * (∫ x : E3, ∫ y : E3, density ψ x * density ψ y / dist x y) -
      (1 / 2 : ℝ) * (∫ x : E3, ∫ y : E3, density φ x * density φ y / dist x y) =
      2 * (∑ i : Fin 9, fockDir φ (φ i) (δ i)).re +
      (∑ i : Fin 9, fockDir φ (δ i) (δ i)).re +
      (1 / 2 : ℝ) * (∫ x : E3, ∫ y : E3,
        (density ψ x - density φ x) * (density ψ y - density φ y) / dist x y) := by
    have hψψ := density_prod_integrable hψ hψ
    have hφφ := density_prod_integrable hφ hφ
    have hψφ := density_prod_integrable hψ hφ
    have hφψ := density_prod_integrable hφ hψ
    have hΔΔ : Integrable (fun p : E3 × E3 =>
        (density ψ p.1 - density φ p.1) * (density ψ p.2 - density φ p.2) / dist p.1 p.2)
        (volume.prod volume) :=
      (((hψψ.sub hψφ).sub hφψ).add hφφ).congr
        (Eventually.of_forall fun p => by simp only [Pi.sub_apply, Pi.add_apply]; ring)
    have hΔφ : Integrable (fun p : E3 × E3 =>
        (density ψ p.1 - density φ p.1) * density φ p.2 / dist p.1 p.2) (volume.prod volume) :=
      (hψφ.sub hφφ).congr (Eventually.of_forall fun p => by simp only [Pi.sub_apply]; ring)
    have hφΔ : Integrable (fun p : E3 × E3 =>
        density φ p.1 * (density ψ p.2 - density φ p.2) / dist p.1 p.2) (volume.prod volume) :=
      (hφψ.sub hφφ).congr (Eventually.of_forall fun p => by simp only [Pi.sub_apply]; ring)
    have hsymm : (∫ p : E3 × E3,
        density φ p.1 * (density ψ p.2 - density φ p.2) / dist p.1 p.2 ∂(volume.prod volume)) =
        ∫ p : E3 × E3, (density ψ p.1 - density φ p.1) * density φ p.2 / dist p.1 p.2
          ∂(volume.prod volume) := by
      rw [integral_prod_symm _ hφΔ, integral_prod _ hΔφ]
      refine integral_congr_ae (Eventually.of_forall fun y =>
        integral_congr_ae (Eventually.of_forall fun x => ?_))
      dsimp only; rw [dist_comm x y, mul_comm]
    have hstep1 :
        (1 / 2 : ℝ) * (∫ x : E3, ∫ y : E3, density ψ x * density ψ y / dist x y) -
        (1 / 2 : ℝ) * (∫ x : E3, ∫ y : E3, density φ x * density φ y / dist x y) -
        (1 / 2 : ℝ) * (∫ x : E3, ∫ y : E3,
          (density ψ x - density φ x) * (density ψ y - density φ y) / dist x y) =
        ∫ p : E3 × E3, (density ψ p.1 - density φ p.1) * density φ p.2 / dist p.1 p.2
          ∂(volume.prod volume) := by
      rw [← integral_prod _ hψψ, ← integral_prod _ hφφ, ← integral_prod _ hΔΔ]
      have hsub1 : Integrable (fun p : E3 × E3 =>
          density ψ p.1 * density ψ p.2 / dist p.1 p.2 -
          density φ p.1 * density φ p.2 / dist p.1 p.2) (volume.prod volume) :=
        hψψ.sub hφφ
      have hcomb : (∫ p : E3 × E3, density ψ p.1 * density ψ p.2 / dist p.1 p.2 ∂(volume.prod volume)) -
          (∫ p : E3 × E3, density φ p.1 * density φ p.2 / dist p.1 p.2 ∂(volume.prod volume)) -
          (∫ p : E3 × E3, (density ψ p.1 - density φ p.1) * (density ψ p.2 - density φ p.2) / dist p.1 p.2
            ∂(volume.prod volume)) =
          (∫ p : E3 × E3, (density ψ p.1 - density φ p.1) * density φ p.2 / dist p.1 p.2
            ∂(volume.prod volume)) +
          (∫ p : E3 × E3, density φ p.1 * (density ψ p.2 - density φ p.2) / dist p.1 p.2
            ∂(volume.prod volume)) := by
        rw [← integral_sub hψψ hφφ, ← integral_sub hsub1 hΔΔ, ← integral_add hΔφ hφΔ]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        dsimp only; ring
      rw [hsymm] at hcomb
      linarith
    have hstep2 :
        (∫ p : E3 × E3, (density ψ p.1 - density φ p.1) * density φ p.2 / dist p.1 p.2
          ∂(volume.prod volume)) =
        2 * (∑ i : Fin 9, fockDir φ (φ i) (δ i)).re + (∑ i : Fin 9, fockDir φ (δ i) (δ i)).re := by
      have hi_cross : ∀ (i : Fin 9) (σ : Fin 2), Integrable (fun p : E3 × E3 =>
          (starRingEnd ℂ (φ i p.1 σ) * δ i p.1 σ * (density φ p.2 : ℂ) / (dist p.1 p.2 : ℂ)).re)
          (volume.prod volume) := fun i σ =>
        integrable_re (fockDir_prod_integrable hφ (hφ i) (hδ i) σ)
      have hi_diag : ∀ (i : Fin 9) (σ : Fin 2), Integrable (fun p : E3 × E3 =>
          (starRingEnd ℂ (δ i p.1 σ) * δ i p.1 σ * (density φ p.2 : ℂ) / (dist p.1 p.2 : ℂ)).re)
          (volume.prod volume) := fun i σ =>
        integrable_re (fockDir_prod_integrable hφ (hδ i) (hδ i) σ)
      have hre_cross : (∑ i : Fin 9, fockDir φ (φ i) (δ i)).re =
          ∫ p : E3 × E3, ∑ i : Fin 9, ∑ σ : Fin 2,
            (starRingEnd ℂ (φ i p.1 σ) * δ i p.1 σ * (density φ p.2 : ℂ) / (dist p.1 p.2 : ℂ)).re
          ∂(volume.prod volume) := by
        rw [integral_sum_univ_real _ fun i => integrable_sum_univ_real _ fun σ => hi_cross i σ]
        simp only [fockDir, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_sum_univ_real _ fun σ => hi_cross i σ]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hi := fockDir_prod_integrable hφ (hφ i) (hδ i) σ
        rw [← integral_prod _ hi, integral_re_eq hi]
      have hre_diag : (∑ i : Fin 9, fockDir φ (δ i) (δ i)).re =
          ∫ p : E3 × E3, ∑ i : Fin 9, ∑ σ : Fin 2,
            (starRingEnd ℂ (δ i p.1 σ) * δ i p.1 σ * (density φ p.2 : ℂ) / (dist p.1 p.2 : ℂ)).re
          ∂(volume.prod volume) := by
        rw [integral_sum_univ_real _ fun i => integrable_sum_univ_real _ fun σ => hi_diag i σ]
        simp only [fockDir, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_sum_univ_real _ fun σ => hi_diag i σ]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hi := fockDir_prod_integrable hφ (hδ i) (hδ i) σ
        rw [← integral_prod _ hi, integral_re_eq hi]
      have hi_cross_sum := integrable_sum_univ_real _ fun i => integrable_sum_univ_real _ fun σ => hi_cross i σ
      have hi_diag_sum := integrable_sum_univ_real _ fun i => integrable_sum_univ_real _ fun σ => hi_diag i σ
      rw [hre_cross, hre_diag, ← integral_const_mul,
        ← integral_add (hi_cross_sum.const_mul 2) hi_diag_sum]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      have hre_real : ∀ (z : ℂ) (r s : ℝ), (z * (r : ℂ) / (s : ℂ)).re = z.re * r / s := by
        intro z r s
        rw [mul_div_assoc, ← Complex.ofReal_div, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, mul_div_assoc]
      simp_rw [hre_real]
      have hpt_ρ : density ψ p.1 - density φ p.1 =
          ∑ i : Fin 9, ∑ σ : Fin 2, (2 * (starRingEnd ℂ (φ i p.1 σ) * δ i p.1 σ).re +
            (starRingEnd ℂ (δ i p.1 σ) * δ i p.1 σ).re) := by
        simp only [density, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
        have hnd := hnorm_diff (φ i p.1 σ) (ψ i p.1 σ)
        have hsq : ‖δ i p.1 σ‖ ^ 2 = (starRingEnd ℂ (δ i p.1 σ) * δ i p.1 σ).re := by
          rw [← norm_sq_ofReal_eq_conj_mul, Complex.ofReal_re]
        rw [← hsq]; exact hnd
      rw [hpt_ρ]
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
      rw [add_mul, add_div, Finset.sum_mul, Finset.sum_div, Finset.sum_mul, Finset.sum_div]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => by ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.sum_div]
    linarith
  -- Part 3: Two-body exchange difference
  have hex_diff :
      -((1 / 2 : ℝ) * (∫ x : E3, ∫ y : E3,
          (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix ψ x σ y τ‖ ^ 2) / dist x y)) +
      (1 / 2 : ℝ) * (∫ x : E3, ∫ y : E3,
          (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix φ x σ y τ‖ ^ 2) / dist x y) =
      -2 * (∑ i : Fin 9, fockEx φ (φ i) (δ i)).re -
      (∑ i : Fin 9, fockEx φ (δ i) (δ i)).re -
      (1 / 2 : ℝ) * (∫ x : E3, ∫ y : E3,
        (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix ψ x σ y τ - densityMatrix φ x σ y τ‖ ^ 2) / dist x y) := by
    have hi_ψ : Integrable (fun p : E3 × E3 =>
        (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix ψ p.1 σ p.2 τ‖ ^ 2) / dist p.1 p.2)
        (volume.prod volume) := by
      simp_rw [Finset.sum_div]
      exact integrable_sum_univ_real _ fun σ => integrable_sum_univ_real _ fun τ =>
        densityMatrix_norm_sq_prod_integrable hψ σ τ
    have hi_φ : Integrable (fun p : E3 × E3 =>
        (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix φ p.1 σ p.2 τ‖ ^ 2) / dist p.1 p.2)
        (volume.prod volume) := by
      simp_rw [Finset.sum_div]
      exact integrable_sum_univ_real _ fun σ => integrable_sum_univ_real _ fun τ =>
        densityMatrix_norm_sq_prod_integrable hφ σ τ
    have hi_Δ : Integrable (fun p : E3 × E3 =>
        (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix ψ p.1 σ p.2 τ - densityMatrix φ p.1 σ p.2 τ‖ ^ 2) /
          dist p.1 p.2) (volume.prod volume) := by
      simp_rw [Finset.sum_div]
      refine integrable_sum_univ_real _ fun σ => integrable_sum_univ_real _ fun τ => ?_
      have h1 := densityMatrix_norm_sq_prod_integrable hψ σ τ
      have h2 := densityMatrix_norm_sq_prod_integrable hφ σ τ
      have h3 := integrable_re (densityMatrix_mul_prod_integrable hφ hψ σ τ)
      refine ((h1.add h2).sub (h3.const_mul 2)).congr (Eventually.of_forall fun p => ?_)
      simp only [Pi.sub_apply, Pi.add_apply]
      have hsub : ‖densityMatrix ψ p.1 σ p.2 τ - densityMatrix φ p.1 σ p.2 τ‖ ^ 2 =
          ‖densityMatrix ψ p.1 σ p.2 τ‖ ^ 2 + ‖densityMatrix φ p.1 σ p.2 τ‖ ^ 2 -
          2 * (starRingEnd ℂ (densityMatrix φ p.1 σ p.2 τ) * densityMatrix ψ p.1 σ p.2 τ).re := by
        have hnd := hnorm_diff (densityMatrix φ p.1 σ p.2 τ) (densityMatrix ψ p.1 σ p.2 τ)
        have hmul : (starRingEnd ℂ (densityMatrix φ p.1 σ p.2 τ) *
            (densityMatrix ψ p.1 σ p.2 τ - densityMatrix φ p.1 σ p.2 τ)).re =
            (starRingEnd ℂ (densityMatrix φ p.1 σ p.2 τ) * densityMatrix ψ p.1 σ p.2 τ).re -
            ‖densityMatrix φ p.1 σ p.2 τ‖ ^ 2 := by
          rw [mul_sub, Complex.sub_re, ← norm_sq_ofReal_eq_conj_mul, Complex.ofReal_re]
        linarith
      have hre_div : (starRingEnd ℂ (densityMatrix φ p.1 σ p.2 τ) *
          densityMatrix ψ p.1 σ p.2 τ / (dist p.1 p.2 : ℂ)).re =
          (starRingEnd ℂ (densityMatrix φ p.1 σ p.2 τ) * densityMatrix ψ p.1 σ p.2 τ).re /
            dist p.1 p.2 := by
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
      rw [hsub, hre_div]; ring
    rw [← integral_prod _ hi_ψ, ← integral_prod _ hi_φ, ← integral_prod _ hi_Δ]
    have hEx_rhs :
        2 * (∑ i : Fin 9, fockEx φ (φ i) (δ i)).re + (∑ i : Fin 9, fockEx φ (δ i) (δ i)).re =
        ∫ p : E3 × E3, ∑ σ : Fin 2, ∑ τ : Fin 2,
          (starRingEnd ℂ (densityMatrix φ p.1 σ p.2 τ) *
            (densityMatrix ψ p.1 σ p.2 τ - densityMatrix φ p.1 σ p.2 τ) / (dist p.1 p.2 : ℂ)).re
          ∂(volume.prod volume) := by
      have hsymm_i : ∀ i : Fin 9, (fockEx φ (φ i) (δ i)).re = (fockEx φ (δ i) (φ i)).re := by
        intro i
        have h1 : fockEx φ (δ i) (φ i) = starRingEnd ℂ (fockEx φ (φ i) (δ i)) := by
          simp only [fockEx, map_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
          have hint_vu := fockEx_prod_integrable hφ (hδ i) (hφ i) τ σ
          have hint_uv := fockEx_prod_integrable hφ (hφ i) (hδ i) σ τ
          have hint_uv_conj : Integrable (fun p : E3 × E3 =>
              starRingEnd ℂ (starRingEnd ℂ (φ i p.1 σ) * densityMatrix φ p.1 σ p.2 τ * δ i p.2 τ /
                (dist p.1 p.2 : ℂ))) (volume.prod volume) :=
            hint_uv.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable
              hint_uv.aestronglyMeasurable) (Eventually.of_forall fun p => by simp)
          rw [← integral_prod _ hint_vu, integral_prod_symm _ hint_vu, ← integral_prod _ hint_uv,
            ← integral_conj, integral_prod _ hint_uv_conj]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          simp only [map_div₀, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
            RingHom.id_apply, densityMatrix_conj_symm, dist_comm y x]
          ring
        rw [h1, Complex.conj_re]
      have hsum_all :
          2 * (∑ i : Fin 9, fockEx φ (φ i) (δ i)).re + (∑ i : Fin 9, fockEx φ (δ i) (δ i)).re =
          (∑ i : Fin 9, (fockEx φ (φ i) (δ i) + fockEx φ (δ i) (φ i) + fockEx φ (δ i) (δ i))).re := by
        simp only [Complex.re_sum, Complex.add_re, Finset.sum_add_distrib]
        have heq : (∑ i : Fin 9, (fockEx φ (δ i) (φ i)).re) = ∑ i : Fin 9, (fockEx φ (φ i) (δ i)).re :=
          Finset.sum_congr rfl fun i _ => (hsymm_i i).symm
        linarith
      rw [hsum_all]
      have hterm : ∀ (i : Fin 9) (σ τ : Fin 2),
          Integrable (fun p : E3 × E3 =>
            ((starRingEnd ℂ (φ i p.1 σ) * densityMatrix φ p.1 σ p.2 τ * δ i p.2 τ +
              starRingEnd ℂ (δ i p.1 σ) * densityMatrix φ p.1 σ p.2 τ * φ i p.2 τ +
              starRingEnd ℂ (δ i p.1 σ) * densityMatrix φ p.1 σ p.2 τ * δ i p.2 τ) /
              (dist p.1 p.2 : ℂ)).re) (volume.prod volume) := by
        intro i σ τ
        have hi1 := fockEx_prod_integrable hφ (hφ i) (hδ i) σ τ
        have hi2 := fockEx_prod_integrable hφ (hδ i) (hφ i) σ τ
        have hi3 := fockEx_prod_integrable hφ (hδ i) (hδ i) σ τ
        refine (integrable_re ((hi1.add hi2).add hi3)).congr (Eventually.of_forall fun p => ?_)
        simp only [Pi.add_apply]; congr 1; ring
      have hre_eq : (∑ i : Fin 9, (fockEx φ (φ i) (δ i) + fockEx φ (δ i) (φ i) + fockEx φ (δ i) (δ i))).re =
          ∫ p : E3 × E3, ∑ i : Fin 9, ∑ σ : Fin 2, ∑ τ : Fin 2,
            ((starRingEnd ℂ (φ i p.1 σ) * densityMatrix φ p.1 σ p.2 τ * δ i p.2 τ +
              starRingEnd ℂ (δ i p.1 σ) * densityMatrix φ p.1 σ p.2 τ * φ i p.2 τ +
              starRingEnd ℂ (δ i p.1 σ) * densityMatrix φ p.1 σ p.2 τ * δ i p.2 τ) /
              (dist p.1 p.2 : ℂ)).re ∂(volume.prod volume) := by
        rw [integral_sum_univ_real _ fun i => integrable_sum_univ_real _ fun σ =>
          integrable_sum_univ_real _ fun τ => hterm i σ τ]
        simp only [fockEx, Complex.re_sum, Complex.add_re]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_sum_univ_real _ fun σ => integrable_sum_univ_real _ fun τ => hterm i σ τ]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [integral_sum_univ_real _ fun τ => hterm i σ τ]
        refine Finset.sum_congr rfl fun τ _ => ?_
        have hi1 := fockEx_prod_integrable hφ (hφ i) (hδ i) σ τ
        have hi2 := fockEx_prod_integrable hφ (hδ i) (hφ i) σ τ
        have hi3 := fockEx_prod_integrable hφ (hδ i) (hδ i) σ τ
        have hadd12 : Integrable (fun p : E3 × E3 =>
            (starRingEnd ℂ (φ i p.1 σ) * densityMatrix φ p.1 σ p.2 τ * δ i p.2 τ / (dist p.1 p.2 : ℂ)).re +
            (starRingEnd ℂ (δ i p.1 σ) * densityMatrix φ p.1 σ p.2 τ * φ i p.2 τ / (dist p.1 p.2 : ℂ)).re)
            (volume.prod volume) := (integrable_re hi1).add (integrable_re hi2)
        rw [← integral_prod _ hi1, ← integral_prod _ hi2, ← integral_prod _ hi3,
          integral_re_eq hi1, integral_re_eq hi2, integral_re_eq hi3,
          ← integral_add (integrable_re hi1) (integrable_re hi2),
          ← integral_add hadd12 (integrable_re hi3)]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        dsimp only
        rw [← Complex.add_re, ← Complex.add_re]
        congr 1; ring
      rw [hre_eq]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      have hre_div : ∀ z : ℂ, (z / (dist p.1 p.2 : ℂ)).re = z.re / dist p.1 p.2 := by
        intro z
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
      simp_rw [hre_div]
      trans ∑ σ : Fin 2, ∑ τ : Fin 2, ∑ i : Fin 9,
          (starRingEnd ℂ (φ i p.1 σ) * densityMatrix φ p.1 σ p.2 τ * δ i p.2 τ +
           starRingEnd ℂ (δ i p.1 σ) * densityMatrix φ p.1 σ p.2 τ * φ i p.2 τ +
           starRingEnd ℂ (δ i p.1 σ) * densityMatrix φ p.1 σ p.2 τ * δ i p.2 τ).re / dist p.1 p.2
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
        rw [← Finset.sum_div, ← Complex.re_sum]
        congr 1
        have hconj_eq : (starRingEnd ℂ (densityMatrix φ p.1 σ p.2 τ) *
            (densityMatrix ψ p.1 σ p.2 τ - densityMatrix φ p.1 σ p.2 τ)).re =
            (densityMatrix φ p.1 σ p.2 τ *
              starRingEnd ℂ (densityMatrix ψ p.1 σ p.2 τ - densityMatrix φ p.1 σ p.2 τ)).re := by
          have := Complex.conj_re (starRingEnd ℂ (densityMatrix φ p.1 σ p.2 τ) *
            (densityMatrix ψ p.1 σ p.2 τ - densityMatrix φ p.1 σ p.2 τ))
          rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at this
          exact this.symm
        rw [hconj_eq]
        congr 1
        have hΔγ : starRingEnd ℂ (densityMatrix ψ p.1 σ p.2 τ - densityMatrix φ p.1 σ p.2 τ) =
            ∑ i : Fin 9, (starRingEnd ℂ (φ i p.1 σ) * δ i p.2 τ +
              starRingEnd ℂ (δ i p.1 σ) * φ i p.2 τ +
              starRingEnd ℂ (δ i p.1 σ) * δ i p.2 τ) := by
          simp only [densityMatrix, ← Finset.sum_sub_distrib, map_sum, map_sub, map_mul,
            RingHomCompTriple.comp_apply, RingHom.id_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hψeq : ψ i p.1 σ = φ i p.1 σ + δ i p.1 σ := by simp [δ]
          have hψeq2 : ψ i p.2 τ = φ i p.2 τ + δ i p.2 τ := by simp [δ]
          rw [hψeq, hψeq2, map_add]; ring
        rw [hΔγ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    have hi_cross_Δ : Integrable (fun p : E3 × E3 => ∑ σ : Fin 2, ∑ τ : Fin 2,
        (starRingEnd ℂ (densityMatrix φ p.1 σ p.2 τ) *
          (densityMatrix ψ p.1 σ p.2 τ - densityMatrix φ p.1 σ p.2 τ) / (dist p.1 p.2 : ℂ)).re)
        (volume.prod volume) := by
      refine integrable_sum_univ_real _ fun σ => integrable_sum_univ_real _ fun τ => ?_
      have h1 := integrable_re (densityMatrix_mul_prod_integrable hφ hψ σ τ)
      have h2 := integrable_re (densityMatrix_mul_prod_integrable hφ hφ σ τ)
      refine (h1.sub h2).congr (Eventually.of_forall fun p => ?_)
      simp only [Pi.sub_apply, ← Complex.sub_re]
      congr 1; ring
    have hcomb : (∫ p : E3 × E3,
        (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix ψ p.1 σ p.2 τ‖ ^ 2) / dist p.1 p.2
          ∂(volume.prod volume)) -
        (∫ p : E3 × E3,
        (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix φ p.1 σ p.2 τ‖ ^ 2) / dist p.1 p.2
          ∂(volume.prod volume)) =
        2 * (∫ p : E3 × E3, ∑ σ : Fin 2, ∑ τ : Fin 2,
          (starRingEnd ℂ (densityMatrix φ p.1 σ p.2 τ) *
            (densityMatrix ψ p.1 σ p.2 τ - densityMatrix φ p.1 σ p.2 τ) / (dist p.1 p.2 : ℂ)).re
          ∂(volume.prod volume)) +
        (∫ p : E3 × E3,
          (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix ψ p.1 σ p.2 τ - densityMatrix φ p.1 σ p.2 τ‖ ^ 2) /
            dist p.1 p.2 ∂(volume.prod volume)) := by
      rw [← integral_sub hi_ψ hi_φ, ← integral_const_mul, ← integral_add (hi_cross_Δ.const_mul 2) hi_Δ]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      have hre_div : ∀ z : ℂ, (z / (dist p.1 p.2 : ℂ)).re = z.re / dist p.1 p.2 := by
        intro z
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
      simp_rw [hre_div]
      rw [← sub_div, ← Finset.sum_sub_distrib]
      have hpt : ∀ σ : Fin 2,
          (∑ τ : Fin 2, ‖densityMatrix ψ p.1 σ p.2 τ‖ ^ 2) -
          (∑ τ : Fin 2, ‖densityMatrix φ p.1 σ p.2 τ‖ ^ 2) =
          ∑ τ : Fin 2, (2 * (starRingEnd ℂ (densityMatrix φ p.1 σ p.2 τ) *
            (densityMatrix ψ p.1 σ p.2 τ - densityMatrix φ p.1 σ p.2 τ)).re +
            ‖densityMatrix ψ p.1 σ p.2 τ - densityMatrix φ p.1 σ p.2 τ‖ ^ 2) := by
        intro σ
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun τ _ =>
          hnorm_diff (densityMatrix φ p.1 σ p.2 τ) (densityMatrix ψ p.1 σ p.2 τ)
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_div]
      rw [add_div, Finset.sum_div, Finset.sum_div, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => by ring
      · refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_div]
    linarith
  -- Combine Parts 1, 2, 3 into hfEnergy 9 ψ h - hfEnergy 9 φ g
  have hsplit_ψ :
      (∫ x : E3, ∫ y : E3,
        (density ψ x * density ψ y - (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix ψ x σ y τ‖ ^ 2)) / dist x y) =
      (∫ x : E3, ∫ y : E3, density ψ x * density ψ y / dist x y) -
      (∫ x : E3, ∫ y : E3, (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix ψ x σ y τ‖ ^ 2) / dist x y) := by
    have h1 := density_prod_integrable hψ hψ
    have h2 : Integrable (fun p : E3 × E3 =>
        (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix ψ p.1 σ p.2 τ‖ ^ 2) / dist p.1 p.2)
        (volume.prod volume) := by
      simp_rw [Finset.sum_div]
      exact integrable_sum_univ_real _ fun σ => integrable_sum_univ_real _ fun τ =>
        densityMatrix_norm_sq_prod_integrable hψ σ τ
    have h12 : Integrable (fun p : E3 × E3 =>
        (density ψ p.1 * density ψ p.2 - (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix ψ p.1 σ p.2 τ‖ ^ 2)) /
          dist p.1 p.2) (volume.prod volume) :=
      (h1.sub h2).congr (Eventually.of_forall fun p => by simp only [Pi.sub_apply]; ring)
    rw [← integral_prod _ h12, ← integral_prod _ h1, ← integral_prod _ h2, ← integral_sub h1 h2]
    exact integral_congr_ae (Eventually.of_forall fun p => by dsimp only; ring)
  have hsplit_φ :
      (∫ x : E3, ∫ y : E3,
        (density φ x * density φ y - (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix φ x σ y τ‖ ^ 2)) / dist x y) =
      (∫ x : E3, ∫ y : E3, density φ x * density φ y / dist x y) -
      (∫ x : E3, ∫ y : E3, (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix φ x σ y τ‖ ^ 2) / dist x y) := by
    have h1 := density_prod_integrable hφ hφ
    have h2 : Integrable (fun p : E3 × E3 =>
        (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix φ p.1 σ p.2 τ‖ ^ 2) / dist p.1 p.2)
        (volume.prod volume) := by
      simp_rw [Finset.sum_div]
      exact integrable_sum_univ_real _ fun σ => integrable_sum_univ_real _ fun τ =>
        densityMatrix_norm_sq_prod_integrable hφ σ τ
    have h12 : Integrable (fun p : E3 × E3 =>
        (density φ p.1 * density φ p.2 - (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix φ p.1 σ p.2 τ‖ ^ 2)) /
          dist p.1 p.2) (volume.prod volume) :=
      (h1.sub h2).congr (Eventually.of_forall fun p => by simp only [Pi.sub_apply]; ring)
    rw [← integral_prod _ h12, ← integral_prod _ h1, ← integral_prod _ h2, ← integral_sub h1 h2]
    exact integral_congr_ae (Eventually.of_forall fun p => by dsimp only; ring)
  unfold hfEnergy
  rw [hsplit_ψ, hsplit_φ]
  have hfock_sum1 : (∑ i : Fin 9, fockForm φ (φ i) (g i) (δ i) (dg i)).re =
      (∑ i : Fin 9, (fockKin (g i) (dg i) - fockNuc (φ i) (δ i))).re +
      (∑ i : Fin 9, fockDir φ (φ i) (δ i)).re -
      (∑ i : Fin 9, fockEx φ (φ i) (δ i)).re := by
    simp only [fockForm, Complex.re_sum, Complex.sub_re, Complex.add_re, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  have hfock_sum2 : (∑ i : Fin 9, fockForm φ (δ i) (dg i) (δ i) (dg i)).re =
      (∑ i : Fin 9, (fockKin (dg i) (dg i) - fockNuc (δ i) (δ i))).re +
      (∑ i : Fin 9, fockDir φ (δ i) (δ i)).re -
      (∑ i : Fin 9, fockEx φ (δ i) (δ i)).re := by
    simp only [fockForm, Complex.re_sum, Complex.sub_re, Complex.add_re, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  rw [hfock_sum1, hfock_sum2]
  linarith

-- =========================================================================
-- Section 6: First-Order Euler-Lagrange Orthogonality Condition
-- =========================================================================

lemma fockForm_add_left {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ}
    {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (hφ : ∀ i σ, IsH1 (fun x => φ i x σ) (g i σ))
    {u₁ u₂ v : E3 → Fin 2 → ℂ} {gu₁ gu₂ gv : Fin 2 → Fin 3 → E3 → ℂ}
    (hu₁ : ∀ σ, IsH1 (fun x => u₁ x σ) (gu₁ σ))
    (hu₂ : ∀ σ, IsH1 (fun x => u₂ x σ) (gu₂ σ))
    (hv : ∀ σ, IsH1 (fun x => v x σ) (gv σ)) :
    fockForm φ (fun x σ => u₁ x σ + u₂ x σ) (fun σ α x => gu₁ σ α x + gu₂ σ α x) v gv =
      fockForm φ u₁ gu₁ v gv + fockForm φ u₂ gu₂ v gv := by
  have hu12 : ∀ σ, IsH1 (fun x => u₁ x σ + u₂ x σ) (fun α x => gu₁ σ α x + gu₂ σ α x) :=
    fun σ => isH1_add (hu₁ σ) (hu₂ σ)
  have h1 := fockForm_conj_symm hφ hv hu12
  rw [fockForm_add_right hφ hv hu₁ hu₂, map_add,
    ← fockForm_conj_symm hφ hv hu₁, ← fockForm_conj_symm hφ hv hu₂] at h1
  exact h1

lemma fockForm_smul_left {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ}
    {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (hφ : ∀ i σ, IsH1 (fun x => φ i x σ) (g i σ))
    {u v : E3 → Fin 2 → ℂ} {gu gv : Fin 2 → Fin 3 → E3 → ℂ}
    (hu : ∀ σ, IsH1 (fun x => u x σ) (gu σ))
    (hv : ∀ σ, IsH1 (fun x => v x σ) (gv σ)) (c : ℂ) :
    fockForm φ (fun x σ => c * u x σ) (fun σ α x => c * gu σ α x) v gv =
      starRingEnd ℂ c * fockForm φ u gu v gv := by
  have hcu : ∀ σ, IsH1 (fun x => c * u x σ) (fun α x => c * gu σ α x) :=
    fun σ => isH1_const_mul (hu σ) c
  have h1 := fockForm_conj_symm hφ hv hcu
  rw [fockForm_smul_right φ v u gv gu c, map_mul, ← fockForm_conj_symm hφ hv hu] at h1
  exact h1

lemma fockForm_sum_left {N : ℕ} {ι : Type*} (s : Finset ι)
    {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ}
    (hφ : ∀ i σ, IsH1 (fun x => φ i x σ) (g i σ))
    (u : ι → E3 → Fin 2 → ℂ) (gu : ι → Fin 2 → Fin 3 → E3 → ℂ)
    (hu : ∀ k ∈ s, ∀ σ, IsH1 (fun x => u k x σ) (gu k σ))
    {v : E3 → Fin 2 → ℂ} {gv : Fin 2 → Fin 3 → E3 → ℂ}
    (hv : ∀ σ, IsH1 (fun x => v x σ) (gv σ)) :
    fockForm φ (fun x σ => ∑ k ∈ s, u k x σ) (fun σ α x => ∑ k ∈ s, gu k σ α x) v gv =
      ∑ k ∈ s, fockForm φ (u k) (gu k) v gv := by
  have hus : ∀ σ, IsH1 (fun x => ∑ k ∈ s, u k x σ) (fun α x => ∑ k ∈ s, gu k σ α x) :=
    fun σ => isH1_sum s (fun k x => u k x σ) (fun k α x => gu k σ α x) (fun k hk => hu k hk σ)
  have h1 := fockForm_conj_symm hφ hv hus
  rw [fockForm_sum_right s hφ hv u gu hu, map_sum] at h1
  exact h1.trans (Finset.sum_congr rfl fun k hk => (fockForm_conj_symm hφ hv (hu k hk)).symm)

lemma euler_lagrange_orth_re {φ : Fin 9 → E3 → Fin 2 → ℂ} {g : Fin 9 → Fin 2 → Fin 3 → E3 → ℂ}
    (hφ : IsAdmissible φ g)
    (hmin : ∀ (χ : Fin 9 → E3 → Fin 2 → ℂ) (k : Fin 9 → Fin 2 → Fin 3 → E3 → ℂ),
      IsAdmissible χ k → hfEnergy 9 φ g ≤ hfEnergy 9 χ k)
    (i₀ : Fin 9) {u : E3 → Fin 2 → ℂ} {gu : Fin 2 → Fin 3 → E3 → ℂ}
    (hu : ∀ σ, IsH1 (fun x => u x σ) (gu σ))
    (horth : ∀ j : Fin 9, (∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (φ j x σ) * u x σ) = 0) :
    (fockForm φ (φ i₀) (g i₀) u gu).re = 0 := by
  set r : ℝ := (fockForm φ (φ i₀) (g i₀) u gu).re
  set Nu : ℝ := ∑ σ : Fin 2, ∫ x : E3, ‖u x σ‖ ^ 2
  have hNu_nn : 0 ≤ Nu := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  set C₁ : ℝ := (fockForm φ (φ i₀) (g i₀) (φ i₀) (g i₀)).re
  set C₂ : ℝ := (fockForm φ u gu u gu).re
  let S : E3 → ℝ := fun x => ∑ σ : Fin 2, (‖φ i₀ x σ‖ ^ 2 + ‖u x σ‖ ^ 2)
  have hS_prod_int : Integrable (fun p : E3 × E3 => S p.1 * S p.2 / dist p.1 p.2)
      (volume.prod volume) := by
    have heq : (fun p : E3 × E3 => S p.1 * S p.2 / dist p.1 p.2) =
        (fun p : E3 × E3 => ∑ σ : Fin 2, ∑ τ : Fin 2,
          (‖φ i₀ p.1 σ‖ ^ 2 * ‖φ i₀ p.2 τ‖ ^ 2 / dist p.1 p.2 +
           ‖φ i₀ p.1 σ‖ ^ 2 * ‖u p.2 τ‖ ^ 2 / dist p.1 p.2 +
           ‖u p.1 σ‖ ^ 2 * ‖φ i₀ p.2 τ‖ ^ 2 / dist p.1 p.2 +
           ‖u p.1 σ‖ ^ 2 * ‖u p.2 τ‖ ^ 2 / dist p.1 p.2)) := by
      ext p
      simp only [S]
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun τ _ => by ring
    rw [heq]
    refine integrable_sum_univ_real _ fun σ => integrable_sum_univ_real _ fun τ => ?_
    have h1 := coulomb_prod_integrable_sq (hφ.1 i₀ σ).1 (hφ.1 i₀ τ)
    have h2 := coulomb_prod_integrable_sq (hφ.1 i₀ σ).1 (hu τ)
    have h3 := coulomb_prod_integrable_sq (hu σ).1 (hφ.1 i₀ τ)
    have h4 := coulomb_prod_integrable_sq (hu σ).1 (hu τ)
    exact ((h1.add h2).add h3).add h4
  set IS : ℝ := ∫ p : E3 × E3, S p.1 * S p.2 / dist p.1 p.2 ∂(volume.prod volume)
  have hIS_nn : 0 ≤ IS := integral_nonneg fun p =>
    div_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
      (Finset.sum_nonneg fun _ _ => by positivity)) dist_nonneg
  set M : ℝ := 2 * |C₁| * Nu + 2 * |r| * Nu + |C₁| * Nu ^ 2 + 2 * |r| * Nu + |C₂| +
    (1 / 2 : ℝ) * (2 * Nu + 2) ^ 2 * IS
  have hM_nn : 0 ≤ M := by positivity
  have hbound : ∀ t : ℝ, |t| ≤ 1 → 0 ≤ 2 * t * r + M * t ^ 2 := by
    intro t ht
    set denom : ℝ := Real.sqrt (1 + t ^ 2 * Nu)
    have hden_ge : 1 ≤ denom := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
    have hden_pos : 0 < denom := by linarith
    have hden_sq : denom ^ 2 = 1 + t ^ 2 * Nu := Real.sq_sqrt (by nlinarith [sq_nonneg t])
    set c : ℝ := 1 / denom
    have hc_pos : 0 < c := by positivity
    have hc_le : c ≤ 1 := by
      rw [div_le_one hden_pos]; exact hden_ge
    have hc_sq : c ^ 2 * (1 + t ^ 2 * Nu) = 1 := by
      simp only [c, div_pow, one_pow, hden_sq]
      field_simp [(by nlinarith [sq_nonneg t] : 1 + t ^ 2 * Nu ≠ 0)]
    have h1mc : 1 - c ≤ Nu * t ^ 2 := by
      have h1 : (denom - 1) ≤ (denom - 1) * (denom + 1) := by nlinarith
      have h2 : (denom - 1) * (denom + 1) = t ^ 2 * Nu := by nlinarith [hden_sq]
      have h3 : 1 - c = (denom - 1) / denom := by simp only [c]; field_simp [hden_pos.ne']
      rw [h3, div_le_iff₀ hden_pos]
      nlinarith
    set a : ℝ := c - 1
    set b : ℝ := t * c
    have ha_abs : |a| ≤ Nu * t ^ 2 := by
      rw [abs_of_nonpos (by linarith : a ≤ 0)]; linarith
    have hb_abs : |b| ≤ |t| := by
      rw [abs_mul, abs_of_pos hc_pos]; exact mul_le_of_le_one_right (abs_nonneg t) hc_le
    have hbt_abs : |b - t| ≤ Nu * t ^ 2 := by
      have heq : b - t = -t * (1 - c) := by simp only [b]; ring
      rw [heq, abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 1 - c)]
      have h1 : |t| * (1 - c) ≤ 1 * (Nu * t ^ 2) :=
        mul_le_mul ht h1mc (by linarith) zero_le_one
      linarith
    let χ : Fin 9 → E3 → Fin 2 → ℂ := fun j x σ =>
      if j = i₀ then (c : ℂ) * (φ i₀ x σ + (t : ℂ) * u x σ) else φ j x σ
    let k : Fin 9 → Fin 2 → Fin 3 → E3 → ℂ := fun j σ α x =>
      if j = i₀ then (c : ℂ) * (g i₀ σ α x + (t : ℂ) * gu σ α x) else g j σ α x
    have hχ_H1 : ∀ j σ, IsH1 (fun x => χ j x σ) (k j σ) := by
      intro j σ
      by_cases hj : j = i₀
      · subst hj
        simpa [χ, k] using isH1_const_mul (isH1_add (hφ.1 j σ) (isH1_const_mul (hu σ) (t : ℂ))) (c : ℂ)
      · simpa [χ, k, hj] using hφ.1 j σ
    have horth_symm : ∀ j : Fin 9,
        (∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (u x σ) * φ j x σ) = 0 := by
      intro j
      have h1 := congrArg (starRingEnd ℂ) (horth j)
      rw [map_zero, map_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [mul_comm]
    have hNu_c : (∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (u x σ) * u x σ) = (Nu : ℂ) := by
      simp only [Nu, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hi : Integrable (fun x : E3 => ‖u x σ‖ ^ 2) := (hu σ).1.norm.integrable_sq
      have hof : ((∫ x : E3, ‖u x σ‖ ^ 2 : ℝ) : ℂ) = ∫ x : E3, ((‖u x σ‖ ^ 2 : ℝ) : ℂ) :=
        (Complex.ofRealCLM.integral_comp_comm hi).symm
      rw [hof]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      exact (norm_sq_ofReal_eq_conj_mul (u x σ)).symm
    have hχ_adm : IsAdmissible χ k := by
      refine ⟨hχ_H1, fun j l => ?_⟩
      by_cases hj : j = i₀ <;> by_cases hl : l = i₀
      · rw [hj, hl]
        simp only [χ, ite_true]
        have hsum : ∀ σ : Fin 2,
            (∫ x : E3, starRingEnd ℂ ((c : ℂ) * (φ i₀ x σ + (t : ℂ) * u x σ)) *
              ((c : ℂ) * (φ i₀ x σ + (t : ℂ) * u x σ))) =
            (c : ℂ) ^ 2 * ((∫ x : E3, starRingEnd ℂ (φ i₀ x σ) * φ i₀ x σ) +
              (t : ℂ) * (∫ x : E3, starRingEnd ℂ (φ i₀ x σ) * u x σ) +
              (t : ℂ) * (∫ x : E3, starRingEnd ℂ (u x σ) * φ i₀ x σ) +
              (t : ℂ) ^ 2 * (∫ x : E3, starRingEnd ℂ (u x σ) * u x σ)) := by
          intro σ
          have h1 := memLp_two_integrable_conj_mul (hφ.1 i₀ σ).1 (hφ.1 i₀ σ).1
          have h2 := (memLp_two_integrable_conj_mul (hφ.1 i₀ σ).1 (hu σ).1).const_mul (t : ℂ)
          have h3 := (memLp_two_integrable_conj_mul (hu σ).1 (hφ.1 i₀ σ).1).const_mul (t : ℂ)
          have h4 := (memLp_two_integrable_conj_mul (hu σ).1 (hu σ).1).const_mul ((t : ℂ) ^ 2)
          have h12 : Integrable (fun x : E3 => starRingEnd ℂ (φ i₀ x σ) * φ i₀ x σ +
              (t : ℂ) * (starRingEnd ℂ (φ i₀ x σ) * u x σ)) := h1.add h2
          have h123 : Integrable (fun x : E3 => starRingEnd ℂ (φ i₀ x σ) * φ i₀ x σ +
              (t : ℂ) * (starRingEnd ℂ (φ i₀ x σ) * u x σ) +
              (t : ℂ) * (starRingEnd ℂ (u x σ) * φ i₀ x σ)) := h12.add h3
          have hpt : (fun x : E3 => starRingEnd ℂ ((c : ℂ) * (φ i₀ x σ + (t : ℂ) * u x σ)) *
              ((c : ℂ) * (φ i₀ x σ + (t : ℂ) * u x σ))) =
              (fun x : E3 => (c : ℂ) ^ 2 * (starRingEnd ℂ (φ i₀ x σ) * φ i₀ x σ +
                (t : ℂ) * (starRingEnd ℂ (φ i₀ x σ) * u x σ) +
                (t : ℂ) * (starRingEnd ℂ (u x σ) * φ i₀ x σ) +
                (t : ℂ) ^ 2 * (starRingEnd ℂ (u x σ) * u x σ))) := by
            ext x; simp only [map_mul, map_add, Complex.conj_ofReal]; ring
          rw [hpt, integral_const_mul, integral_add h123 h4, integral_add h12 h3,
            integral_add h1 h2, integral_const_mul, integral_const_mul, integral_const_mul]
        simp_rw [hsum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hjj := hφ.2 i₀ i₀; simp only [ite_true] at hjj
        rw [hjj, horth i₀, horth_symm i₀, hNu_c]
        have h1 : (c : ℂ) ^ 2 * (1 + (t : ℂ) * 0 + (t : ℂ) * 0 + (t : ℂ) ^ 2 * (Nu : ℂ)) =
            ((c ^ 2 * (1 + t ^ 2 * Nu) : ℝ) : ℂ) := by push_cast; ring
        rw [h1, hc_sq, Complex.ofReal_one]
      · rw [hj]
        simp only [χ, ite_true, hl, ite_false]
        have hsum : ∀ σ : Fin 2,
            (∫ x : E3, starRingEnd ℂ ((c : ℂ) * (φ i₀ x σ + (t : ℂ) * u x σ)) * φ l x σ) =
            (c : ℂ) * ((∫ x : E3, starRingEnd ℂ (φ i₀ x σ) * φ l x σ) +
              (t : ℂ) * (∫ x : E3, starRingEnd ℂ (u x σ) * φ l x σ)) := by
          intro σ
          have h1 := memLp_two_integrable_conj_mul (hφ.1 i₀ σ).1 (hφ.1 l σ).1
          have h2 := (memLp_two_integrable_conj_mul (hu σ).1 (hφ.1 l σ).1).const_mul (t : ℂ)
          have hpt : (fun x : E3 => starRingEnd ℂ ((c : ℂ) * (φ i₀ x σ + (t : ℂ) * u x σ)) * φ l x σ) =
              (fun x : E3 => (c : ℂ) * (starRingEnd ℂ (φ i₀ x σ) * φ l x σ +
                (t : ℂ) * (starRingEnd ℂ (u x σ) * φ l x σ))) := by
            ext x; simp only [map_mul, map_add, Complex.conj_ofReal]; ring
          rw [hpt, integral_const_mul, integral_add h1 h2, integral_const_mul]
        simp_rw [hsum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hjl := hφ.2 i₀ l; simp only [Ne.symm hl, ite_false] at hjl
        rw [hjl, horth_symm l]; simp [Ne.symm hl]
      · rw [hl]
        simp only [χ, hj, ite_false, ite_true]
        have hsum : ∀ σ : Fin 2,
            (∫ x : E3, starRingEnd ℂ (φ j x σ) * ((c : ℂ) * (φ i₀ x σ + (t : ℂ) * u x σ))) =
            (c : ℂ) * ((∫ x : E3, starRingEnd ℂ (φ j x σ) * φ i₀ x σ) +
              (t : ℂ) * (∫ x : E3, starRingEnd ℂ (φ j x σ) * u x σ)) := by
          intro σ
          have h1 := memLp_two_integrable_conj_mul (hφ.1 j σ).1 (hφ.1 i₀ σ).1
          have h2 := (memLp_two_integrable_conj_mul (hφ.1 j σ).1 (hu σ).1).const_mul (t : ℂ)
          have hpt : (fun x : E3 => starRingEnd ℂ (φ j x σ) * ((c : ℂ) * (φ i₀ x σ + (t : ℂ) * u x σ))) =
              (fun x : E3 => (c : ℂ) * (starRingEnd ℂ (φ j x σ) * φ i₀ x σ +
                (t : ℂ) * (starRingEnd ℂ (φ j x σ) * u x σ))) := by
            ext x; ring
          rw [hpt, integral_const_mul, integral_add h1 h2, integral_const_mul]
        simp_rw [hsum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hjl := hφ.2 j i₀; simp only [hj, ite_false] at hjl
        rw [hjl, horth j]; simp
      · simp only [χ, hj, hl, ite_false]; exact hφ.2 j l
    have hE_nn : 0 ≤ hfEnergy 9 χ k - hfEnergy 9 φ g := sub_nonneg.2 (hmin χ k hχ_adm)
    have hexp := hfEnergy_diff_expansion hφ.1 hχ_H1
    dsimp only at hexp
    let δ : Fin 9 → E3 → Fin 2 → ℂ := fun j x σ => χ j x σ - φ j x σ
    let dg : Fin 9 → Fin 2 → Fin 3 → E3 → ℂ := fun j σ α x => k j σ α x - g j σ α x
    have hδ_ne : ∀ j : Fin 9, j ≠ i₀ → δ j = (fun _ _ => 0) ∧ dg j = (fun _ _ _ => 0) := by
      intro j hj
      constructor <;> (ext; simp [δ, dg, χ, k, hj])
    have hδ_eq : δ i₀ = (fun x σ => (a : ℂ) * φ i₀ x σ + (b : ℂ) * u x σ) ∧
        dg i₀ = (fun σ α x => (a : ℂ) * g i₀ σ α x + (b : ℂ) * gu σ α x) := by
      constructor
      · ext x σ; simp only [δ, χ, ite_true, a, b]; push_cast; ring
      · ext σ α x; simp only [dg, k, ite_true, a, b]; push_cast; ring
    have hterm1 : (∑ j : Fin 9, fockForm φ (φ j) (g j) (δ j) (dg j)).re = a * C₁ + b * r := by
      have hsingle : ∀ j : Fin 9, j ≠ i₀ → fockForm φ (φ j) (g j) (δ j) (dg j) = 0 := by
        intro j hj
        rw [(hδ_ne j hj).1, (hδ_ne j hj).2]
        exact fockForm_zero_right φ (φ j) (g j)
      rw [Finset.sum_eq_single i₀ (fun j _ hj => hsingle j hj) (by simp)]
      rw [hδ_eq.1, hδ_eq.2,
        fockForm_add_right hφ.1 (hφ.1 i₀)
          (fun σ => isH1_const_mul (hφ.1 i₀ σ) (a : ℂ))
          (fun σ => isH1_const_mul (hu σ) (b : ℂ)),
        fockForm_smul_right, fockForm_smul_right, Complex.add_re]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, C₁, r]
    have hterm2 : (∑ j : Fin 9, fockForm φ (δ j) (dg j) (δ j) (dg j)).re =
        a ^ 2 * C₁ + 2 * a * b * r + b ^ 2 * C₂ := by
      have hsingle : ∀ j : Fin 9, j ≠ i₀ → fockForm φ (δ j) (dg j) (δ j) (dg j) = 0 := by
        intro j hj
        rw [(hδ_ne j hj).1, (hδ_ne j hj).2]
        exact fockForm_zero_right φ _ _
      rw [Finset.sum_eq_single i₀ (fun j _ hj => hsingle j hj) (by simp)]
      have h1a : ∀ σ, IsH1 (fun x => (a : ℂ) * φ i₀ x σ) (fun α x => (a : ℂ) * g i₀ σ α x) :=
        fun σ => isH1_const_mul (hφ.1 i₀ σ) (a : ℂ)
      have h1b : ∀ σ, IsH1 (fun x => (b : ℂ) * u x σ) (fun α x => (b : ℂ) * gu σ α x) :=
        fun σ => isH1_const_mul (hu σ) (b : ℂ)
      have h1ab : ∀ σ, IsH1 (fun x => (a : ℂ) * φ i₀ x σ + (b : ℂ) * u x σ)
          (fun α x => (a : ℂ) * g i₀ σ α x + (b : ℂ) * gu σ α x) :=
        fun σ => isH1_add (h1a σ) (h1b σ)
      rw [hδ_eq.1, hδ_eq.2, fockForm_add_left hφ.1 h1a h1b h1ab,
        fockForm_add_right hφ.1 h1a h1a h1b, fockForm_add_right hφ.1 h1b h1a h1b,
        fockForm_smul_left hφ.1 (hφ.1 i₀) h1a (a : ℂ),
        fockForm_smul_left hφ.1 (hφ.1 i₀) h1b (a : ℂ),
        fockForm_smul_left hφ.1 hu h1a (b : ℂ),
        fockForm_smul_left hφ.1 hu h1b (b : ℂ),
        fockForm_smul_right, fockForm_smul_right, fockForm_smul_right, fockForm_smul_right,
        fockForm_conj_symm hφ.1 (hφ.1 i₀) hu]
      simp only [Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.conj_re, C₁, C₂, r]
      ring
    have hterm3 : (1 / 2 : ℝ) * (∫ x : E3, ∫ y : E3,
        (density χ x - density φ x) * (density χ y - density φ y) / dist x y) ≤
        (1 / 2 : ℝ) * (2 * Nu + 2) ^ 2 * IS * t ^ 2 := by
      have hΔ_pt : ∀ x : E3, |density χ x - density φ x| ≤ (2 * Nu + 2) * |t| * S x := by
        intro x
        have hdiff : density χ x - density φ x =
            ∑ σ : Fin 2, (‖(c : ℂ) * (φ i₀ x σ + (t : ℂ) * u x σ)‖ ^ 2 - ‖φ i₀ x σ‖ ^ 2) := by
          simp only [density, ← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single i₀]
          · simp [χ]
          · intro j _ hj; simp [χ, hj]
          · simp
        rw [hdiff]
        have hσ_le : ∀ σ : Fin 2,
            |‖(c : ℂ) * (φ i₀ x σ + (t : ℂ) * u x σ)‖ ^ 2 - ‖φ i₀ x σ‖ ^ 2| ≤
            (2 * Nu + 2) * |t| * (‖φ i₀ x σ‖ ^ 2 + ‖u x σ‖ ^ 2) := by
          intro σ
          have hexp_σ : ‖(c : ℂ) * (φ i₀ x σ + (t : ℂ) * u x σ)‖ ^ 2 - ‖φ i₀ x σ‖ ^ 2 =
              (c ^ 2 - 1) * ‖φ i₀ x σ‖ ^ 2 +
              2 * c ^ 2 * t * (starRingEnd ℂ (φ i₀ x σ) * u x σ).re +
              c ^ 2 * t ^ 2 * ‖u x σ‖ ^ 2 := by
            have h1 : ‖(c : ℂ) * (φ i₀ x σ + (t : ℂ) * u x σ)‖ ^ 2 =
                c ^ 2 * (starRingEnd ℂ (φ i₀ x σ + (t : ℂ) * u x σ) *
                  (φ i₀ x σ + (t : ℂ) * u x σ)).re := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, mul_pow,
                ← Complex.ofReal_re (‖_‖ ^ 2), norm_sq_ofReal_eq_conj_mul]
            rw [h1]
            simp only [map_add, map_mul, Complex.conj_ofReal, add_mul, mul_add, Complex.add_re]
            have hsq1 : (starRingEnd ℂ (φ i₀ x σ) * φ i₀ x σ).re = ‖φ i₀ x σ‖ ^ 2 := by
              rw [← norm_sq_ofReal_eq_conj_mul, Complex.ofReal_re]
            have hsq2 : (starRingEnd ℂ (u x σ) * u x σ).re = ‖u x σ‖ ^ 2 := by
              rw [← norm_sq_ofReal_eq_conj_mul, Complex.ofReal_re]
            have hcross : (starRingEnd ℂ (u x σ) * φ i₀ x σ).re =
                (starRingEnd ℂ (φ i₀ x σ) * u x σ).re := by
              have := Complex.conj_re (starRingEnd ℂ (φ i₀ x σ) * u x σ)
              rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm] at this
              exact this
            have hm1 : (starRingEnd ℂ (φ i₀ x σ) * ((t : ℂ) * u x σ)).re =
                t * (starRingEnd ℂ (φ i₀ x σ) * u x σ).re := by
              rw [mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            have hm2 : ((t : ℂ) * starRingEnd ℂ (u x σ) * φ i₀ x σ).re =
                t * (starRingEnd ℂ (u x σ) * φ i₀ x σ).re := by
              rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            have hm3 : ((t : ℂ) * starRingEnd ℂ (u x σ) * ((t : ℂ) * u x σ)).re =
                t ^ 2 * (starRingEnd ℂ (u x σ) * u x σ).re := by
              have : (t : ℂ) * starRingEnd ℂ (u x σ) * ((t : ℂ) * u x σ) =
                  ((t ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (u x σ) * u x σ) := by push_cast; ring
              rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            rw [hsq1, hm1, hm2, hcross, hm3, hsq2]; ring
          rw [hexp_σ]
          have htri := abs_add_le ((c ^ 2 - 1) * ‖φ i₀ x σ‖ ^ 2 +
            2 * c ^ 2 * t * (starRingEnd ℂ (φ i₀ x σ) * u x σ).re) (c ^ 2 * t ^ 2 * ‖u x σ‖ ^ 2)
          have htri2 := abs_add_le ((c ^ 2 - 1) * ‖φ i₀ x σ‖ ^ 2)
            (2 * c ^ 2 * t * (starRingEnd ℂ (φ i₀ x σ) * u x σ).re)
          have hb1 : |(c ^ 2 - 1) * ‖φ i₀ x σ‖ ^ 2| ≤ 2 * Nu * |t| * ‖φ i₀ x σ‖ ^ 2 := by
            have hc2_le : c ^ 2 ≤ 1 := by nlinarith only [hc_pos, hc_le]
            rw [abs_mul, abs_of_nonpos (by linarith only [hc2_le] : c ^ 2 - 1 ≤ 0),
              abs_of_nonneg (sq_nonneg _)]
            have ht2 : t ^ 2 ≤ |t| := by nlinarith only [ht, sq_abs t, abs_nonneg t]
            have h1c2 : -(c ^ 2 - 1) ≤ 2 * Nu * |t| := by
              have h1mc2 : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
              have hle1 : (1 - c) * (1 + c) ≤ (Nu * t ^ 2) * 2 :=
                mul_le_mul h1mc (by linarith only [hc_le]) (by linarith only [hc_pos])
                  (mul_nonneg hNu_nn (sq_nonneg t))
              have hle2 : Nu * t ^ 2 * 2 ≤ 2 * Nu * |t| := by nlinarith only [hNu_nn, ht2]
              linarith only [h1mc2, hle1, hle2]
            exact mul_le_mul_of_nonneg_right h1c2 (sq_nonneg _)
          have hb2 : |2 * c ^ 2 * t * (starRingEnd ℂ (φ i₀ x σ) * u x σ).re| ≤
              |t| * (‖φ i₀ x σ‖ ^ 2 + ‖u x σ‖ ^ 2) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * c ^ 2)]
            have hre : |(starRingEnd ℂ (φ i₀ x σ) * u x σ).re| ≤ ‖φ i₀ x σ‖ * ‖u x σ‖ := by
              simpa [Real.norm_eq_abs, norm_mul] using
                Complex.abs_re_le_norm (starRingEnd ℂ (φ i₀ x σ) * u x σ)
            have h2ab : 2 * (‖φ i₀ x σ‖ * ‖u x σ‖) ≤ ‖φ i₀ x σ‖ ^ 2 + ‖u x σ‖ ^ 2 := by
              nlinarith only [sq_nonneg (‖φ i₀ x σ‖ - ‖u x σ‖)]
            have hc2_le : c ^ 2 ≤ 1 := by nlinarith only [hc_pos, hc_le]
            have hstep1 : 2 * c ^ 2 * |t| * |(starRingEnd ℂ (φ i₀ x σ) * u x σ).re| ≤
                2 * 1 * |t| * (‖φ i₀ x σ‖ * ‖u x σ‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hc2_le]) (abs_nonneg t))
                hre (abs_nonneg _) (by positivity)
            have hstep2 : 2 * 1 * |t| * (‖φ i₀ x σ‖ * ‖u x σ‖) =
                |t| * (2 * (‖φ i₀ x σ‖ * ‖u x σ‖)) := by ring
            have hstep3 : |t| * (2 * (‖φ i₀ x σ‖ * ‖u x σ‖)) ≤ |t| * (‖φ i₀ x σ‖ ^ 2 + ‖u x σ‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h2ab (abs_nonneg t)
            linarith only [hstep1, hstep2, hstep3]
          have hb3 : |c ^ 2 * t ^ 2 * ‖u x σ‖ ^ 2| ≤ |t| * ‖u x σ‖ ^ 2 := by
            rw [abs_of_nonneg (by positivity)]
            have ht2 : t ^ 2 ≤ |t| := by nlinarith only [ht, sq_abs t, abs_nonneg t]
            have hc2_le : c ^ 2 ≤ 1 := by nlinarith only [hc_pos, hc_le]
            have hct : c ^ 2 * t ^ 2 ≤ |t| := by nlinarith only [hc2_le, ht2, sq_nonneg t]
            exact mul_le_mul_of_nonneg_right hct (sq_nonneg _)
          have h_extra : 0 ≤ 2 * Nu * |t| * ‖u x σ‖ ^ 2 + |t| * ‖φ i₀ x σ‖ ^ 2 := by positivity
          have halg_σ : 2 * Nu * |t| * ‖φ i₀ x σ‖ ^ 2 + |t| * (‖φ i₀ x σ‖ ^ 2 + ‖u x σ‖ ^ 2) +
              |t| * ‖u x σ‖ ^ 2 + (2 * Nu * |t| * ‖u x σ‖ ^ 2 + |t| * ‖φ i₀ x σ‖ ^ 2) =
              (2 * Nu + 2) * |t| * (‖φ i₀ x σ‖ ^ 2 + ‖u x σ‖ ^ 2) := by ring
          linarith only [htri, htri2, hb1, hb2, hb3, h_extra, halg_σ]
        calc |∑ σ : Fin 2, (‖(c : ℂ) * (φ i₀ x σ + (t : ℂ) * u x σ)‖ ^ 2 - ‖φ i₀ x σ‖ ^ 2)|
            ≤ ∑ σ : Fin 2, |‖(c : ℂ) * (φ i₀ x σ + (t : ℂ) * u x σ)‖ ^ 2 - ‖φ i₀ x σ‖ ^ 2| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ σ : Fin 2, (2 * Nu + 2) * |t| * (‖φ i₀ x σ‖ ^ 2 + ‖u x σ‖ ^ 2) :=
              Finset.sum_le_sum fun σ _ => hσ_le σ
          _ = (2 * Nu + 2) * |t| * S x := by simp only [S, ← Finset.mul_sum]
      have hΔΔ_int : Integrable (fun p : E3 × E3 =>
          (density χ p.1 - density φ p.1) * (density χ p.2 - density φ p.2) / dist p.1 p.2)
          (volume.prod volume) := by
        have h1 := density_prod_integrable hχ_H1 hχ_H1
        have h2 := density_prod_integrable hχ_H1 hφ.1
        have h3 := density_prod_integrable hφ.1 hχ_H1
        have h4 := density_prod_integrable hφ.1 hφ.1
        exact (((h1.sub h2).sub h3).add h4).congr
          (Eventually.of_forall fun p => by simp only [Pi.sub_apply, Pi.add_apply]; ring)
      rw [← integral_prod _ hΔΔ_int]
      have hmono : (∫ p : E3 × E3,
          (density χ p.1 - density φ p.1) * (density χ p.2 - density φ p.2) / dist p.1 p.2
          ∂(volume.prod volume)) ≤
          ∫ p : E3 × E3, ((2 * Nu + 2) ^ 2 * t ^ 2) * (S p.1 * S p.2 / dist p.1 p.2)
          ∂(volume.prod volume) := by
        refine integral_mono hΔΔ_int (hS_prod_int.const_mul _) fun p => ?_
        have h1 : (density χ p.1 - density φ p.1) * (density χ p.2 - density φ p.2) ≤
            |density χ p.1 - density φ p.1| * |density χ p.2 - density φ p.2| := by
          rw [← abs_mul]; exact le_abs_self _
        have h2 : |density χ p.1 - density φ p.1| * |density χ p.2 - density φ p.2| ≤
            ((2 * Nu + 2) * |t| * S p.1) * ((2 * Nu + 2) * |t| * S p.2) :=
          mul_le_mul (hΔ_pt p.1) (hΔ_pt p.2) (abs_nonneg _)
            (mul_nonneg (mul_nonneg (by positivity) (abs_nonneg t))
              (Finset.sum_nonneg fun _ _ => by positivity))
        have h3 : ((2 * Nu + 2) * |t| * S p.1) * ((2 * Nu + 2) * |t| * S p.2) =
            ((2 * Nu + 2) ^ 2 * t ^ 2) * (S p.1 * S p.2) := by
          calc ((2 * Nu + 2) * |t| * S p.1) * ((2 * Nu + 2) * |t| * S p.2)
              = (2 * Nu + 2) ^ 2 * (|t| * |t|) * (S p.1 * S p.2) := by ring
            _ = ((2 * Nu + 2) ^ 2 * t ^ 2) * (S p.1 * S p.2) := by rw [← sq, sq_abs]
        have hdiv := div_le_div_of_nonneg_right (h1.trans (h2.trans_eq h3))
          (dist_nonneg (x := p.1) (y := p.2))
        rw [← mul_div_assoc]
        exact hdiv
      rw [integral_const_mul] at hmono
      have hmul := mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 1 / 2)
      calc (1 / 2 : ℝ) * (∫ p : E3 × E3,
            (density χ p.1 - density φ p.1) * (density χ p.2 - density φ p.2) / dist p.1 p.2
            ∂(volume.prod volume))
          ≤ (1 / 2 : ℝ) * ((2 * Nu + 2) ^ 2 * t ^ 2 * IS) := hmul
        _ = (1 / 2 : ℝ) * (2 * Nu + 2) ^ 2 * IS * t ^ 2 := by ring
    have hterm4_nn : 0 ≤ (1 / 2 : ℝ) * (∫ x : E3, ∫ y : E3,
        (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix χ x σ y τ - densityMatrix φ x σ y τ‖ ^ 2) / dist x y) :=
      mul_nonneg (by norm_num) (integral_nonneg fun _ => integral_nonneg fun _ =>
        div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) dist_nonneg)
    have hlin_bound : 2 * (a * C₁ + b * r) ≤ 2 * t * r + (2 * |C₁| * Nu + 2 * |r| * Nu) * t ^ 2 := by
      have h1 : a * C₁ ≤ |C₁| * (Nu * t ^ 2) := by
        calc a * C₁ ≤ |a * C₁| := le_abs_self _
          _ = |a| * |C₁| := abs_mul a C₁
          _ ≤ (Nu * t ^ 2) * |C₁| := mul_le_mul_of_nonneg_right ha_abs (abs_nonneg _)
          _ = |C₁| * (Nu * t ^ 2) := mul_comm _ _
      have h2 : (b - t) * r ≤ |r| * (Nu * t ^ 2) := by
        calc (b - t) * r ≤ |(b - t) * r| := le_abs_self _
          _ = |b - t| * |r| := abs_mul _ _
          _ ≤ (Nu * t ^ 2) * |r| := mul_le_mul_of_nonneg_right hbt_abs (abs_nonneg _)
          _ = |r| * (Nu * t ^ 2) := mul_comm _ _
      have halg1 : 2 * (a * C₁ + b * r) = 2 * t * r + 2 * (a * C₁) + 2 * ((b - t) * r) := by ring
      have halg2 : 2 * t * r + 2 * (|C₁| * (Nu * t ^ 2)) + 2 * (|r| * (Nu * t ^ 2)) =
          2 * t * r + (2 * |C₁| * Nu + 2 * |r| * Nu) * t ^ 2 := by ring
      linarith only [h1, h2, halg1, halg2]
    have hquad_bound : a ^ 2 * C₁ + 2 * a * b * r + b ^ 2 * C₂ ≤
        (|C₁| * Nu ^ 2 + 2 * |r| * Nu + |C₂|) * t ^ 2 := by
      have ht2_le : t ^ 2 ≤ 1 := by nlinarith only [ht, sq_abs t, abs_nonneg t]
      have ha2 : a ^ 2 ≤ Nu ^ 2 * t ^ 2 := by
        have h1 : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
        have h2 : |a| ^ 2 ≤ (Nu * t ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg a) ha_abs 2
        have h3 : (Nu * t ^ 2) ^ 2 = (Nu ^ 2 * t ^ 2) * t ^ 2 := by ring
        have h4 : (Nu ^ 2 * t ^ 2) * t ^ 2 ≤ (Nu ^ 2 * t ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left ht2_le (by positivity)
        linarith only [h1, h2, h3, h4]
      have hab : |a * b| ≤ Nu * t ^ 2 := by
        rw [abs_mul]
        have h1 := mul_le_mul ha_abs hb_abs (abs_nonneg b) (by positivity)
        have h2 : Nu * t ^ 2 * |t| ≤ Nu * t ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left ht (by positivity)
        linarith only [h1, h2]
      have hb2 : b ^ 2 ≤ t ^ 2 := by
        have h2 := pow_le_pow_left₀ (abs_nonneg b) hb_abs 2
        rw [sq_abs, sq_abs] at h2
        exact h2
      have hc1 : a ^ 2 * C₁ ≤ |C₁| * (Nu ^ 2 * t ^ 2) := by
        calc a ^ 2 * C₁ ≤ a ^ 2 * |C₁| := mul_le_mul_of_nonneg_left (le_abs_self C₁) (sq_nonneg a)
          _ ≤ (Nu ^ 2 * t ^ 2) * |C₁| := mul_le_mul_of_nonneg_right ha2 (abs_nonneg C₁)
          _ = |C₁| * (Nu ^ 2 * t ^ 2) := mul_comm _ _
      have hc2 : 2 * a * b * r ≤ 2 * |r| * (Nu * t ^ 2) := by
        have h1 : a * b * r ≤ |a * b * r| := le_abs_self _
        rw [abs_mul] at h1
        have h2 := mul_le_mul_of_nonneg_right hab (abs_nonneg r)
        have h3 : 2 * (Nu * t ^ 2 * |r|) = 2 * |r| * (Nu * t ^ 2) := by ring
        linarith only [h1, h2, h3]
      have hc3 : b ^ 2 * C₂ ≤ |C₂| * t ^ 2 := by
        calc b ^ 2 * C₂ ≤ b ^ 2 * |C₂| := mul_le_mul_of_nonneg_left (le_abs_self C₂) (sq_nonneg b)
          _ ≤ t ^ 2 * |C₂| := mul_le_mul_of_nonneg_right hb2 (abs_nonneg C₂)
          _ = |C₂| * t ^ 2 := mul_comm _ _
      have halg3 : |C₁| * (Nu ^ 2 * t ^ 2) + 2 * |r| * (Nu * t ^ 2) + |C₂| * t ^ 2 =
          (|C₁| * Nu ^ 2 + 2 * |r| * Nu + |C₂|) * t ^ 2 := by ring
      linarith only [hc1, hc2, hc3, halg3]
    have hM_eq : M * t ^ 2 = (2 * |C₁| * Nu + 2 * |r| * Nu) * t ^ 2 +
        (|C₁| * Nu ^ 2 + 2 * |r| * Nu + |C₂|) * t ^ 2 +
        (1 / 2 : ℝ) * (2 * Nu + 2) ^ 2 * IS * t ^ 2 := by
      simp only [M]; ring
    linarith only [hE_nn, hexp, hterm1, hterm2, hterm3, hterm4_nn, hlin_bound, hquad_bound, hM_eq]
  by_contra hr
  set D : ℝ := M + |r| + 1
  have hD_pos : 0 < D := by positivity
  set t0 : ℝ := -r / (2 * D)
  have ht0_abs : |t0| ≤ 1 := by
    simp only [t0, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * D)]
    rw [div_le_one (by positivity)]
    have hD_def : D = M + |r| + 1 := rfl
    linarith only [hM_nn, abs_nonneg r, hD_def]
  have h0 := hbound t0 ht0_abs
  have halg : 2 * t0 * r + M * t0 ^ 2 = r ^ 2 * (M - 4 * D) / (4 * D ^ 2) := by
    simp only [t0]; field_simp [hD_pos.ne']; ring
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  have hnum_neg : r ^ 2 * (M - 4 * D) < 0 := by
    have hD_def : D = M + |r| + 1 := rfl
    have : M - 4 * D < 0 := by linarith only [hM_nn, abs_nonneg r, hD_def]
    exact mul_neg_of_pos_of_neg hr2 this
  have hneg : r ^ 2 * (M - 4 * D) / (4 * D ^ 2) < 0 :=
    div_neg_of_neg_of_pos hnum_neg (by positivity)
  linarith only [h0, halg, hneg]

lemma euler_lagrange_orth {φ : Fin 9 → E3 → Fin 2 → ℂ} {g : Fin 9 → Fin 2 → Fin 3 → E3 → ℂ}
    (hφ : IsAdmissible φ g)
    (hmin : ∀ (χ : Fin 9 → E3 → Fin 2 → ℂ) (k : Fin 9 → Fin 2 → Fin 3 → E3 → ℂ),
      IsAdmissible χ k → hfEnergy 9 φ g ≤ hfEnergy 9 χ k)
    (i₀ : Fin 9) {u : E3 → Fin 2 → ℂ} {gu : Fin 2 → Fin 3 → E3 → ℂ}
    (hu : ∀ σ, IsH1 (fun x => u x σ) (gu σ))
    (horth : ∀ j : Fin 9, (∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (φ j x σ) * u x σ) = 0) :
    fockForm φ (φ i₀) (g i₀) u gu = 0 := by
  have hre := euler_lagrange_orth_re hφ hmin i₀ hu horth
  have hu' : ∀ σ, IsH1 (fun x => (-Complex.I) * u x σ) (fun α x => (-Complex.I) * gu σ α x) :=
    fun σ => isH1_const_mul (hu σ) (-Complex.I)
  have horth' : ∀ j : Fin 9,
      (∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (φ j x σ) * ((-Complex.I) * u x σ)) = 0 := by
    intro j
    have h1 : ∀ σ : Fin 2,
        (∫ x : E3, starRingEnd ℂ (φ j x σ) * ((-Complex.I) * u x σ)) =
        (-Complex.I) * ∫ x : E3, starRingEnd ℂ (φ j x σ) * u x σ := by
      intro σ; rw [← integral_const_mul]; congr 1; ext x; ring
    simp_rw [h1, ← Finset.mul_sum, horth j, mul_zero]
  have him' := euler_lagrange_orth_re hφ hmin i₀ hu' horth'
  rw [fockForm_smul_right] at him'
  have him : (fockForm φ (φ i₀) (g i₀) u gu).im = 0 := by
    simpa [Complex.mul_re] using him'
  exact Complex.ext hre him

-- =========================================================================
-- Section 7: First-Variation Bound, Density Error Bound, and Final H3
-- =========================================================================

lemma first_variation_bound {φ ψ : Fin 9 → E3 → Fin 2 → ℂ}
    {g h : Fin 9 → Fin 2 → Fin 3 → E3 → ℂ}
    (hφ : IsAdmissible φ g)
    (hmin : ∀ (χ : Fin 9 → E3 → Fin 2 → ℂ) (k : Fin 9 → Fin 2 → Fin 3 → E3 → ℂ),
      IsAdmissible χ k → hfEnergy 9 φ g ≤ hfEnergy 9 χ k)
    (hψ : IsAdmissible ψ h) :
    let δ : Fin 9 → E3 → Fin 2 → ℂ := fun i x σ => ψ i x σ - φ i x σ
    let dg : Fin 9 → Fin 2 → Fin 3 → E3 → ℂ := fun i σ α x => h i σ α x - g i σ α x
    2 * (∑ i : Fin 9, fockForm φ (φ i) (g i) (δ i) (dg i)).re ≤
      (81 / 2 : ℝ) * (∑ i : Fin 9, ∑ σ : Fin 2, ∫ x : E3, ‖δ i x σ‖ ^ 2) := by
  intro δ dg
  have hδ : ∀ i σ, IsH1 (fun x => δ i x σ) (dg i σ) :=
    fun i σ => isH1_sub (hψ.1 i σ) (hφ.1 i σ)
  let A : Fin 9 → Fin 9 → ℂ := fun k i =>
    ∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (φ k x σ) * δ i x σ
  let Gmat : Fin 9 → Fin 9 → ℂ := fun k i =>
    ∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (δ k x σ) * δ i x σ
  let Lam : Fin 9 → Fin 9 → ℂ := fun i k => fockForm φ (φ i) (g i) (φ k) (g k)
  have hEL_i : ∀ i : Fin 9,
      fockForm φ (φ i) (g i) (δ i) (dg i) = ∑ k : Fin 9, A k i * Lam i k := by
    intro i
    let u : E3 → Fin 2 → ℂ := fun x σ => δ i x σ - ∑ k : Fin 9, A k i * φ k x σ
    let gu : Fin 2 → Fin 3 → E3 → ℂ := fun σ α x => dg i σ α x - ∑ k : Fin 9, A k i * g k σ α x
    have hsum_H1 : ∀ σ : Fin 2,
        IsH1 (fun x => ∑ k : Fin 9, A k i * φ k x σ)
          (fun α x => ∑ k : Fin 9, A k i * g k σ α x) := fun σ =>
      isH1_sum Finset.univ (fun k x => A k i * φ k x σ) (fun k α x => A k i * g k σ α x)
        (fun k _ => isH1_const_mul (hφ.1 k σ) (A k i))
    have hu_H1 : ∀ σ : Fin 2, IsH1 (fun x => u x σ) (gu σ) :=
      fun σ => isH1_sub (hδ i σ) (hsum_H1 σ)
    have hu_orth : ∀ m : Fin 9, (∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (φ m x σ) * u x σ) = 0 := by
      intro m
      have hterm : ∀ σ : Fin 2,
          (∫ x : E3, starRingEnd ℂ (φ m x σ) * u x σ) =
          (∫ x : E3, starRingEnd ℂ (φ m x σ) * δ i x σ) -
          ∑ k : Fin 9, A k i * ∫ x : E3, starRingEnd ℂ (φ m x σ) * φ k x σ := by
        intro σ
        have h1 := memLp_two_integrable_conj_mul (hφ.1 m σ).1 (hδ i σ).1
        have h2 : Integrable (fun x : E3 => ∑ k : Fin 9, A k i * (starRingEnd ℂ (φ m x σ) * φ k x σ)) :=
          integrable_sum_univ_complex _ fun k =>
            (memLp_two_integrable_conj_mul (hφ.1 m σ).1 (hφ.1 k σ).1).const_mul (A k i)
        have hpt : (fun x : E3 => starRingEnd ℂ (φ m x σ) * u x σ) =
            (fun x : E3 => starRingEnd ℂ (φ m x σ) * δ i x σ -
              ∑ k : Fin 9, A k i * (starRingEnd ℂ (φ m x σ) * φ k x σ)) := by
          ext x; simp only [u, mul_sub, Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hpt, integral_sub h1 h2,
          integral_sum_univ_complex _ fun k =>
            (memLp_two_integrable_conj_mul (hφ.1 m σ).1 (hφ.1 k σ).1).const_mul (A k i)]
        congr 1
        exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
      simp_rw [hterm, Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      have hsum_m : (∑ k : Fin 9, ∑ σ : Fin 2, A k i * ∫ x : E3, starRingEnd ℂ (φ m x σ) * φ k x σ) =
          A m i := by
        simp_rw [← Finset.mul_sum, hφ.2 m]
        simp
      rw [hsum_m]; simp [A]
    have h0 := euler_lagrange_orth hφ hmin i hu_H1 hu_orth
    have hsplit : δ i = (fun x σ => u x σ + ∑ k : Fin 9, A k i * φ k x σ) ∧
        dg i = (fun σ α x => gu σ α x + ∑ k : Fin 9, A k i * g k σ α x) := by
      constructor <;> (ext; simp [u, gu])
    rw [hsplit.1, hsplit.2, fockForm_add_right hφ.1 (hφ.1 i) hu_H1 hsum_H1, h0, zero_add,
      fockForm_sum_right Finset.univ hφ.1 (hφ.1 i)
        (fun k x σ => A k i * φ k x σ) (fun k σ α x => A k i * g k σ α x)
        (fun k _ σ => isH1_const_mul (hφ.1 k σ) (A k i))]
    refine Finset.sum_congr rfl fun k _ => fockForm_smul_right φ (φ i) (φ k) (g i) (g k) (A k i)
  have horth_rel : ∀ k i : Fin 9, A k i + starRingEnd ℂ (A i k) = -Gmat k i := by
    intro k i
    have hconj : starRingEnd ℂ (A i k) = ∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (δ k x σ) * φ i x σ := by
      simp only [A, map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [mul_comm]
    have hψ_ki := hψ.2 k i
    have hφ_ki := hφ.2 k i
    have hexp : (∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (ψ k x σ) * ψ i x σ) =
        (∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (φ k x σ) * φ i x σ) + A k i +
        starRingEnd ℂ (A i k) + Gmat k i := by
      rw [hconj]
      simp only [A, Gmat, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have h1 := memLp_two_integrable_conj_mul (hφ.1 k σ).1 (hφ.1 i σ).1
      have h2 := memLp_two_integrable_conj_mul (hφ.1 k σ).1 (hδ i σ).1
      have h3 := memLp_two_integrable_conj_mul (hδ k σ).1 (hφ.1 i σ).1
      have h4 := memLp_two_integrable_conj_mul (hδ k σ).1 (hδ i σ).1
      have h12 : Integrable (fun x : E3 => starRingEnd ℂ (φ k x σ) * φ i x σ +
          starRingEnd ℂ (φ k x σ) * δ i x σ) := h1.add h2
      have h123 : Integrable (fun x : E3 => starRingEnd ℂ (φ k x σ) * φ i x σ +
          starRingEnd ℂ (φ k x σ) * δ i x σ +
          starRingEnd ℂ (δ k x σ) * φ i x σ) := h12.add h3
      have hpt : (fun x : E3 => starRingEnd ℂ (ψ k x σ) * ψ i x σ) =
          (fun x : E3 => starRingEnd ℂ (φ k x σ) * φ i x σ +
            starRingEnd ℂ (φ k x σ) * δ i x σ +
            starRingEnd ℂ (δ k x σ) * φ i x σ +
            starRingEnd ℂ (δ k x σ) * δ i x σ) := by
        ext x
        have hψk : ψ k x σ = φ k x σ + δ k x σ := by simp [δ]
        have hψi : ψ i x σ = φ i x σ + δ i x σ := by simp [δ]
        rw [hψk, hψi, map_add]; ring
      rw [hpt, integral_add h123 h4, integral_add h12 h3, integral_add h1 h2]
    rw [hψ_ki, hφ_ki] at hexp
    linear_combination -hexp
  have htrace : 2 * (∑ i : Fin 9, fockForm φ (φ i) (g i) (δ i) (dg i)).re =
      -(∑ i : Fin 9, ∑ k : Fin 9, Gmat k i * Lam i k).re := by
    simp_rw [hEL_i]
    set Z : ℂ := ∑ i : Fin 9, ∑ k : Fin 9, A k i * Lam i k
    have h2re : 2 * Z.re = (Z + starRingEnd ℂ Z).re := by
      simp only [Complex.add_re, Complex.conj_re]; ring
    rw [h2re]
    have hconjZ : starRingEnd ℂ Z = ∑ i : Fin 9, ∑ k : Fin 9, starRingEnd ℂ (A i k) * Lam i k := by
      simp only [Z, map_sum, map_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      have hsym : starRingEnd ℂ (Lam k i) = Lam i k := (fockForm_conj_symm hφ.1 (hφ.1 k) (hφ.1 i)).symm
      rw [hsym]
    have hsumZ : Z + starRingEnd ℂ Z = -(∑ i : Fin 9, ∑ k : Fin 9, Gmat k i * Lam i k) := by
      rw [hconjZ]
      simp only [Z, ← Finset.sum_add_distrib, ← add_mul, horth_rel, neg_mul, Finset.sum_neg_distrib]
    rw [hsumZ, Complex.neg_re]
  have hG_lower : -(81 / 2 : ℝ) * (∑ k : Fin 9, ∑ σ : Fin 2, ∫ x : E3, ‖δ k x σ‖ ^ 2) ≤
      (∑ i : Fin 9, ∑ k : Fin 9, Gmat k i * Lam i k).re := by
    have hG_int : (∑ i : Fin 9, ∑ k : Fin 9, Gmat k i * Lam i k).re =
        ∑ σ : Fin 2, ∫ x : E3,
          (∑ i : Fin 9, ∑ k : Fin 9, starRingEnd ℂ (δ k x σ) * δ i x σ * Lam i k).re := by
      have hi_ik : ∀ (σ : Fin 2) (i k : Fin 9),
          Integrable (fun x : E3 => starRingEnd ℂ (δ k x σ) * δ i x σ * Lam i k) :=
        fun σ i k => (memLp_two_integrable_conj_mul (hδ k σ).1 (hδ i σ).1).mul_const (Lam i k)
      have h1 : (∑ i : Fin 9, ∑ k : Fin 9, Gmat k i * Lam i k) =
          ∑ σ : Fin 2, ∫ x : E3, ∑ i : Fin 9, ∑ k : Fin 9,
            starRingEnd ℂ (δ k x σ) * δ i x σ * Lam i k := by
        have hstep : ∀ i k : Fin 9, Gmat k i * Lam i k =
            ∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (δ k x σ) * δ i x σ * Lam i k := by
          intro i k
          simp only [Gmat, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => (integral_mul_const _ _).symm
        simp_rw [hstep]
        trans ∑ σ : Fin 2, ∑ i : Fin 9, ∑ k : Fin 9,
            ∫ x : E3, starRingEnd ℂ (δ k x σ) * δ i x σ * Lam i k
        · trans ∑ i : Fin 9, ∑ σ : Fin 2, ∑ k : Fin 9,
              ∫ x : E3, starRingEnd ℂ (δ k x σ) * δ i x σ * Lam i k
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          · exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun σ _ => ?_
          rw [integral_sum_univ_complex _ fun i => integrable_sum_univ_complex _ fun k => hi_ik σ i k]
          refine Finset.sum_congr rfl fun i _ =>
            (integral_sum_univ_complex _ fun k => hi_ik σ i k).symm
      rw [h1, Complex.re_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      exact integral_re_eq (integrable_sum_univ_complex _ fun i =>
        integrable_sum_univ_complex _ fun k => hi_ik σ i k)
    have hpt_lower : ∀ (σ : Fin 2) (x : E3),
        -(81 / 2 : ℝ) * (∑ k : Fin 9, ‖δ k x σ‖ ^ 2) ≤
        (∑ i : Fin 9, ∑ k : Fin 9, starRingEnd ℂ (δ k x σ) * δ i x σ * Lam i k).re := by
      intro σ x
      let c : Fin 9 → ℂ := fun k => starRingEnd ℂ (δ k x σ)
      let u : E3 → Fin 2 → ℂ := fun y τ => ∑ k : Fin 9, c k * φ k y τ
      let gu : Fin 2 → Fin 3 → E3 → ℂ := fun τ α y => ∑ k : Fin 9, c k * g k τ α y
      have hu_H1 : ∀ τ : Fin 2, IsH1 (fun y => u y τ) (gu τ) := fun τ =>
        isH1_sum Finset.univ (fun k y => c k * φ k y τ) (fun k α y => c k * g k τ α y)
          (fun k _ => isH1_const_mul (hφ.1 k τ) (c k))
      have hfock_u : fockForm φ u gu u gu =
          ∑ i : Fin 9, ∑ k : Fin 9, starRingEnd ℂ (δ k x σ) * δ i x σ * Lam i k := by
        rw [fockForm_sum_left Finset.univ hφ.1
          (fun k y τ => c k * φ k y τ) (fun k τ α y => c k * g k τ α y)
          (fun k _ τ => isH1_const_mul (hφ.1 k τ) (c k)) hu_H1]
        have hinner : ∀ k : Fin 9,
            fockForm φ (fun y τ => c k * φ k y τ) (fun τ α y => c k * g k τ α y) u gu =
            ∑ i : Fin 9, starRingEnd ℂ (c k) * c i * Lam k i := by
          intro k
          rw [fockForm_smul_left hφ.1 (hφ.1 k) hu_H1 (c k),
            fockForm_sum_right Finset.univ hφ.1 (hφ.1 k)
              (fun i y τ => c i * φ i y τ) (fun i τ α y => c i * g i τ α y)
              (fun i _ τ => isH1_const_mul (hφ.1 i τ) (c i)),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [fockForm_smul_right]; ring
        simp_rw [hinner]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        simp only [c, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
      have hnorm_u : (∑ τ : Fin 2, ∫ y : E3, ‖u y τ‖ ^ 2) = ∑ k : Fin 9, ‖δ k x σ‖ ^ 2 := by
        have hc_eq : ((∑ τ : Fin 2, ∫ y : E3, ‖u y τ‖ ^ 2 : ℝ) : ℂ) =
            ∑ k : Fin 9, ((‖δ k x σ‖ ^ 2 : ℝ) : ℂ) := by
          have hL : ((∑ τ : Fin 2, ∫ y : E3, ‖u y τ‖ ^ 2 : ℝ) : ℂ) =
              ∑ τ : Fin 2, ∫ y : E3, starRingEnd ℂ (u y τ) * u y τ := by
            rw [Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun τ _ => ?_
            have hi : Integrable (fun y : E3 => ‖u y τ‖ ^ 2) := (hu_H1 τ).1.norm.integrable_sq
            have hof : ((∫ y : E3, ‖u y τ‖ ^ 2 : ℝ) : ℂ) = ∫ y : E3, ((‖u y τ‖ ^ 2 : ℝ) : ℂ) :=
              (Complex.ofRealCLM.integral_comp_comm hi).symm
            rw [hof]
            exact integral_congr_ae (Eventually.of_forall fun y => norm_sq_ofReal_eq_conj_mul _)
          rw [hL]
          have hτ : ∀ τ : Fin 2, (∫ y : E3, starRingEnd ℂ (u y τ) * u y τ) =
              ∑ k : Fin 9, ∑ l : Fin 9,
                starRingEnd ℂ (c k) * c l * ∫ y : E3, starRingEnd ℂ (φ k y τ) * φ l y τ := by
            intro τ
            have hpt : (fun y : E3 => starRingEnd ℂ (u y τ) * u y τ) =
                (fun y : E3 => ∑ k : Fin 9, ∑ l : Fin 9,
                  (starRingEnd ℂ (c k) * c l) * (starRingEnd ℂ (φ k y τ) * φ l y τ)) := by
              ext y
              simp only [u, map_sum, map_mul]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
            rw [hpt, integral_sum_univ_complex _ fun k => integrable_sum_univ_complex _ fun l =>
              (memLp_two_integrable_conj_mul (hφ.1 k τ).1 (hφ.1 l τ).1).const_mul _]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [integral_sum_univ_complex _ fun l =>
              (memLp_two_integrable_conj_mul (hφ.1 k τ).1 (hφ.1 l τ).1).const_mul _]
            exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
          simp_rw [hτ]
          rw [Finset.sum_comm]
          trans ∑ k : Fin 9, ∑ l : Fin 9, starRingEnd ℂ (c k) * c l *
              (∑ τ : Fin 2, ∫ y : E3, starRingEnd ℂ (φ k y τ) * φ l y τ)
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
          · simp_rw [hφ.2]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
            simp only [c, RingHomCompTriple.comp_apply, RingHom.id_apply, norm_sq_ofReal_eq_conj_mul,
              mul_comm]
        have hre := congrArg Complex.re hc_eq
        simpa only [Complex.ofReal_re, Complex.re_sum] using hre
      have hlb := fockForm_diag_lower_bound hφ.1 hu_H1
      rw [hfock_u, hnorm_u] at hlb
      exact hlb
    rw [hG_int]
    have hsum_swap : (∑ k : Fin 9, ∑ σ : Fin 2, ∫ x : E3, ‖δ k x σ‖ ^ 2) =
        ∑ σ : Fin 2, ∫ x : E3, ∑ k : Fin 9, ‖δ k x σ‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ =>
        (integral_sum_univ_real _ fun k => (hδ k σ).1.norm.integrable_sq).symm
    rw [hsum_swap, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [← integral_const_mul]
    have hi_L : Integrable (fun x : E3 => -(81 / 2 : ℝ) * ∑ k : Fin 9, ‖δ k x σ‖ ^ 2) :=
      (integrable_sum_univ_real _ fun k => (hδ k σ).1.norm.integrable_sq).const_mul _
    have hi_R : Integrable (fun x : E3 =>
        (∑ i : Fin 9, ∑ k : Fin 9, starRingEnd ℂ (δ k x σ) * δ i x σ * Lam i k).re) :=
      integrable_re (integrable_sum_univ_complex _ fun i => integrable_sum_univ_complex _ fun k =>
        (memLp_two_integrable_conj_mul (hδ k σ).1 (hδ i σ).1).mul_const (Lam i k))
    exact integral_mono hi_L hi_R (hpt_lower σ)
  linarith

lemma density_diff_coulomb_bound {φ ψ : Fin 9 → E3 → Fin 2 → ℂ}
    {g h : Fin 9 → Fin 2 → Fin 3 → E3 → ℂ}
    (hφ : IsAdmissible φ g) (hψ : IsAdmissible ψ h)
    (hKφ : (∑ i : Fin 9, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖g i σ α x‖ ^ 2) ≤ 729)
    (hG : (∑ i : Fin 9, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖h i σ α x - g i σ α x‖ ^ 2) ≤ 1) :
    (1 / 2 : ℝ) * (∫ x : E3, ∫ y : E3,
      (density ψ x - density φ x) * (density ψ y - density φ y) / dist x y) ≤
      165 * (∑ i : Fin 9, ∑ σ : Fin 2, ∫ x : E3, ‖ψ i x σ - φ i x σ‖ ^ 2) := by
  let δ : Fin 9 → E3 → Fin 2 → ℂ := fun i x σ => ψ i x σ - φ i x σ
  let dg : Fin 9 → Fin 2 → Fin 3 → E3 → ℂ := fun i σ α x => h i σ α x - g i σ α x
  have hδ : ∀ i σ, IsH1 (fun x => δ i x σ) (dg i σ) :=
    fun i σ => isH1_sub (hψ.1 i σ) (hφ.1 i σ)
  have hKψ : (∑ i : Fin 9, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖h i σ α x‖ ^ 2) ≤ 784 := by
    have hpt : ∀ (i : Fin 9) (σ : Fin 2) (α : Fin 3) (x : E3),
        ‖h i σ α x‖ ^ 2 ≤ (28 / 27 : ℝ) * ‖g i σ α x‖ ^ 2 + 28 * ‖h i σ α x - g i σ α x‖ ^ 2 := by
      intro i σ α x
      have htri : ‖h i σ α x‖ ≤ ‖g i σ α x‖ + ‖h i σ α x - g i σ α x‖ := by
        simpa [add_sub_cancel] using norm_add_le (g i σ α x) (h i σ α x - g i σ α x)
      have hsq : ‖h i σ α x‖ ^ 2 ≤ (‖g i σ α x‖ + ‖h i σ α x - g i σ α x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖g i σ α x‖ - 27 * ‖h i σ α x - g i σ α x‖)]
    have hsum_le : (∑ i : Fin 9, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖h i σ α x‖ ^ 2) ≤
        (28 / 27 : ℝ) * (∑ i : Fin 9, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖g i σ α x‖ ^ 2) +
        28 * (∑ i : Fin 9, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖h i σ α x - g i σ α x‖ ^ 2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun α _ => ?_
      have hi1 := ((hφ.1 i σ).2.1 α).norm.integrable_sq.const_mul (28 / 27 : ℝ)
      have hi2 := ((hδ i σ).2.1 α).norm.integrable_sq.const_mul (28 : ℝ)
      have hi12 : Integrable (fun x : E3 =>
          (28 / 27 : ℝ) * ‖g i σ α x‖ ^ 2 + 28 * ‖h i σ α x - g i σ α x‖ ^ 2) := hi1.add hi2
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
      exact integral_mono ((hψ.1 i σ).2.1 α).norm.integrable_sq hi12 (hpt i σ α)
    linarith
  have hV_bound : ∀ x : E3, ∫ y : E3, (density φ y + density ψ y) / dist x y ≤ 165 := by
    intro x
    have h1 := density_coulomb_bound hφ x
    have h2 := density_coulomb_bound hψ x
    have hsqrt9 : Real.sqrt ((9 : ℕ) : ℝ) = 3 := by
      rw [show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrtKφ : Real.sqrt (∑ i : Fin 9, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ y : E3, ‖g i σ α y‖ ^ 2) ≤ 27 := by
      rw [show (27 : ℝ) = Real.sqrt 729 by rw [show (729 : ℝ) = 27 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hKφ
    have hsqrtKψ : Real.sqrt (∑ i : Fin 9, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ y : E3, ‖h i σ α y‖ ^ 2) ≤ 28 := by
      rw [show (28 : ℝ) = Real.sqrt 784 by rw [show (784 : ℝ) = 28 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hKψ
    have h1' : ∫ y : E3, density φ y / dist x y ≤ 81 := by
      have := h1.2; rw [hsqrt9] at this; linarith
    have h2' : ∫ y : E3, density ψ y / dist x y ≤ 84 := by
      have := h2.2; rw [hsqrt9] at this; linarith
    have hadd : (∫ y : E3, (density φ y + density ψ y) / dist x y) =
        (∫ y : E3, density φ y / dist x y) + (∫ y : E3, density ψ y / dist x y) := by
      simp_rw [add_div]
      exact integral_add h1.1 h2.1
    linarith
  have hΔ_sq : ∀ x : E3, (density ψ x - density φ x) ^ 2 ≤
      2 * density δ x * (density φ x + density ψ x) := by
    intro x
    have habs : |density ψ x - density φ x| ≤
        ∑ p : Fin 9 × Fin 2, ‖δ p.1 x p.2‖ * (‖ψ p.1 x p.2‖ + ‖φ p.1 x p.2‖) := by
      have heq : density ψ x - density φ x =
          ∑ p : Fin 9 × Fin 2, (‖ψ p.1 x p.2‖ ^ 2 - ‖φ p.1 x p.2‖ ^ 2) := by
        simp only [density, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
      rw [heq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      have hfac : ‖ψ p.1 x p.2‖ ^ 2 - ‖φ p.1 x p.2‖ ^ 2 =
          (‖ψ p.1 x p.2‖ - ‖φ p.1 x p.2‖) * (‖ψ p.1 x p.2‖ + ‖φ p.1 x p.2‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖ψ p.1 x p.2‖ + ‖φ p.1 x p.2‖)]
      exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
    have hsq1 : (density ψ x - density φ x) ^ 2 ≤
        (∑ p : Fin 9 × Fin 2, ‖δ p.1 x p.2‖ * (‖ψ p.1 x p.2‖ + ‖φ p.1 x p.2‖)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 9 × Fin 2))
      (fun p => ‖δ p.1 x p.2‖) (fun p => ‖ψ p.1 x p.2‖ + ‖φ p.1 x p.2‖)
    have hsum1 : ∑ p : Fin 9 × Fin 2, ‖δ p.1 x p.2‖ ^ 2 = density δ x := by
      simp only [density, Fintype.sum_prod_type]
    have hsum2 : ∑ p : Fin 9 × Fin 2, (‖ψ p.1 x p.2‖ + ‖φ p.1 x p.2‖) ^ 2 ≤
        2 * (density φ x + density ψ x) := by
      have h1 : ∀ p : Fin 9 × Fin 2,
          (‖ψ p.1 x p.2‖ + ‖φ p.1 x p.2‖) ^ 2 ≤ 2 * (‖φ p.1 x p.2‖ ^ 2 + ‖ψ p.1 x p.2‖ ^ 2) :=
        fun p => by nlinarith [sq_nonneg (‖ψ p.1 x p.2‖ - ‖φ p.1 x p.2‖)]
      calc (∑ p : Fin 9 × Fin 2, (‖ψ p.1 x p.2‖ + ‖φ p.1 x p.2‖) ^ 2)
          ≤ ∑ p : Fin 9 × Fin 2, 2 * (‖φ p.1 x p.2‖ ^ 2 + ‖ψ p.1 x p.2‖ ^ 2) :=
            Finset.sum_le_sum fun p _ => h1 p
        _ = 2 * (density φ x + density ψ x) := by
            simp only [density, Fintype.sum_prod_type, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hmul : (∑ p : Fin 9 × Fin 2, ‖δ p.1 x p.2‖ ^ 2) *
        (∑ p : Fin 9 × Fin 2, (‖ψ p.1 x p.2‖ + ‖φ p.1 x p.2‖) ^ 2) ≤
        density δ x * (2 * (density φ x + density ψ x)) := by
      rw [hsum1]
      exact mul_le_mul_of_nonneg_left hsum2 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  have hpt_pair : ∀ p : E3 × E3,
      (density ψ p.1 - density φ p.1) * (density ψ p.2 - density φ p.2) / dist p.1 p.2 ≤
      density δ p.1 * (density φ p.2 + density ψ p.2) / dist p.1 p.2 +
      density δ p.2 * (density φ p.1 + density ψ p.1) / dist p.1 p.2 := by
    intro p
    set A : ℝ := density δ p.1 * (density φ p.2 + density ψ p.2)
    set B : ℝ := density δ p.2 * (density φ p.1 + density ψ p.1)
    have hA_nn : 0 ≤ A := mul_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hB_nn : 0 ≤ B := mul_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hsq_prod : ((density ψ p.1 - density φ p.1) * (density ψ p.2 - density φ p.2)) ^ 2 ≤
        (A + B) ^ 2 := by
      have h1 := hΔ_sq p.1
      have h2 := hΔ_sq p.2
      have h1_nn : 0 ≤ 2 * density δ p.1 * (density φ p.1 + density ψ p.1) :=
        le_trans (sq_nonneg _) h1
      have h3 := mul_le_mul h1 h2 (sq_nonneg _) h1_nn
      have h4 : (2 * density δ p.1 * (density φ p.1 + density ψ p.1)) *
          (2 * density δ p.2 * (density φ p.2 + density ψ p.2)) = 4 * A * B := by
        simp only [A, B]; ring
      rw [mul_pow]; nlinarith only [h3, h4, sq_nonneg (A - B)]
    have hle : (density ψ p.1 - density φ p.1) * (density ψ p.2 - density φ p.2) ≤ A + B := by
      nlinarith [sq_nonneg ((density ψ p.1 - density φ p.1) * (density ψ p.2 - density φ p.2) - (A + B))]
    have hdiv := div_le_div_of_nonneg_right hle (dist_nonneg (x := p.1) (y := p.2))
    simpa only [add_div, A, B] using hdiv
  have hΔΔ_int : Integrable (fun p : E3 × E3 =>
      (density ψ p.1 - density φ p.1) * (density ψ p.2 - density φ p.2) / dist p.1 p.2)
      (volume.prod volume) := by
    have h1 := density_prod_integrable hψ.1 hψ.1
    have h2 := density_prod_integrable hψ.1 hφ.1
    have h3 := density_prod_integrable hφ.1 hψ.1
    have h4 := density_prod_integrable hφ.1 hφ.1
    exact (((h1.sub h2).sub h3).add h4).congr
      (Eventually.of_forall fun p => by simp only [Pi.sub_apply, Pi.add_apply]; ring)
  have hR1_int : Integrable (fun p : E3 × E3 =>
      density δ p.1 * (density φ p.2 + density ψ p.2) / dist p.1 p.2) (volume.prod volume) := by
    have h1 := density_prod_integrable hδ hφ.1
    have h2 := density_prod_integrable hδ hψ.1
    exact (h1.add h2).congr (Eventually.of_forall fun p => by simp only [Pi.add_apply]; ring)
  have hR2_int : Integrable (fun p : E3 × E3 =>
      density δ p.2 * (density φ p.1 + density ψ p.1) / dist p.1 p.2) (volume.prod volume) := by
    refine hR1_int.swap.congr (Eventually.of_forall fun p => ?_)
    dsimp only [Function.comp_apply, Prod.swap]; rw [dist_comm p.2 p.1]
  have hR_add_int : Integrable (fun p : E3 × E3 =>
      density δ p.1 * (density φ p.2 + density ψ p.2) / dist p.1 p.2 +
      density δ p.2 * (density φ p.1 + density ψ p.1) / dist p.1 p.2) (volume.prod volume) :=
    hR1_int.add hR2_int
  have hR_symm : (∫ p : E3 × E3,
      density δ p.2 * (density φ p.1 + density ψ p.1) / dist p.1 p.2 ∂(volume.prod volume)) =
      ∫ p : E3 × E3, density δ p.1 * (density φ p.2 + density ψ p.2) / dist p.1 p.2
        ∂(volume.prod volume) := by
    rw [integral_prod_symm _ hR2_int, integral_prod _ hR1_int]
    refine integral_congr_ae (Eventually.of_forall fun y =>
      integral_congr_ae (Eventually.of_forall fun x => ?_))
    dsimp only; rw [dist_comm x y]
  rw [← integral_prod _ hΔΔ_int]
  have hmono := integral_mono hΔΔ_int hR_add_int hpt_pair
  rw [integral_add hR1_int hR2_int, hR_symm, integral_prod _ hR1_int] at hmono
  have hinner : (∫ x : E3, ∫ y : E3, density δ x * (density φ y + density ψ y) / dist x y) ≤
      165 * (∑ i : Fin 9, ∑ σ : Fin 2, ∫ x : E3, ‖δ i x σ‖ ^ 2) := by
    have heq : (fun x : E3 => ∫ y : E3, density δ x * (density φ y + density ψ y) / dist x y) =
        (fun x : E3 => density δ x * ∫ y : E3, (density φ y + density ψ y) / dist x y) := by
      ext x; rw [← integral_const_mul]; congr 1; ext y; ring
    have hρδ_int : Integrable (density δ) :=
      integrable_sum_univ_real _ fun i => integrable_sum_univ_real _ fun σ =>
        (hδ i σ).1.norm.integrable_sq
    have hρδ_eq : (∫ x : E3, density δ x) = ∑ i : Fin 9, ∑ σ : Fin 2, ∫ x : E3, ‖δ i x σ‖ ^ 2 := by
      simp only [density]
      rw [integral_sum_univ_real _ fun i => integrable_sum_univ_real _ fun σ => (hδ i σ).1.norm.integrable_sq]
      refine Finset.sum_congr rfl fun i _ =>
        integral_sum_univ_real _ fun σ => (hδ i σ).1.norm.integrable_sq
    have hleft_int : Integrable (fun x : E3 =>
        density δ x * ∫ y : E3, (density φ y + density ψ y) / dist x y) := by
      refine hR1_int.integral_prod_left.congr (Eventually.of_forall fun x => ?_)
      exact congrFun heq x
    rw [heq, ← hρδ_eq, ← integral_const_mul]
    refine integral_mono hleft_int (hρδ_int.const_mul 165) fun x => ?_
    have hnn : 0 ≤ density δ x :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have := mul_le_mul_of_nonneg_left (hV_bound x) hnn
    linarith
  linarith

-- =========================================================================
-- Final Theorem: H3
-- =========================================================================

theorem H3_proof : OMA.R_hartree_fock_binds_a_negative_atomic_ion_R1_H3_R1.H3 := by
  intro φ g ψ h hφ hmin hψ d hd
  let δ : Fin 9 → E3 → Fin 2 → ℂ := fun i x σ => ψ i x σ - φ i x σ
  let dg : Fin 9 → Fin 2 → Fin 3 → E3 → ℂ := fun i σ α x => h i σ α x - g i σ α x
  have hδ : ∀ i σ, IsH1 (fun x => δ i x σ) (dg i σ) :=
    fun i σ => isH1_sub (hψ.1 i σ) (hφ.1 i σ)
  set G : ℝ := ∑ i : Fin 9, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖dg i σ α x‖ ^ 2
  set L : ℝ := ∑ i : Fin 9, ∑ σ : Fin 2, ∫ x : E3, ‖δ i x σ‖ ^ 2
  have hG_nn : 0 ≤ G :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hL_nn : 0 ≤ L :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hd_eq : d = G + 577 * L := rfl
  have hG_le1 : G ≤ 1 := by linarith
  have hKφ : (∑ i : Fin 9, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖g i σ α x‖ ^ 2) ≤ 729 :=
    minimizer_kinetic_bound hφ hmin
  have hexp := hfEnergy_diff_expansion hφ.1 hψ.1
  dsimp only at hexp
  have hfv := first_variation_bound hφ hmin hψ
  dsimp only at hfv
  have hdiag : (∑ i : Fin 9, fockForm φ (δ i) (dg i) (δ i) (dg i)).re ≤
      (1 / 2 : ℝ) * G + 81 * L := by
    rw [Complex.re_sum]
    have hsum : (∑ i : Fin 9, (fockForm φ (δ i) (dg i) (δ i) (dg i)).re) ≤
        ∑ i : Fin 9, ((1 / 2 : ℝ) * (∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖dg i σ α x‖ ^ 2) +
          81 * (∑ σ : Fin 2, ∫ x : E3, ‖δ i x σ‖ ^ 2)) :=
      Finset.sum_le_sum fun i _ => fockForm_diag_upper_bound hφ hKφ (hδ i)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    exact hsum
  have hdens := density_diff_coulomb_bound hφ hψ hKφ hG_le1
  have hex_rem_nn : 0 ≤ (1 / 2 : ℝ) * (∫ x : E3, ∫ y : E3,
      (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix ψ x σ y τ - densityMatrix φ x σ y τ‖ ^ 2) / dist x y) :=
    mul_nonneg (by norm_num) (integral_nonneg fun _ => integral_nonneg fun _ =>
      div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) dist_nonneg)
  linarith

end HFH3Proof

theorem OMA.solution : OMA.R_hartree_fock_binds_a_negative_atomic_ion_R1_H3_R1.H3 :=
  HFH3Proof.H3_proof

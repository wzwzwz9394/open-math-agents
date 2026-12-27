import OMAReductions.R_hartree_fock_binds_a_negative_atomic_ion_R1

/-!
Proof of `hartree-fock-binds-a-negative-atomic-ion.R1.H1` (Lieb-Simon 1977 / Lieb 1981):
Strict binding gap a < b (N = M + 1, Z = M >= 1) implies existence of a global HF minimizer.
Sections 1-3 reuse verified H1/Kato-Hardy/Coulomb/dilation helpers from
`proofs/hartree-fock-binds-a-negative-atomic-ion.R1.H3.R1.H3.lean` (PR merged on main).
-/

namespace OMA.Proof_hartree_fock_binds_a_negative_atomic_ion_R1_H1

open MeasureTheory Set Filter Topology
open scoped Convolution BigOperators ENNReal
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


-- =========================================================================
-- Section 4: Coercivity, BddBelow, and Pair Energy Nonnegativity
-- =========================================================================

lemma hf_pair_integrand_nonneg {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) (x y : E3) :
    0 ≤ (density φ x * density φ y - ∑ σ, ∑ τ, ‖densityMatrix φ x σ y τ‖ ^ 2) / dist x y := by
  refine div_nonneg ?_ dist_nonneg
  exact sub_nonneg.mpr (exchange_le_direct_pointwise φ x y)

lemma hf_pair_energy_nonneg {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) :
    0 ≤ ∫ x, ∫ y, (density φ x * density φ y - ∑ σ, ∑ τ, ‖densityMatrix φ x σ y τ‖ ^ 2) / dist x y :=
  integral_nonneg fun x => integral_nonneg fun y => hf_pair_integrand_nonneg φ x y

lemma hf_one_body_integrable {Z : ℝ} {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (hf : IsH1 f g) :
    Integrable (fun x => (∑ α, ‖g α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖f x‖ ^ 2) := by
  have hkin : Integrable (fun x => (∑ α, ‖g α x‖ ^ 2) / 2) :=
    (integrable_sum_univ_real (fun α x => ‖g α x‖ ^ 2) fun α => memLp_two_integrable_norm_sq (hf.2.1 α)).div_const 2
  have hnuc : Integrable (fun x => Z / ‖x‖ * ‖f x‖ ^ 2) := by
    have h0 := (coulomb_grad_bound hf (0 : E3)).1
    have : (fun x : E3 => Z / ‖x‖ * ‖f x‖ ^ 2) = fun x => Z * (‖f x‖ ^ 2 / dist x 0) := by
      ext x; simp [dist_zero_right]; ring
    rw [this]; exact h0.const_mul Z
  exact hkin.sub hnuc

private lemma nuc_alg (Z I1 I2 : ℝ) (hZ : Z ≠ 0) :
    Z * (2 * Z / 2 * I1 + 1 / (2 * (2 * Z)) * I2) = 1 / 4 * I2 + Z ^ 2 * I1 := by
  field_simp [hZ]; ring

lemma hf_coercivity {N : ℕ} {Z : ℝ} (hZ : 0 ≤ Z)
    {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ}
    (hadm : IsAdmissible φ g) :
    (1 / 4 : ℝ) * (∑ i, ∑ σ, ∑ α, ∫ x, ‖g i σ α x‖ ^ 2) - (N : ℝ) * Z ^ 2 ≤ hfEnergy Z φ g := by
  have hpair := hf_pair_energy_nonneg φ
  have hone : ∀ i σ,
      (1 / 4 : ℝ) * (∑ α, ∫ x, ‖g i σ α x‖ ^ 2) - Z ^ 2 * (∫ x, ‖φ i x σ‖ ^ 2) ≤
      ∫ x, ((∑ α, ‖g i σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖φ i x σ‖ ^ 2) := by
    intro i σ
    have hf := hadm.1 i σ
    have hkin_int : Integrable (fun x => (∑ α, ‖g i σ α x‖ ^ 2) / 2) :=
      (integrable_sum_univ_real (fun α x => ‖g i σ α x‖ ^ 2) fun α => memLp_two_integrable_norm_sq (hf.2.1 α)).div_const 2
    have hnuc_int : Integrable (fun x => Z / ‖x‖ * ‖φ i x σ‖ ^ 2) := by
      have h0 := (coulomb_grad_bound hf (0 : E3)).1
      have : (fun x : E3 => Z / ‖x‖ * ‖φ i x σ‖ ^ 2) = fun x => Z * (‖φ i x σ‖ ^ 2 / dist x 0) := by
        ext x; simp [dist_zero_right]; ring
      rw [this]; exact h0.const_mul Z
    have hkin_eq : ∫ x, (∑ α, ‖g i σ α x‖ ^ 2) / 2 = (1 / 2 : ℝ) * (∑ α, ∫ x, ‖g i σ α x‖ ^ 2) := by
      rw [integral_div, integral_sum_univ_real (fun α x => ‖g i σ α x‖ ^ 2) fun α => memLp_two_integrable_norm_sq (hf.2.1 α)]; ring
    have hnuc_le : ∫ x, Z / ‖x‖ * ‖φ i x σ‖ ^ 2 ≤
        (1 / 4 : ℝ) * (∑ α, ∫ x, ‖g i σ α x‖ ^ 2) + Z ^ 2 * (∫ x, ‖φ i x σ‖ ^ 2) := by
      by_cases hZ0 : Z = 0
      · subst hZ0
        have hsum_nn : 0 ≤ ∑ α, ∫ x, ‖g i σ α x‖ ^ 2 :=
          Finset.sum_nonneg fun α _ => integral_nonneg fun x => sq_nonneg _
        simp only [zero_div, zero_mul, integral_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero]
        linarith
      · have hZpos : 0 < Z := lt_of_le_of_ne hZ (Ne.symm hZ0)
        have hcb := (coulomb_grad_bound_param hf (0 : E3) (c := 2 * Z) (by linarith)).2
        simp_rw [sub_zero] at hcb
        have hlhs : ∫ x, Z / ‖x‖ * ‖φ i x σ‖ ^ 2 =
            Z * ∫ x, ‖φ i x σ‖ ^ 2 / ‖x‖ := by
          have : (fun x : E3 => Z / ‖x‖ * ‖φ i x σ‖ ^ 2) = fun x => Z * (‖φ i x σ‖ ^ 2 / ‖x‖) := by
            ext x; ring
          rw [this, integral_const_mul]
        rw [hlhs]
        have halg := nuc_alg Z (∫ x, ‖φ i x σ‖ ^ 2) (∑ α, ∫ x, ‖g i σ α x‖ ^ 2) hZ0
        have hmul := mul_le_mul_of_nonneg_left hcb hZ
        linarith only [hlhs, hmul, halg]
    rw [integral_sub hkin_int hnuc_int, hkin_eq]
    linarith
  have hsum_one :
      (1 / 4 : ℝ) * (∑ i, ∑ σ, ∑ α, ∫ x, ‖g i σ α x‖ ^ 2) - Z ^ 2 * (∑ i, ∑ σ, ∫ x, ‖φ i x σ‖ ^ 2) ≤
      ∑ i, ∑ σ, ∫ x, ((∑ α, ‖g i σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖φ i x σ‖ ^ 2) := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => hone i σ
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    exact h1
  have hcard : ∑ i, ∑ σ, ∫ x, ‖φ i x σ‖ ^ 2 = (N : ℝ) := sum_norm_sq_eq_card hadm
  rw [hcard] at hsum_one
  unfold hfEnergy
  linarith

lemma hf_bddBelow {N : ℕ} {Z : ℝ} (hZ : 0 ≤ Z) :
    BddBelow {e : ℝ | ∃ (φ : Fin N → E3 → Fin 2 → ℂ) (g : Fin N → Fin 2 → Fin 3 → E3 → ℂ),
      IsAdmissible φ g ∧ hfEnergy Z φ g = e} := by
  refine ⟨-((N : ℝ) * Z ^ 2), ?_⟩
  rintro e ⟨φ, g, hadm, rfl⟩
  have h := hf_coercivity hZ hadm
  have hnn : 0 ≤ (1 / 4 : ℝ) * (∑ i, ∑ σ, ∑ α, ∫ x, ‖g i σ α x‖ ^ 2) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun σ _ =>
      Finset.sum_nonneg fun α _ => integral_nonneg fun x => sq_nonneg _)
  linarith

-- =========================================================================
-- Section 5A: Weak Sequential Compactness in Any Complex Hilbert Space
-- =========================================================================

lemma exists_diag_subseq_complex {a : ℕ → ℕ → ℂ} {C : ℝ}
    (hb : ∀ m n, ‖a m n‖ ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ m : ℕ, ∃ l : ℂ, Tendsto (fun k => a m (σ k)) atTop (nhds l) := by
  -- Construct a chain of subsequences τ m such that τ (m+1) = τ m ∘ ρ m
  -- and a m ∘ τ m converges.
  have hstep : ∀ (m : ℕ) (ρ : ℕ → ℕ), StrictMono ρ →
      ∃ ρ' : ℕ → ℕ, StrictMono ρ' ∧ ∃ l : ℂ, Tendsto (fun k => a m (ρ (ρ' k))) atTop (nhds l) := by
    intro m ρ _
    have hcpt : IsCompact (Metric.closedBall (0 : ℂ) C) := isCompact_closedBall (0 : ℂ) C
    have hmem : ∀ k, a m (ρ k) ∈ Metric.closedBall (0 : ℂ) C := fun k => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hb m (ρ k)
    obtain ⟨l, _, ρ', hρ', hl⟩ := hcpt.tendsto_subseq hmem
    exact ⟨ρ', hρ', l, hl⟩
  let recSeq : ∀ m : ℕ, { ρ : ℕ → ℕ // StrictMono ρ ∧ ∀ j < m, ∃ l : ℂ, Tendsto (fun k => a j (ρ k)) atTop (nhds l) } :=
    Nat.rec ⟨id, strictMono_id, fun j hj => absurd hj (Nat.not_lt_zero j)⟩ fun m prev => by
      let ρ' := Classical.choose (hstep m prev.1 prev.2.1)
      have hρ' := Classical.choose_spec (hstep m prev.1 prev.2.1)
      refine ⟨prev.1 ∘ ρ', prev.2.1.comp hρ'.1, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · obtain ⟨l, hl⟩ := prev.2.2 j hlt
        exact ⟨l, hl.comp hρ'.1.tendsto_atTop⟩
      · exact hρ'.2
  -- Show for all m ≤ n, recSeq n factors through recSeq m via a strict mono map
  have hfac : ∀ m n : ℕ, m ≤ n →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (recSeq n).1 = (recSeq m).1 ∘ ψ := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step k _ ih =>
      obtain ⟨ψ, hψ, heq⟩ := ih
      let ρ' := Classical.choose (hstep k (recSeq k).1 (recSeq k).2.1)
      have hρ' := (Classical.choose_spec (hstep k (recSeq k).1 (recSeq k).2.1)).1
      refine ⟨ψ ∘ ρ', hψ.comp hρ', ?_⟩
      change (recSeq k).1 ∘ ρ' = (recSeq m).1 ∘ (ψ ∘ ρ')
      rw [heq]; rfl
  let σ : ℕ → ℕ := fun k => (recSeq k).1 k
  have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun k => by
    let ρ' := Classical.choose (hstep k (recSeq k).1 (recSeq k).2.1)
    have hρ' := (Classical.choose_spec (hstep k (recSeq k).1 (recSeq k).2.1)).1
    have hge : k + 1 ≤ ρ' (k + 1) := hρ'.id_le (k + 1)
    change (recSeq k).1 k < (recSeq k).1 (ρ' (k + 1))
    exact (recSeq k).2.1 (by omega)
  refine ⟨σ, hσ_mono, fun m => ?_⟩
  obtain ⟨l, hl⟩ := (recSeq (m + 1)).2.2 m (Nat.lt_succ_self m)
  refine ⟨l, ?_⟩
  -- For k ≥ m + 1, σ k = (recSeq (m+1)).1 (ψ_k k) with ψ_k k ≥ k
  let ψ : ℕ → ℕ := fun k =>
    if hk : m + 1 ≤ k then (Classical.choose (hfac (m + 1) k hk)) k else k
  have hψ_atTop : Tendsto ψ atTop atTop := tendsto_atTop_mono (fun k => by
    dsimp only [ψ]; split_ifs with hk
    · exact (Classical.choose_spec (hfac (m + 1) k hk)).1.id_le k
    · exact le_rfl) tendsto_id
  have hev : (fun k => a m (σ k)) =ᶠ[atTop] fun k => a m ((recSeq (m + 1)).1 (ψ k)) := by
    filter_upwards [eventually_ge_atTop (m + 1)] with k hk
    dsimp only [σ, ψ]; rw [dif_pos hk]
    have heq := (Classical.choose_spec (hfac (m + 1) k hk)).2
    have hval := congrFun heq k
    simp only [Function.comp_apply] at hval
    rw [hval]
  exact (hl.comp hψ_atTop).congr' hev.symm

lemma hilbert_weak_seq_compact {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u : ℕ → H) {B : ℝ} (hB : 0 ≤ B) (hbd : ∀ n, ‖u n‖ ≤ B) :
    ∃ (σ : ℕ → ℕ) (v : H), StrictMono σ ∧ ‖v‖ ≤ B ∧
      ∀ w : H, Tendsto (fun k => @inner ℂ H _ w (u (σ k))) atTop (nhds (@inner ℂ H _ w v)) := by
  have hinner_bd : ∀ m n, ‖@inner ℂ H _ (u m) (u n)‖ ≤ B * B := fun m n =>
    le_trans (norm_inner_le_norm (u m) (u n)) (mul_le_mul (hbd m) (hbd n) (norm_nonneg _) hB)
  obtain ⟨σ, hσ, hconv_u⟩ := exists_diag_subseq_complex hinner_bd
  let V : Submodule ℂ H := (Submodule.span ℂ (Set.range u)).topologicalClosure
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hmem_u : ∀ n, u n ∈ V := fun n =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
  -- Convergence on span (range u)
  have hconv_span : ∀ w ∈ Submodule.span ℂ (Set.range u),
      ∃ l : ℂ, Tendsto (fun k => @inner ℂ H _ (u (σ k)) w) atTop (nhds l) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨m, rfl⟩
      obtain ⟨l, hl⟩ := hconv_u m
      refine ⟨starRingEnd ℂ l, ?_⟩
      have h := (Complex.continuous_conj.tendsto l).comp hl
      refine h.congr fun k => ?_
      exact inner_conj_symm _ _
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨lx, hlx⟩ := ihx; obtain ⟨ly, hly⟩ := ihy
      refine ⟨lx + ly, ?_⟩
      simpa [inner_add_right] using hlx.add hly
    | smul c x _ ihx =>
      obtain ⟨lx, hlx⟩ := ihx
      refine ⟨c * lx, ?_⟩
      simpa [inner_smul_right] using hlx.const_mul c
  -- Convergence on V by Cauchy criterion
  have hcauchy_V : ∀ w : V, CauchySeq (fun k => @inner ℂ H _ (u (σ k)) (w : H)) := by
    intro w
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hcl : (w : H) ∈ closure (Submodule.span ℂ (Set.range u) : Set H) := w.2
    let δ : ℝ := ε / (3 * (B + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp hcl δ hδ
    obtain ⟨l, hl⟩ := hconv_span z hz
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq (ε / 3) (by positivity)
    refine ⟨K, fun m hm n hn => ?_⟩
    have h1 : ‖@inner ℂ H _ (u (σ m)) ((w : H) - z)‖ ≤ B * δ := by
      calc ‖@inner ℂ H _ (u (σ m)) ((w : H) - z)‖
          ≤ ‖u (σ m)‖ * ‖(w : H) - z‖ := norm_inner_le_norm _ _
        _ ≤ B * δ := mul_le_mul (hbd (σ m)) (by simpa [dist_eq_norm] using hdist.le) (norm_nonneg _) hB
    have h2 : ‖@inner ℂ H _ (u (σ n)) ((w : H) - z)‖ ≤ B * δ := by
      calc ‖@inner ℂ H _ (u (σ n)) ((w : H) - z)‖
          ≤ ‖u (σ n)‖ * ‖(w : H) - z‖ := norm_inner_le_norm _ _
        _ ≤ B * δ := mul_le_mul (hbd (σ n)) (by simpa [dist_eq_norm] using hdist.le) (norm_nonneg _) hB
    have h3 : ‖@inner ℂ H _ (u (σ m)) z - @inner ℂ H _ (u (σ n)) z‖ < ε / 3 := by
      simpa [dist_eq_norm] using hK m hm n hn
    have hBδ : B * δ < ε / 3 := by
      dsimp only [δ]
      rw [mul_div_assoc']
      have : B * ε < (ε / 3) * (3 * (B + 1)) := by nlinarith
      exact (div_lt_iff₀ (by positivity)).mpr this
    rw [dist_eq_norm]
    have hdecomp : @inner ℂ H _ (u (σ m)) (w : H) - @inner ℂ H _ (u (σ n)) (w : H) =
        @inner ℂ H _ (u (σ m)) ((w : H) - z) +
        (@inner ℂ H _ (u (σ m)) z - @inner ℂ H _ (u (σ n)) z) -
        @inner ℂ H _ (u (σ n)) ((w : H) - z) := by
      simp only [inner_sub_right]; ring
    rw [hdecomp]
    calc ‖@inner ℂ H _ (u (σ m)) ((w : H) - z) +
            (@inner ℂ H _ (u (σ m)) z - @inner ℂ H _ (u (σ n)) z) -
            @inner ℂ H _ (u (σ n)) ((w : H) - z)‖
        ≤ ‖@inner ℂ H _ (u (σ m)) ((w : H) - z) +
            (@inner ℂ H _ (u (σ m)) z - @inner ℂ H _ (u (σ n)) z)‖ +
          ‖@inner ℂ H _ (u (σ n)) ((w : H) - z)‖ := norm_sub_le _ _
      _ ≤ ‖@inner ℂ H _ (u (σ m)) ((w : H) - z)‖ +
          ‖@inner ℂ H _ (u (σ m)) z - @inner ℂ H _ (u (σ n)) z‖ +
          ‖@inner ℂ H _ (u (σ n)) ((w : H) - z)‖ := by linarith [norm_add_le (@inner ℂ H _ (u (σ m)) ((w : H) - z)) (@inner ℂ H _ (u (σ m)) z - @inner ℂ H _ (u (σ n)) z)]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hconv_V : ∀ w : V, Tendsto (fun k => @inner ℂ H _ (u (σ k)) (w : H)) atTop
      (nhds (limUnder atTop (fun k => @inner ℂ H _ (u (σ k)) (w : H)))) := fun w => by
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hcauchy_V w)
    rwa [hl.limUnder_eq]
  -- Build bounded linear functional on V
  let ℓ : V →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun w => limUnder atTop (fun k => @inner ℂ H _ (u (σ k)) (w : H))
      map_add' := fun x y => by
        have h := (hconv_V x).add (hconv_V y)
        have h' : Tendsto (fun k => @inner ℂ H _ (u (σ k)) ((x + y : V) : H)) atTop
            (nhds (limUnder atTop (fun k => @inner ℂ H _ (u (σ k)) (x : H)) +
                   limUnder atTop (fun k => @inner ℂ H _ (u (σ k)) (y : H)))) := by
          simpa [inner_add_right] using h
        exact tendsto_nhds_unique (hconv_V (x + y)) h'
      map_smul' := fun c x => by
        have h := (hconv_V x).const_mul c
        have h' : Tendsto (fun k => @inner ℂ H _ (u (σ k)) ((c • x : V) : H)) atTop
            (nhds (c * limUnder atTop (fun k => @inner ℂ H _ (u (σ k)) (x : H)))) := by
          simpa [inner_smul_right] using h
        simpa [RingHom.id_apply] using tendsto_nhds_unique (hconv_V (c • x)) h' }
    B
    (fun w => le_of_tendsto (hconv_V w).norm (Eventually.of_forall fun k =>
      le_trans (norm_inner_le_norm (u (σ k)) (w : H)) (mul_le_mul_of_nonneg_right (hbd (σ k)) (norm_nonneg _))))
  let vV : V := (InnerProductSpace.toDual ℂ V).symm ℓ
  have hv_norm : ‖(vV : H)‖ ≤ B := by
    have h1 : ‖vV‖ = ‖ℓ‖ := (InnerProductSpace.toDual ℂ V).symm.norm_map ℓ
    have h2 : ‖ℓ‖ ≤ B := LinearMap.mkContinuous_norm_le _ hB _
    exact le_trans h1.le h2
  refine ⟨σ, (vV : H), hσ, hv_norm, fun w => ?_⟩
  have hdec := Submodule.exists_add_mem_mem_orthogonal (K := V) w
  obtain ⟨w1, hw1, w2, hw2, rfl⟩ := hdec
  have h0_u : ∀ k, @inner ℂ H _ w2 (u (σ k)) = 0 := fun k => by
    rw [← inner_conj_symm, (Submodule.mem_orthogonal V w2).mp hw2 (u (σ k)) (hmem_u (σ k)), map_zero]
  have h0_v : @inner ℂ H _ w2 (vV : H) = 0 := by
    rw [← inner_conj_symm, (Submodule.mem_orthogonal V w2).mp hw2 (vV : H) vV.2, map_zero]
  have hV_lim : Tendsto (fun k => @inner ℂ H _ w1 (u (σ k))) atTop (nhds (@inner ℂ H _ w1 (vV : H))) := by
    have h1 := (Complex.continuous_conj.tendsto (ℓ ⟨w1, hw1⟩)).comp (hconv_V ⟨w1, hw1⟩)
    have h2 : starRingEnd ℂ (ℓ ⟨w1, hw1⟩) = @inner ℂ H _ w1 (vV : H) := by
      have : @inner ℂ V _ vV ⟨w1, hw1⟩ = ℓ ⟨w1, hw1⟩ := by
        dsimp only [vV]
        exact InnerProductSpace.toDual_symm_apply
      have hcoe : @inner ℂ H _ (vV : H) w1 = @inner ℂ V _ vV ⟨w1, hw1⟩ := rfl
      rw [← inner_conj_symm, hcoe, this]
    rw [h2] at h1
    refine h1.congr fun k => inner_conj_symm _ _
  simpa [inner_add_left, h0_u, h0_v] using hV_lim

lemma hilbert_weak_seq_compact_fin {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (m : ℕ) (u : Fin m → ℕ → H) {B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ i n, ‖u i n‖ ≤ B) :
    ∃ (σ : ℕ → ℕ) (v : Fin m → H), StrictMono σ ∧ (∀ i, ‖v i‖ ≤ B) ∧
      ∀ i w, Tendsto (fun k => @inner ℂ H _ w (u i (σ k))) atTop (nhds (@inner ℂ H _ w (v i))) := by
  induction m with
  | zero => exact ⟨id, Fin.elim0, strictMono_id, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨σ1, v1, hσ1, hbv1, hv1⟩ := ih (fun i => u i.castSucc) (fun i n => hbd i.castSucc n)
    obtain ⟨σ2, vlast, hσ2, hbvlast, hvlast⟩ :=
      hilbert_weak_seq_compact (fun k => u (Fin.last m) (σ1 k)) hB (fun k => hbd (Fin.last m) (σ1 k))
    refine ⟨σ1 ∘ σ2, Fin.snoc v1 vlast, hσ1.comp hσ2, ?_, ?_⟩
    · intro i; refine Fin.lastCases ?_ ?_ i
      · simpa using hbvlast
      · intro j; simpa using hbv1 j
    · intro i w; refine Fin.lastCases ?_ ?_ i
      · simpa using hvlast w
      · intro j; rw [Fin.snoc_castSucc]; exact (hv1 j w).comp hσ2.tendsto_atTop

-- =========================================================================
-- Section 5B: L² Bridge, Weak Limit of IsH1, and Elementary Rellich-Kondrachov
-- =========================================================================

private noncomputable abbrev L2E3 := Lp ℂ 2 (volume : Measure E3)

lemma l2_inner_eq_integral {f g : E3 → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    @inner ℂ L2E3 _ (hf.toLp f) (hg.toLp g) = ∫ x, starRingEnd ℂ (f x) * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx, RCLike.inner_apply]; simp [mul_comm]

lemma l2_norm_sq_eq_integral {f : E3 → ℂ} (hf : MemLp f 2) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have h1 : (‖hf.toLp f‖ ^ 2 : ℝ) = Complex.re (@inner ℂ L2E3 _ (hf.toLp f) (hf.toLp f)) := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  rw [h1, l2_inner_eq_integral hf hf]
  have h2 : (fun x : E3 => starRingEnd ℂ (f x) * f x) = fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    ext x; rw [norm_sq_ofReal_eq_conj_mul]
  rw [h2, integral_complex_ofReal]; rfl

lemma l2_norm_sq_weak_lsc {u : ℕ → L2E3} {v : L2E3} {L : ℝ}
    (hw : ∀ w : L2E3, Tendsto (fun k => @inner ℂ L2E3 _ w (u k)) atTop (nhds (@inner ℂ L2E3 _ w v)))
    (hlim : Tendsto (fun k => ‖u k‖ ^ 2) atTop (nhds L)) :
    ‖v‖ ^ 2 ≤ L := by
  have h1 : Tendsto (fun k => Complex.re (@inner ℂ L2E3 _ v (u k))) atTop
      (nhds (Complex.re (@inner ℂ L2E3 _ v v))) :=
    (Complex.continuous_re.tendsto _).comp (hw v)
  have h2 : Complex.re (@inner ℂ L2E3 _ v v) = ‖v‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  have h3 : Tendsto (fun k => ‖u k - v‖ ^ 2) atTop (nhds (L - ‖v‖ ^ 2)) := by
    have hexp : ∀ k, ‖u k - v‖ ^ 2 = ‖u k‖ ^ 2 - 2 * Complex.re (@inner ℂ L2E3 _ v (u k)) + ‖v‖ ^ 2 := by
      intro k
      have hsq := norm_sub_sq (𝕜 := ℂ) (u k) v
      have hre1 : RCLike.re (@inner ℂ L2E3 _ (u k) v) = Complex.re (@inner ℂ L2E3 _ (u k) v) := rfl
      have hre2 : Complex.re (@inner ℂ L2E3 _ (u k) v) = Complex.re (@inner ℂ L2E3 _ v (u k)) := by
        rw [← inner_conj_symm]; exact Complex.conj_re _
      rw [hre1, hre2] at hsq
      linarith
    simp_rw [hexp]
    have h4 := (hlim.sub (h1.const_mul 2)).add_const (‖v‖ ^ 2)
    rw [h2] at h4
    simpa [show L - 2 * ‖v‖ ^ 2 + ‖v‖ ^ 2 = L - ‖v‖ ^ 2 by ring] using h4
  have hnn : 0 ≤ L - ‖v‖ ^ 2 := ge_of_tendsto' h3 fun k => sq_nonneg _
  linarith

private lemma hasCompactSupport_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E3 → E} (hψ : HasCompactSupport ψ) (v : E3) :
    HasCompactSupport (fun x => fderiv ℝ ψ x v) :=
  HasCompactSupport.of_support_subset_isCompact (hψ.fderiv ℝ) fun x hx =>
    subset_tsupport (fderiv ℝ ψ) fun h0 => hx (by simp [h0])

-- Weak limit preserves IsH1
lemma isH1_of_weak_limit {f : ℕ → E3 → ℂ} {g : ℕ → Fin 3 → E3 → ℂ}
    {f0 : E3 → ℂ} {g0 : Fin 3 → E3 → ℂ}
    (hf : ∀ n, IsH1 (f n) (g n))
    (u : ℕ → L2E3) (ug : ℕ → Fin 3 → L2E3) (v : L2E3) (vg : Fin 3 → L2E3)
    (hu : ∀ n, (u n : E3 → ℂ) =ᵐ[volume] f n)
    (hug : ∀ n α, (ug n α : E3 → ℂ) =ᵐ[volume] g n α)
    (hv : (v : E3 → ℂ) =ᵐ[volume] f0)
    (hvg : ∀ α, (vg α : E3 → ℂ) =ᵐ[volume] g0 α)
    (hwf : ∀ w : L2E3, Tendsto (fun k => @inner ℂ L2E3 _ w (u k)) atTop (nhds (@inner ℂ L2E3 _ w v)))
    (hwg : ∀ α w, Tendsto (fun k => @inner ℂ L2E3 _ w (ug k α)) atTop (nhds (@inner ℂ L2E3 _ w (vg α)))) :
    IsH1 f0 g0 := by
  have hf0 : MemLp f0 2 := (Lp.memLp v).ae_eq hv
  have hg0 : ∀ α, MemLp (g0 α) 2 := fun α => (Lp.memLp (vg α)).ae_eq (hvg α)
  refine ⟨hf0, hg0, fun ψ hψ1 hψ2 α => ?_⟩
  let dψ : E3 → ℂ := fun x => fderiv ℝ ψ x (EuclideanSpace.single α (1 : ℝ))
  let ψc : E3 → ℂ := fun x => starRingEnd ℂ (ψ x)
  let dψc : E3 → ℂ := fun x => starRingEnd ℂ (dψ x)
  have hψ_L2 : MemLp ψc 2 :=
    (Complex.continuous_conj.comp hψ1.continuous).memLp_of_hasCompactSupport
      (hψ2.comp_left (map_zero _))
  have hd_cont : Continuous dψ :=
    (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hd_supp : HasCompactSupport dψ :=
    hasCompactSupport_fderiv_apply hψ2 (EuclideanSpace.single α (1 : ℝ))
  have hd_L2 : MemLp dψc 2 :=
    (Complex.continuous_conj.comp hd_cont).memLp_of_hasCompactSupport
      (hd_supp.comp_left (map_zero _))
  have hinner_dψ : ∀ (w : L2E3) (hfun : E3 → ℂ), (w : E3 → ℂ) =ᵐ[volume] hfun →
      @inner ℂ L2E3 _ (hd_L2.toLp dψc) w = ∫ x, hfun x * dψ x := fun w hfun hw => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hd_L2.coeFn_toLp, hw] with x hdx hwx
    rw [hdx, hwx, RCLike.inner_apply]; simp [dψc]
  have hinner_ψ : ∀ (w : L2E3) (hfun : E3 → ℂ), (w : E3 → ℂ) =ᵐ[volume] hfun →
      @inner ℂ L2E3 _ (hψ_L2.toLp ψc) w = ∫ x, hfun x * ψ x := fun w hfun hw => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hψ_L2.coeFn_toLp, hw] with x hψx hwx
    rw [hψx, hwx, RCLike.inner_apply]; simp [ψc]
  have hL : Tendsto (fun k => ∫ x, f k x * dψ x) atTop (nhds (∫ x, f0 x * dψ x)) := by
    have h := hwf (hd_L2.toLp dψc)
    rw [hinner_dψ v f0 hv] at h
    exact h.congr fun k => hinner_dψ (u k) (f k) (hu k)
  have hR : Tendsto (fun k => -(∫ x, g k α x * ψ x)) atTop (nhds (-(∫ x, g0 α x * ψ x))) := by
    have h := (hwg α (hψ_L2.toLp ψc)).neg
    rw [hinner_ψ (vg α) (g0 α) (hvg α)] at h
    exact h.congr fun k => congrArg Neg.neg (hinner_ψ (ug k α) (g k α) (hug k α))
  have heq : (fun k => ∫ x, f k x * dψ x) = fun k => -(∫ x, g k α x * ψ x) :=
    funext fun k => (hf k).2.2 ψ hψ1 hψ2 α
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR

-- Smooth L² difference-quotient bound:
--   For C¹ h ∈ L² with ∂_α h ∈ L², ∫ ‖h x - h (x - y)‖² ≤ ‖y‖² * ∑_α ∫ ‖∂_α h x‖².
lemma smooth_l2_shift_bound {h : E3 → ℂ} {dh : Fin 3 → E3 → ℂ}
    (hh_cd : ContDiff ℝ 1 h)
    (hh_deriv : ∀ α x, HasDerivAt (fun t : ℝ => h (x + t • EuclideanSpace.single α (1 : ℝ))) (dh α x) 0)
    (hh_L2 : MemLp h 2) (hdh_L2 : ∀ α, MemLp (dh α) 2) (y : E3) :
    ∫ x, ‖h x - h (x - y)‖ ^ 2 ≤ ‖y‖ ^ 2 * ∑ α, ∫ x, ‖dh α x‖ ^ 2 := by
  have hdh_cont : ∀ α, Continuous (dh α) := fun α => by
    have heq : dh α = fun x => fderiv ℝ h x (EuclideanSpace.single α (1 : ℝ)) := by
      ext x
      have hfd := (hh_cd.differentiable one_ne_zero x).hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single α (1 : ℝ))
          (EuclideanSpace.single α (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single α (1 : ℝ))).const_add x
      have hcomp := (by simpa using hfd : HasFDerivAt h (fderiv ℝ h x) ((fun t : ℝ => x + t • EuclideanSpace.single α (1 : ℝ)) 0)).comp_hasDerivAt 0 hline
      exact (hh_deriv α x).unique hcomp
    rw [heq]; exact (hh_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- FTC along t ↦ h(x - (1 - t) • y), t ∈ [0, 1]
  have hpt : ∀ x : E3,
      ‖h x - h (x - y)‖ ^ 2 ≤ ‖y‖ ^ 2 * ∫ t in (0 : ℝ)..1, ∑ α, ‖dh α (x - (1 - t) • y)‖ ^ 2 := by
    intro x
    let γ : ℝ → ℂ := fun t => h (x - (1 - t) • y)
    let γ' : ℝ → ℂ := fun t => fderiv ℝ h (x - (1 - t) • y) y
    have hderiv_γ : ∀ t : ℝ, HasDerivAt γ (γ' t) t := fun t => by
      have hline : HasDerivAt (fun s : ℝ => x - (1 - s) • y) y t := by
        have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
          simpa [sub_eq_add_neg] using (hasDerivAt_id t).neg.const_add (1 : ℝ)
        have h2 : HasDerivAt (fun s : ℝ => (1 - s) • y) ((-1 : ℝ) • y) t := h1.smul_const y
        have h3 : HasDerivAt (fun s : ℝ => x + -((1 - s) • y)) (-((-1 : ℝ) • y)) t :=
          h2.neg.const_add x
        simpa [sub_eq_add_neg] using h3
      exact (hh_cd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hline
    have hγ'_cont : Continuous γ' :=
      ((hh_cd.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub ((continuous_const.sub continuous_id).smul continuous_const))).clm_apply continuous_const
    have hftc : ∫ t in (0 : ℝ)..1, γ' t = h x - h (x - y) := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv_γ t) (hγ'_cont.intervalIntegrable 0 1)
      simpa [γ] using this
    -- Pointwise Cauchy-Schwarz on γ' t = ∑ α, y α * dh α (...)
    have hγ'_sq : ∀ t : ℝ, ‖γ' t‖ ^ 2 ≤ ‖y‖ ^ 2 * ∑ α, ‖dh α (x - (1 - t) • y)‖ ^ 2 := fun t => by
      have hdecomp : y = ∑ α : Fin 3, y α • EuclideanSpace.single α (1 : ℝ) := by
        ext β; simp [Finset.sum_apply, Pi.single_apply]
      have hlin : γ' t = ∑ α : Fin 3, (y α : ℂ) * dh α (x - (1 - t) • y) := by
        dsimp only [γ']
        conv_lhs => arg 2; rw [hdecomp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_smul, Complex.real_smul]
        congr 1
        have hfd := (hh_cd.differentiable one_ne_zero (x - (1 - t) • y)).hasFDerivAt
        have hline : HasDerivAt (fun s : ℝ => (x - (1 - t) • y) + s • EuclideanSpace.single α (1 : ℝ))
            (EuclideanSpace.single α (1 : ℝ)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single α (1 : ℝ))).const_add (x - (1 - t) • y)
        have hcomp := (by simpa using hfd : HasFDerivAt h (fderiv ℝ h (x - (1 - t) • y))
          ((fun s : ℝ => (x - (1 - t) • y) + s • EuclideanSpace.single α (1 : ℝ)) 0)).comp_hasDerivAt 0 hline
        exact hcomp.unique (hh_deriv α _)
      rw [hlin]
      have htri : ‖∑ α : Fin 3, (y α : ℂ) * dh α (x - (1 - t) • y)‖ ≤
          ∑ α : Fin 3, |y α| * ‖dh α (x - (1 - t) • y)‖ := by
        calc _ ≤ ∑ α : Fin 3, ‖(y α : ℂ) * dh α (x - (1 - t) • y)‖ := norm_sum_le _ _
          _ = ∑ α : Fin 3, |y α| * ‖dh α (x - (1 - t) • y)‖ := by
            refine Finset.sum_congr rfl fun α _ => by simp [Complex.norm_real]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun α : Fin 3 => |y α|)
        (fun α : Fin 3 => ‖dh α (x - (1 - t) • y)‖)
      have hy_sq : ∑ α : Fin 3, |y α| ^ 2 = ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun α _ => by simp [Real.norm_eq_abs]
      calc ‖∑ α : Fin 3, (y α : ℂ) * dh α (x - (1 - t) • y)‖ ^ 2
          ≤ (∑ α : Fin 3, |y α| * ‖dh α (x - (1 - t) • y)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (∑ α : Fin 3, |y α| ^ 2) * (∑ α : Fin 3, ‖dh α (x - (1 - t) • y)‖ ^ 2) := hcs
        _ = ‖y‖ ^ 2 * ∑ α : Fin 3, ‖dh α (x - (1 - t) • y)‖ ^ 2 := by rw [hy_sq]
    -- Cauchy-Schwarz in t ∈ [0, 1]
    have hnorm_le : ‖h x - h (x - y)‖ ≤ ∫ t in (0 : ℝ)..1, ‖γ' t‖ := by
      rw [← hftc]; exact intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    have hcs_t : (∫ t in (0 : ℝ)..1, ‖γ' t‖) ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2 := by
      have hi1 : Integrable (fun t : ℝ => ‖γ' t‖) (volume.restrict (Ioc 0 1)) :=
        hγ'_cont.norm.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
      have hi2 : Integrable (fun t : ℝ => ‖γ' t‖ ^ 2) (volume.restrict (Ioc 0 1)) :=
        (show Continuous (fun t => ‖γ' t‖ ^ 2) from hγ'_cont.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
      have hnn : ∀ c : ℝ, 0 ≤ ∫ t in Ioc (0 : ℝ) 1, (‖γ' t‖ - c) ^ 2 := fun c =>
        setIntegral_nonneg measurableSet_Ioc fun t _ => sq_nonneg _
      let c := ∫ t in Ioc (0 : ℝ) 1, ‖γ' t‖
      have hexp : ∫ t in Ioc (0 : ℝ) 1, (‖γ' t‖ - c) ^ 2 =
          (∫ t in Ioc (0 : ℝ) 1, ‖γ' t‖ ^ 2) - c ^ 2 := by
        have hfun : (fun t : ℝ => (‖γ' t‖ - c) ^ 2) = fun t => (‖γ' t‖ ^ 2 - 2 * c * ‖γ' t‖) + c ^ 2 := by
          ext t; ring
        have hi12 : Integrable (fun t : ℝ => ‖γ' t‖ ^ 2 - 2 * c * ‖γ' t‖) (volume.restrict (Ioc 0 1)) :=
          hi2.sub (hi1.const_mul (2 * c))
        rw [hfun, integral_add hi12 (integrable_const _),
            integral_sub hi2 (hi1.const_mul (2 * c)), integral_const_mul, integral_const]
        simp [Measure.real_def, Real.volume_Ioc, c]; ring
      have := hnn c; rw [hexp] at this
      rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num)]
      dsimp only [c] at this; linarith
    have hγ'_sq_int : IntervalIntegrable (fun t : ℝ => ‖γ' t‖ ^ 2) volume 0 1 :=
      (show Continuous (fun t => ‖γ' t‖ ^ 2) from hγ'_cont.norm.pow 2).intervalIntegrable 0 1
    have hint_le : ∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..1, ‖y‖ ^ 2 * ∑ α, ‖dh α (x - (1 - t) • y)‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on (by norm_num) hγ'_sq_int ?_ (fun t _ => hγ'_sq t)
      exact (continuous_const.mul (continuous_finsetSum Finset.univ fun α _ =>
        ((hdh_cont α).comp (continuous_const.sub ((continuous_const.sub continuous_id).smul continuous_const))).norm.pow 2)).intervalIntegrable _ _
    calc ‖h x - h (x - y)‖ ^ 2
        ≤ (∫ t in (0 : ℝ)..1, ‖γ' t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ ≤ ∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2 := hcs_t
      _ ≤ ∫ t in (0 : ℝ)..1, ‖y‖ ^ 2 * ∑ α, ‖dh α (x - (1 - t) • y)‖ ^ 2 := hint_le
      _ = ‖y‖ ^ 2 * ∫ t in (0 : ℝ)..1, ∑ α, ‖dh α (x - (1 - t) • y)‖ ^ 2 :=
        intervalIntegral.integral_const_mul _ _
  -- Integrate in x and apply Tonelli (lintegral_prod)
  have hshift_L2 : Integrable (fun x => ‖h x - h (x - y)‖ ^ 2) :=
    memLp_two_integrable_norm_sq (hh_L2.sub (hh_L2.comp_measurePreserving (measurePreserving_sub_right volume y)))
  have hprod_int : Integrable (Function.uncurry fun (x : E3) (t : ℝ) =>
      ∑ α, ‖dh α (x - (1 - t) • y)‖ ^ 2) (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    refine integrable_sum_univ_real _ fun α => ?_
    have hm : AEStronglyMeasurable (fun p : E3 × ℝ => ‖dh α (p.1 - (1 - p.2) • y)‖ ^ 2)
        (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
      (((hdh_cont α).comp (continuous_fst.sub ((continuous_const.sub continuous_snd).smul continuous_const))).norm.pow 2).aestronglyMeasurable
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => sq_nonneg _),
        lintegral_prod_symm _ hm.aemeasurable.ennreal_ofReal]
    have hconst : ∀ t : ℝ, ∫⁻ x : E3, ENNReal.ofReal (‖dh α (x - (1 - t) • y)‖ ^ 2) =
        ∫⁻ x : E3, ENNReal.ofReal (‖dh α x‖ ^ 2) := fun t =>
      (measurePreserving_sub_right volume ((1 - t) • y)).lintegral_comp_emb
        (MeasurableEquiv.subRight ((1 - t) • y)).measurableEmbedding (fun x => ENNReal.ofReal (‖dh α x‖ ^ 2))
    simp_rw [hconst]
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
    simp only [sub_zero, ENNReal.ofReal_one, mul_one]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mp
      (memLp_two_integrable_norm_sq (hdh_L2 α)).hasFiniteIntegral
  have hRHS_eq : ∫ x : E3, ‖y‖ ^ 2 * ∫ t in (0 : ℝ)..1, ∑ α, ‖dh α (x - (1 - t) • y)‖ ^ 2 =
      ‖y‖ ^ 2 * ∑ α, ∫ x, ‖dh α x‖ ^ 2 := by
    rw [integral_const_mul]
    congr 1
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [integral_integral_swap hprod_int]
    have hinner : ∀ t : ℝ, ∫ x : E3, ∑ α, ‖dh α (x - (1 - t) • y)‖ ^ 2 =
        ∑ α, ∫ x, ‖dh α x‖ ^ 2 := fun t => by
      rw [integral_sum_univ_real (fun α x => ‖dh α (x - (1 - t) • y)‖ ^ 2) fun α =>
        (memLp_two_integrable_norm_sq ((hdh_L2 α).comp_measurePreserving (measurePreserving_sub_right volume ((1 - t) • y))))]
      refine Finset.sum_congr rfl fun α _ =>
        (measurePreserving_sub_right volume ((1 - t) • y)).integral_comp
          (MeasurableEquiv.subRight _).measurableEmbedding (fun x => ‖dh α x‖ ^ 2)
    simp_rw [hinner]
    rw [integral_const]; simp [Measure.real_def, Real.volume_Ioc]
  calc ∫ x, ‖h x - h (x - y)‖ ^ 2
      ≤ ∫ x : E3, ‖y‖ ^ 2 * ∫ t in (0 : ℝ)..1, ∑ α, ‖dh α (x - (1 - t) • y)‖ ^ 2 := by
        refine integral_mono hshift_L2 ?_ hpt
        have h1 : Integrable (fun x : E3 => ∫ t in Ioc (0 : ℝ) 1, ∑ α, ‖dh α (x - (1 - t) • y)‖ ^ 2) :=
          hprod_int.integral_prod_left
        simpa [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] using h1.const_mul (‖y‖ ^ 2)
    _ = ‖y‖ ^ 2 * ∑ α, ∫ x, ‖dh α x‖ ^ 2 := hRHS_eq

-- Standard mollifier bump of radius r > 0
private noncomputable def stdBump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : E3) where
  rIn := r / 2
  rOut := r
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

-- L² continuity of convolution with stdBump r as r → 0
lemma bump_conv_l2_tendsto {f : E3 → ℂ} (hf : MemLp f 2) :
    Tendsto (fun n : ℕ => ∫ x, ‖f x - ((stdBump (1 / ((n : ℝ) + 1)) (by positivity)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x‖ ^ 2)
      atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := Real.sqrt ε / 4
  have hδ : 0 < δ := by positivity
  -- Approximate f in L² by continuous compactly supported φ
  obtain ⟨φ, hφ_supp, hφ_err, hφ_cont, hφ_L2⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (ENNReal.ofReal_pos.mpr hδ).ne'
  have hφ_uc : UniformContinuous φ := hφ_supp.uniformContinuous_of_continuous hφ_cont
  -- Bound ‖f - φ‖_{L²}² ≤ δ²
  have hfφ_sq : ∫ x, ‖f x - φ x‖ ^ 2 ≤ δ ^ 2 := by
    have heq : ‖(hf.sub hφ_L2).toLp (f - φ)‖ ≤ δ := by
      have h1 : ‖(hf.sub hφ_L2).toLp (f - φ)‖ = (eLpNorm (f - φ) 2 volume).toReal := by
        rw [Lp.norm_toLp]
      rw [h1]
      exact (ENNReal.toReal_le_of_le_ofReal hδ.le hφ_err)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) heq 2
    rwa [l2_norm_sq_eq_integral (hf.sub hφ_L2)] at hsq
  -- Choose r0 so ‖y‖ < r0 ⇒ ‖φ(x) - φ(x - y)‖ ≤ ...
  -- Actually bound ∫ ‖φ - η_r ⋆ φ‖² ≤ (sup_{‖y‖≤r} ‖φ(·)-φ(·-y)‖)² * μ(ball 0 (R+1))
  obtain ⟨R, hR⟩ := hφ_supp.isBounded.subset_closedBall (0 : E3)
  let R1 : ℝ := max R 0 + 1
  have hvol_pos : 0 < (volume (Metric.closedBall (0 : E3) R1)).toReal := by
    have h1 : volume (Metric.ball (0 : E3) R1) ≠ 0 := (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (by dsimp only [R1]; positivity)⟩).ne'
    have h2 : volume (Metric.closedBall (0 : E3) R1) ≠ ⊤ := (isCompact_closedBall (0 : E3) R1).measure_lt_top.ne
    exact ENNReal.toReal_pos (fun h => h1 (measure_mono_null Metric.ball_subset_closedBall h)) h2
  let ηu : ℝ := Real.sqrt ε / (4 * Real.sqrt (volume (Metric.closedBall (0 : E3) R1)).toReal)
  have hηu : 0 < ηu := by positivity
  obtain ⟨r0, hr0_pos, hr0⟩ := Metric.uniformContinuous_iff.mp hφ_uc ηu hηu
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / min r0 1)
  refine ⟨N, fun n hn => ?_⟩
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < min r0 1 := by
    dsimp only [r]
    have hN' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hn' : (1 : ℝ) / min r0 1 < (n : ℝ) + 1 := by linarith
    exact (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ (by positivity)).mp hn' |> fun h => by linarith)
  have hr_r0 : r < r0 := lt_of_lt_of_le hr_lt (min_le_left _ _)
  have hr_1 : r < 1 := lt_of_lt_of_le hr_lt (min_le_right _ _)
  let b := stdBump r hr_pos
  let η : E3 → ℝ := b.normed volume
  let conv : (E3 → ℂ) → E3 → ℂ := fun h => η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h
  have hint_cv : ∀ (h : E3 → ℂ), MemLp h 2 → ∀ x, Integrable (fun t : E3 => η t • h (x - t)) :=
    fun h hh x => by
      have h0 : ConvolutionExistsAt η h x (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
        b.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
          b.continuous_normed (hh.locallyIntegrable (by norm_num)) x
      exact h0
  -- Split f - conv f = (f - φ) + (φ - conv φ) + conv (φ - f)
  have hlin : ∀ x, f x - conv f x = (f x - φ x) + (φ x - conv φ x) + conv (φ - f) x := by
    intro x
    have h1 : conv f x - conv φ x = conv (f - φ) x := by
      change (∫ t, η t • f (x - t)) - (∫ t, η t • φ (x - t)) = ∫ t, η t • (f (x - t) - φ (x - t))
      rw [← integral_sub (hint_cv f hf x) (hint_cv φ hφ_L2 x)]
      refine integral_congr_ae (Eventually.of_forall fun t => (smul_sub _ _ _).symm)
    have h2 : conv (φ - f) x = -conv (f - φ) x := by
      change (∫ t, η t • (φ (x - t) - f (x - t))) = -(∫ t, η t • (f (x - t) - φ (x - t)))
      rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun t => by simp [Complex.real_smul]; ring)
    rw [h2, ← h1]; ring
  have hsupp_φ_diff : ∀ x : E3, x ∉ Metric.closedBall (0 : E3) R1 → φ x - conv φ x = 0 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hφx : φ x = 0 := by
      by_contra hne
      have := hR (subset_tsupport φ hne)
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith [le_max_left R 0]
    have hcx : conv φ x = 0 := by
      simp only [conv, convolution_def, ContinuousLinearMap.lsmul_apply, Complex.real_smul]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Metric.ball (0 : E3) r
      · have hxt : φ (x - t) = 0 := by
          by_contra hne
          have h1 := hR (subset_tsupport φ hne)
          rw [Metric.mem_closedBall, dist_zero_right] at h1
          rw [Metric.mem_ball, dist_zero_right] at ht
          have htri : ‖x‖ ≤ ‖x - t‖ + ‖t‖ := by simpa using norm_add_le (x - t) t
          linarith [le_max_left R 0]
        simp [hxt]
      · have hηt : η t = 0 := by
          by_contra hne
          have hmem : t ∈ Function.support (b.normed volume) := Function.mem_support.mpr hne
          rw [b.support_normed_eq] at hmem
          exact ht hmem
        simp [hηt]
    rw [hφx, hcx, sub_zero]
  have hpt_φ : ∀ x : E3, ‖φ x - conv φ x‖ ≤ ηu := by
    intro x
    have h1 : φ x - conv φ x = ∫ t, η t • (φ x - φ (x - t)) := by
      have hi1 : Integrable (fun t => η t • φ x) := b.integrable_normed.smul_const (φ x)
      have hi2 : Integrable (fun t => η t • φ (x - t)) := hint_cv φ hφ_L2 x
      have heq : ∫ t, η t • φ x = φ x := by rw [integral_smul_const, b.integral_normed, one_smul]
      change φ x - ∫ t, η t • φ (x - t) = _
      calc φ x - ∫ t, η t • φ (x - t)
          = (∫ t, η t • φ x) - ∫ t, η t • φ (x - t) := by rw [heq]
        _ = ∫ t, (η t • φ x - η t • φ (x - t)) := (integral_sub hi1 hi2).symm
        _ = ∫ t, η t • (φ x - φ (x - t)) := integral_congr_ae (Eventually.of_forall fun t => (smul_sub _ _ _).symm)
    rw [h1]
    have hsub_int : Integrable (fun t : E3 => η t • (φ x - φ (x - t))) :=
      ((b.integrable_normed.smul_const (φ x)).sub (hint_cv φ hφ_L2 x)).congr
        (Eventually.of_forall fun t => (smul_sub _ _ _).symm)
    calc ‖∫ t, η t • (φ x - φ (x - t))‖
        ≤ ∫ t, ‖η t • (φ x - φ (x - t))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t, η t * ηu := by
        refine integral_mono_ae hsub_int.norm (b.integrable_normed.mul_const ηu)
          (Eventually.of_forall fun t => ?_)
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg (b.nonneg_normed t)]
        by_cases ht : t ∈ Metric.ball (0 : E3) r
        · rw [Metric.mem_ball, dist_zero_right] at ht
          have hd : dist x (x - t) < r0 := by simpa [dist_eq_norm] using lt_trans ht hr_r0
          have hφd : ‖φ x - φ (x - t)‖ ≤ ηu := by rw [← dist_eq_norm]; exact (hr0 hd).le
          exact mul_le_mul_of_nonneg_left hφd (b.nonneg_normed t)
        · have hηt : b.normed volume t = 0 := by
            by_contra hne
            have hmem : t ∈ Function.support (b.normed volume) := Function.mem_support.mpr hne
            rw [b.support_normed_eq] at hmem
            exact ht hmem
          have hηt' : η t = 0 := hηt
          simp [hηt, hηt']
      _ = ηu := by rw [integral_mul_const, b.integral_normed, one_mul]
  have hφ_conv_sq : ∫ x, ‖φ x - conv φ x‖ ^ 2 ≤ ε / 16 := by
    have h1 : ∫ x, ‖φ x - conv φ x‖ ^ 2 ≤ ∫ x, (Metric.closedBall (0 : E3) R1).indicator (fun _ => ηu ^ 2) x := by
      refine integral_mono
        (memLp_two_integrable_norm_sq (hφ_L2.sub (bump_conv_memLp_and_norm_sq_le b hφ_L2).1))
        ((integrableOn_const (hs := (isCompact_closedBall (0 : E3) R1).measure_lt_top.ne)).integrable_indicator measurableSet_closedBall)
        fun x => ?_
      by_cases hx : x ∈ Metric.closedBall (0 : E3) R1
      · rw [Set.indicator_of_mem hx]; exact pow_le_pow_left₀ (norm_nonneg _) (hpt_φ x) 2
      · rw [Set.indicator_of_notMem hx, hsupp_φ_diff x hx]; simp
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, Measure.real_def] at h1
    have h2 : (volume (Metric.closedBall (0 : E3) R1)).toReal * ηu ^ 2 = ε / 16 := by
      dsimp only [ηu]; rw [div_pow, mul_pow, Real.sq_sqrt hε.le, Real.sq_sqrt hvol_pos.le]
      field_simp [hvol_pos.ne']; ring
    linarith
  have hconv_err : ∫ x, ‖conv (φ - f) x‖ ^ 2 ≤ δ ^ 2 := by
    have := (bump_conv_memLp_and_norm_sq_le b (hφ_L2.sub hf)).2
    have hsym : (fun x => ‖(φ - f) x‖ ^ 2) = fun x => ‖f x - φ x‖ ^ 2 := by
      ext x; simp [Pi.sub_apply, norm_sub_rev]
    rw [hsym] at this; exact this.trans hfφ_sq
  have htot : ∫ x, ‖f x - conv f x‖ ^ 2 ≤ 3 * ((∫ x, ‖f x - φ x‖ ^ 2) + (∫ x, ‖φ x - conv φ x‖ ^ 2) + (∫ x, ‖conv (φ - f) x‖ ^ 2)) := by
    have hpt3 : ∀ x, ‖f x - conv f x‖ ^ 2 ≤ 3 * (‖f x - φ x‖ ^ 2 + ‖φ x - conv φ x‖ ^ 2 + ‖conv (φ - f) x‖ ^ 2) := by
      intro x; rw [hlin x]
      have htri : ‖(f x - φ x) + (φ x - conv φ x) + conv (φ - f) x‖ ≤
          ‖f x - φ x‖ + ‖φ x - conv φ x‖ + ‖conv (φ - f) x‖ := by
        linarith [norm_add_le (f x - φ x) (φ x - conv φ x),
                  norm_add_le ((f x - φ x) + (φ x - conv φ x)) (conv (φ - f) x)]
      have hsq : (‖f x - φ x‖ + ‖φ x - conv φ x‖ + ‖conv (φ - f) x‖) ^ 2 ≤
          3 * (‖f x - φ x‖ ^ 2 + ‖φ x - conv φ x‖ ^ 2 + ‖conv (φ - f) x‖ ^ 2) := by
        nlinarith [sq_nonneg (‖f x - φ x‖ - ‖φ x - conv φ x‖),
                   sq_nonneg (‖φ x - conv φ x‖ - ‖conv (φ - f) x‖),
                   sq_nonneg (‖conv (φ - f) x‖ - ‖f x - φ x‖)]
      exact le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) hsq
    have hi1 : Integrable (fun x => ‖f x - φ x‖ ^ 2) := memLp_two_integrable_norm_sq (hf.sub hφ_L2)
    have hi2 : Integrable (fun x => ‖φ x - conv φ x‖ ^ 2) := memLp_two_integrable_norm_sq (hφ_L2.sub (bump_conv_memLp_and_norm_sq_le b hφ_L2).1)
    have hi3 : Integrable (fun x => ‖conv (φ - f) x‖ ^ 2) := memLp_two_integrable_norm_sq (bump_conv_memLp_and_norm_sq_le b (hφ_L2.sub hf)).1
    have h12 : Integrable (fun x => ‖f x - φ x‖ ^ 2 + ‖φ x - conv φ x‖ ^ 2) := hi1.add hi2
    have h := integral_mono (memLp_two_integrable_norm_sq (hf.sub (bump_conv_memLp_and_norm_sq_le b hf).1))
      ((h12.add hi3).const_mul 3) hpt3
    change ∫ x, ‖f x - conv f x‖ ^ 2 ≤
      ∫ x, 3 * ((‖f x - φ x‖ ^ 2 + ‖φ x - conv φ x‖ ^ 2) + ‖conv (φ - f) x‖ ^ 2) at h
    rw [integral_const_mul, integral_add h12 hi3, integral_add hi1 hi2] at h
    linarith
  have hδ_sq : δ ^ 2 = ε / 16 := by dsimp only [δ]; rw [div_pow, Real.sq_sqrt hε.le]; norm_num
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  change ∫ x, ‖f x - conv f x‖ ^ 2 < ε
  linarith

-- =========================================================================
-- Section 5C: Elementary Rellich-Kondrachov, Nuclear Convergence & Fatou
-- =========================================================================

-- Helper: Cauchy-Schwarz for probability weight η : E3 → ℝ with η ≥ 0, ∫ η = 1
lemma integral_sq_le_weighted {η : E3 → ℝ} {h : E3 → ℝ}
    (hη_nn : ∀ y, 0 ≤ η y) (hη_int : Integrable η) (hη_one : ∫ y, η y = 1)
    (hh_int : Integrable (fun y => η y * h y))
    (hh2_int : Integrable (fun y => η y * h y ^ 2)) :
    (∫ y, η y * h y) ^ 2 ≤ ∫ y, η y * h y ^ 2 := by
  let c : ℝ := ∫ y, η y * h y
  have hnn : 0 ≤ ∫ y, η y * (h y - c) ^ 2 :=
    integral_nonneg fun y => mul_nonneg (hη_nn y) (sq_nonneg _)
  have hexp : (fun y => η y * (h y - c) ^ 2) =
      fun y => (η y * h y ^ 2 - (2 * c) * (η y * h y)) + c ^ 2 * η y := by
    ext y; ring
  have hi12 : Integrable (fun y => η y * h y ^ 2 - (2 * c) * (η y * h y)) :=
    hh2_int.sub (hh_int.const_mul (2 * c))
  rw [hexp] at hnn
  have hadd := integral_add hi12 (hη_int.const_mul (c ^ 2))
  have hsub := integral_sub hh2_int (hh_int.const_mul (2 * c))
  rw [hadd, hsub, integral_const_mul, integral_const_mul, hη_one] at hnn
  change 0 ≤ (∫ y, η y * h y ^ 2) - 2 * c * c + c ^ 2 * 1 at hnn
  linarith

-- Helper: L² norm triangle inequality for three MemLp functions
lemma l2_norm_le_add3 {f₁ f₂ f₃ : E3 → ℂ}
    (h₁ : MemLp f₁ 2) (h₂ : MemLp f₂ 2) (h₃ : MemLp f₃ 2) :
    Real.sqrt (∫ x, ‖f₁ x + f₂ x + f₃ x‖ ^ 2) ≤
      Real.sqrt (∫ x, ‖f₁ x‖ ^ 2) + Real.sqrt (∫ x, ‖f₂ x‖ ^ 2) + Real.sqrt (∫ x, ‖f₃ x‖ ^ 2) := by
  have hnorm : ∀ (f : E3 → ℂ) (hf : MemLp f 2), ‖hf.toLp f‖ = Real.sqrt (∫ x, ‖f x‖ ^ 2) :=
    fun f hf => by
      rw [← Real.sqrt_sq (norm_nonneg (hf.toLp f)), l2_norm_sq_eq_integral hf]
  have heq : (h₁.add h₂ |>.add h₃).toLp (f₁ + f₂ + f₃) = h₁.toLp f₁ + h₂.toLp f₂ + h₃.toLp f₃ := by
    apply Lp.ext
    filter_upwards [(h₁.add h₂ |>.add h₃).coeFn_toLp,
      Lp.coeFn_add (h₁.toLp f₁ + h₂.toLp f₂) (h₃.toLp f₃),
      Lp.coeFn_add (h₁.toLp f₁) (h₂.toLp f₂),
      h₁.coeFn_toLp, h₂.coeFn_toLp, h₃.coeFn_toLp] with x h123 ha1 ha2 hx1 hx2 hx3
    rw [h123, ha1]; simp only [Pi.add_apply]; rw [ha2]; simp only [Pi.add_apply]; rw [hx1, hx2, hx3]
  have htri : ‖(h₁.add h₂ |>.add h₃).toLp (f₁ + f₂ + f₃)‖ ≤
      ‖h₁.toLp f₁‖ + ‖h₂.toLp f₂‖ + ‖h₃.toLp f₃‖ := by
    rw [heq]; exact le_trans (norm_add_le _ _) (by linarith [norm_add_le (h₁.toLp f₁) (h₂.toLp f₂)])
  rw [hnorm _ (h₁.add h₂ |>.add h₃), hnorm _ h₁, hnorm _ h₂, hnorm _ h₃] at htri
  exact htri

-- L² shift bound for any f ∈ H¹:
--   ∫ ‖f x - f (x - y)‖² ≤ ‖y‖² * ∑_α ∫ ‖g α x‖².
lemma isH1_l2_shift_bound {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (hf : IsH1 f g) (y : E3) :
    ∫ x, ‖f x - f (x - y)‖ ^ 2 ≤ ‖y‖ ^ 2 * ∑ α, ∫ x, ‖g α x‖ ^ 2 := by
  let G : ℝ := ∑ α, ∫ x, ‖g α x‖ ^ 2
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun α _ => integral_nonneg fun _ => sq_nonneg _
  let b : ℕ → ContDiffBump (0 : E3) := fun n => stdBump (1 / ((n : ℝ) + 1)) (by positivity)
  let h : ℕ → E3 → ℂ := fun n => (b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  let dh : ℕ → Fin 3 → E3 → ℂ := fun n α => (b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g α
  have hbound_n : ∀ n : ℕ,
      Real.sqrt (∫ x, ‖f x - f (x - y)‖ ^ 2) ≤
        2 * Real.sqrt (∫ x, ‖f x - h n x‖ ^ 2) + ‖y‖ * Real.sqrt G := fun n => by
    have hcd : ContDiff ℝ 1 (h n) :=
      (b n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (b n).contDiff_normed (hf.1.locallyIntegrable (by norm_num))
    have hh_L2 := bump_conv_memLp_and_norm_sq_le (b n) hf.1
    have hdh_L2 : ∀ α, MemLp (dh n α) 2 ∧ ∫ x, ‖dh n α x‖ ^ 2 ≤ ∫ x, ‖g α x‖ ^ 2 :=
      fun α => bump_conv_memLp_and_norm_sq_le (b n) (hf.2.1 α)
    have hsm : ∫ x, ‖h n x - h n (x - y)‖ ^ 2 ≤ ‖y‖ ^ 2 * G := by
      have h1 := smooth_l2_shift_bound hcd (fun α x => bump_conv_hasDerivAt_coord (b n) hf α x)
        hh_L2.1 (fun α => (hdh_L2 α).1) y
      have h2 : ∑ α, ∫ x, ‖dh n α x‖ ^ 2 ≤ G := Finset.sum_le_sum fun α _ => (hdh_L2 α).2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
    have hsm_sqrt : Real.sqrt (∫ x, ‖h n x - h n (x - y)‖ ^ 2) ≤ ‖y‖ * Real.sqrt G := by
      calc Real.sqrt (∫ x, ‖h n x - h n (x - y)‖ ^ 2)
          ≤ Real.sqrt (‖y‖ ^ 2 * G) := Real.sqrt_le_sqrt hsm
        _ = ‖y‖ * Real.sqrt G := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    have hmp := measurePreserving_sub_right (volume : Measure E3) y
    have hf_sub : MemLp (fun x => f x - h n x) 2 := hf.1.sub hh_L2.1
    have hmid : MemLp (fun x => h n x - h n (x - y)) 2 :=
      hh_L2.1.sub (hh_L2.1.comp_measurePreserving hmp)
    have ht_sub : MemLp (fun x => h n (x - y) - f (x - y)) 2 :=
      (hh_L2.1.sub hf.1).comp_measurePreserving hmp
    have htri := l2_norm_le_add3 hf_sub hmid ht_sub
    have hlhs_eq : ∀ x, (f x - h n x) + (h n x - h n (x - y)) + (h n (x - y) - f (x - y)) =
        f x - f (x - y) := fun x => by ring
    have htail_eq : ∫ x, ‖h n (x - y) - f (x - y)‖ ^ 2 = ∫ x, ‖f x - h n x‖ ^ 2 := by
      have heq1 : (fun x => ‖h n (x - y) - f (x - y)‖ ^ 2) = fun x => ‖f (x - y) - h n (x - y)‖ ^ 2 := by
        ext x; rw [norm_sub_rev]
      rw [heq1]
      exact hmp.integral_comp (MeasurableEquiv.subRight y).measurableEmbedding (fun x => ‖f x - h n x‖ ^ 2)
    simp_rw [hlhs_eq] at htri
    rw [htail_eq] at htri
    linarith
  have htend : Tendsto (fun n : ℕ => 2 * Real.sqrt (∫ x, ‖f x - h n x‖ ^ 2) + ‖y‖ * Real.sqrt G)
      atTop (nhds (‖y‖ * Real.sqrt G)) := by
    have h0 := (Real.continuous_sqrt.tendsto 0).comp (bump_conv_l2_tendsto hf.1)
    rw [Real.sqrt_zero] at h0
    have h1 := (h0.const_mul 2).add_const (‖y‖ * Real.sqrt G)
    simpa [Function.comp_def, h, b, one_div] using h1
  have hsqrt_le : Real.sqrt (∫ x, ‖f x - f (x - y)‖ ^ 2) ≤ ‖y‖ * Real.sqrt G :=
    ge_of_tendsto' htend hbound_n
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), mul_pow, Real.sq_sqrt hG_nn] at hsq
  exact hsq

-- Mollification L² approximation bound for any f ∈ H¹:
--   ∫ ‖f x - (η_r ⋆ f) x‖² ≤ r² * ∑_α ∫ ‖g α x‖².
lemma bump_conv_l2_diff_bound {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (hf : IsH1 f g)
    {r : ℝ} (hr : 0 < r) :
    let b := stdBump r hr
    ∫ x, ‖f x - (b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x‖ ^ 2 ≤
      r ^ 2 * ∑ α, ∫ x, ‖g α x‖ ^ 2 := by
  intro b
  let η : E3 → ℝ := b.normed volume
  let h : E3 → ℂ := η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  let G : ℝ := ∑ α, ∫ x, ‖g α x‖ ^ 2
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun α _ => integral_nonneg fun _ => sq_nonneg _
  have hη_L1 : Integrable η := b.integrable_normed
  have hη_nn : ∀ y, 0 ≤ η y := b.nonneg_normed
  have hη_one : ∫ y, η y = 1 := b.integral_normed
  have hη_supp_zero : ∀ y : E3, y ∉ Metric.ball (0 : E3) r → η y = 0 := fun y hy => by
    by_contra hne
    have hmem : y ∈ Function.support (b.normed volume) := Function.mem_support.mpr hne
    rw [b.support_normed_eq] at hmem
    exact hy hmem
  -- Integrability of (x, y) ↦ η y * ‖f x - f (x - y)‖² on ℝ³ × ℝ³
  have hprod_int : Integrable (fun p : E3 × E3 => η p.2 * ‖f p.1 - f (p.1 - p.2)‖ ^ 2)
      (volume.prod volume) := by
    have hm1 : AEStronglyMeasurable (fun p : E3 × E3 => η p.2) (volume.prod volume) :=
      (b.continuous_normed.comp continuous_snd).aestronglyMeasurable
    have hf_ae : AEStronglyMeasurable f volume := hf.1.aestronglyMeasurable
    have hm_f1 : AEStronglyMeasurable (fun p : E3 × E3 => f p.1) (volume.prod volume) :=
      hf_ae.comp_fst
    have hm_f2 : AEStronglyMeasurable (fun p : E3 × E3 => f (p.1 - p.2)) (volume.prod volume) := by
      have hmp : MeasurePreserving (fun p : E3 × E3 => (p.1 - p.2, p.2)) (volume.prod volume) (volume.prod volume) :=
        measurePreserving_sub_prod volume volume
      exact (hf_ae.comp_fst).comp_measurePreserving hmp
    have hm : AEStronglyMeasurable (fun p : E3 × E3 => η p.2 * ‖f p.1 - f (p.1 - p.2)‖ ^ 2)
        (volume.prod volume) := hm1.mul ((hm_f1.sub hm_f2).norm.pow 2)
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (f := fun p : E3 × E3 => η p.2 * ‖f p.1 - f (p.1 - p.2)‖ ^ 2)
          (Eventually.of_forall fun p => mul_nonneg (hη_nn p.2) (sq_nonneg _)),
        lintegral_prod_symm _ hm.aemeasurable.ennreal_ofReal]
    have hinner_le : ∀ y : E3, ∫⁻ x : E3, ENNReal.ofReal (η y * ‖f x - f (x - y)‖ ^ 2) ≤
        ENNReal.ofReal (η y * (r ^ 2 * G)) := fun y => by
      by_cases hy : y ∈ Metric.ball (0 : E3) r
      · have hy_le : ‖y‖ ^ 2 ≤ r ^ 2 := by
          rw [Metric.mem_ball, dist_zero_right] at hy
          exact pow_le_pow_left₀ (norm_nonneg y) hy.le 2
        have hshift := isH1_l2_shift_bound hf y
        have hint_x : Integrable (fun x => ‖f x - f (x - y)‖ ^ 2) :=
          memLp_two_integrable_norm_sq (hf.1.sub (hf.1.comp_measurePreserving (measurePreserving_sub_right volume y)))
        have hle : ∫ x, η y * ‖f x - f (x - y)‖ ^ 2 ≤ η y * (r ^ 2 * G) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hshift.trans (mul_le_mul_of_nonneg_right hy_le hG_nn)) (hη_nn y)
        have hof := (ofReal_integral_eq_lintegral_ofReal (hint_x.const_mul (η y))
          (Eventually.of_forall fun x => mul_nonneg (hη_nn y) (sq_nonneg _))).symm
        rw [hof]; exact ENNReal.ofReal_le_ofReal hle
      · simp [hη_supp_zero y hy]
    calc ∫⁻ y : E3, ∫⁻ x : E3, ENNReal.ofReal (η y * ‖f x - f (x - y)‖ ^ 2)
        ≤ ∫⁻ y : E3, ENNReal.ofReal (η y * (r ^ 2 * G)) := lintegral_mono hinner_le
      _ = ENNReal.ofReal (∫ y, η y * (r ^ 2 * G)) :=
        (ofReal_integral_eq_lintegral_ofReal (hη_L1.mul_const (r ^ 2 * G))
          (Eventually.of_forall fun y => mul_nonneg (hη_nn y) (by positivity))).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  -- Pointwise Jensen for a.e. x
  have hpt_ae : ∀ᵐ x : E3, ‖f x - h x‖ ^ 2 ≤ ∫ y, η y * ‖f x - f (x - y)‖ ^ 2 := by
    filter_upwards [hprod_int.prod_right_ae] with x hx_int2
    have hcv_int : Integrable (fun y : E3 => η y • f (x - y)) :=
      b.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        b.continuous_normed (hf.1.locallyIntegrable (by norm_num)) x
    have hsub_int : Integrable (fun y : E3 => η y • (f x - f (x - y))) :=
      ((hη_L1.smul_const (f x)).sub hcv_int).congr (Eventually.of_forall fun y => (smul_sub _ _ _).symm)
    have hrep : f x - h x = ∫ y, η y • (f x - f (x - y)) := by
      have heq : ∫ y, η y • f x = f x := by rw [integral_smul_const, hη_one, one_smul]
      change f x - ∫ y, η y • f (x - y) = _
      calc f x - ∫ y, η y • f (x - y)
          = (∫ y, η y • f x) - ∫ y, η y • f (x - y) := by rw [heq]
        _ = ∫ y, (η y • f x - η y • f (x - y)) := (integral_sub (hη_L1.smul_const (f x)) hcv_int).symm
        _ = ∫ y, η y • (f x - f (x - y)) := integral_congr_ae (Eventually.of_forall fun y => (smul_sub _ _ _).symm)
    have hnorm_le : ‖f x - h x‖ ≤ ∫ y, η y * ‖f x - f (x - y)‖ := by
      rw [hrep]
      calc ‖∫ y, η y • (f x - f (x - y))‖
          ≤ ∫ y, ‖η y • (f x - f (x - y))‖ := norm_integral_le_integral_norm _
        _ = ∫ y, η y * ‖f x - f (x - y)‖ := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only; rw [norm_smul, Real.norm_of_nonneg (hη_nn y)]
    have hη_h_int : Integrable (fun y => η y * ‖f x - f (x - y)‖) :=
      hsub_int.norm.congr (Eventually.of_forall fun y => by dsimp only; rw [norm_smul, Real.norm_of_nonneg (hη_nn y)])
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2)
      (integral_sq_le_weighted hη_nn hη_L1 hη_one hη_h_int hx_int2)
  have hlhs_int : Integrable (fun x => ‖f x - h x‖ ^ 2) :=
    memLp_two_integrable_norm_sq (hf.1.sub (bump_conv_memLp_and_norm_sq_le b hf.1).1)
  calc ∫ x, ‖f x - h x‖ ^ 2
      ≤ ∫ x, ∫ y, η y * ‖f x - f (x - y)‖ ^ 2 :=
        integral_mono_ae hlhs_int hprod_int.integral_prod_left hpt_ae
    _ = ∫ y, ∫ x, η y * ‖f x - f (x - y)‖ ^ 2 := integral_integral_swap hprod_int
    _ ≤ ∫ y, η y * (r ^ 2 * G) := by
        refine integral_mono hprod_int.integral_prod_right (hη_L1.mul_const (r ^ 2 * G)) fun y => ?_
        by_cases hy : y ∈ Metric.ball (0 : E3) r
        · have hy_le : ‖y‖ ^ 2 ≤ r ^ 2 := by
            rw [Metric.mem_ball, dist_zero_right] at hy
            exact pow_le_pow_left₀ (norm_nonneg y) hy.le 2
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left
            ((isH1_l2_shift_bound hf y).trans (mul_le_mul_of_nonneg_right hy_le hG_nn)) (hη_nn y)
        · simp [hη_supp_zero y hy]
    _ = r ^ 2 * G := by rw [integral_mul_const, hη_one, one_mul]

-- Elementary Rellich-Kondrachov on balls (no Arzela-Ascoli!):
--   Weak L² convergence + uniform H¹ bound ⇒ strong L² convergence on every closedBall 0 R.
lemma h1_strong_L2_ball {f : ℕ → E3 → ℂ} {g : ℕ → Fin 3 → E3 → ℂ}
    {f0 : E3 → ℂ} {g0 : Fin 3 → E3 → ℂ}
    (hf : ∀ n, IsH1 (f n) (g n)) (hf0 : IsH1 f0 g0)
    (u : ℕ → L2E3) (v : L2E3)
    (hu : ∀ n, (u n : E3 → ℂ) =ᵐ[volume] f n)
    (hv : (v : E3 → ℂ) =ᵐ[volume] f0)
    (hwf : ∀ w : L2E3, Tendsto (fun n => @inner ℂ L2E3 _ w (u n)) atTop (nhds (@inner ℂ L2E3 _ w v)))
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hb_f : ∀ n, ∫ x, ‖f n x‖ ^ 2 ≤ M)
    (hb_g : ∀ n, ∑ α, ∫ x, ‖g n α x‖ ^ 2 ≤ K)
    (R : ℝ) :
    Tendsto (fun n => ∫ x in Metric.closedBall (0 : E3) R, ‖f n x - f0 x‖ ^ 2) atTop (nhds 0) := by
  let G0 : ℝ := ∑ α, ∫ x, ‖g0 α x‖ ^ 2
  have hG0_nn : 0 ≤ G0 := Finset.sum_nonneg fun α _ => integral_nonneg fun _ => sq_nonneg _
  have hM0_nn : 0 ≤ ∫ x, ‖f0 x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  let M' : ℝ := max M (∫ x, ‖f0 x‖ ^ 2)
  have hM'_nn : 0 ≤ M' := le_trans hM (le_max_left _ _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick r > 0 so 3 * r² * (K + G0) < ε / 3
  let r : ℝ := Real.sqrt (ε / (18 * (K + G0 + 1)))
  have hr_pos : 0 < r := by positivity
  have hr_bound : 3 * r ^ 2 * (K + G0) < ε / 3 := by
    have hsq : r ^ 2 = ε / (18 * (K + G0 + 1)) := Real.sq_sqrt (by positivity)
    rw [hsq]
    have h1 : K + G0 < K + G0 + 1 := by linarith
    have h2 : 0 < 18 * (K + G0 + 1) := by positivity
    calc 3 * (ε / (18 * (K + G0 + 1))) * (K + G0)
        = ε * (K + G0) / (6 * (K + G0 + 1)) := by field_simp; ring
      _ < ε * (K + G0 + 1) / (6 * (K + G0 + 1)) := by
          gcongr
      _ = ε / 6 := by field_simp
      _ < ε / 3 := by linarith
  let b : ContDiffBump (0 : E3) := stdBump r hr_pos
  let η : E3 → ℝ := b.normed volume
  let cn : ℕ → E3 → ℂ := fun n => η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f n
  let c0 : E3 → ℂ := η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f0
  -- For fixed x, t ↦ η(x - t) is in L² with norm² = ∫ η²
  have hη_L2 : MemLp η 2 := b.continuous_normed.memLp_of_hasCompactSupport b.hasCompactSupport_normed
  let Cη : ℝ := ∫ t, ‖η t‖ ^ 2
  have hCη_nn : 0 ≤ Cη := integral_nonneg fun _ => sq_nonneg _
  have hkx_L2 : ∀ x : E3, MemLp (fun t : E3 => ((η (x - t) : ℝ) : ℂ)) 2 := fun x =>
    (Complex.continuous_ofReal.comp (b.continuous_normed.comp (continuous_const.sub continuous_id))).memLp_of_hasCompactSupport
      (((b.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x))).comp_left (by simp))
  have hmp_sl : ∀ x : E3, MeasurePreserving (fun t : E3 => x - t) (volume : Measure E3) volume := fun x => by
    have h := (measurePreserving_add_left (volume : Measure E3) x).comp (Measure.measurePreserving_neg volume)
    have heq : ((fun y : E3 => x + y) ∘ Neg.neg) = fun t : E3 => x - t := funext fun t => (sub_eq_add_neg x t).symm
    rwa [heq] at h
  have hcv_inner : ∀ (x : E3) (w : L2E3) (hfun : E3 → ℂ), (w : E3 → ℂ) =ᵐ[volume] hfun →
      @inner ℂ L2E3 _ ((hkx_L2 x).toLp (fun t => ((η (x - t) : ℝ) : ℂ))) w =
      (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] hfun) x := fun x w hfun hw => by
    rw [L2.inner_def]
    have h1 : ∫ t : E3, @inner ℂ ℂ _ (((hkx_L2 x).toLp (fun t => ((η (x - t) : ℝ) : ℂ))) t) (w t) =
        ∫ t : E3, η (x - t) • hfun t := by
      refine integral_congr_ae ?_
      filter_upwards [(hkx_L2 x).coeFn_toLp, hw] with t hkt hwt
      rw [hkt, hwt, RCLike.inner_apply]; simp [Complex.real_smul, mul_comm]
    rw [h1]
    have hsub := (hmp_sl x).integral_comp
      (MeasurableEquiv.subLeft x).measurableEmbedding (fun t : E3 => η t • hfun (x - t))
    simpa [convolution_def, ContinuousLinearMap.lsmul_apply, sub_sub_cancel] using hsub
  -- Pointwise convergence cn n x → c0 x
  have hpt_tend : ∀ x : E3, Tendsto (fun n => ‖cn n x - c0 x‖ ^ 2) atTop (nhds 0) := fun x => by
    have h := hwf ((hkx_L2 x).toLp (fun t => ((η (x - t) : ℝ) : ℂ)))
    rw [hcv_inner x v f0 hv] at h
    have h' : Tendsto (fun n => cn n x) atTop (nhds (c0 x)) :=
      h.congr fun n => hcv_inner x (u n) (f n) (hu n)
    simpa using ((h'.sub_const (c0 x)).norm.pow 2)
  -- Uniform pointwise bound ‖cn n x - c0 x‖² ≤ 4 * Cη * M'
  have hcv_bd : ∀ (x : E3) (hfun : E3 → ℂ) (hh : MemLp hfun 2), ∫ t, ‖hfun t‖ ^ 2 ≤ M' →
      ‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] hfun) x‖ ^ 2 ≤ Cη * M' := fun x hfun hh hMle => by
    have hcs := norm_inner_le_norm (𝕜 := ℂ)
      ((hkx_L2 x).toLp (fun t => ((η (x - t) : ℝ) : ℂ))) (hh.toLp hfun)
    rw [hcv_inner x (hh.toLp hfun) hfun hh.coeFn_toLp] at hcs
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hcs 2
    rw [mul_pow, l2_norm_sq_eq_integral (hkx_L2 x), l2_norm_sq_eq_integral hh] at hsq
    have hk_eq : ∫ t : E3, ‖((η (x - t) : ℝ) : ℂ)‖ ^ 2 = Cη := by
      have h1 : (fun t : E3 => ‖((η (x - t) : ℝ) : ℂ)‖ ^ 2) = fun t => ‖η (x - t)‖ ^ 2 := by
        ext t; simp [Complex.norm_real]
      rw [h1]
      exact (hmp_sl x).integral_comp
        (MeasurableEquiv.subLeft x).measurableEmbedding (fun t => ‖η t‖ ^ 2)
    rw [hk_eq] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_left hMle hCη_nn)
  have hdom_bd : ∀ n x, ‖cn n x - c0 x‖ ^ 2 ≤ 4 * Cη * M' := fun n x => by
    have h1 := hcv_bd x (f n) (hf n).1 (le_trans (hb_f n) (le_max_left _ _))
    have h2 := hcv_bd x f0 hf0.1 (le_max_right _ _)
    have htri : ‖cn n x - c0 x‖ ≤ ‖cn n x‖ + ‖c0 x‖ := norm_sub_le _ _
    have hsq : ‖cn n x - c0 x‖ ^ 2 ≤ 2 * ‖cn n x‖ ^ 2 + 2 * ‖c0 x‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖cn n x‖ - ‖c0 x‖)]
    linarith
  -- DCT on closedBall 0 R
  have hdct : Tendsto (fun n => ∫ x in Metric.closedBall (0 : E3) R, ‖cn n x - c0 x‖ ^ 2)
      atTop (nhds 0) := by
    have hzero : (0 : ℝ) = ∫ _ in Metric.closedBall (0 : E3) R, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_integral_of_dominated_convergence (fun _ => 4 * Cη * M') ?_ ?_ ?_ ?_
    · intro n
      have hmn := (bump_conv_memLp_and_norm_sq_le b (hf n).1).1
      have hm0 := (bump_conv_memLp_and_norm_sq_le b hf0.1).1
      exact ((hmn.sub hm0).aestronglyMeasurable.norm.pow 2).restrict
    · exact integrableOn_const (hs := (isCompact_closedBall (0 : E3) R).measure_lt_top.ne)
    · intro n; exact Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdom_bd n x
    · exact Eventually.of_forall hpt_tend
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdct) (ε / 9) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hmid : ∫ x in Metric.closedBall (0 : E3) R, ‖cn n x - c0 x‖ ^ 2 < ε / 9 := by
    have := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at this
  have hball_le : ∫ x in Metric.closedBall (0 : E3) R, ‖f n x - f0 x‖ ^ 2 ≤
      3 * ((∫ x, ‖f n x - cn n x‖ ^ 2) +
           (∫ x in Metric.closedBall (0 : E3) R, ‖cn n x - c0 x‖ ^ 2) +
           (∫ x, ‖f0 x - c0 x‖ ^ 2)) := by
    have hpt3 : ∀ x, ‖f n x - f0 x‖ ^ 2 ≤
        3 * (‖f n x - cn n x‖ ^ 2 + ‖cn n x - c0 x‖ ^ 2 + ‖f0 x - c0 x‖ ^ 2) := fun x => by
      have heq : f n x - f0 x = (f n x - cn n x) + (cn n x - c0 x) + (c0 x - f0 x) := by ring
      rw [heq]
      have htri : ‖(f n x - cn n x) + (cn n x - c0 x) + (c0 x - f0 x)‖ ≤
          ‖f n x - cn n x‖ + ‖cn n x - c0 x‖ + ‖f0 x - c0 x‖ := by
        have hr : ‖c0 x - f0 x‖ = ‖f0 x - c0 x‖ := norm_sub_rev _ _
        linarith [norm_add_le (f n x - cn n x) (cn n x - c0 x),
                  norm_add_le ((f n x - cn n x) + (cn n x - c0 x)) (c0 x - f0 x)]
      have hsq : (‖f n x - cn n x‖ + ‖cn n x - c0 x‖ + ‖f0 x - c0 x‖) ^ 2 ≤
          3 * (‖f n x - cn n x‖ ^ 2 + ‖cn n x - c0 x‖ ^ 2 + ‖f0 x - c0 x‖ ^ 2) := by
        nlinarith [sq_nonneg (‖f n x - cn n x‖ - ‖cn n x - c0 x‖),
                   sq_nonneg (‖cn n x - c0 x‖ - ‖f0 x - c0 x‖),
                   sq_nonneg (‖f0 x - c0 x‖ - ‖f n x - cn n x‖)]
      exact le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) hsq
    have hi1 := memLp_two_integrable_norm_sq ((hf n).1.sub (bump_conv_memLp_and_norm_sq_le b (hf n).1).1)
    have hi2 := memLp_two_integrable_norm_sq ((bump_conv_memLp_and_norm_sq_le b (hf n).1).1.sub (bump_conv_memLp_and_norm_sq_le b hf0.1).1)
    have hi3 := memLp_two_integrable_norm_sq (hf0.1.sub (bump_conv_memLp_and_norm_sq_le b hf0.1).1)
    have hi0 := memLp_two_integrable_norm_sq ((hf n).1.sub hf0.1)
    have hi1_B := hi1.integrableOn (s := Metric.closedBall (0 : E3) R)
    have hi2_B := hi2.integrableOn (s := Metric.closedBall (0 : E3) R)
    have hi3_B := hi3.integrableOn (s := Metric.closedBall (0 : E3) R)
    have hi0_B := hi0.integrableOn (s := Metric.closedBall (0 : E3) R)
    have h1 := integral_mono hi0_B (((hi1_B.add hi2_B).add hi3_B).const_mul 3) hpt3
    change (∫ x in Metric.closedBall (0 : E3) R, ‖f n x - f0 x‖ ^ 2) ≤
      ∫ x in Metric.closedBall (0 : E3) R,
        3 * ((‖f n x - cn n x‖ ^ 2 + ‖cn n x - c0 x‖ ^ 2) + ‖f0 x - c0 x‖ ^ 2) at h1
    have hadd12 : (∫ x in Metric.closedBall (0 : E3) R, (‖f n x - cn n x‖ ^ 2 + ‖cn n x - c0 x‖ ^ 2)) =
        (∫ x in Metric.closedBall (0 : E3) R, ‖f n x - cn n x‖ ^ 2) +
        (∫ x in Metric.closedBall (0 : E3) R, ‖cn n x - c0 x‖ ^ 2) :=
      integral_add hi1_B hi2_B
    have hadd123 : (∫ x in Metric.closedBall (0 : E3) R,
        ((‖f n x - cn n x‖ ^ 2 + ‖cn n x - c0 x‖ ^ 2) + ‖f0 x - c0 x‖ ^ 2)) =
        (∫ x in Metric.closedBall (0 : E3) R, (‖f n x - cn n x‖ ^ 2 + ‖cn n x - c0 x‖ ^ 2)) +
        (∫ x in Metric.closedBall (0 : E3) R, ‖f0 x - c0 x‖ ^ 2) :=
      integral_add (hi1_B.add hi2_B) hi3_B
    rw [integral_const_mul, hadd123, hadd12] at h1
    have hle1 : ∫ x in Metric.closedBall (0 : E3) R, ‖f n x - cn n x‖ ^ 2 ≤ ∫ x, ‖f n x - cn n x‖ ^ 2 :=
      setIntegral_le_integral hi1 (Eventually.of_forall fun _ => sq_nonneg _)
    have hle3 : ∫ x in Metric.closedBall (0 : E3) R, ‖f0 x - c0 x‖ ^ 2 ≤ ∫ x, ‖f0 x - c0 x‖ ^ 2 :=
      setIntegral_le_integral hi3 (Eventually.of_forall fun _ => sq_nonneg _)
    linarith
  have hd_n : ∫ x, ‖f n x - cn n x‖ ^ 2 ≤ r ^ 2 * K :=
    (bump_conv_l2_diff_bound (hf n) hr_pos).trans (mul_le_mul_of_nonneg_left (hb_g n) (sq_nonneg _))
  have hd_0 : ∫ x, ‖f0 x - c0 x‖ ^ 2 ≤ r ^ 2 * G0 := bump_conv_l2_diff_bound hf0 hr_pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  linarith

-- Product rule for H¹ × ContDiffBump
lemma isH1_mul_bump (χ : ContDiffBump (0 : E3)) {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (hf : IsH1 f g) :
    IsH1 (fun x => (χ x : ℂ) * f x)
      (fun α x => ((fderiv ℝ χ x (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) * f x + (χ x : ℂ) * g α x) := by
  have hχ_bdd : ∀ x, ‖(χ x : ℂ)‖ ≤ 1 := fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg χ.nonneg]; exact χ.le_one
  have hmul_L2 : ∀ (φ : E3 → ℝ) (h : E3 → ℂ), Continuous φ → (∃ C, ∀ x, |φ x| ≤ C) →
      MemLp h 2 → MemLp (fun x => (φ x : ℂ) * h x) 2 := fun φ h hφ ⟨C, hC⟩ hh => by
    refine MemLp.mono' (hh.norm.const_mul (max C 0)) ?_ ?_
    · exact (Complex.continuous_ofReal.comp hφ).aestronglyMeasurable.mul hh.aestronglyMeasurable
    · exact Eventually.of_forall fun x => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (le_trans (hC x) (le_max_left C 0)) (norm_nonneg _)
  have hfχ : MemLp (fun x => (χ x : ℂ) * f x) 2 :=
    hmul_L2 χ f χ.continuous ⟨1, fun x => by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one⟩ hf.1
  have hgχ : ∀ α, MemLp (fun x => ((fderiv ℝ χ x (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) * f x +
      (χ x : ℂ) * g α x) 2 := fun α => by
    have hd_cont : Continuous (fun x => fderiv ℝ χ x (EuclideanSpace.single α (1 : ℝ))) :=
      (χ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hd_supp : HasCompactSupport (fun x => fderiv ℝ χ x (EuclideanSpace.single α (1 : ℝ))) :=
      hasCompactSupport_fderiv_apply χ.hasCompactSupport (EuclideanSpace.single α (1 : ℝ))
    obtain ⟨C, hC⟩ := hd_cont.bounded_above_of_compact_support hd_supp
    have h1 := hmul_L2 _ f hd_cont ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC x⟩ hf.1
    have h2 := hmul_L2 χ (g α) χ.continuous ⟨1, fun x => by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one⟩ (hf.2.1 α)
    exact h1.add h2
  refine ⟨hfχ, hgχ, fun ψ hψ1 hψ2 α => ?_⟩
  let χψ : E3 → ℂ := fun x => (χ x : ℂ) * ψ x
  have hχ_c : ContDiff ℝ 1 (fun x => (χ x : ℂ)) := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hχψ1 : ContDiff ℝ 1 χψ := hχ_c.mul hψ1
  have hχψ2 : HasCompactSupport χψ := hψ2.mul_left
  have hfderiv_χψ : ∀ x, fderiv ℝ χψ x (EuclideanSpace.single α (1 : ℝ)) =
      ((fderiv ℝ χ x (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) * ψ x +
      (χ x : ℂ) * fderiv ℝ ψ x (EuclideanSpace.single α (1 : ℝ)) := fun x => by
    have hd1 : HasFDerivAt (fun x => (χ x : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ χ x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (χ.contDiff.differentiable one_ne_zero x).hasFDerivAt
    have hd2 : HasFDerivAt ψ (fderiv ℝ ψ x) x := (hψ1.differentiable one_ne_zero x).hasFDerivAt
    have hprod := hd1.mul hd2
    have hfderiv_eq : fderiv ℝ χψ x = (χ x : ℂ) • fderiv ℝ ψ x + ψ x • (Complex.ofRealCLM.comp (fderiv ℝ χ x)) :=
      hprod.fderiv
    rw [hfderiv_eq]
    simp [mul_comm, add_comm]
  have hweak := hf.2.2 χψ hχψ1 hχψ2 α
  have hd_cont : Continuous (fun x => fderiv ℝ χ x (EuclideanSpace.single α (1 : ℝ))) :=
    (χ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hd_supp : HasCompactSupport (fun x => fderiv ℝ χ x (EuclideanSpace.single α (1 : ℝ))) :=
    hasCompactSupport_fderiv_apply χ.hasCompactSupport (EuclideanSpace.single α (1 : ℝ))
  have hterm1_L2 : MemLp (fun x => ((fderiv ℝ χ x (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) * f x) 2 := by
    obtain ⟨C, hC⟩ := hd_cont.bounded_above_of_compact_support hd_supp
    exact hmul_L2 _ f hd_cont ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC x⟩ hf.1
  have hterm2_L2 : MemLp (fun x => (χ x : ℂ) * g α x) 2 :=
    hmul_L2 χ (g α) χ.continuous ⟨1, fun x => by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one⟩ (hf.2.1 α)
  have hψ_L2 : MemLp ψ 2 := hψ1.continuous.memLp_of_hasCompactSupport hψ2
  have hdψ_L2 : MemLp (fun x => fderiv ℝ ψ x (EuclideanSpace.single α (1 : ℝ))) 2 :=
    ((hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hψ2 (EuclideanSpace.single α (1 : ℝ)))
  have hi_l1 := memLp_two_integrable_mul hterm1_L2 hψ_L2
  have hi_l2 := memLp_two_integrable_mul hfχ hdψ_L2
  have hi_r1 := memLp_two_integrable_mul hterm1_L2 hψ_L2
  have hi_r2 := memLp_two_integrable_mul hterm2_L2 hψ_L2
  have hlhs_eq : ∫ x, f x * fderiv ℝ χψ x (EuclideanSpace.single α 1) =
      (∫ x, ((fderiv ℝ χ x (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) * f x * ψ x) +
      ∫ x, (χ x : ℂ) * f x * fderiv ℝ ψ x (EuclideanSpace.single α 1) := by
    have heq : (fun x => f x * fderiv ℝ χψ x (EuclideanSpace.single α 1)) =
        fun x => ((fderiv ℝ χ x (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) * f x * ψ x +
          (χ x : ℂ) * f x * fderiv ℝ ψ x (EuclideanSpace.single α 1) := by
      ext x; rw [hfderiv_χψ x]; ring
    rw [heq, integral_add hi_l1 hi_l2]
  have hrhs_eq : ∫ x, g α x * χψ x = ∫ x, (χ x : ℂ) * g α x * ψ x :=
    integral_congr_ae (Eventually.of_forall fun x => by dsimp only [χψ]; ring)
  have hgoal_rhs : ∫ x, (((fderiv ℝ χ x (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) * f x +
      (χ x : ℂ) * g α x) * ψ x =
      (∫ x, ((fderiv ℝ χ x (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) * f x * ψ x) +
      ∫ x, (χ x : ℂ) * g α x * ψ x := by
    have heq : (fun x => (((fderiv ℝ χ x (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) * f x +
        (χ x : ℂ) * g α x) * ψ x) =
        fun x => ((fderiv ℝ χ x (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) * f x * ψ x +
          (χ x : ℂ) * g α x * ψ x := by ext x; ring
    rw [heq, integral_add hi_r1 hi_r2]
  rw [hlhs_eq, hrhs_eq] at hweak
  rw [hgoal_rhs]
  linear_combination hweak

-- Strong convergence of nuclear energy ∫ ‖f n‖² / ‖x‖ → ∫ ‖f0‖² / ‖x‖
set_option maxHeartbeats 400000 in
lemma nuclear_tendsto_of_h1_weak {f : ℕ → E3 → ℂ} {g : ℕ → Fin 3 → E3 → ℂ}
    {f0 : E3 → ℂ} {g0 : Fin 3 → E3 → ℂ}
    (hf : ∀ n, IsH1 (f n) (g n)) (hf0 : IsH1 f0 g0)
    (u : ℕ → L2E3) (v : L2E3)
    (hu : ∀ n, (u n : E3 → ℂ) =ᵐ[volume] f n)
    (hv : (v : E3 → ℂ) =ᵐ[volume] f0)
    (hwf : ∀ w : L2E3, Tendsto (fun n => @inner ℂ L2E3 _ w (u n)) atTop (nhds (@inner ℂ L2E3 _ w v)))
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hb_f : ∀ n, ∫ x, ‖f n x‖ ^ 2 ≤ M)
    (hb_g : ∀ n, ∑ α, ∫ x, ‖g n α x‖ ^ 2 ≤ K) :
    Tendsto (fun n => ∫ x, ‖f n x‖ ^ 2 / ‖x‖) atTop (nhds (∫ x, ‖f0 x‖ ^ 2 / ‖x‖)) := by
  let G0 : ℝ := ∑ α, ∫ x, ‖g0 α x‖ ^ 2
  have hG0_nn : 0 ≤ G0 := Finset.sum_nonneg fun α _ => integral_nonneg fun _ => sq_nonneg _
  let M' : ℝ := max M (∫ x, ‖f0 x‖ ^ 2)
  have hM'_nn : 0 ≤ M' := le_trans hM (le_max_left _ _)
  have hcb_f : ∀ n, ∫ x, ‖f n x‖ ^ 2 / ‖x‖ ≤ (M' + K) / 2 := fun n => by
    have h := (coulomb_grad_bound (hf n) (0 : E3)).2
    simp_rw [sub_zero] at h
    have hgn : 0 ≤ ∑ α, ∫ x, ‖g n α x‖ ^ 2 := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    have hfn : 0 ≤ ∫ x, ‖f n x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have ham : Real.sqrt (∑ α, ∫ x, ‖g n α x‖ ^ 2) * Real.sqrt (∫ x, ‖f n x‖ ^ 2) ≤
        ((∑ α, ∫ x, ‖g n α x‖ ^ 2) + ∫ x, ‖f n x‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (Real.sqrt (∑ α, ∫ x, ‖g n α x‖ ^ 2) - Real.sqrt (∫ x, ‖f n x‖ ^ 2)),
                 Real.sq_sqrt hgn, Real.sq_sqrt hfn]
    linarith [hb_f n, hb_g n, le_max_left M (∫ x, ‖f0 x‖ ^ 2)]
  have hcb_0 : ∫ x, ‖f0 x‖ ^ 2 / ‖x‖ ≤ (M' + G0) / 2 := by
    have h := (coulomb_grad_bound hf0 (0 : E3)).2
    simp_rw [sub_zero] at h
    have hf0_nn : 0 ≤ ∫ x, ‖f0 x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have ham : Real.sqrt G0 * Real.sqrt (∫ x, ‖f0 x‖ ^ 2) ≤ (G0 + ∫ x, ‖f0 x‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (Real.sqrt G0 - Real.sqrt (∫ x, ‖f0 x‖ ^ 2)),
                 Real.sq_sqrt hG0_nn, Real.sq_sqrt hf0_nn]
    linarith [le_max_right M (∫ x, ‖f0 x‖ ^ 2)]
  let A : ℝ := 2 * (M' + K + G0) + 1
  have hA_pos : 0 < A := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Choose R ≥ 1 so tail 2 * M' / R < ε / 3
  let R : ℝ := max 1 (6 * M' / ε + 1)
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have htail_eps : 2 * M' / R < ε / 3 := by
    have hR_ge : 6 * M' / ε < R := by
      have : 6 * M' / ε + 1 ≤ R := le_max_right _ _
      linarith
    have h1 : 6 * M' < R * ε := (div_lt_iff₀ hε).mp hR_ge
    exact (div_lt_iff₀ hR_pos).mpr (by linarith)
  -- Step 2: Cutoff bump χ = 1 on B_R, supp ⊆ B_{2R}
  let χ : ContDiffBump (0 : E3) :=
    { rIn := R
      rOut := 2 * R
      rIn_pos := hR_pos
      rIn_lt_rOut := by linarith }
  have hgrad_bd : ∃ Cχ : ℝ, 0 ≤ Cχ ∧ ∀ α x, |fderiv ℝ χ x (EuclideanSpace.single α (1 : ℝ))| ≤ Cχ := by
    have hbα : ∀ α : Fin 3, ∃ C : ℝ, ∀ x, |fderiv ℝ χ x (EuclideanSpace.single α (1 : ℝ))| ≤ C := fun α => by
      have hd_cont : Continuous (fun x => fderiv ℝ χ x (EuclideanSpace.single α (1 : ℝ))) :=
        (χ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hd_supp : HasCompactSupport (fun x => fderiv ℝ χ x (EuclideanSpace.single α (1 : ℝ))) :=
        hasCompactSupport_fderiv_apply χ.hasCompactSupport (EuclideanSpace.single α (1 : ℝ))
      obtain ⟨C, hC⟩ := hd_cont.bounded_above_of_compact_support hd_supp
      exact ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC x⟩
    choose C hC using hbα
    exact ⟨max 0 (∑ α : Fin 3, max (C α) 0), le_max_left _ _, fun α x => by
      have h1 : max (C α) 0 ≤ ∑ β : Fin 3, max (C β) 0 :=
        Finset.single_le_sum (f := fun β : Fin 3 => max (C β) 0) (fun β _ => le_max_right (C β) 0) (Finset.mem_univ α)
      exact le_trans (hC α x) (le_trans (le_max_left _ _) (le_trans h1 (le_max_right _ _)))⟩
  obtain ⟨Cχ, hCχ_nn, hCχ⟩ := hgrad_bd
  -- Uniform gradient bound on χ · (f n - f0)
  let Kg : ℝ := 24 * Cχ ^ 2 * M' + 4 * (K + G0)
  have hKg_nn : 0 ≤ Kg := by positivity
  -- Step 3: Pick c > 0 so (1/(2c)) * Kg < (ε / (3 * √A))² / 2
  let δ : ℝ := (ε / 3) ^ 2 / A
  have hδ_pos : 0 < δ := by positivity
  let c : ℝ := Kg / δ + 1
  have hc_pos : 0 < c := by positivity
  have hc_term : 1 / (2 * c) * Kg < δ / 2 := by
    have h1 : Kg / δ < c := by dsimp only [c]; linarith
    have h2 : Kg < c * δ := (div_lt_iff₀ hδ_pos).mp h1
    rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * c) (by norm_num : (0 : ℝ) < 2)]
    linarith
  -- Step 4: Strong L² convergence on B_{2R}
  have hL2_2R := h1_strong_L2_ball hf hf0 u v hu hv hwf hM hK hb_f hb_g (2 * R)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hL2_2R) (δ / c) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hdiff_2R : ∫ x in Metric.closedBall (0 : E3) (2 * R), ‖f n x - f0 x‖ ^ 2 < δ / c := by
    have := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at this
  have hdiff_int : Integrable (fun x => ‖f n x - f0 x‖ ^ 2 / ‖x‖) := by
    have h := (coulomb_grad_bound (isH1_sub (hf n) hf0) (0 : E3)).1
    simpa [sub_zero] using h
  have hn_int : Integrable (fun x => ‖f n x‖ ^ 2 / ‖x‖) := by
    have h := (coulomb_grad_bound (hf n) (0 : E3)).1
    simpa [sub_zero] using h
  have h0_int : Integrable (fun x => ‖f0 x‖ ^ 2 / ‖x‖) := by
    have h := (coulomb_grad_bound hf0 (0 : E3)).1
    simpa [sub_zero] using h
  -- Bound ∫_{B_R} ‖f n - f0‖² / ‖x‖ < δ
  have hdiff_coul : ∫ x in Metric.closedBall (0 : E3) R, ‖f n x - f0 x‖ ^ 2 / ‖x‖ < δ := by
    let df := fun x => f n x - f0 x
    let dg := fun α x => g n α x - g0 α x
    have hdf : IsH1 df dg := isH1_sub (hf n) hf0
    have hχdf := isH1_mul_bump χ hdf
    have hcb := (coulomb_grad_bound_param hχdf (0 : E3) (c := c) hc_pos).2
    simp_rw [sub_zero] at hcb
    have hball_le : ∫ x in Metric.closedBall (0 : E3) R, ‖df x‖ ^ 2 / ‖x‖ ≤
        ∫ x, ‖(χ x : ℂ) * df x‖ ^ 2 / ‖x‖ := by
      have h1 : ∀ x ∈ Metric.closedBall (0 : E3) R, ‖df x‖ ^ 2 / ‖x‖ = ‖(χ x : ℂ) * df x‖ ^ 2 / ‖x‖ := by
        intro x hx; rw [χ.one_of_mem_closedBall hx]; simp
      rw [setIntegral_congr_fun measurableSet_closedBall h1]
      exact setIntegral_le_integral (by simpa [sub_zero] using (coulomb_grad_bound hχdf (0 : E3)).1)
        (Eventually.of_forall fun x => div_nonneg (sq_nonneg _) (norm_nonneg _))
    have hL2_χdf : ∫ x, ‖(χ x : ℂ) * df x‖ ^ 2 ≤ ∫ x in Metric.closedBall (0 : E3) (2 * R), ‖df x‖ ^ 2 := by
      have h1 : ∀ x : E3, ‖(χ x : ℂ) * df x‖ ^ 2 ≤ (Metric.closedBall (0 : E3) (2 * R)).indicator (fun x => ‖df x‖ ^ 2) x := fun x => by
        by_cases hx : x ∈ Metric.closedBall (0 : E3) (2 * R)
        · rw [Set.indicator_of_mem hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg χ.nonneg, mul_pow]
          have hsq1 : (χ x : ℝ) ^ 2 ≤ 1 := by
            have h0 : (0 : ℝ) ≤ χ x := χ.nonneg
            have h1' : (χ x : ℝ) ≤ 1 := χ.le_one
            nlinarith
          exact mul_le_of_le_one_left (sq_nonneg _) hsq1
        · rw [Set.indicator_of_notMem hx]
          have h0 : χ x = 0 := χ.zero_of_le_dist (by
            rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
            rw [dist_zero_right]; exact hx.le)
          simp [h0]
      rw [← integral_indicator measurableSet_closedBall]
      exact integral_mono (memLp_two_integrable_norm_sq hχdf.1)
        ((memLp_two_integrable_norm_sq hdf.1).integrableOn.integrable_indicator measurableSet_closedBall) h1
    have hgrad_χdf : ∑ α : Fin 3, ∫ x, ‖((fderiv ℝ χ x (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) * df x + (χ x : ℂ) * dg α x‖ ^ 2 ≤ Kg := by
      have hpt : ∀ α x,
          ‖((fderiv ℝ χ x (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) * df x + (χ x : ℂ) * dg α x‖ ^ 2 ≤
          2 * Cχ ^ 2 * ‖df x‖ ^ 2 + 2 * ‖dg α x‖ ^ 2 := fun α x => by
        have htri : ‖((fderiv ℝ χ x (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) * df x + (χ x : ℂ) * dg α x‖ ≤
            Cχ * ‖df x‖ + ‖dg α x‖ := by
          have h1 : ‖((fderiv ℝ χ x (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) * df x‖ ≤ Cχ * ‖df x‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hCχ α x) (norm_nonneg _)
          have h2 : ‖(χ x : ℂ) * dg α x‖ ≤ ‖dg α x‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg χ.nonneg]
            exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
          linarith [norm_add_le (((fderiv ℝ χ x (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) * df x) ((χ x : ℂ) * dg α x)]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (Cχ * ‖df x‖ - ‖dg α x‖)]
      have hdf_sq : ∫ x, ‖df x‖ ^ 2 ≤ 4 * M' := by
        have h1 : ∀ x, ‖df x‖ ^ 2 ≤ 2 * ‖f n x‖ ^ 2 + 2 * ‖f0 x‖ ^ 2 := fun x => by
          have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f n x) (f0 x)) 2
          nlinarith [sq_nonneg (‖f n x‖ - ‖f0 x‖)]
        have h := integral_mono (memLp_two_integrable_norm_sq hdf.1)
          (((memLp_two_integrable_norm_sq (hf n).1).const_mul 2).add ((memLp_two_integrable_norm_sq hf0.1).const_mul 2)) h1
        change ∫ x, ‖df x‖ ^ 2 ≤ ∫ x, (2 * ‖f n x‖ ^ 2 + 2 * ‖f0 x‖ ^ 2) at h
        rw [integral_add ((memLp_two_integrable_norm_sq (hf n).1).const_mul 2) ((memLp_two_integrable_norm_sq hf0.1).const_mul 2),
            integral_const_mul, integral_const_mul] at h
        linarith [hb_f n, le_max_left M (∫ x, ‖f0 x‖ ^ 2), le_max_right M (∫ x, ‖f0 x‖ ^ 2)]
      have hdg_sq : ∑ α : Fin 3, ∫ x, ‖dg α x‖ ^ 2 ≤ 2 * (K + G0) := by
        have hα : ∀ α : Fin 3, ∫ x, ‖dg α x‖ ^ 2 ≤ (2 * ∫ x, ‖g n α x‖ ^ 2) + (2 * ∫ x, ‖g0 α x‖ ^ 2) := fun α => by
          have h1 : ∀ x, ‖dg α x‖ ^ 2 ≤ 2 * ‖g n α x‖ ^ 2 + 2 * ‖g0 α x‖ ^ 2 := fun x => by
            have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (g n α x) (g0 α x)) 2
            nlinarith [sq_nonneg (‖g n α x‖ - ‖g0 α x‖)]
          have h := integral_mono (memLp_two_integrable_norm_sq (hdf.2.1 α))
            (((memLp_two_integrable_norm_sq ((hf n).2.1 α)).const_mul 2).add ((memLp_two_integrable_norm_sq (hf0.2.1 α)).const_mul 2)) h1
          change ∫ x, ‖dg α x‖ ^ 2 ≤ ∫ x, (2 * ‖g n α x‖ ^ 2 + 2 * ‖g0 α x‖ ^ 2) at h
          rw [integral_add ((memLp_two_integrable_norm_sq ((hf n).2.1 α)).const_mul 2) ((memLp_two_integrable_norm_sq (hf0.2.1 α)).const_mul 2),
              integral_const_mul, integral_const_mul] at h
          exact h
        calc ∑ α : Fin 3, ∫ x, ‖dg α x‖ ^ 2
            ≤ ∑ α : Fin 3, ((2 * ∫ x, ‖g n α x‖ ^ 2) + (2 * ∫ x, ‖g0 α x‖ ^ 2)) := Finset.sum_le_sum fun α _ => hα α
          _ = 2 * (∑ α, ∫ x, ‖g n α x‖ ^ 2) + 2 * G0 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ 2 * (K + G0) := by linarith [hb_g n]
      calc ∑ α : Fin 3, ∫ x, ‖((fderiv ℝ χ x (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) * df x + (χ x : ℂ) * dg α x‖ ^ 2
          ≤ ∑ α : Fin 3, ((2 * Cχ ^ 2 * ∫ x, ‖df x‖ ^ 2) + (2 * ∫ x, ‖dg α x‖ ^ 2)) := by
            refine Finset.sum_le_sum fun α _ => ?_
            have h := integral_mono (memLp_two_integrable_norm_sq (hχdf.2.1 α))
              (((memLp_two_integrable_norm_sq hdf.1).const_mul (2 * Cχ ^ 2)).add
                ((memLp_two_integrable_norm_sq (hdf.2.1 α)).const_mul 2)) (hpt α)
            change ∫ x, ‖((fderiv ℝ χ x (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) * df x + (χ x : ℂ) * dg α x‖ ^ 2 ≤
              ∫ x, (2 * Cχ ^ 2 * ‖df x‖ ^ 2 + 2 * ‖dg α x‖ ^ 2) at h
            rw [integral_add ((memLp_two_integrable_norm_sq hdf.1).const_mul (2 * Cχ ^ 2))
                  ((memLp_two_integrable_norm_sq (hdf.2.1 α)).const_mul 2),
                integral_const_mul, integral_const_mul] at h
            exact h
        _ = 6 * Cχ ^ 2 * (∫ x, ‖df x‖ ^ 2) + 2 * (∑ α, ∫ x, ‖dg α x‖ ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
            ring
        _ ≤ 6 * Cχ ^ 2 * (4 * M') + 2 * (2 * (K + G0)) := by
            have h1 := mul_le_mul_of_nonneg_left hdf_sq (by positivity : (0 : ℝ) ≤ 6 * Cχ ^ 2)
            linarith [h1, hdg_sq]
        _ = 24 * Cχ ^ 2 * M' + 4 * (K + G0) := by ring
        _ ≤ Kg := by dsimp only [Kg]; nlinarith [sq_nonneg Cχ, hM'_nn]
    have h1 := mul_le_mul_of_nonneg_left (hL2_χdf.trans hdiff_2R.le) (by positivity : 0 ≤ c / 2)
    have h2 := mul_le_mul_of_nonneg_left hgrad_χdf (by positivity : 0 ≤ 1 / (2 * c))
    have hc_eq : c / 2 * (δ / c) = δ / 2 := by field_simp [hc_pos.ne']
    linarith
  -- Bound |∫_{B_R} (‖f n‖² - ‖f0‖²) / ‖x‖| < ε / 3 via AM-GM
  have hball_diff : |∫ x in Metric.closedBall (0 : E3) R, (‖f n x‖ ^ 2 / ‖x‖ - ‖f0 x‖ ^ 2 / ‖x‖)| < ε / 3 := by
    let t : ℝ := Real.sqrt (δ / A)
    have ht_pos : 0 < t := by positivity
    have hpt_amgm : ∀ x : E3, |‖f n x‖ ^ 2 / ‖x‖ - ‖f0 x‖ ^ 2 / ‖x‖| ≤
        (1 / (2 * t)) * (‖f n x - f0 x‖ ^ 2 / ‖x‖) + t * (‖f n x‖ ^ 2 / ‖x‖ + ‖f0 x‖ ^ 2 / ‖x‖) := by
      intro x
      by_cases hx0 : ‖x‖ = 0
      · simp [hx0]
      · have hxp : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
        have h1 : |‖f n x‖ ^ 2 - ‖f0 x‖ ^ 2| ≤ ‖f n x - f0 x‖ * (‖f n x‖ + ‖f0 x‖) := by
          have : ‖f n x‖ ^ 2 - ‖f0 x‖ ^ 2 = (‖f n x‖ - ‖f0 x‖) * (‖f n x‖ + ‖f0 x‖) := by ring
          rw [this, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
        have h2 : ‖f n x - f0 x‖ * (‖f n x‖ + ‖f0 x‖) ≤
            (1 / (2 * t)) * ‖f n x - f0 x‖ ^ 2 + (t / 2) * (‖f n x‖ + ‖f0 x‖) ^ 2 := by
          let a : ℝ := ‖f n x - f0 x‖
          let b : ℝ := ‖f n x‖ + ‖f0 x‖
          change a * b ≤ (1 / (2 * t)) * a ^ 2 + (t / 2) * b ^ 2
          have hsq : 0 ≤ (a - t * b) ^ 2 := sq_nonneg _
          have h1 : 2 * t * (a * b) ≤ a ^ 2 + t ^ 2 * b ^ 2 := by
            calc 2 * t * (a * b) = (a ^ 2 + t ^ 2 * b ^ 2) - (a - t * b) ^ 2 := by ring
              _ ≤ a ^ 2 + t ^ 2 * b ^ 2 := sub_le_self _ hsq
          have h2 := div_le_div_of_nonneg_right h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht_pos.le)
          have hL : 2 * t * (a * b) / (2 * t) = a * b := by field_simp [ht_pos.ne']
          have hR : (a ^ 2 + t ^ 2 * b ^ 2) / (2 * t) = (1 / (2 * t)) * a ^ 2 + (t / 2) * b ^ 2 := by
            field_simp [ht_pos.ne']
          linarith only [h2, hL, hR]
        have h3 : (‖f n x‖ + ‖f0 x‖) ^ 2 ≤ 2 * (‖f n x‖ ^ 2 + ‖f0 x‖ ^ 2) := by
          calc (‖f n x‖ + ‖f0 x‖) ^ 2 = 2 * (‖f n x‖ ^ 2 + ‖f0 x‖ ^ 2) - (‖f n x‖ - ‖f0 x‖) ^ 2 := by ring
            _ ≤ 2 * (‖f n x‖ ^ 2 + ‖f0 x‖ ^ 2) := sub_le_self _ (sq_nonneg _)
        have hlhs : |‖f n x‖ ^ 2 / ‖x‖ - ‖f0 x‖ ^ 2 / ‖x‖| = |‖f n x‖ ^ 2 - ‖f0 x‖ ^ 2| / ‖x‖ := by
          rw [← sub_div, abs_div, abs_of_pos hxp]
        rw [hlhs]
        have hnum : |‖f n x‖ ^ 2 - ‖f0 x‖ ^ 2| ≤
            (1 / (2 * t)) * ‖f n x - f0 x‖ ^ 2 + t * (‖f n x‖ ^ 2 + ‖f0 x‖ ^ 2) := by
          have ht3 := mul_le_mul_of_nonneg_left h3 (div_nonneg ht_pos.le (by norm_num : (0 : ℝ) ≤ 2))
          calc |‖f n x‖ ^ 2 - ‖f0 x‖ ^ 2|
              ≤ ‖f n x - f0 x‖ * (‖f n x‖ + ‖f0 x‖) := h1
            _ ≤ (1 / (2 * t)) * ‖f n x - f0 x‖ ^ 2 + (t / 2) * (‖f n x‖ + ‖f0 x‖) ^ 2 := h2
            _ ≤ (1 / (2 * t)) * ‖f n x - f0 x‖ ^ 2 + (t / 2) * (2 * (‖f n x‖ ^ 2 + ‖f0 x‖ ^ 2)) :=
                add_le_add le_rfl ht3
            _ = (1 / (2 * t)) * ‖f n x - f0 x‖ ^ 2 + t * (‖f n x‖ ^ 2 + ‖f0 x‖ ^ 2) := by ring
        calc |‖f n x‖ ^ 2 - ‖f0 x‖ ^ 2| / ‖x‖
            ≤ ((1 / (2 * t)) * ‖f n x - f0 x‖ ^ 2 + t * (‖f n x‖ ^ 2 + ‖f0 x‖ ^ 2)) / ‖x‖ :=
              div_le_div_of_nonneg_right hnum hxp.le
          _ = (1 / (2 * t)) * (‖f n x - f0 x‖ ^ 2 / ‖x‖) + t * (‖f n x‖ ^ 2 / ‖x‖ + ‖f0 x‖ ^ 2 / ‖x‖) := by
              ring
    have hsum_le : ∫ x in Metric.closedBall (0 : E3) R, (‖f n x‖ ^ 2 / ‖x‖ + ‖f0 x‖ ^ 2 / ‖x‖) ≤ A / 2 := by
      have h1 : (∫ x in Metric.closedBall (0 : E3) R, (‖f n x‖ ^ 2 / ‖x‖ + ‖f0 x‖ ^ 2 / ‖x‖)) ≤
          ∫ x, (‖f n x‖ ^ 2 / ‖x‖ + ‖f0 x‖ ^ 2 / ‖x‖) :=
        setIntegral_le_integral (s := Metric.closedBall (0 : E3) R) (hn_int.add h0_int)
          (Eventually.of_forall fun x => add_nonneg (div_nonneg (sq_nonneg _) (norm_nonneg _)) (div_nonneg (sq_nonneg _) (norm_nonneg _)))
      have hadd := integral_add hn_int h0_int
      dsimp only [A]; linarith only [hcb_f n, hcb_0, h1, hadd, hK, hG0_nn]
    have hbound : |∫ x in Metric.closedBall (0 : E3) R, (‖f n x‖ ^ 2 / ‖x‖ - ‖f0 x‖ ^ 2 / ‖x‖)| ≤
        (1 / (2 * t)) * (∫ x in Metric.closedBall (0 : E3) R, ‖f n x - f0 x‖ ^ 2 / ‖x‖) +
        t * (∫ x in Metric.closedBall (0 : E3) R, (‖f n x‖ ^ 2 / ‖x‖ + ‖f0 x‖ ^ 2 / ‖x‖)) := by
      have hi1 : IntegrableOn (fun x => (1 / (2 * t)) * (‖f n x - f0 x‖ ^ 2 / ‖x‖))
          (Metric.closedBall (0 : E3) R) volume :=
        (hdiff_int.const_mul (1 / (2 * t))).integrableOn (s := Metric.closedBall (0 : E3) R)
      have hi2 : IntegrableOn (fun x => t * (‖f n x‖ ^ 2 / ‖x‖ + ‖f0 x‖ ^ 2 / ‖x‖))
          (Metric.closedBall (0 : E3) R) volume :=
        ((hn_int.add h0_int).const_mul t).integrableOn (s := Metric.closedBall (0 : E3) R)
      have hi12 : IntegrableOn
          (fun x => (1 / (2 * t)) * (‖f n x - f0 x‖ ^ 2 / ‖x‖) + t * (‖f n x‖ ^ 2 / ‖x‖ + ‖f0 x‖ ^ 2 / ‖x‖))
          (Metric.closedBall (0 : E3) R) volume := hi1.add hi2
      calc |∫ x in Metric.closedBall (0 : E3) R, (‖f n x‖ ^ 2 / ‖x‖ - ‖f0 x‖ ^ 2 / ‖x‖)|
          ≤ ∫ x in Metric.closedBall (0 : E3) R, |‖f n x‖ ^ 2 / ‖x‖ - ‖f0 x‖ ^ 2 / ‖x‖| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x in Metric.closedBall (0 : E3) R,
              ((1 / (2 * t)) * (‖f n x - f0 x‖ ^ 2 / ‖x‖) + t * (‖f n x‖ ^ 2 / ‖x‖ + ‖f0 x‖ ^ 2 / ‖x‖)) :=
            integral_mono (hn_int.sub h0_int).integrableOn.abs hi12 hpt_amgm
        _ = _ := by
            rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
    have hval : (1 / (2 * t)) * δ + t * (A / 2) = ε / 3 := by
      have ht_sq : t ^ 2 = δ / A := Real.sq_sqrt (by positivity)
      have h1 : (1 / (2 * t)) * δ + t * (A / 2) = Real.sqrt (δ * A) := by
        have hsq1 : ((1 / (2 * t)) * δ + t * (A / 2)) ^ 2 = δ * A := by
          have hhalf : (1 / (2 * t)) * δ = t * (A / 2) := by
            have := ht_sq; field_simp [ht_pos.ne', hA_pos.ne'] at this ⊢; linarith
          rw [hhalf]
          calc (t * (A / 2) + t * (A / 2)) ^ 2 = t ^ 2 * A ^ 2 := by ring
            _ = (δ / A) * A ^ 2 := by rw [ht_sq]
            _ = δ * A := by field_simp [hA_pos.ne']
        have hnn : 0 ≤ (1 / (2 * t)) * δ + t * (A / 2) := by positivity
        rw [← Real.sqrt_sq hnn, hsq1]
      have hsqA : (ε / 3) ^ 2 / A * A = (ε / 3) ^ 2 := div_mul_cancel₀ _ hA_pos.ne'
      rw [h1]; dsimp only [δ]; rw [hsqA, Real.sqrt_sq (by positivity)]
    have hlt1 := mul_lt_mul_of_pos_left hdiff_coul (by positivity : 0 < 1 / (2 * t))
    have hle2 := mul_le_mul_of_nonneg_left hsum_le ht_pos.le
    linarith
  -- Tail bound on B_Rᶜ
  have htail : ∀ (hfun : E3 → ℂ) (hh : MemLp hfun 2) (hcb : Integrable (fun x => ‖hfun x‖ ^ 2 / ‖x‖)),
      ∫ x, ‖hfun x‖ ^ 2 ≤ M' →
      0 ≤ ∫ x in (Metric.closedBall (0 : E3) R)ᶜ, ‖hfun x‖ ^ 2 / ‖x‖ ∧
      ∫ x in (Metric.closedBall (0 : E3) R)ᶜ, ‖hfun x‖ ^ 2 / ‖x‖ ≤ M' / R := fun hfun hh hcb hMle => by
    refine ⟨setIntegral_nonneg measurableSet_closedBall.compl fun _ _ => div_nonneg (sq_nonneg _) (norm_nonneg _), ?_⟩
    have h1 : ∫ x in (Metric.closedBall (0 : E3) R)ᶜ, ‖hfun x‖ ^ 2 / ‖x‖ ≤
        ∫ x in (Metric.closedBall (0 : E3) R)ᶜ, ‖hfun x‖ ^ 2 / R := by
      refine setIntegral_mono_on hcb.integrableOn ((memLp_two_integrable_norm_sq hh).div_const R).integrableOn
        measurableSet_closedBall.compl fun x hx => ?_
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact div_le_div_of_nonneg_left (sq_nonneg _) hR_pos hx.le
    have h2 : ∫ x in (Metric.closedBall (0 : E3) R)ᶜ, ‖hfun x‖ ^ 2 / R ≤ ∫ x, ‖hfun x‖ ^ 2 / R :=
      setIntegral_le_integral ((memLp_two_integrable_norm_sq hh).div_const R)
        (Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) hR_pos.le)
    rw [integral_div] at h1
    rw [integral_div, integral_div] at h2
    exact h1.trans (h2.trans (div_le_div_of_nonneg_right hMle hR_pos.le))
  have htn := htail (f n) (hf n).1 hn_int (le_trans (hb_f n) (le_max_left _ _))
  have ht0 := htail f0 hf0.1 h0_int (le_max_right _ _)
  have hsplit_n : ∫ x, ‖f n x‖ ^ 2 / ‖x‖ =
      (∫ x in Metric.closedBall (0 : E3) R, ‖f n x‖ ^ 2 / ‖x‖) +
      ∫ x in (Metric.closedBall (0 : E3) R)ᶜ, ‖f n x‖ ^ 2 / ‖x‖ :=
    (integral_add_compl measurableSet_closedBall hn_int).symm
  have hsplit_0 : ∫ x, ‖f0 x‖ ^ 2 / ‖x‖ =
      (∫ x in Metric.closedBall (0 : E3) R, ‖f0 x‖ ^ 2 / ‖x‖) +
      ∫ x in (Metric.closedBall (0 : E3) R)ᶜ, ‖f0 x‖ ^ 2 / ‖x‖ :=
    (integral_add_compl measurableSet_closedBall h0_int).symm
  rw [Real.dist_eq, hsplit_n, hsplit_0]
  rw [show (∫ x in Metric.closedBall (0 : E3) R, ‖f n x‖ ^ 2 / ‖x‖) +
      (∫ x in (Metric.closedBall (0 : E3) R)ᶜ, ‖f n x‖ ^ 2 / ‖x‖) -
      ((∫ x in Metric.closedBall (0 : E3) R, ‖f0 x‖ ^ 2 / ‖x‖) +
      (∫ x in (Metric.closedBall (0 : E3) R)ᶜ, ‖f0 x‖ ^ 2 / ‖x‖)) =
      (∫ x in Metric.closedBall (0 : E3) R, (‖f n x‖ ^ 2 / ‖x‖ - ‖f0 x‖ ^ 2 / ‖x‖)) +
      ((∫ x in (Metric.closedBall (0 : E3) R)ᶜ, ‖f n x‖ ^ 2 / ‖x‖) -
      (∫ x in (Metric.closedBall (0 : E3) R)ᶜ, ‖f0 x‖ ^ 2 / ‖x‖)) by
        rw [integral_sub hn_int.integrableOn h0_int.integrableOn]; ring]
  have habs_add := abs_add_le
    (∫ x in Metric.closedBall (0 : E3) R, (‖f n x‖ ^ 2 / ‖x‖ - ‖f0 x‖ ^ 2 / ‖x‖))
    ((∫ x in (Metric.closedBall (0 : E3) R)ᶜ, ‖f n x‖ ^ 2 / ‖x‖) -
     (∫ x in (Metric.closedBall (0 : E3) R)ᶜ, ‖f0 x‖ ^ 2 / ‖x‖))
  have habs_tail : |(∫ x in (Metric.closedBall (0 : E3) R)ᶜ, ‖f n x‖ ^ 2 / ‖x‖) -
      (∫ x in (Metric.closedBall (0 : E3) R)ᶜ, ‖f0 x‖ ^ 2 / ‖x‖)| ≤ 2 * M' / R := by
    have h2MR : 2 * M' / R = M' / R + M' / R := by ring
    rw [abs_le]; constructor <;> linarith [htn.1, htn.2, ht0.1, ht0.2, h2MR]
  linarith

-- Extract a single subsequence converging a.e. on all of ℝ³ from L² convergence on every ball
lemma exists_ae_subseq_from_L2_balls {N : ℕ}
    {φ : ℕ → Fin N → E3 → Fin 2 → ℂ} {φ0 : Fin N → E3 → Fin 2 → ℂ}
    (hφ : ∀ n i σ, MemLp (fun x => φ n i x σ) 2)
    (hφ0 : ∀ i σ, MemLp (fun x => φ0 i x σ) 2)
    (hconv : ∀ (R : ℝ) i σ,
      Tendsto (fun n => ∫ x in Metric.closedBall (0 : E3) R, ‖φ n i x σ - φ0 i x σ‖ ^ 2) atTop (nhds 0)) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ i σ, ∀ᵐ x : E3, Tendsto (fun k => φ (τ k) i x σ) atTop (nhds (φ0 i x σ)) := by
  have hsum_conv : ∀ R : ℝ,
      Tendsto (fun n => ∫ x in Metric.closedBall (0 : E3) R, ∑ i, ∑ σ, ‖φ n i x σ - φ0 i x σ‖ ^ 2)
        atTop (nhds 0) := fun R => by
    have h0 : (0 : ℝ) = ∑ _i : Fin N, ∑ _σ : Fin 2, (0 : ℝ) := by simp
    rw [h0]
    have ht := tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun σ _ => hconv R i σ
    refine ht.congr fun n => ?_
    have hi : ∀ i : Fin N,
        ∑ σ : Fin 2, ∫ x in Metric.closedBall (0 : E3) R, ‖φ n i x σ - φ0 i x σ‖ ^ 2 =
        ∫ x in Metric.closedBall (0 : E3) R, ∑ σ : Fin 2, ‖φ n i x σ - φ0 i x σ‖ ^ 2 := fun i =>
      (integral_sum_univ_real (fun σ x => ‖φ n i x σ - φ0 i x σ‖ ^ 2) fun σ =>
        (memLp_two_integrable_norm_sq ((hφ n i σ).sub (hφ0 i σ))).integrableOn).symm
    simp_rw [hi]
    exact (integral_sum_univ_real (fun i x => ∑ σ, ‖φ n i x σ - φ0 i x σ‖ ^ 2) fun i =>
      integrable_sum_univ_real (fun σ x => ‖φ n i x σ - φ0 i x σ‖ ^ 2) fun σ =>
        (memLp_two_integrable_norm_sq ((hφ n i σ).sub (hφ0 i σ))).integrableOn).symm
  -- Choose strictly increasing τ k so ∫_{B_{k+1}} ∑ ‖φ (τ k) - φ0‖² ≤ (1/2)^k
  have hpick : ∀ (k m : ℕ), ∃ n : ℕ, m < n ∧
      ∫ x in Metric.closedBall (0 : E3) ((k : ℝ) + 1), ∑ i, ∑ σ, ‖φ n i x σ - φ0 i x σ‖ ^ 2 ≤ (1 / 2 : ℝ) ^ k := by
    intro k m
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (hsum_conv ((k : ℝ) + 1))) ((1 / 2 : ℝ) ^ k) (by positivity)
    refine ⟨max K (m + 1), by omega, ?_⟩
    have := hK (max K (m + 1)) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
    exact this.le
  let τ : ℕ → ℕ := Nat.rec (Classical.choose (hpick 0 0)) fun k prev =>
    Classical.choose (hpick (k + 1) prev)
  have hτ_mono : StrictMono τ := strictMono_nat_of_lt_succ fun k =>
    (Classical.choose_spec (hpick (k + 1) (τ k))).1
  have hτ_bd : ∀ k : ℕ,
      ∫ x in Metric.closedBall (0 : E3) ((k : ℝ) + 1), ∑ i, ∑ σ, ‖φ (τ k) i x σ - φ0 i x σ‖ ^ 2 ≤
      (1 / 2 : ℝ) ^ k := fun k => by
    cases k with
    | zero => exact (Classical.choose_spec (hpick 0 0)).2
    | succ k => exact (Classical.choose_spec (hpick (k + 1) (τ k))).2
  refine ⟨τ, hτ_mono, fun i σ => ?_⟩
  -- For each m : ℕ, on B_{m+1}, ∑_{k ≥ m} ∫_{B_{m+1}} ‖φ (τ k) i x σ - φ0 i x σ‖² < ∞
  have hae_ball : ∀ m : ℕ, ∀ᵐ x : E3, x ∈ Metric.closedBall (0 : E3) ((m : ℝ) + 1) →
      Tendsto (fun k => φ (τ k) i x σ) atTop (nhds (φ0 i x σ)) := fun m => by
    let μ := (volume : Measure E3).restrict (Metric.closedBall (0 : E3) ((m : ℝ) + 1))
    have hm_k : ∀ k : ℕ, AEMeasurable (fun x : E3 => ENNReal.ofReal (‖φ (τ (m + k)) i x σ - φ0 i x σ‖ ^ 2)) μ := fun k => by
      have hsub := (((hφ (τ (m + k)) i σ).sub (hφ0 i σ)).aestronglyMeasurable).restrict (s := Metric.closedBall (0 : E3) ((m : ℝ) + 1))
      exact (hsub.norm.pow 2).aemeasurable.ennreal_ofReal
    have hlint_fin : ∫⁻ x, (∑' k : ℕ, ENNReal.ofReal (‖φ (τ (m + k)) i x σ - φ0 i x σ‖ ^ 2)) ∂μ ≠ ⊤ := by
      rw [lintegral_tsum hm_k]
      have hterm : ∀ k : ℕ,
          ∫⁻ x, ENNReal.ofReal (‖φ (τ (m + k)) i x σ - φ0 i x σ‖ ^ 2) ∂μ ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + k)) := fun k => by
        have hsub : Metric.closedBall (0 : E3) ((m : ℝ) + 1) ⊆
            Metric.closedBall (0 : E3) (((m + k : ℕ) : ℝ) + 1) :=
          Metric.closedBall_subset_closedBall (by push_cast; linarith)
        have hi : IntegrableOn (fun x => ‖φ (τ (m + k)) i x σ - φ0 i x σ‖ ^ 2)
            (Metric.closedBall (0 : E3) (((m + k : ℕ) : ℝ) + 1)) volume :=
          (memLp_two_integrable_norm_sq ((hφ (τ (m + k)) i σ).sub (hφ0 i σ))).integrableOn
        change ∫⁻ x in Metric.closedBall (0 : E3) ((m : ℝ) + 1), ENNReal.ofReal (‖φ (τ (m + k)) i x σ - φ0 i x σ‖ ^ 2) ≤ _
        rw [← ofReal_integral_eq_lintegral_ofReal (hi.mono_set hsub) (Eventually.of_forall fun _ => sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ∫ x in Metric.closedBall (0 : E3) ((m : ℝ) + 1), ‖φ (τ (m + k)) i x σ - φ0 i x σ‖ ^ 2 ≤
            ∫ x in Metric.closedBall (0 : E3) (((m + k : ℕ) : ℝ) + 1), ‖φ (τ (m + k)) i x σ - φ0 i x σ‖ ^ 2 :=
          setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE
        have h2 : ∫ x in Metric.closedBall (0 : E3) (((m + k : ℕ) : ℝ) + 1), ‖φ (τ (m + k)) i x σ - φ0 i x σ‖ ^ 2 ≤
            ∫ x in Metric.closedBall (0 : E3) (((m + k : ℕ) : ℝ) + 1), ∑ i', ∑ σ', ‖φ (τ (m + k)) i' x σ' - φ0 i' x σ'‖ ^ 2 := by
          refine setIntegral_mono hi
            (integrable_sum_univ_real _ fun i' => integrable_sum_univ_real _ fun σ' =>
              (memLp_two_integrable_norm_sq ((hφ (τ (m + k)) i' σ').sub (hφ0 i' σ'))).integrableOn)
            fun x => ?_
          exact le_trans
            (Finset.single_le_sum (f := fun σ' : Fin 2 => ‖φ (τ (m + k)) i x σ' - φ0 i x σ'‖ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ σ))
            (Finset.single_le_sum (f := fun i' : Fin N => ∑ σ' : Fin 2, ‖φ (τ (m + k)) i' x σ' - φ0 i' x σ'‖ ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
        exact h1.trans (h2.trans (hτ_bd (m + k)))
      have hsum_le : ∑' k : ℕ, ∫⁻ x, ENNReal.ofReal (‖φ (τ (m + k)) i x σ - φ0 i x σ‖ ^ 2) ∂μ ≤
          ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + k)) := ENNReal.tsum_le_tsum hterm
      have hgeom : ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + k)) < ⊤ := by
        have hsum : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (m + k)) :=
          (summable_geometric_two.comp_injective (add_right_injective m))
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
        exact ENNReal.ofReal_lt_top
      exact (lt_of_le_of_lt hsum_le hgeom).ne
    have hfin_ae' : ∀ᵐ x ∂μ, (∑' k : ℕ, ENNReal.ofReal (‖φ (τ (m + k)) i x σ - φ0 i x σ‖ ^ 2)) < ⊤ :=
      ae_lt_top' (AEMeasurable.tsum hm_k) hlint_fin
    rw [ae_restrict_iff' measurableSet_closedBall] at hfin_ae'
    filter_upwards [hfin_ae'] with x hx hmem
    have hlt := hx hmem
    have hsumm : Summable (fun k : ℕ => ‖φ (τ (m + k)) i x σ - φ0 i x σ‖ ^ 2) := by
      have h1 := ENNReal.summable_toReal hlt.ne
      exact h1.congr fun k => ENNReal.toReal_ofReal (sq_nonneg _)
    have ht0 : Tendsto (fun k : ℕ => ‖φ (τ (m + k)) i x σ - φ0 i x σ‖ ^ 2) atTop (nhds 0) :=
      hsumm.tendsto_atTop_zero
    have ht_norm : Tendsto (fun k : ℕ => ‖φ (τ (m + k)) i x σ - φ0 i x σ‖) atTop (nhds 0) := by
      have h1 := (Real.continuous_sqrt.tendsto 0).comp ht0
      have h2 : (fun k : ℕ => Real.sqrt (‖φ (τ (m + k)) i x σ - φ0 i x σ‖ ^ 2)) =
          fun k => ‖φ (τ (m + k)) i x σ - φ0 i x σ‖ := funext fun k => Real.sqrt_sq (norm_nonneg _)
      simpa [Function.comp_def, h2] using h1
    have ht_sub : Tendsto (fun k : ℕ => φ (τ (m + k)) i x σ) atTop (nhds (φ0 i x σ)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr ht_norm
    exact (tendsto_add_atTop_iff_nat m).mp (by simpa [Nat.add_comm] using ht_sub)
  filter_upwards [ae_all_iff.mpr hae_ball] with x hx
  obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
  exact hx m (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)

-- Pair energy weak lower semicontinuity via Fatou's lemma
lemma pair_energy_weak_lsc {N : ℕ} {L : ℝ}
    {φ : ℕ → Fin N → E3 → Fin 2 → ℂ} {φ0 : Fin N → E3 → Fin 2 → ℂ}
    (hpair_int : ∀ n, Integrable (fun p : E3 × E3 =>
      (density (φ n) p.1 * density (φ n) p.2 - ∑ σ, ∑ τ, ‖densityMatrix (φ n) p.1 σ p.2 τ‖ ^ 2) / dist p.1 p.2)
      (volume.prod volume))
    (hpair0_int : Integrable (fun p : E3 × E3 =>
      (density φ0 p.1 * density φ0 p.2 - ∑ σ, ∑ τ, ‖densityMatrix φ0 p.1 σ p.2 τ‖ ^ 2) / dist p.1 p.2)
      (volume.prod volume))
    (hae : ∀ i σ, ∀ᵐ x : E3, Tendsto (fun k => φ k i x σ) atTop (nhds (φ0 i x σ)))
    (hlim : Tendsto (fun k => ∫ x, ∫ y,
      (density (φ k) x * density (φ k) y - ∑ σ, ∑ τ, ‖densityMatrix (φ k) x σ y τ‖ ^ 2) / dist x y)
      atTop (nhds L)) :
    ∫ x, ∫ y, (density φ0 x * density φ0 y - ∑ σ, ∑ τ, ‖densityMatrix φ0 x σ y τ‖ ^ 2) / dist x y ≤ L := by
  let F : ℕ → E3 × E3 → ℝ := fun k p =>
    (density (φ k) p.1 * density (φ k) p.2 - ∑ σ, ∑ τ, ‖densityMatrix (φ k) p.1 σ p.2 τ‖ ^ 2) / dist p.1 p.2
  let F0 : E3 × E3 → ℝ := fun p =>
    (density φ0 p.1 * density φ0 p.2 - ∑ σ, ∑ τ, ‖densityMatrix φ0 p.1 σ p.2 τ‖ ^ 2) / dist p.1 p.2
  have hae_pair : ∀ᵐ p : E3 × E3 ∂(volume.prod volume),
      Tendsto (fun k => ENNReal.ofReal (F k p)) atTop (nhds (ENNReal.ofReal (F0 p))) := by
    have h1 : ∀ᵐ x : E3, ∀ i σ, Tendsto (fun k => φ k i x σ) atTop (nhds (φ0 i x σ)) :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun σ => hae i σ
    have hfst : ∀ᵐ p : E3 × E3 ∂(volume.prod volume), ∀ i σ, Tendsto (fun k => φ k i p.1 σ) atTop (nhds (φ0 i p.1 σ)) :=
      Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h1
    have hsnd : ∀ᵐ p : E3 × E3 ∂(volume.prod volume), ∀ i σ, Tendsto (fun k => φ k i p.2 σ) atTop (nhds (φ0 i p.2 σ)) :=
      Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h1
    filter_upwards [hfst, hsnd] with p hp1 hp2
    have hρ1 : Tendsto (fun k => density (φ k) p.1) atTop (nhds (density φ0 p.1)) :=
      tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum Finset.univ fun σ _ => ((hp1 i σ).norm.pow 2)
    have hρ2 : Tendsto (fun k => density (φ k) p.2) atTop (nhds (density φ0 p.2)) :=
      tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum Finset.univ fun σ _ => ((hp2 i σ).norm.pow 2)
    have hγ : ∀ σ τ, Tendsto (fun k => ‖densityMatrix (φ k) p.1 σ p.2 τ‖ ^ 2) atTop
        (nhds (‖densityMatrix φ0 p.1 σ p.2 τ‖ ^ 2)) := fun σ τ =>
      ((tendsto_finsetSum Finset.univ fun i _ =>
        (hp1 i σ).mul ((Complex.continuous_conj.tendsto _).comp (hp2 i τ))).norm.pow 2)
    have hF : Tendsto (fun k => F k p) atTop (nhds (F0 p)) :=
      ((hρ1.mul hρ2).sub (tendsto_finsetSum Finset.univ fun σ _ =>
        tendsto_finsetSum Finset.univ fun τ _ => hγ σ τ)).div_const (dist p.1 p.2)
    exact (ENNReal.continuous_ofReal.tendsto _).comp hF
  have hfatou : ∫⁻ p : E3 × E3, ENNReal.ofReal (F0 p) ∂(volume.prod volume) ≤
      Filter.liminf (fun k => ∫⁻ p : E3 × E3, ENNReal.ofReal (F k p) ∂(volume.prod volume)) atTop := by
    have hliminf_eq : (fun p : E3 × E3 => ENNReal.ofReal (F0 p)) =ᵐ[volume.prod volume]
        fun p => Filter.liminf (fun k => ENNReal.ofReal (F k p)) atTop := by
      filter_upwards [hae_pair] with p hp
      exact hp.liminf_eq.symm
    rw [lintegral_congr_ae hliminf_eq]
    exact lintegral_liminf_le' fun k => (hpair_int k).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hlint0 : ∫⁻ p : E3 × E3, ENNReal.ofReal (F0 p) ∂(volume.prod volume) =
      ENNReal.ofReal (∫ x, ∫ y, F0 (x, y)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hpair0_int (Eventually.of_forall fun p => hf_pair_integrand_nonneg φ0 p.1 p.2),
        integral_prod _ hpair0_int]
  have hlint_k : ∀ k, ∫⁻ p : E3 × E3, ENNReal.ofReal (F k p) ∂(volume.prod volume) =
      ENNReal.ofReal (∫ x, ∫ y, F k (x, y)) := fun k => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hpair_int k) (Eventually.of_forall fun p => hf_pair_integrand_nonneg (φ k) p.1 p.2),
        integral_prod _ (hpair_int k)]
  simp_rw [hlint_k] at hfatou
  rw [hlint0] at hfatou
  have hlim_enn : Tendsto (fun k => ENNReal.ofReal (∫ x, ∫ y, F k (x, y))) atTop (nhds (ENNReal.ofReal L)) :=
    (ENNReal.continuous_ofReal.tendsto L).comp hlim
  rw [hlim_enn.liminf_eq] at hfatou
  have hL_nn : 0 ≤ L := ge_of_tendsto' hlim fun k => hf_pair_energy_nonneg (φ k)
  exact (ENNReal.ofReal_le_ofReal_iff hL_nn).mp hfatou

-- Gram matrix G_{ij} = ∑_σ ∫ conj(φ0 i x σ) * φ0 j x σ satisfies 0 ≤ G ≤ I_N
lemma gram_le_one_of_weak_limit {N : ℕ}
    {φ : ℕ → Fin N → E3 → Fin 2 → ℂ} {φ0 : Fin N → E3 → Fin 2 → ℂ}
    (u : Fin N → Fin 2 → ℕ → L2E3) (v : Fin N → Fin 2 → L2E3)
    (hu : ∀ i σ n, (u i σ n : E3 → ℂ) =ᵐ[volume] fun x => φ n i x σ)
    (hv : ∀ i σ, (v i σ : E3 → ℂ) =ᵐ[volume] fun x => φ0 i x σ)
    (horth : ∀ n i j, (∑ σ, ∫ x, starRingEnd ℂ (φ n i x σ) * φ n j x σ) = if i = j then 1 else 0)
    (hwf : ∀ i σ (w : L2E3), Tendsto (fun n => @inner ℂ L2E3 _ w (u i σ n)) atTop
      (nhds (@inner ℂ L2E3 _ w (v i σ))))
    (c : Fin N → ℂ) :
    (∑ i, ∑ j, starRingEnd ℂ (c i) * c j *
      ∑ σ, ∫ x, starRingEnd ℂ (φ0 i x σ) * φ0 j x σ).re ≤ ∑ i, ‖c i‖ ^ 2 := by
  -- Direct expansion of ∑_σ ‖∑_i c_i v_i σ‖² ≤ ∑_i ‖c_i‖² via nonnegativity of ∑_σ ‖∑_i c_i (u - v)‖²
  have hsum_quad : ∀ (w : Fin N → Fin 2 → L2E3) (ψ : Fin N → E3 → Fin 2 → ℂ),
      (∀ i σ, (w i σ : E3 → ℂ) =ᵐ[volume] fun x => ψ i x σ) →
      ((∑ σ : Fin 2, ‖∑ i : Fin N, c i • w i σ‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Fin N, ∑ j : Fin N, starRingEnd ℂ (c i) * c j *
        ∑ σ : Fin 2, ∫ x, starRingEnd ℂ (ψ i x σ) * ψ j x σ := fun w ψ hw => by
    have h1 : ((∑ σ : Fin 2, ‖∑ i : Fin N, c i • w i σ‖ ^ 2 : ℝ) : ℂ) =
        ∑ σ : Fin 2, @inner ℂ L2E3 _ (∑ i : Fin N, c i • w i σ) (∑ j : Fin N, c j • w j σ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hself := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ i : Fin N, c i • w i σ)
      exact_mod_cast hself.symm
    rw [h1]
    have h2 : ∀ σ : Fin 2,
        @inner ℂ L2E3 _ (∑ i : Fin N, c i • w i σ) (∑ j : Fin N, c j • w j σ) =
        ∑ i : Fin N, ∑ j : Fin N, starRingEnd ℂ (c i) * c j *
          ∫ x, starRingEnd ℂ (ψ i x σ) * ψ j x σ := fun σ => by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_left, inner_smul_right, L2.inner_def]
      have hint : ∫ x, @inner ℂ ℂ _ (w i σ x) (w j σ x) = ∫ x, starRingEnd ℂ (ψ i x σ) * ψ j x σ := by
        refine integral_congr_ae ?_
        filter_upwards [hw i σ, hw j σ] with x hix hjx
        rw [hix, hjx, RCLike.inner_apply]; simp [mul_comm]
      rw [hint]; ring
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  have hnorm_sum_n : ∀ n, ∑ σ : Fin 2, ‖∑ i : Fin N, c i • u i σ n‖ ^ 2 = ∑ i : Fin N, ‖c i‖ ^ 2 := fun n => by
    have h1 := hsum_quad (fun i σ => u i σ n) (φ n) (fun i σ => hu i σ n)
    simp_rw [horth n] at h1
    have h3 : (∑ i : Fin N, ∑ j : Fin N, starRingEnd ℂ (c i) * c j * (if i = j then (1 : ℂ) else 0)) =
        ((∑ i : Fin N, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun i _ => by simp [← norm_sq_ofReal_eq_conj_mul]
    rw [h3] at h1; exact_mod_cast h1
  have hnorm_sum_0 : (∑ i : Fin N, ∑ j : Fin N, starRingEnd ℂ (c i) * c j *
      ∑ σ : Fin 2, ∫ x, starRingEnd ℂ (φ0 i x σ) * φ0 j x σ).re =
      ∑ σ : Fin 2, ‖∑ i : Fin N, c i • v i σ‖ ^ 2 := by
    rw [← hsum_quad v φ0 hv, Complex.ofReal_re]
  rw [hnorm_sum_0]
  -- 0 ≤ ∑_σ ‖u_σ(n) - v_σ‖² = ∑_σ ‖u_σ(n)‖² - 2 Re ∑_σ ⟨v_σ, u_σ(n)⟩ + ∑_σ ‖v_σ‖²
  have hdiff_nn : ∀ n, 0 ≤ (∑ i : Fin N, ‖c i‖ ^ 2) -
      2 * (∑ σ : Fin 2, (@inner ℂ L2E3 _ (∑ i, c i • v i σ) (∑ i, c i • u i σ n)).re) +
      ∑ σ : Fin 2, ‖∑ i : Fin N, c i • v i σ‖ ^ 2 := fun n => by
    rw [← hnorm_sum_n n]
    have hexp : ∀ σ : Fin 2, ‖(∑ i : Fin N, c i • u i σ n) - (∑ i : Fin N, c i • v i σ)‖ ^ 2 =
        ‖∑ i : Fin N, c i • u i σ n‖ ^ 2 -
        2 * (@inner ℂ L2E3 _ (∑ i, c i • v i σ) (∑ i, c i • u i σ n)).re +
        ‖∑ i : Fin N, c i • v i σ‖ ^ 2 := fun σ => by
      have hsq := norm_sub_sq (𝕜 := ℂ) (∑ i : Fin N, c i • u i σ n) (∑ i : Fin N, c i • v i σ)
      have hre1 : RCLike.re (@inner ℂ L2E3 _ (∑ i, c i • u i σ n) (∑ i, c i • v i σ)) =
          (@inner ℂ L2E3 _ (∑ i, c i • u i σ n) (∑ i, c i • v i σ)).re := rfl
      have hre2 : (@inner ℂ L2E3 _ (∑ i, c i • u i σ n) (∑ i, c i • v i σ)).re =
          (@inner ℂ L2E3 _ (∑ i, c i • v i σ) (∑ i, c i • u i σ n)).re := by
        rw [← inner_conj_symm]; exact Complex.conj_re _
      rw [hre1, hre2] at hsq; linarith
    have hnn := Finset.sum_nonneg fun σ (_ : σ ∈ Finset.univ) =>
      sq_nonneg ‖(∑ i : Fin N, c i • u i σ n) - (∑ i : Fin N, c i • v i σ)‖
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hnn
    exact hnn
  have hre_tend : Tendsto (fun n => ∑ σ : Fin 2, (@inner ℂ L2E3 _ (∑ i, c i • v i σ) (∑ i, c i • u i σ n)).re)
      atTop (nhds (∑ σ : Fin 2, ‖∑ i : Fin N, c i • v i σ‖ ^ 2)) := by
    refine tendsto_finsetSum Finset.univ fun σ _ => ?_
    have ht : Tendsto (fun n => @inner ℂ L2E3 _ (∑ i, c i • v i σ) (∑ i, c i • u i σ n))
        atTop (nhds (@inner ℂ L2E3 _ (∑ i, c i • v i σ) (∑ i, c i • v i σ))) := by
      simp_rw [inner_sum, inner_smul_right]
      exact tendsto_finsetSum Finset.univ fun i _ => (hwf i σ _).const_mul (c i)
    have hre := (Complex.continuous_re.tendsto _).comp ht
    have hself : (@inner ℂ L2E3 _ (∑ i, c i • v i σ) (∑ i, c i • v i σ)).re =
        ‖∑ i : Fin N, c i • v i σ‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
    rwa [hself] at hre
  have hlim_diff : Tendsto (fun n => (∑ i : Fin N, ‖c i‖ ^ 2) -
      2 * (∑ σ : Fin 2, (@inner ℂ L2E3 _ (∑ i, c i • v i σ) (∑ i, c i • u i σ n)).re) +
      ∑ σ : Fin 2, ‖∑ i : Fin N, c i • v i σ‖ ^ 2)
      atTop (nhds ((∑ i : Fin N, ‖c i‖ ^ 2) - ∑ σ : Fin 2, ‖∑ i : Fin N, c i • v i σ‖ ^ 2)) := by
    have h1 := ((tendsto_const_nhds (x := ∑ i : Fin N, ‖c i‖ ^ 2)).sub (hre_tend.const_mul 2)).add_const
      (∑ σ : Fin 2, ‖∑ i : Fin N, c i • v i σ‖ ^ 2)
    have hlim_eq : (∑ i : Fin N, ‖c i‖ ^ 2) - 2 * (∑ σ : Fin 2, ‖∑ i : Fin N, c i • v i σ‖ ^ 2) +
        ∑ σ : Fin 2, ‖∑ i : Fin N, c i • v i σ‖ ^ 2 =
        (∑ i : Fin N, ‖c i‖ ^ 2) - ∑ σ : Fin 2, ‖∑ i : Fin N, c i • v i σ‖ ^ 2 := by ring
    rwa [hlim_eq] at h1
  have hge := ge_of_tendsto' hlim_diff hdiff_nn
  linarith


-- =========================================================================
-- Section 6: Gram Matrix Diagonalization and Lieb's Variational Principle
-- Drop-in module for `OMA.Proof_hartree_fock_binds_a_negative_atomic_ion_R1_H1`
-- =========================================================================

lemma sum_mul_conj_unitary {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (v w : Fin N → ℂ) :
    (∑ a : Fin N, (∑ i : Fin N, (U : Matrix (Fin N) (Fin N) ℂ) i a * v i) *
      starRingEnd ℂ (∑ j : Fin N, (U : Matrix (Fin N) (Fin N) ℂ) j a * w j)) =
    ∑ i : Fin N, v i * starRingEnd ℂ (w i) := by
  have hUU : (U : Matrix (Fin N) (Fin N) ℂ) * star (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Unitary.coe_mul_star_self U
  have h1 : ∀ a : Fin N,
      (∑ i : Fin N, (U : Matrix (Fin N) (Fin N) ℂ) i a * v i) *
        starRingEnd ℂ (∑ j : Fin N, (U : Matrix (Fin N) (Fin N) ℂ) j a * w j) =
      ∑ i : Fin N, ∑ j : Fin N,
        ((U : Matrix (Fin N) (Fin N) ℂ) i a * star (U : Matrix (Fin N) (Fin N) ℂ) a j) *
          (v i * starRingEnd ℂ (w j)) := by
    intro a
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    change ((U : Matrix (Fin N) (Fin N) ℂ) i a * v i) *
        (starRingEnd ℂ ((U : Matrix (Fin N) (Fin N) ℂ) j a) * starRingEnd ℂ (w j)) =
      ((U : Matrix (Fin N) (Fin N) ℂ) i a * starRingEnd ℂ ((U : Matrix (Fin N) (Fin N) ℂ) j a)) *
        (v i * starRingEnd ℂ (w j))
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have h2 : ∀ j : Fin N,
      (∑ a : Fin N,
        ((U : Matrix (Fin N) (Fin N) ℂ) i a * star (U : Matrix (Fin N) (Fin N) ℂ) a j) *
          (v i * starRingEnd ℂ (w j))) =
      ((1 : Matrix (Fin N) (Fin N) ℂ) i j) * (v i * starRingEnd ℂ (w j)) := by
    intro j
    rw [← Finset.sum_mul]
    congr 1
    have hij := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) hUU
    simpa [Matrix.mul_apply] using hij
  simp_rw [h2]
  simp [Matrix.one_apply]

lemma sum_norm_sq_unitary {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (v : Fin N → ℂ) :
    (∑ a : Fin N, ‖∑ i : Fin N, (U : Matrix (Fin N) (Fin N) ℂ) i a * v i‖ ^ 2) =
    ∑ i : Fin N, ‖v i‖ ^ 2 := by
  have h := congrArg Complex.re (sum_mul_conj_unitary U v v)
  simp only [Complex.re_sum] at h
  have hterm : ∀ z : ℂ, (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := by
    intro z
    rw [mul_comm, ← norm_sq_ofReal_eq_conj_mul, Complex.ofReal_re]
  simp_rw [hterm] at h
  exact h

lemma gramMatrix_isHermitian {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ}
    (hH1 : ∀ i σ, IsH1 (fun x => φ i x σ) (g i σ)) :
    (Matrix.of fun i j : Fin N =>
      ∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (φ i x σ) * φ j x σ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, Complex.star_def]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hint := memLp_two_integrable_conj_mul (hH1 j σ).1 (hH1 i σ).1
  change Complex.conjCLE (∫ x : E3, starRingEnd ℂ (φ j x σ) * φ i x σ) =
    ∫ x : E3, starRingEnd ℂ (φ i x σ) * φ j x σ
  rw [← Complex.conjCLE.integral_comp_comm (fun x : E3 => starRingEnd ℂ (φ j x σ) * φ i x σ)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change starRingEnd ℂ (starRingEnd ℂ (φ j x σ) * φ i x σ) = starRingEnd ℂ (φ i x σ) * φ j x σ
  rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

lemma gramMatrix_quadForm {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ}
    (hH1 : ∀ i σ, IsH1 (fun x => φ i x σ) (g i σ)) (c : Fin N → ℂ) :
    (∑ i : Fin N, ∑ j : Fin N,
      starRingEnd ℂ (c i) * (∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (φ i x σ) * φ j x σ) * c j) =
    ((∑ σ : Fin 2, ∫ x : E3, ‖∑ i : Fin N, c i * φ i x σ‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ∀ i j : Fin N,
      starRingEnd ℂ (c i) * (∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (φ i x σ) * φ j x σ) * c j =
      ∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (c i * φ i x σ) * (c j * φ j x σ) := by
    intro i j
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [map_mul]; ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hswap : (∑ j : Fin N, ∑ i : Fin N, ∑ σ : Fin 2,
      ∫ x : E3, starRingEnd ℂ (c i * φ i x σ) * (c j * φ j x σ)) =
      ∑ σ : Fin 2, ∑ i : Fin N, ∑ j : Fin N,
        ∫ x : E3, starRingEnd ℂ (c i * φ i x σ) * (c j * φ j x σ) := by
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hswap, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hint : ∀ i j : Fin N, Integrable (fun x : E3 => starRingEnd ℂ (c i * φ i x σ) * (c j * φ j x σ)) :=
    fun i j => memLp_two_integrable_conj_mul ((hH1 i σ).1.const_mul (c i)) ((hH1 j σ).1.const_mul (c j))
  have hsum_int : (∑ i : Fin N, ∑ j : Fin N,
      ∫ x : E3, starRingEnd ℂ (c i * φ i x σ) * (c j * φ j x σ)) =
      ∫ x : E3, ∑ i : Fin N, ∑ j : Fin N, starRingEnd ℂ (c i * φ i x σ) * (c j * φ j x σ) := by
    have hinner : ∀ i : Fin N,
        ∑ j : Fin N, ∫ x : E3, starRingEnd ℂ (c i * φ i x σ) * (c j * φ j x σ) =
        ∫ x : E3, ∑ j : Fin N, starRingEnd ℂ (c i * φ i x σ) * (c j * φ j x σ) := fun i =>
      (integral_sum_univ_complex (fun j x => starRingEnd ℂ (c i * φ i x σ) * (c j * φ j x σ)) fun j => hint i j).symm
    simp_rw [hinner]
    exact (integral_sum_univ_complex (fun i x => ∑ j : Fin N, starRingEnd ℂ (c i * φ i x σ) * (c j * φ j x σ))
      fun i => integrable_sum_univ_complex (fun j x => starRingEnd ℂ (c i * φ i x σ) * (c j * φ j x σ)) fun j => hint i j).symm
  rw [hsum_int, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [norm_sq_ofReal_eq_conj_mul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

lemma hfEnergy_unitary_invariant {N : ℕ} (Z : ℝ) (U : Matrix.unitaryGroup (Fin N) ℂ)
    {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ}
    (hH1 : ∀ i σ, IsH1 (fun x => φ i x σ) (g i σ)) :
    let ψ : Fin N → E3 → Fin 2 → ℂ :=
      fun a x σ => ∑ i : Fin N, (U : Matrix (Fin N) (Fin N) ℂ) i a * φ i x σ
    let h : Fin N → Fin 2 → Fin 3 → E3 → ℂ :=
      fun a σ α x => ∑ i : Fin N, (U : Matrix (Fin N) (Fin N) ℂ) i a * g i σ α x
    hfEnergy Z ψ h = hfEnergy Z φ g := by
  intro ψ h
  have hH1_ψ : ∀ a σ, IsH1 (fun x => ψ a x σ) (h a σ) := fun a σ =>
    isH1_sum Finset.univ (fun i x => (U : Matrix (Fin N) (Fin N) ℂ) i a * φ i x σ)
      (fun i α x => (U : Matrix (Fin N) (Fin N) ℂ) i a * g i σ α x)
      (fun i _ => isH1_const_mul (hH1 i σ) ((U : Matrix (Fin N) (Fin N) ℂ) i a))
  have hdm : ∀ x y σ τ, densityMatrix ψ x σ y τ = densityMatrix φ x σ y τ := fun x y σ τ =>
    sum_mul_conj_unitary U (fun i => φ i x σ) (fun j => φ j y τ)
  have hdens : ∀ x, density ψ x = density φ x := by
    intro x
    unfold density
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact sum_norm_sq_unitary U (fun i => φ i x σ)
  have h1body :
      (∑ a : Fin N, ∑ σ : Fin 2, ∫ x : E3, ((∑ α : Fin 3, ‖h a σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖ψ a x σ‖ ^ 2)) =
      ∑ i : Fin N, ∑ σ : Fin 2, ∫ x : E3, ((∑ α : Fin 3, ‖g i σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖φ i x σ‖ ^ 2) := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← integral_sum_univ_real (fun a x => (∑ α : Fin 3, ‖h a σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖ψ a x σ‖ ^ 2)
          fun a => hf_one_body_integrable (Z := Z) (hH1_ψ a σ),
      ← integral_sum_univ_real (fun i x => (∑ α : Fin 3, ‖g i σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖φ i x σ‖ ^ 2)
          fun i => hf_one_body_integrable (Z := Z) (hH1 i σ)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    have hkin : (∑ a : Fin N, ∑ α : Fin 3, ‖h a σ α x‖ ^ 2) =
        ∑ i : Fin N, ∑ α : Fin 3, ‖g i σ α x‖ ^ 2 := by
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => sum_norm_sq_unitary U (fun i => g i σ α x)
    have hnuc : (∑ a : Fin N, ‖ψ a x σ‖ ^ 2) = ∑ i : Fin N, ‖φ i x σ‖ ^ 2 :=
      sum_norm_sq_unitary U (fun i => φ i x σ)
    rw [hkin, hnuc]
  unfold hfEnergy
  simp_rw [h1body, hdens, hdm]

-- Multiaffine vertex theorem on [0, 1]^m when diagonal quadratic terms vanish
lemma multiaffine_vertex {m : ℕ} (T : Fin m → ℝ) (J : Fin m → Fin m → ℝ)
    (hJdiag : ∀ i : Fin m, J i i = 0)
    (w : Fin m → ℝ) (hw : ∀ i : Fin m, 0 ≤ w i ∧ w i ≤ 1) :
    ∃ w' : Fin m → ℝ,
      (∀ i : Fin m, w' i = 0 ∨ w' i = 1) ∧
      (∑ i : Fin m, w' i * T i + (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, w' i * w' j * J i j) ≤
      (∑ i : Fin m, w i * T i + (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, w i * w j * J i j) := by
  let F : (Fin m → ℝ) → ℝ := fun u =>
    ∑ i : Fin m, u i * T i + (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, u i * u j * J i j
  -- One-coordinate flip preserving [0,1]^m and not increasing F
  have hstep : ∀ (u : Fin m → ℝ) (_ : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (k : Fin m),
      ∃ t : ℝ, (t = 0 ∨ t = 1) ∧ F (Function.update u k t) ≤ F u := by
    intro u hu k
    -- Express F (update u k t) - F u as B * (t - u k)
    let B : ℝ := T k + (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase k, u j * (J k j + J j k)
    have hdiff : ∀ t : ℝ, F (Function.update u k t) - F u = B * (t - u k) := by
      intro t
      let u' := Function.update u k t
      have h1 : (∑ i : Fin m, u' i * T i) - (∑ i : Fin m, u i * T i) = (t - u k) * T k := by
        rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have hrest : ∑ i ∈ Finset.univ.erase k, (u' i * T i - u i * T i) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hik : i ≠ k := Finset.ne_of_mem_erase hi
          simp [u', Function.update_of_ne hik]
        rw [hrest, add_zero]
        simp [u']; ring
      have h2 : (∑ i : Fin m, ∑ j : Fin m, u' i * u' j * J i j) -
          (∑ i : Fin m, ∑ j : Fin m, u i * u j * J i j) =
          (t - u k) * ∑ j ∈ Finset.univ.erase k, u j * (J k j + J j k) := by
        have hsplit : ∀ v : Fin m → ℝ,
            (∑ i : Fin m, ∑ j : Fin m, v i * v j * J i j) =
            (∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, v i * v j * J i j) +
            v k * ∑ j ∈ Finset.univ.erase k, v j * (J k j + J j k) := by
          intro v
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          rw [← Finset.add_sum_erase (s := Finset.univ) (f := fun j => v k * v j * J k j) (a := k) (Finset.mem_univ k)]
          rw [hJdiag k, mul_zero, zero_add]
          have hinner : ∀ i ∈ Finset.univ.erase k,
              (∑ j : Fin m, v i * v j * J i j) =
              v i * v k * J i k + ∑ j ∈ Finset.univ.erase k, v i * v j * J i j := fun i _ =>
            (Finset.add_sum_erase (s := Finset.univ) (f := fun j => v i * v j * J i j) (a := k) (Finset.mem_univ k)).symm
          rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
          have hcomb : (∑ j ∈ Finset.univ.erase k, v k * v j * J k j) +
              (∑ i ∈ Finset.univ.erase k, v i * v k * J i k) =
              v k * ∑ j ∈ Finset.univ.erase k, v j * (J k j + J j k) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          linarith
        rw [hsplit u', hsplit u]
        have heq1 : (∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, u' i * u' j * J i j) =
            ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, u i * u j * J i j := by
          refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
          simp [u', Function.update_of_ne (Finset.ne_of_mem_erase hi),
            Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have heq2 : (∑ j ∈ Finset.univ.erase k, u' j * (J k j + J j k)) =
            ∑ j ∈ Finset.univ.erase k, u j * (J k j + J j k) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          simp [u', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [heq1, heq2]
        simp only [u', Function.update_self]
        ring
      dsimp only [F, B]
      linarith
    by_cases hB : B ≤ 0
    · refine ⟨1, Or.inr rfl, ?_⟩
      have h := hdiff 1
      have hle : B * (1 - u k) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB (by linarith [(hu k).2])
      linarith
    · push Not at hB
      refine ⟨0, Or.inl rfl, ?_⟩
      have h := hdiff 0
      have hle : B * (0 - u k) ≤ 0 := by nlinarith [(hu k).1]
      linarith
  -- Induction over the number of coordinates fixed to {0, 1}
  suffices ∀ (r : ℕ) (hr : r ≤ m),
      ∃ u : Fin m → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
        (∀ i : Fin m, i.1 < r → (u i = 0 ∨ u i = 1)) ∧ F u ≤ F w by
    obtain ⟨u, _, hbin, hle⟩ := this m le_rfl
    exact ⟨u, fun i => hbin i i.2, hle⟩
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨w, hw, fun i hi => absurd hi (Nat.not_lt_zero _), le_rfl⟩
  | succ r ih =>
    intro hr
    obtain ⟨u, hu, hbin, hle⟩ := ih (Nat.le_of_succ_le hr)
    let k : Fin m := ⟨r, hr⟩
    obtain ⟨t, ht, hstep_le⟩ := hstep u hu k
    refine ⟨Function.update u k t, ?_, ?_, hstep_le.trans hle⟩
    · intro i
      by_cases hik : i = k
      · subst hik
        simp only [Function.update_self]
        rcases ht with rfl | rfl <;> norm_num
      · simp only [Function.update_of_ne hik]
        exact hu i
    · intro i hi
      by_cases hik : i = k
      · subst hik; simp only [Function.update_self]; exact ht
      · simp only [Function.update_of_ne hik]
        have hne : i.1 ≠ r := fun h => hik (Fin.ext h)
        exact hbin i (by omega)

-- Expand hfEnergy of weighted orbitals √(w_i) u_i into a multiaffine form
lemma hfEnergy_weighted_expand {m : ℕ} (Z : ℝ)
    {u : Fin m → E3 → Fin 2 → ℂ} {du : Fin m → Fin 2 → Fin 3 → E3 → ℂ}
    (hH1 : ∀ i σ, IsH1 (fun x => u i x σ) (du i σ))
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
    let φw : Fin m → E3 → Fin 2 → ℂ := fun i x σ => ((Real.sqrt (w i) : ℝ) : ℂ) * u i x σ
    let gw : Fin m → Fin 2 → Fin 3 → E3 → ℂ := fun i σ α x => ((Real.sqrt (w i) : ℝ) : ℂ) * du i σ α x
    let T : Fin m → ℝ := fun i =>
      ∑ σ : Fin 2, ∫ x : E3, ((∑ α : Fin 3, ‖du i σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖u i x σ‖ ^ 2)
    let P : Fin m → Fin m → E3 → E3 → ℝ := fun i j x y =>
      (∑ σ : Fin 2, ‖u i x σ‖ ^ 2) * (∑ τ : Fin 2, ‖u j y τ‖ ^ 2) -
        ∑ σ : Fin 2, ∑ τ : Fin 2,
          (u i x σ * starRingEnd ℂ (u i y τ) * starRingEnd ℂ (u j x σ) * u j y τ).re
    let J : Fin m → Fin m → ℝ := fun i j => ∫ x : E3, ∫ y : E3, P i j x y / dist x y
    hfEnergy Z φw gw = ∑ i : Fin m, w i * T i + (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, w i * w j * J i j := by
  intro φw gw T P J
  have h1body :
      (∑ i : Fin m, ∑ σ : Fin 2,
        ∫ x : E3, ((∑ α : Fin 3, ‖gw i σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖φw i x σ‖ ^ 2)) =
      ∑ i : Fin m, w i * T i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [T]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hsq : ‖((Real.sqrt (w i) : ℝ) : ℂ)‖ ^ 2 = w i := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw i)]
    simp only [gw, φw, norm_mul, mul_pow, hsq, ← Finset.mul_sum]
    ring
  have hP_int : ∀ i j : Fin m, Integrable (fun p : E3 × E3 => P i j p.1 p.2 / dist p.1 p.2) (volume.prod volume) := by
    intro i j
    have hdir : Integrable (fun p : E3 × E3 =>
        ((∑ σ : Fin 2, ‖u i p.1 σ‖ ^ 2) * (∑ τ : Fin 2, ‖u j p.2 τ‖ ^ 2)) / dist p.1 p.2)
        (volume.prod volume) := by
      have heq : (fun p : E3 × E3 =>
            ((∑ σ : Fin 2, ‖u i p.1 σ‖ ^ 2) * (∑ τ : Fin 2, ‖u j p.2 τ‖ ^ 2)) / dist p.1 p.2) =
          (fun p : E3 × E3 => ∑ σ : Fin 2, ∑ τ : Fin 2,
            ‖u i p.1 σ‖ ^ 2 * ‖u j p.2 τ‖ ^ 2 / dist p.1 p.2) := by
        ext p
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum, Finset.sum_div]
      rw [heq]
      have hterm : ∀ (σ τ : Fin 2), Integrable (fun p : E3 × E3 => ‖u i p.1 σ‖ ^ 2 * ‖u j p.2 τ‖ ^ 2 / dist p.1 p.2)
          (volume.prod volume) := fun σ τ =>
        coulomb_prod_integrable_sq (u := fun x => u i x σ) (v := fun x => u j x τ) (hH1 i σ).1 (hH1 j τ)
      exact integrable_finsetSum Finset.univ fun σ _ =>
        integrable_finsetSum Finset.univ fun τ _ => hterm σ τ
    have hex : Integrable (fun p : E3 × E3 =>
        (∑ σ : Fin 2, ∑ τ : Fin 2,
          (u i p.1 σ * starRingEnd ℂ (u i p.2 τ) * starRingEnd ℂ (u j p.1 σ) * u j p.2 τ).re) /
          dist p.1 p.2) (volume.prod volume) := by
      have heq : (fun p : E3 × E3 =>
            (∑ σ : Fin 2, ∑ τ : Fin 2,
              (u i p.1 σ * starRingEnd ℂ (u i p.2 τ) * starRingEnd ℂ (u j p.1 σ) * u j p.2 τ).re) /
              dist p.1 p.2) =
          (fun p : E3 × E3 => ∑ σ : Fin 2, ∑ τ : Fin 2,
            ((u i p.1 σ * starRingEnd ℂ (u j p.1 σ) * starRingEnd ℂ (u i p.2 τ) * u j p.2 τ) /
              (dist p.1 p.2 : ℂ)).re) := by
        ext p
        simp only [Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
        have hcomm : u i p.1 σ * starRingEnd ℂ (u i p.2 τ) * starRingEnd ℂ (u j p.1 σ) * u j p.2 τ =
            u i p.1 σ * starRingEnd ℂ (u j p.1 σ) * starRingEnd ℂ (u i p.2 τ) * u j p.2 τ := by ring
        rw [hcomm, Complex.div_ofReal_re]
      rw [heq]
      have hterm : ∀ (σ τ : Fin 2), Integrable (fun p : E3 × E3 =>
          ((u i p.1 σ * starRingEnd ℂ (u j p.1 σ) * starRingEnd ℂ (u i p.2 τ) * u j p.2 τ) /
            (dist p.1 p.2 : ℂ)).re) (volume.prod volume) := fun σ τ =>
        integrable_re (coulomb_prod_integrable_four
          (u₁ := fun x => u i x σ) (u₂ := fun x => starRingEnd ℂ (u j x σ))
          (v₁ := fun x => starRingEnd ℂ (u i x τ)) (v₂ := fun x => u j x τ)
          (hH1 i σ) (isH1_conj (hH1 j σ)) (isH1_conj (hH1 i τ)) (hH1 j τ))
      exact integrable_finsetSum Finset.univ fun σ _ =>
        integrable_finsetSum Finset.univ fun τ _ => hterm σ τ
    have hsub : (fun p : E3 × E3 => P i j p.1 p.2 / dist p.1 p.2) =
        fun p : E3 × E3 =>
          ((∑ σ : Fin 2, ‖u i p.1 σ‖ ^ 2) * (∑ τ : Fin 2, ‖u j p.2 τ‖ ^ 2)) / dist p.1 p.2 -
          (∑ σ : Fin 2, ∑ τ : Fin 2,
            (u i p.1 σ * starRingEnd ℂ (u i p.2 τ) * starRingEnd ℂ (u j p.1 σ) * u j p.2 τ).re) /
            dist p.1 p.2 := by
      ext p; simp only [P, sub_div]
    rw [hsub]
    exact hdir.sub hex
  have hpt : ∀ x y : E3,
      (density φw x * density φw y - ∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix φw x σ y τ‖ ^ 2) / dist x y =
      ∑ i : Fin m, ∑ j : Fin m, w i * w j * (P i j x y / dist x y) := by
    intro x y
    have hsq : ∀ i : Fin m, ‖((Real.sqrt (w i) : ℝ) : ℂ)‖ ^ 2 = w i := fun i => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw i)]
    have hmul_sqrt : ∀ i : Fin m,
        ((Real.sqrt (w i) : ℝ) : ℂ) * ((Real.sqrt (w i) : ℝ) : ℂ) = (w i : ℂ) := fun i => by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw i)]
    have hdens_eq : ∀ z : E3, density φw z = ∑ i : Fin m, w i * (∑ σ : Fin 2, ‖u i z σ‖ ^ 2) := by
      intro z
      unfold density
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [φw, norm_mul, mul_pow, hsq i]
    have hdm_eq : ∀ σ τ : Fin 2,
        densityMatrix φw x σ y τ = ∑ i : Fin m, (w i : ℂ) * (u i x σ * starRingEnd ℂ (u i y τ)) := by
      intro σ τ
      unfold densityMatrix
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [φw, map_mul, Complex.conj_ofReal]
      have := hmul_sqrt i
      calc ((Real.sqrt (w i) : ℝ) : ℂ) * u i x σ * (((Real.sqrt (w i) : ℝ) : ℂ) * starRingEnd ℂ (u i y τ))
          = (((Real.sqrt (w i) : ℝ) : ℂ) * ((Real.sqrt (w i) : ℝ) : ℂ)) * (u i x σ * starRingEnd ℂ (u i y τ)) := by ring
        _ = (w i : ℂ) * (u i x σ * starRingEnd ℂ (u i y τ)) := by rw [this]
    have hdir_eq : density φw x * density φw y =
        ∑ i : Fin m, ∑ j : Fin m, w i * w j *
          ((∑ σ : Fin 2, ‖u i x σ‖ ^ 2) * (∑ τ : Fin 2, ‖u j y τ‖ ^ 2)) := by
      rw [hdens_eq x, hdens_eq y, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hex_eq : (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix φw x σ y τ‖ ^ 2) =
        ∑ i : Fin m, ∑ j : Fin m, w i * w j *
          (∑ σ : Fin 2, ∑ τ : Fin 2,
            (u i x σ * starRingEnd ℂ (u i y τ) * starRingEnd ℂ (u j x σ) * u j y τ).re) := by
      have hterm : ∀ σ τ : Fin 2,
          ‖densityMatrix φw x σ y τ‖ ^ 2 =
          ∑ i : Fin m, ∑ j : Fin m, w i * w j *
            (u i x σ * starRingEnd ℂ (u i y τ) * starRingEnd ℂ (u j x σ) * u j y τ).re := by
        intro σ τ
        have hc : ((‖densityMatrix φw x σ y τ‖ ^ 2 : ℝ) : ℂ) =
            densityMatrix φw x σ y τ * starRingEnd ℂ (densityMatrix φw x σ y τ) := by
          rw [mul_comm, norm_sq_ofReal_eq_conj_mul]
        have hre := congrArg Complex.re hc
        rw [Complex.ofReal_re] at hre
        rw [hre, hdm_eq σ τ, map_sum, Finset.sum_mul]
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
        have heq : (w i : ℂ) * (u i x σ * starRingEnd ℂ (u i y τ)) *
              ((w j : ℂ) * (starRingEnd ℂ (u j x σ) * u j y τ)) =
            ((w i * w j : ℝ) : ℂ) *
              (u i x σ * starRingEnd ℂ (u i y τ) * starRingEnd ℂ (u j x σ) * u j y τ) := by
          push_cast; ring
        rw [heq, Complex.re_ofReal_mul]
      simp_rw [hterm]
      -- Swap (σ, τ) inside (i, j)
      have hswap1 : ∀ σ : Fin 2,
          (∑ τ : Fin 2, ∑ i : Fin m, ∑ j : Fin m, w i * w j *
            (u i x σ * starRingEnd ℂ (u i y τ) * starRingEnd ℂ (u j x σ) * u j y τ).re) =
          ∑ i : Fin m, ∑ j : Fin m, ∑ τ : Fin 2, w i * w j *
            (u i x σ * starRingEnd ℂ (u i y τ) * starRingEnd ℂ (u j x σ) * u j y τ).re := by
        intro σ
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      simp_rw [hswap1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
    rw [hdir_eq, hex_eq, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [P]; ring
  have h2body :
      (∫ x : E3, ∫ y : E3,
        (density φw x * density φw y - ∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix φw x σ y τ‖ ^ 2) / dist x y) =
      ∑ i : Fin m, ∑ j : Fin m, w i * w j * J i j := by
    have hinner_int : ∀ i : Fin m, Integrable (fun p : E3 × E3 => ∑ j : Fin m, w i * w j * (P i j p.1 p.2 / dist p.1 p.2))
        (volume.prod volume) := fun i =>
      integrable_finsetSum Finset.univ fun j _ => (hP_int i j).const_mul (w i * w j)
    have hprod_sum : Integrable (fun p : E3 × E3 => ∑ i : Fin m, ∑ j : Fin m, w i * w j * (P i j p.1 p.2 / dist p.1 p.2))
        (volume.prod volume) :=
      integrable_finsetSum Finset.univ fun i _ => hinner_int i
    have hlhs_eq : (∫ x : E3, ∫ y : E3,
          (density φw x * density φw y - ∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix φw x σ y τ‖ ^ 2) / dist x y) =
        ∫ p : E3 × E3, ∑ i : Fin m, ∑ j : Fin m, w i * w j * (P i j p.1 p.2 / dist p.1 p.2) := by
      rw [show (∫ p : E3 × E3, ∑ i : Fin m, ∑ j : Fin m, w i * w j * (P i j p.1 p.2 / dist p.1 p.2)) =
          ∫ x : E3, ∫ y : E3, ∑ i : Fin m, ∑ j : Fin m, w i * w j * (P i j x y / dist x y) from
        integral_prod _ hprod_sum]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      refine integral_congr_ae (Eventually.of_forall fun y => hpt x y)
    rw [hlhs_eq,
      show (∫ p : E3 × E3, ∑ i : Fin m, ∑ j : Fin m, w i * w j * (P i j p.1 p.2 / dist p.1 p.2)) =
          ∑ i : Fin m, ∫ p : E3 × E3, ∑ j : Fin m, w i * w j * (P i j p.1 p.2 / dist p.1 p.2) from
        integral_finsetSum Finset.univ fun i _ => hinner_int i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (∫ p : E3 × E3, ∑ j : Fin m, w i * w j * (P i j p.1 p.2 / dist p.1 p.2)) =
          ∑ j : Fin m, ∫ p : E3 × E3, w i * w j * (P i j p.1 p.2 / dist p.1 p.2) from
        integral_finsetSum Finset.univ fun j _ => (hP_int i j).const_mul (w i * w j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul,
      show (∫ p : E3 × E3, P i j p.1 p.2 / dist p.1 p.2) =
          ∫ x : E3, ∫ y : E3, P i j x y / dist x y from
        integral_prod _ (hP_int i j)]
  unfold hfEnergy
  rw [h1body, h2body]

-- Main Lieb (1981) Variational Principle: from a relaxed family with 0 ≤ G ≤ I_N,
-- produce an admissible k-orbital family (k ≤ N) with no higher energy.
theorem lieb_variational_principle {N : ℕ} (Z : ℝ)
    {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ}
    (hH1 : ∀ i σ, IsH1 (fun x => φ i x σ) (g i σ))
    (hGram_le : ∀ c : Fin N → ℂ,
      (∑ σ : Fin 2, ∫ x : E3, ‖∑ i : Fin N, c i * φ i x σ‖ ^ 2) ≤ ∑ i : Fin N, ‖c i‖ ^ 2) :
    ∃ (k : ℕ) (_ : k ≤ N) (ψ : Fin k → E3 → Fin 2 → ℂ) (h : Fin k → Fin 2 → Fin 3 → E3 → ℂ),
      IsAdmissible ψ h ∧ hfEnergy Z ψ h ≤ hfEnergy Z φ g := by
  classical
  -- Step 1: Spectral diagonalization of the Gram matrix G
  let G : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun i j => ∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (φ i x σ) * φ j x σ
  have hG : G.IsHermitian := gramMatrix_isHermitian hH1
  let U := hG.eigenvectorUnitary
  let ev : Fin N → ℝ := hG.eigenvalues
  let ψ0 : Fin N → E3 → Fin 2 → ℂ :=
    fun a x σ => ∑ i : Fin N, (U : Matrix (Fin N) (Fin N) ℂ) i a * φ i x σ
  let h0 : Fin N → Fin 2 → Fin 3 → E3 → ℂ :=
    fun a σ α x => ∑ i : Fin N, (U : Matrix (Fin N) (Fin N) ℂ) i a * g i σ α x
  have hH1_ψ0 : ∀ a σ, IsH1 (fun x => ψ0 a x σ) (h0 a σ) := fun a σ =>
    isH1_sum Finset.univ (fun i x => (U : Matrix (Fin N) (Fin N) ℂ) i a * φ i x σ)
      (fun i α x => (U : Matrix (Fin N) (Fin N) ℂ) i a * g i σ α x)
      (fun i _ => isH1_const_mul (hH1 i σ) ((U : Matrix (Fin N) (Fin N) ℂ) i a))
  have hE_ψ0 : hfEnergy Z ψ0 h0 = hfEnergy Z φ g := hfEnergy_unitary_invariant Z U hH1
  have hspec : star (U : Matrix (Fin N) (Fin N) ℂ) * G * (U : Matrix (Fin N) (Fin N) ℂ) =
      Matrix.diagonal (fun a => (ev a : ℂ)) := by
    have hs := hG.spectral_theorem
    have hUU1 : star (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
      Unitary.coe_star_mul_self U
    calc star (U : Matrix (Fin N) (Fin N) ℂ) * G * (U : Matrix (Fin N) (Fin N) ℂ)
        = star (U : Matrix (Fin N) (Fin N) ℂ) *
            ((U : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun a => (ev a : ℂ)) *
              star (U : Matrix (Fin N) (Fin N) ℂ)) * (U : Matrix (Fin N) (Fin N) ℂ) := by
          simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, U, ev] using
            congrArg (fun M => star (U : Matrix (Fin N) (Fin N) ℂ) * M * (U : Matrix (Fin N) (Fin N) ℂ)) hs
      _ = (star (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)) *
            Matrix.diagonal (fun a => (ev a : ℂ)) *
            (star (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun a => (ev a : ℂ)) := by rw [hUU1, one_mul, mul_one]
  -- Orthogonality of ψ0: ⟨ψ0 a, ψ0 b⟩ = δ_{ab} ev a
  have hgram_ψ0 : ∀ a b : Fin N,
      (∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (ψ0 a x σ) * ψ0 b x σ) =
      if a = b then (ev a : ℂ) else 0 := by
    intro a b
    have hlhs : (∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (ψ0 a x σ) * ψ0 b x σ) =
        ∑ i : Fin N, ∑ j : Fin N,
          starRingEnd ℂ ((U : Matrix (Fin N) (Fin N) ℂ) i a) * G i j *
            (U : Matrix (Fin N) (Fin N) ℂ) j b := by
      have h1 : ∀ σ : Fin 2,
          (∫ x : E3, starRingEnd ℂ (ψ0 a x σ) * ψ0 b x σ) =
          ∑ i : Fin N, ∑ j : Fin N,
            starRingEnd ℂ ((U : Matrix (Fin N) (Fin N) ℂ) i a) *
              (∫ x : E3, starRingEnd ℂ (φ i x σ) * φ j x σ) *
              (U : Matrix (Fin N) (Fin N) ℂ) j b := by
        intro σ
        have hexp : ∀ x : E3, starRingEnd ℂ (ψ0 a x σ) * ψ0 b x σ =
            ∑ i : Fin N, ∑ j : Fin N,
              starRingEnd ℂ ((U : Matrix (Fin N) (Fin N) ℂ) i a * φ i x σ) *
                ((U : Matrix (Fin N) (Fin N) ℂ) j b * φ j x σ) := by
          intro x
          simp only [ψ0, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
        simp_rw [hexp]
        have hint : ∀ i j : Fin N, Integrable (fun x : E3 =>
            starRingEnd ℂ ((U : Matrix (Fin N) (Fin N) ℂ) i a * φ i x σ) *
              ((U : Matrix (Fin N) (Fin N) ℂ) j b * φ j x σ)) := fun i j =>
          memLp_two_integrable_conj_mul ((hH1 i σ).1.const_mul _) ((hH1 j σ).1.const_mul _)
        rw [integral_sum_univ_complex (fun i x => ∑ j : Fin N, starRingEnd ℂ ((U : Matrix (Fin N) (Fin N) ℂ) i a * φ i x σ) *
              ((U : Matrix (Fin N) (Fin N) ℂ) j b * φ j x σ))
          fun i => integrable_sum_univ_complex (fun j x => starRingEnd ℂ ((U : Matrix (Fin N) (Fin N) ℂ) i a * φ i x σ) *
              ((U : Matrix (Fin N) (Fin N) ℂ) j b * φ j x σ)) fun j => hint i j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_sum_univ_complex (fun j x => starRingEnd ℂ ((U : Matrix (Fin N) (Fin N) ℂ) i a * φ i x σ) *
              ((U : Matrix (Fin N) (Fin N) ℂ) j b * φ j x σ)) fun j => hint i j]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← integral_const_mul, ← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only; rw [map_mul]; ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [G, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [hlhs]
    have hmat := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M a b) hspec
    have hmat' : (∑ i : Fin N, ∑ j : Fin N, starRingEnd ℂ ((U : Matrix (Fin N) (Fin N) ℂ) i a) *
        (G i j * (U : Matrix (Fin N) (Fin N) ℂ) j b)) = if a = b then (ev a : ℂ) else 0 := by
      have h0 : (∑ j : Fin N, ∑ i : Fin N, starRingEnd ℂ ((U : Matrix (Fin N) (Fin N) ℂ) i a) *
          (G i j * (U : Matrix (Fin N) (Fin N) ℂ) j b)) = if a = b then (ev a : ℂ) else 0 := by
        simpa [Matrix.mul_apply, Matrix.diagonal_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc] using hmat
      rwa [Finset.sum_comm] at h0
    simpa [mul_assoc] using hmat'
  -- Eigenvalue bounds 0 ≤ ev a ≤ 1 and norm² = ev a
  have hnorm_ψ0 : ∀ a : Fin N, (∑ σ : Fin 2, ∫ x : E3, ‖ψ0 a x σ‖ ^ 2) = ev a := by
    intro a
    have h := congrArg Complex.re (hgram_ψ0 a a)
    simp only [ite_true, Complex.ofReal_re, Complex.re_sum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hint := memLp_two_integrable_conj_mul (hH1_ψ0 a σ).1 (hH1_ψ0 a σ).1
    change (∫ x : E3, ‖ψ0 a x σ‖ ^ 2) = Complex.reCLM (∫ x : E3, starRingEnd ℂ (ψ0 a x σ) * ψ0 a x σ)
    rw [← Complex.reCLM.integral_comp_comm hint]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ‖ψ0 a x σ‖ ^ 2 = (starRingEnd ℂ (ψ0 a x σ) * ψ0 a x σ).re
    rw [← norm_sq_ofReal_eq_conj_mul, Complex.ofReal_re]
  have hev_bounds : ∀ a : Fin N, 0 ≤ ev a ∧ ev a ≤ 1 := by
    intro a
    constructor
    · rw [← hnorm_ψ0 a]
      exact Finset.sum_nonneg fun σ _ => integral_nonneg fun x => sq_nonneg _
    · rw [← hnorm_ψ0 a]
      have hle := hGram_le (fun i => (U : Matrix (Fin N) (Fin N) ℂ) i a)
      have hcol : (∑ i : Fin N, ‖(U : Matrix (Fin N) (Fin N) ℂ) i a‖ ^ 2) = 1 := by
        have h1 := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => (M a a).re) (Unitary.coe_star_mul_self U)
        simp only [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun i _ => ?_
        change ‖(U : Matrix (Fin N) (Fin N) ℂ) i a‖ ^ 2 =
          (starRingEnd ℂ ((U : Matrix (Fin N) (Fin N) ℂ) i a) * (U : Matrix (Fin N) (Fin N) ℂ) i a).re
        rw [← norm_sq_ofReal_eq_conj_mul, Complex.ofReal_re]
      exact hle.trans_eq hcol
  -- Step 2: Drop zero eigenvalues (their orbitals vanish a.e., so dropping only lowers energy)
  let S0 : Finset (Fin N) := Finset.univ.filter (fun a : Fin N => 0 < ev a)
  let m : ℕ := S0.card
  have hm_le : m ≤ N := (Finset.card_le_univ S0).trans_eq (Fintype.card_fin N)
  let e0 : Fin m ≃ S0 := (Fintype.equivFinOfCardEq (Fintype.card_coe S0)).symm
  have hzero_ae : ∀ a : Fin N, a ∉ S0 → ∀ σ : Fin 2, ∀ᵐ x : E3, ψ0 a x σ = 0 := by
    intro a ha σ
    have hev0 : ev a = 0 := by
      have hnot : ¬ 0 < ev a := by simpa [S0] using ha
      linarith [(hev_bounds a).1]
    have hsum0 : (∑ τ : Fin 2, ∫ x : E3, ‖ψ0 a x τ‖ ^ 2) = 0 := by rw [hnorm_ψ0 a, hev0]
    have hσ0 : ∫ x : E3, ‖ψ0 a x σ‖ ^ 2 = 0 := by
      have hle : ∫ x : E3, ‖ψ0 a x σ‖ ^ 2 ≤ ∑ τ : Fin 2, ∫ x : E3, ‖ψ0 a x τ‖ ^ 2 :=
        Finset.single_le_sum (f := fun τ : Fin 2 => ∫ x : E3, ‖ψ0 a x τ‖ ^ 2)
          (fun τ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ σ)
      have hnn : 0 ≤ ∫ x : E3, ‖ψ0 a x σ‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
      linarith
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (memLp_two_integrable_norm_sq (hH1_ψ0 a σ).1)).1 hσ0
    filter_upwards [hae] with x hx
    have hsq0 : ‖ψ0 a x σ‖ ^ 2 = 0 := hx
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
  let ψ1 : Fin m → E3 → Fin 2 → ℂ := fun j x σ => ψ0 (e0 j).1 x σ
  let h1 : Fin m → Fin 2 → Fin 3 → E3 → ℂ := fun j σ α x => h0 (e0 j).1 σ α x
  have hE_drop : hfEnergy Z ψ1 h1 ≤ hfEnergy Z ψ0 h0 := by
    have hdens_ae : ∀ᵐ x : E3, density ψ1 x = density ψ0 x := by
      have hall : ∀ᵐ x : E3, ∀ a : Fin N, a ∉ S0 → ∀ σ : Fin 2, ψ0 a x σ = 0 := by
        rw [ae_all_iff]; intro a
        by_cases ha : a ∈ S0
        · exact Eventually.of_forall fun _ h => absurd ha h
        · rw [ae_all_iff]; intro _; rw [ae_all_iff]; exact hzero_ae a ha
      filter_upwards [hall] with x hx
      unfold density
      have hsum_e0 : (∑ j : Fin m, ∑ σ : Fin 2, ‖ψ1 j x σ‖ ^ 2) =
          ∑ a ∈ S0, ∑ σ : Fin 2, ‖ψ0 a x σ‖ ^ 2 := by
        rw [← Finset.sum_attach S0]
        exact Fintype.sum_equiv e0 _ (fun a : S0 => ∑ σ : Fin 2, ‖ψ0 a.1 x σ‖ ^ 2) (fun _ => rfl)
      rw [hsum_e0]
      refine Finset.sum_subset (Finset.subset_univ S0) fun a _ ha => ?_
      refine Finset.sum_eq_zero fun σ _ => ?_
      simp [hx a ha σ]
    have hdm_ae : ∀ᵐ p : E3 × E3 ∂(volume.prod volume),
        ∀ σ τ : Fin 2, densityMatrix ψ1 p.1 σ p.2 τ = densityMatrix ψ0 p.1 σ p.2 τ := by
      have hx_ae : ∀ᵐ x : E3, ∀ a : Fin N, a ∉ S0 → ∀ σ : Fin 2, ψ0 a x σ = 0 := by
        rw [ae_all_iff]; intro a
        by_cases ha : a ∈ S0
        · exact Eventually.of_forall fun _ h => absurd ha h
        · rw [ae_all_iff]; intro _; rw [ae_all_iff]; exact hzero_ae a ha
      have hfst : ∀ᵐ p : E3 × E3 ∂(volume.prod volume),
          ∀ a : Fin N, a ∉ S0 → ∀ σ : Fin 2, ψ0 a p.1 σ = 0 :=
        Measure.quasiMeasurePreserving_fst.ae hx_ae
      filter_upwards [hfst] with p hp σ τ
      unfold densityMatrix
      have hsum_e0 : (∑ j : Fin m, ψ1 j p.1 σ * starRingEnd ℂ (ψ1 j p.2 τ)) =
          ∑ a ∈ S0, ψ0 a p.1 σ * starRingEnd ℂ (ψ0 a p.2 τ) := by
        rw [← Finset.sum_attach S0]
        exact Fintype.sum_equiv e0 _ (fun a : S0 => ψ0 a.1 p.1 σ * starRingEnd ℂ (ψ0 a.1 p.2 τ))
          (fun _ => rfl)
      rw [hsum_e0]
      refine Finset.sum_subset (Finset.subset_univ S0) fun a _ ha => ?_
      simp [hp a ha σ]
    have hpair_eq :
        (∫ x : E3, ∫ y : E3,
          (density ψ1 x * density ψ1 y - ∑ σ, ∑ τ, ‖densityMatrix ψ1 x σ y τ‖ ^ 2) / dist x y) =
        ∫ x : E3, ∫ y : E3,
          (density ψ0 x * density ψ0 y - ∑ σ, ∑ τ, ‖densityMatrix ψ0 x σ y τ‖ ^ 2) / dist x y := by
      have hint1 : Integrable (fun p : E3 × E3 =>
          (density ψ1 p.1 * density ψ1 p.2 - ∑ σ, ∑ τ, ‖densityMatrix ψ1 p.1 σ p.2 τ‖ ^ 2) / dist p.1 p.2)
          (volume.prod volume) := by
        have h1' := density_prod_integrable (fun j σ => hH1_ψ0 (e0 j).1 σ) (fun j σ => hH1_ψ0 (e0 j).1 σ)
        have h2' : Integrable (fun p : E3 × E3 => ∑ σ, ∑ τ, ‖densityMatrix ψ1 p.1 σ p.2 τ‖ ^ 2 / dist p.1 p.2) (volume.prod volume) :=
          integrable_finsetSum Finset.univ fun σ _ =>
            integrable_finsetSum Finset.univ fun τ _ =>
              densityMatrix_norm_sq_prod_integrable (fun j σ => hH1_ψ0 (e0 j).1 σ) σ τ
        exact (h1'.sub h2').congr (Eventually.of_forall fun p => by dsimp only [Pi.sub_apply, ψ1]; simp only [Finset.sum_div, sub_div])
      have hint0 : Integrable (fun p : E3 × E3 =>
          (density ψ0 p.1 * density ψ0 p.2 - ∑ σ, ∑ τ, ‖densityMatrix ψ0 p.1 σ p.2 τ‖ ^ 2) / dist p.1 p.2)
          (volume.prod volume) := by
        have h1' := density_prod_integrable hH1_ψ0 hH1_ψ0
        have h2' : Integrable (fun p : E3 × E3 => ∑ σ, ∑ τ, ‖densityMatrix ψ0 p.1 σ p.2 τ‖ ^ 2 / dist p.1 p.2) (volume.prod volume) :=
          integrable_finsetSum Finset.univ fun σ _ =>
            integrable_finsetSum Finset.univ fun τ _ =>
              densityMatrix_norm_sq_prod_integrable hH1_ψ0 σ τ
        exact (h1'.sub h2').congr (Eventually.of_forall fun p => by dsimp only [Pi.sub_apply]; simp only [Finset.sum_div, sub_div])
      rw [← integral_prod _ hint1, ← integral_prod _ hint0]
      refine integral_congr_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hdens_ae,
        Measure.quasiMeasurePreserving_snd.ae hdens_ae, hdm_ae] with p hp1 hp2 hpdm
      rw [hp1, hp2]
      congr 2
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
      rw [hpdm σ τ]
    have h1body_le :
        (∑ j : Fin m, ∑ σ : Fin 2, ∫ x : E3, ((∑ α : Fin 3, ‖h1 j σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖ψ1 j x σ‖ ^ 2)) ≤
        ∑ a : Fin N, ∑ σ : Fin 2, ∫ x : E3, ((∑ α : Fin 3, ‖h0 a σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖ψ0 a x σ‖ ^ 2) := by
      have hsum_e0 : (∑ j : Fin m, ∑ σ : Fin 2,
            ∫ x : E3, ((∑ α : Fin 3, ‖h1 j σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖ψ1 j x σ‖ ^ 2)) =
          ∑ a ∈ S0, ∑ σ : Fin 2,
            ∫ x : E3, ((∑ α : Fin 3, ‖h0 a σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖ψ0 a x σ‖ ^ 2) := by
        rw [← Finset.sum_attach S0]
        exact Fintype.sum_equiv e0 _
          (fun a : S0 => ∑ σ : Fin 2,
            ∫ x : E3, ((∑ α : Fin 3, ‖h0 a.1 σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖ψ0 a.1 x σ‖ ^ 2))
          (fun _ => rfl)
      rw [hsum_e0]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S0) fun a _ ha => ?_
      refine Finset.sum_nonneg fun σ _ => ?_
      have hnonneg : (∫ x : E3, ((∑ α : Fin 3, ‖h0 a σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖ψ0 a x σ‖ ^ 2)) =
          ∫ x : E3, (∑ α : Fin 3, ‖h0 a σ α x‖ ^ 2) / 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hzero_ae a ha σ] with x hx
        simp [hx]
      rw [hnonneg]
      exact integral_nonneg fun x => div_nonneg (Finset.sum_nonneg fun α _ => sq_nonneg _) (by norm_num)
    unfold hfEnergy
    linarith [hpair_eq, h1body_le]
  -- Step 3: Normalize ψ1 on Fin m to an orthonormal family u, with weights lam_j = ev (e0 j) ∈ (0, 1]
  let lam : Fin m → ℝ := fun j => ev (e0 j).1
  have hlam_pos : ∀ j : Fin m, 0 < lam j := fun j => (Finset.mem_filter.1 (e0 j).2).2
  have hlam_le : ∀ j : Fin m, lam j ≤ 1 := fun j => (hev_bounds (e0 j).1).2
  let u : Fin m → E3 → Fin 2 → ℂ :=
    fun j x σ => (((Real.sqrt (lam j))⁻¹ : ℝ) : ℂ) * ψ1 j x σ
  let du : Fin m → Fin 2 → Fin 3 → E3 → ℂ :=
    fun j σ α x => (((Real.sqrt (lam j))⁻¹ : ℝ) : ℂ) * h1 j σ α x
  have hu_adm : IsAdmissible u du := by
    refine ⟨fun j σ => isH1_const_mul (hH1_ψ0 (e0 j).1 σ) _, fun j l => ?_⟩
    have h1' : ∀ σ : Fin 2,
        (∫ x : E3, starRingEnd ℂ (u j x σ) * u l x σ) =
        (((Real.sqrt (lam j))⁻¹ * (Real.sqrt (lam l))⁻¹ : ℝ) : ℂ) *
          ∫ x : E3, starRingEnd ℂ (ψ1 j x σ) * ψ1 l x σ := by
      intro σ
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [u, map_mul, Complex.conj_ofReal]
      push_cast; ring
    simp_rw [h1', ← Finset.mul_sum]
    have hg := hgram_ψ0 (e0 j).1 (e0 l).1
    change (((Real.sqrt (lam j))⁻¹ * (Real.sqrt (lam l))⁻¹ : ℝ) : ℂ) *
        (∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (ψ0 (e0 j).1 x σ) * ψ0 (e0 l).1 x σ) =
      if j = l then 1 else 0
    rw [hg]
    by_cases hjl : j = l
    · subst hjl
      simp only [ite_true]
      have hpos := hlam_pos j
      have hsq : Real.sqrt (lam j) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      have hreal : (Real.sqrt (lam j))⁻¹ * (Real.sqrt (lam j))⁻¹ * lam j = 1 := by
        have hmul := Real.mul_self_sqrt hpos.le
        field_simp [hsq]
        linarith
      exact_mod_cast hreal
    · have hne : (e0 j).1 ≠ (e0 l).1 := fun h => hjl (e0.injective (Subtype.ext h))
      simp [hjl, hne]
  -- Check ψ1 = √(lam) • u and h1 = √(lam) • du
  have hψ1_eq : ψ1 = fun j x σ => ((Real.sqrt (lam j) : ℝ) : ℂ) * u j x σ := by
    ext j x σ
    have hsq : Real.sqrt (lam j) ≠ 0 := (Real.sqrt_pos.2 (hlam_pos j)).ne'
    simp only [u]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hsq, Complex.ofReal_one, one_mul]
  have hh1_eq : h1 = fun j σ α x => ((Real.sqrt (lam j) : ℝ) : ℂ) * du j σ α x := by
    ext j σ α x
    have hsq : Real.sqrt (lam j) ≠ 0 := (Real.sqrt_pos.2 (hlam_pos j)).ne'
    simp only [du]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hsq, Complex.ofReal_one, one_mul]
  -- Step 4: Apply multiaffine vertex theorem
  let T : Fin m → ℝ := fun j =>
    ∑ σ : Fin 2, ∫ x : E3, ((∑ α : Fin 3, ‖du j σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖u j x σ‖ ^ 2)
  let P : Fin m → Fin m → E3 → E3 → ℝ := fun i j x y =>
    (∑ σ : Fin 2, ‖u i x σ‖ ^ 2) * (∑ τ : Fin 2, ‖u j y τ‖ ^ 2) -
      ∑ σ : Fin 2, ∑ τ : Fin 2,
        (u i x σ * starRingEnd ℂ (u i y τ) * starRingEnd ℂ (u j x σ) * u j y τ).re
  let J : Fin m → Fin m → ℝ := fun i j => ∫ x : E3, ∫ y : E3, P i j x y / dist x y
  have hPdiag : ∀ i : Fin m, ∀ x y : E3, P i i x y = 0 := by
    intro i x y
    dsimp only [P]
    have hprod : (∑ σ : Fin 2, ‖u i x σ‖ ^ 2) * (∑ τ : Fin 2, ‖u i y τ‖ ^ 2) =
        ∑ σ : Fin 2, ∑ τ : Fin 2, ‖u i x σ‖ ^ 2 * ‖u i y τ‖ ^ 2 := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun σ _ => Finset.mul_sum _ _ _
    rw [hprod, sub_eq_zero]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    have hcomm : u i x σ * starRingEnd ℂ (u i y τ) * starRingEnd ℂ (u i x σ) * u i y τ =
        (starRingEnd ℂ (u i x σ) * u i x σ) * (starRingEnd ℂ (u i y τ) * u i y τ) := by ring
    rw [hcomm, ← norm_sq_ofReal_eq_conj_mul, ← norm_sq_ofReal_eq_conj_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hJdiag : ∀ i : Fin m, J i i = 0 := fun i => by
    simp [J, hPdiag i]
  obtain ⟨w', hw'_bin, hw'_le⟩ :=
    multiaffine_vertex T J hJdiag lam (fun j => ⟨(hlam_pos j).le, hlam_le j⟩)
  have hw'_nn : ∀ j : Fin m, 0 ≤ w' j := fun j => by
    rcases hw'_bin j with h | h <;> linarith
  have hEw_lam : hfEnergy Z ψ1 h1 =
      ∑ j : Fin m, lam j * T j + (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, lam i * lam j * J i j := by
    conv_lhs => rw [hψ1_eq, hh1_eq]
    exact hfEnergy_weighted_expand Z hu_adm.1 lam (fun j => (hlam_pos j).le)
  let φw' : Fin m → E3 → Fin 2 → ℂ := fun j x σ => ((Real.sqrt (w' j) : ℝ) : ℂ) * u j x σ
  let gw' : Fin m → Fin 2 → Fin 3 → E3 → ℂ := fun j σ α x => ((Real.sqrt (w' j) : ℝ) : ℂ) * du j σ α x
  have hEw_w' : hfEnergy Z φw' gw' =
      ∑ j : Fin m, w' j * T j + (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, w' i * w' j * J i j :=
    hfEnergy_weighted_expand Z hu_adm.1 w' hw'_nn
  -- Step 5: Restrict to S = {j | w' j = 1}
  let S : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => w' j = 1)
  let k : ℕ := S.card
  have hk_le : k ≤ N := ((Finset.card_le_univ S).trans_eq (Fintype.card_fin m)).trans hm_le
  let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let ψ : Fin k → E3 → Fin 2 → ℂ := fun i => u (e i).1
  let h : Fin k → Fin 2 → Fin 3 → E3 → ℂ := fun i => du (e i).1
  have hψ_adm : IsAdmissible ψ h := by
    refine ⟨fun i σ => hu_adm.1 (e i).1 σ, fun i j => ?_⟩
    have hij := hu_adm.2 (e i).1 (e j).1
    by_cases h1 : i = j
    · subst h1; simpa [ψ] using hij
    · have hne : (e i).1 ≠ (e j).1 := fun heq => h1 (e.injective (Subtype.ext heq))
      simpa [ψ, h1, hne] using hij
  have hE_eq : hfEnergy Z ψ h = hfEnergy Z φw' gw' := by
    have hcoeff : ∀ j : Fin m, (j ∈ S → Real.sqrt (w' j) = 1) ∧ (j ∉ S → Real.sqrt (w' j) = 0) := by
      intro j
      constructor
      · intro hj; rw [(Finset.mem_filter.1 hj).2, Real.sqrt_one]
      · intro hj
        have hne : w' j ≠ 1 := by simpa [S] using hj
        rcases hw'_bin j with h0 | h1
        · rw [h0, Real.sqrt_zero]
        · exact absurd h1 hne
    have hdens : ∀ x : E3, density ψ x = density φw' x := by
      intro x
      unfold density
      have hs : (∑ i : Fin k, ∑ σ : Fin 2, ‖ψ i x σ‖ ^ 2) =
          ∑ j ∈ S, ∑ σ : Fin 2, ‖φw' j x σ‖ ^ 2 := by
        rw [← Finset.sum_attach S]
        refine Fintype.sum_equiv e _ (fun j : S => ∑ σ : Fin 2, ‖φw' j.1 x σ‖ ^ 2) fun i => ?_
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp [ψ, φw', (hcoeff (e i).1).1 (e i).2]
      rw [hs]
      refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
      refine Finset.sum_eq_zero fun σ _ => ?_
      simp [φw', (hcoeff j).2 hj]
    have hdm : ∀ x y σ τ, densityMatrix ψ x σ y τ = densityMatrix φw' x σ y τ := by
      intro x y σ τ
      unfold densityMatrix
      have hs : (∑ i : Fin k, ψ i x σ * starRingEnd ℂ (ψ i y τ)) =
          ∑ j ∈ S, φw' j x σ * starRingEnd ℂ (φw' j y τ) := by
        rw [← Finset.sum_attach S]
        refine Fintype.sum_equiv e _ (fun j : S => φw' j.1 x σ * starRingEnd ℂ (φw' j.1 y τ)) fun i => ?_
        simp [ψ, φw', (hcoeff (e i).1).1 (e i).2]
      rw [hs]
      refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
      simp [φw', (hcoeff j).2 hj]
    have h1b :
        (∑ i : Fin k, ∑ σ : Fin 2, ∫ x : E3, ((∑ α : Fin 3, ‖h i σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖ψ i x σ‖ ^ 2)) =
        ∑ j : Fin m, ∑ σ : Fin 2, ∫ x : E3, ((∑ α : Fin 3, ‖gw' j σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖φw' j x σ‖ ^ 2) := by
      have hs : (∑ i : Fin k, ∑ σ : Fin 2,
            ∫ x : E3, ((∑ α : Fin 3, ‖h i σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖ψ i x σ‖ ^ 2)) =
          ∑ j ∈ S, ∑ σ : Fin 2,
            ∫ x : E3, ((∑ α : Fin 3, ‖gw' j σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖φw' j x σ‖ ^ 2) := by
        rw [← Finset.sum_attach S]
        refine Fintype.sum_equiv e _
          (fun j : S => ∑ σ : Fin 2,
            ∫ x : E3, ((∑ α : Fin 3, ‖gw' j.1 σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖φw' j.1 x σ‖ ^ 2))
          fun i => ?_
        refine Finset.sum_congr rfl fun σ _ => ?_
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp [ψ, h, φw', gw', (hcoeff (e i).1).1 (e i).2]
      rw [hs]
      refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
      refine Finset.sum_eq_zero fun σ _ => ?_
      simp [φw', gw', (hcoeff j).2 hj]
    unfold hfEnergy
    simp_rw [h1b, hdens, hdm]
  refine ⟨k, hk_le, ψ, h, hψ_adm, ?_⟩
  linarith [hE_eq, hEw_w', hw'_le, hEw_lam, hE_drop, hE_ψ0]

-- =========================================================================
-- Section 7: Energy Monotonicity in Particle Number (Ruling out k ≤ M)
-- Drop-in module for `OMA.Proof_hartree_fock_binds_a_negative_atomic_ion_R1_H1`
-- =========================================================================

-- Smooth compactly supported function is in H1 with its classical partial derivatives
lemma isH1_of_contDiff_hasCompactSupport {f : E3 → ℂ}
    (hf1 : ContDiff ℝ 1 f) (hf2 : HasCompactSupport f) :
    IsH1 f (fun α x => fderiv ℝ f x (EuclideanSpace.single α (1 : ℝ))) := by
  have hf_L2 : MemLp f 2 := hf1.continuous.memLp_of_hasCompactSupport hf2
  have hdf_cont : ∀ α : Fin 3, Continuous (fun x => fderiv ℝ f x (EuclideanSpace.single α (1 : ℝ))) :=
    fun α => (hf1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdf_supp : ∀ α : Fin 3, HasCompactSupport (fun x => fderiv ℝ f x (EuclideanSpace.single α (1 : ℝ))) :=
    fun α => hasCompactSupport_fderiv_apply hf2 (EuclideanSpace.single α (1 : ℝ))
  refine ⟨hf_L2, fun α => (hdf_cont α).memLp_of_hasCompactSupport (hdf_supp α), ?_⟩
  intro ψ hψ1 hψ2 α
  let F : E3 → ℂ := fun x => f x * ψ x
  let dF : E3 → ℂ := fun x =>
    fderiv ℝ f x (EuclideanSpace.single α (1 : ℝ)) * ψ x +
    f x * fderiv ℝ ψ x (EuclideanSpace.single α (1 : ℝ))
  have hF_int : Integrable F :=
    (hf1.continuous.mul hψ1.continuous).integrable_of_hasCompactSupport (hf2.mul_right)
  have hdψ_cont : Continuous (fun x => fderiv ℝ ψ x (EuclideanSpace.single α (1 : ℝ))) :=
    (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdψ_supp : HasCompactSupport (fun x => fderiv ℝ ψ x (EuclideanSpace.single α (1 : ℝ))) :=
    (hψ2.fderiv ℝ).comp_left (g := fun L : E3 →L[ℝ] ℂ => L (EuclideanSpace.single α (1 : ℝ))) (by simp)
  have hdF1_int : Integrable (fun x => fderiv ℝ f x (EuclideanSpace.single α (1 : ℝ)) * ψ x) :=
    ((hdf_cont α).mul hψ1.continuous).integrable_of_hasCompactSupport (hψ2.mul_left)
  have hdF2_int : Integrable (fun x => f x * fderiv ℝ ψ x (EuclideanSpace.single α (1 : ℝ))) :=
    (hf1.continuous.mul hdψ_cont).integrable_of_hasCompactSupport (hf2.mul_right)
  have hdF_int : Integrable dF := hdF1_int.add hdF2_int
  have hline_deriv : ∀ x : E3,
      HasDerivAt (fun t : ℝ => F (x + t • EuclideanSpace.single α (1 : ℝ))) (dF x) 0 := by
    intro x
    have hl : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single α (1 : ℝ))
        (EuclideanSpace.single α (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single α (1 : ℝ))).const_add x
    have hfd_f : HasFDerivAt f (fderiv ℝ f x) ((fun t : ℝ => x + t • EuclideanSpace.single α (1 : ℝ)) 0) := by
      simpa using (hf1.differentiable one_ne_zero x).hasFDerivAt
    have hfd_ψ : HasFDerivAt ψ (fderiv ℝ ψ x) ((fun t : ℝ => x + t • EuclideanSpace.single α (1 : ℝ)) 0) := by
      simpa using (hψ1.differentiable one_ne_zero x).hasFDerivAt
    have h1 := hfd_f.comp_hasDerivAt 0 hl
    have h2 := hfd_ψ.comp_hasDerivAt 0 hl
    exact (h1.mul h2).congr_deriv (by simp only [dF, Function.comp_apply, zero_smul, add_zero])
  have hre_zero : ∫ x : E3, (dF x).re = 0 := by
    refine integral_eq_zero_of_partial_hasDerivAt α (integrable_re hF_int) (integrable_re hdF_int) fun x => ?_
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hline_deriv x)
  have him_zero : ∫ x : E3, (dF x).im = 0 := by
    refine integral_eq_zero_of_partial_hasDerivAt α
      (Complex.imCLM.integrable_comp hF_int) (Complex.imCLM.integrable_comp hdF_int) fun x => ?_
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hline_deriv x)
  have hdF_zero : ∫ x : E3, dF x = 0 := by
    apply Complex.ext
    · have hre : (∫ x : E3, dF x).re = ∫ x : E3, (dF x).re :=
        (Complex.reCLM.integral_comp_comm hdF_int).symm
      rw [hre, hre_zero, Complex.zero_re]
    · have him : (∫ x : E3, dF x).im = ∫ x : E3, (dF x).im :=
        (Complex.imCLM.integral_comp_comm hdF_int).symm
      rw [him, him_zero, Complex.zero_im]
  have hsplit : (∫ x : E3, dF x) =
      (∫ x : E3, fderiv ℝ f x (EuclideanSpace.single α (1 : ℝ)) * ψ x) +
      (∫ x : E3, f x * fderiv ℝ ψ x (EuclideanSpace.single α (1 : ℝ))) :=
    integral_add hdF1_int hdF2_int
  rw [hdF_zero] at hsplit
  exact eq_neg_of_add_eq_zero_right hsplit.symm

-- Existence of a bounded, unit-L² H1 bump function
lemma exists_unit_bounded_H1 :
    ∃ (χ : E3 → ℂ) (dχ : Fin 3 → E3 → ℂ) (C : ℝ),
      IsH1 χ dχ ∧ (∫ x : E3, ‖χ x‖ ^ 2) = 1 ∧ 0 < C ∧ ∀ x : E3, ‖χ x‖ ≤ C := by
  let b : ContDiffBump (0 : E3) :=
    { rIn := 1
      rOut := 2
      rIn_pos := one_pos
      rIn_lt_rOut := one_lt_two }
  let χ0 : E3 → ℂ := fun x => (b x : ℂ)
  have hχ0_cd : ContDiff ℝ 1 χ0 := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hχ0_supp : HasCompactSupport χ0 := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hχ0_H1 : IsH1 χ0 (fun α x => fderiv ℝ χ0 x (EuclideanSpace.single α (1 : ℝ))) :=
    isH1_of_contDiff_hasCompactSupport hχ0_cd hχ0_supp
  set I0 : ℝ := ∫ x : E3, ‖χ0 x‖ ^ 2
  have hI0_pos : 0 < I0 := by
    have hball_pos : 0 < (volume (Metric.ball (0 : E3) 1)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E3) one_pos).ne'
        (measure_ball_lt_top.ne)
    have hle1 : (volume (Metric.ball (0 : E3) 1)).toReal ≤ ∫ x in Metric.ball (0 : E3) 1, ‖χ0 x‖ ^ 2 := by
      have h1 : (volume (Metric.ball (0 : E3) 1)).toReal = ∫ _ in Metric.ball (0 : E3) 1, (1 : ℝ) := by
        simp [Measure.real_def]
      rw [h1]
      refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
        (memLp_two_integrable_norm_sq hχ0_H1.1).integrableOn measurableSet_ball fun x hx => ?_
      have hb1 : b x = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
      simp [χ0, hb1]
    have hle2 : (∫ x in Metric.ball (0 : E3) 1, ‖χ0 x‖ ^ 2) ≤ I0 :=
      setIntegral_le_integral (memLp_two_integrable_norm_sq hχ0_H1.1)
        (Eventually.of_forall fun _ => sq_nonneg _)
    linarith
  let c0 : ℝ := (Real.sqrt I0)⁻¹
  have hc0_pos : 0 < c0 := inv_pos.2 (Real.sqrt_pos.2 hI0_pos)
  refine ⟨fun x => (c0 : ℂ) * χ0 x,
    fun α x => (c0 : ℂ) * fderiv ℝ χ0 x (EuclideanSpace.single α (1 : ℝ)),
    c0, isH1_const_mul hχ0_H1 (c0 : ℂ), ?_, hc0_pos, ?_⟩
  · have heq : (fun x : E3 => ‖(c0 : ℂ) * χ0 x‖ ^ 2) = fun x => c0 ^ 2 * ‖χ0 x‖ ^ 2 := by
      ext x
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0_pos.le, mul_pow]
    rw [heq, integral_const_mul]
    have hsq : c0 ^ 2 * I0 = 1 := by
      dsimp only [c0]
      rw [inv_pow, Real.sq_sqrt hI0_pos.le, inv_mul_cancel₀ hI0_pos.ne']
    exact hsq
  · intro x
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0_pos.le]
    have hχ0_le : ‖χ0 x‖ ≤ 1 := by
      simp only [χ0, Complex.norm_real, Real.norm_of_nonneg b.nonneg]
      exact b.le_one
    nlinarith

-- Dilated bounded bump converges weakly to 0 in L² as ε = 1/(n+1) → 0
lemma inner_dilate_tendsto_zero {f χ : E3 → ℂ} {C : ℝ}
    (hf : MemLp f 2) (hχ_L2 : MemLp χ 2) (hχ_unit : (∫ x : E3, ‖χ x‖ ^ 2) = 1)
    (hC_pos : 0 < C) (hχ_bdd : ∀ x : E3, ‖χ x‖ ≤ C) :
    let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    let w : ℕ → E3 → ℂ := fun n x => ((ε n * Real.sqrt (ε n) : ℝ) : ℂ) * χ (ε n • x)
    Tendsto (fun n => ∫ x : E3, starRingEnd ℂ (f x) * w n x) atTop (nhds 0) := by
  intro ε w
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => by dsimp only [ε]; positivity
  have hw_L2 : ∀ n : ℕ, MemLp (w n) 2 := fun n => memLp_two_dilate hχ_L2 (hε_pos n)
  have hw_unit : ∀ n : ℕ, (∫ x : E3, ‖w n x‖ ^ 2) = 1 := by
    intro n
    have heq : (fun x : E3 => ‖w n x‖ ^ 2) = fun x => (ε n) ^ 3 * ‖χ (ε n • x)‖ ^ 2 := by
      ext x
      simp only [w, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ ε n * Real.sqrt (ε n)), mul_pow,
        Real.sq_sqrt (hε_pos n).le]
      ring
    rw [heq, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg volume (fun y : E3 => ‖χ y‖ ^ 2) (ε n) (hR := (hε_pos n).le),
      finrank_E3, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 (hε_pos n).ne'),
      one_mul, hχ_unit]
  -- Tail L² norm of f vanishes as R → ∞ by Dominated Convergence
  have htail : Tendsto (fun R : ℕ => ∫ x : E3, ((Metric.ball (0 : E3) (R : ℝ))ᶜ).indicator (fun x => ‖f x‖ ^ 2) x)
      atTop (nhds 0) := by
    have hdom : Integrable (fun x : E3 => ‖f x‖ ^ 2) := memLp_two_integrable_norm_sq hf
    have hmeas : ∀ R : ℕ, AEStronglyMeasurable
        (((Metric.ball (0 : E3) (R : ℝ))ᶜ).indicator (fun x => ‖f x‖ ^ 2)) volume := fun R =>
      hdom.aestronglyMeasurable.indicator measurableSet_ball.compl
    have hbound : ∀ R : ℕ, ∀ᵐ x : E3,
        ‖((Metric.ball (0 : E3) (R : ℝ))ᶜ).indicator (fun x => ‖f x‖ ^ 2) x‖ ≤ ‖f x‖ ^ 2 := by
      intro R
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ (Metric.ball (0 : E3) (R : ℝ))ᶜ
      · simp [Set.indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _)]
      · simp [Set.indicator_of_notMem hx, sq_nonneg]
    have hpt : ∀ᵐ x : E3,
        Tendsto (fun R : ℕ => ((Metric.ball (0 : E3) (R : ℝ))ᶜ).indicator (fun x => ‖f x‖ ^ 2) x)
          atTop (nhds 0) := by
      refine Eventually.of_forall fun x => ?_
      obtain ⟨R0, hR0⟩ := exists_nat_gt ‖x‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop R0] with R hR
      have hx : x ∈ Metric.ball (0 : E3) (R : ℝ) := by
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_lt_of_le hR0 (by exact_mod_cast hR)
      simp [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx)]
    simpa [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun x : E3 => ‖f x‖ ^ 2) hmeas hdom hbound hpt
  rw [Metric.tendsto_atTop]
  intro η hη
  -- Choose R so that tail L² integral < (η / 2)²
  have hη2 : 0 < (η / 2) ^ 2 := by positivity
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.1 htail ((η / 2) ^ 2) hη2)
  have htail_R : (∫ x : E3, ((Metric.ball (0 : E3) (R : ℝ))ᶜ).indicator (fun x => ‖f x‖ ^ 2) x) < (η / 2) ^ 2 := by
    have h := hR R le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x =>
      Set.indicator_nonneg (fun _ _ => sq_nonneg _) x)] at h
    exact h
  -- On ball 0 R, bound ∫_{B_R} ‖f‖ * ‖w n‖ ≤ ε_n^{3/2} * C * √(vol B_R) * √(∫ ‖f‖²) → 0
  let A : ℝ := C * Real.sqrt ((volume (Metric.ball (0 : E3) (R : ℝ))).toReal) *
    Real.sqrt (∫ x : E3, ‖f x‖ ^ 2)
  have hε_pow : Tendsto (fun n : ℕ => ε n * Real.sqrt (ε n) * A) atTop (nhds 0) := by
    have h1 : Tendsto ε atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n => Real.sqrt (ε n)) atTop (nhds 0) := by
      have hc := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at hc
      exact hc
    simpa using (h1.mul h2).mul tendsto_const_nhds
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.1 hε_pow (η / 2) (by linarith))
  refine ⟨N0, fun n hn => ?_⟩
  rw [dist_zero_right]
  have hnorm_le : ‖∫ x : E3, starRingEnd ℂ (f x) * w n x‖ ≤ ∫ x : E3, ‖f x‖ * ‖w n x‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [norm_mul]
  have hprod_int : Integrable (fun x : E3 => ‖f x‖ * ‖w n x‖) :=
    memLp_two_integrable_norm_mul hf (hw_L2 n)
  let B : Set E3 := Metric.ball (0 : E3) (R : ℝ)
  have hsplit : (∫ x : E3, ‖f x‖ * ‖w n x‖) =
      (∫ x : E3, B.indicator (fun x => ‖f x‖ * ‖w n x‖) x) +
      (∫ x : E3, Bᶜ.indicator (fun x => ‖f x‖ * ‖w n x‖) x) := by
    rw [← integral_add (hprod_int.indicator measurableSet_ball)
      (hprod_int.indicator measurableSet_ball.compl)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ B <;> simp [hx]
  -- Inner bound on B using Cauchy-Schwarz: 2 a b ≤ t a² + t⁻¹ b² or direct L² CS
  have hcs_real : ∀ (u v : E3 → ℝ), (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ v x) →
      Integrable (fun x => u x ^ 2) → Integrable (fun x => v x ^ 2) →
      Integrable (fun x => u x * v x) →
      (∫ x : E3, u x * v x) ≤ Real.sqrt (∫ x : E3, u x ^ 2) * Real.sqrt (∫ x : E3, v x ^ 2) := by
    intro u v hu hv hu2 hv2 huv
    set U : ℝ := ∫ x : E3, u x ^ 2
    set V : ℝ := ∫ x : E3, v x ^ 2
    have hU : 0 ≤ U := integral_nonneg fun _ => sq_nonneg _
    have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * U - 2 * t * (∫ x : E3, u x * v x) + V := by
      intro t
      have h0 : 0 ≤ ∫ x : E3, (t * u x - v x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have hexp : (fun x : E3 => (t * u x - v x) ^ 2) =
          fun x => (t ^ 2 * u x ^ 2 - 2 * t * (u x * v x)) + v x ^ 2 := by ext x; ring
      have hi12 : Integrable (fun x : E3 => t ^ 2 * u x ^ 2 - 2 * t * (u x * v x)) :=
        (hu2.const_mul (t ^ 2)).sub (huv.const_mul (2 * t))
      rw [hexp] at h0
      rw [integral_add hi12 hv2, integral_sub (hu2.const_mul (t ^ 2)) (huv.const_mul (2 * t)),
        integral_const_mul, integral_const_mul] at h0
      exact h0
    by_cases hU0 : U = 0
    · have hle0 : (∫ x : E3, u x * v x) ≤ 0 := by
        by_contra hpos; push Not at hpos
        have := hquad ((V + 1) / (∫ x : E3, u x * v x))
        rw [hU0, mul_zero, zero_sub] at this
        have hcalc : 2 * ((V + 1) / (∫ x : E3, u x * v x)) * (∫ x : E3, u x * v x) = 2 * (V + 1) := by
          field_simp [hpos.ne']
        linarith
      have hrhs : 0 ≤ Real.sqrt U * Real.sqrt V := by positivity
      linarith
    · have hUpos : 0 < U := lt_of_le_of_ne hU (Ne.symm hU0)
      have hdisc := hquad ((∫ x : E3, u x * v x) / U)
      have hmul := mul_nonneg hUpos.le hdisc
      have hsimp : U * (((∫ x : E3, u x * v x) / U) ^ 2 * U -
          2 * ((∫ x : E3, u x * v x) / U) * (∫ x : E3, u x * v x) + V) =
          U * V - (∫ x : E3, u x * v x) ^ 2 := by field_simp [hUpos.ne']; ring
      rw [hsimp] at hmul
      have hsq : (∫ x : E3, u x * v x) ^ 2 ≤ U * V := by linarith
      rw [← Real.sqrt_mul hU]
      exact Real.le_sqrt_of_sq_le hsq
  have hB_le : (∫ x : E3, B.indicator (fun x => ‖f x‖ * ‖w n x‖) x) ≤ ε n * Real.sqrt (ε n) * A := by
    have hpt_le : ∀ x : E3, B.indicator (fun x => ‖f x‖ * ‖w n x‖) x ≤
        (ε n * Real.sqrt (ε n) * C) * (B.indicator (fun _ => (1 : ℝ)) x * ‖f x‖) := by
      intro x
      by_cases hx : x ∈ B
      · simp only [Set.indicator_of_mem hx, one_mul]
        have hw_le : ‖w n x‖ ≤ ε n * Real.sqrt (ε n) * C := by
          simp only [w, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : 0 ≤ ε n * Real.sqrt (ε n))]
          exact mul_le_mul_of_nonneg_left (hχ_bdd (ε n • x)) (by positivity)
        have := mul_le_mul_of_nonneg_left hw_le (norm_nonneg (f x))
        linarith
      · simp [Set.indicator_of_notMem hx]
    have h1_L2 : Integrable (fun x : E3 => (B.indicator (fun _ => (1 : ℝ)) x) ^ 2) := by
      have : (fun x : E3 => (B.indicator (fun _ => (1 : ℝ)) x) ^ 2) = B.indicator (fun _ => (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ B <;> simp [hx]
      rw [this]
      exact (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
    have h1f_int : Integrable (fun x : E3 => B.indicator (fun _ => (1 : ℝ)) x * ‖f x‖) := by
      have : (fun x : E3 => B.indicator (fun _ => (1 : ℝ)) x * ‖f x‖) = B.indicator (fun x => ‖f x‖) := by
        ext x; by_cases hx : x ∈ B <;> simp [hx]
      rw [this]
      have hloc := (hf.locallyIntegrable (by norm_num)).integrableOn_isCompact (isCompact_closedBall (0 : E3) (R : ℝ))
      have hb_int : IntegrableOn (fun x => ‖f x‖) B volume := (hloc.mono_set Metric.ball_subset_closedBall).norm
      exact hb_int.integrable_indicator measurableSet_ball
    have hmono := integral_mono (hprod_int.indicator measurableSet_ball)
      (h1f_int.const_mul (ε n * Real.sqrt (ε n) * C)) hpt_le
    rw [integral_const_mul] at hmono
    have hcs := hcs_real (fun x => B.indicator (fun _ => (1 : ℝ)) x) (fun x => ‖f x‖)
      (fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x) (fun x => norm_nonneg _)
      h1_L2 (memLp_two_integrable_norm_sq hf) h1f_int
    have hvol : (∫ x : E3, (B.indicator (fun _ => (1 : ℝ)) x) ^ 2) = (volume B).toReal := by
      have : (fun x : E3 => (B.indicator (fun _ => (1 : ℝ)) x) ^ 2) = B.indicator (fun _ => (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ B <;> simp [hx]
      rw [this, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    rw [hvol] at hcs
    have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ ε n * Real.sqrt (ε n) * C)
    dsimp only [A]
    linarith
  have hBc_le : (∫ x : E3, Bᶜ.indicator (fun x => ‖f x‖ * ‖w n x‖) x) < η / 2 := by
    have heq : (fun x : E3 => Bᶜ.indicator (fun x => ‖f x‖ * ‖w n x‖) x) =
        fun x => Bᶜ.indicator (fun x => ‖f x‖) x * ‖w n x‖ := by
      ext x; by_cases hx : x ∈ Bᶜ <;> simp [hx]
    rw [heq]
    have hsq1 : (fun x : E3 => (Bᶜ.indicator (fun x => ‖f x‖) x) ^ 2) =
        Bᶜ.indicator (fun x => ‖f x‖ ^ 2) := by
      ext x; by_cases hx : x ∈ Bᶜ <;> simp [hx]
    have hcs := hcs_real (fun x => Bᶜ.indicator (fun x => ‖f x‖) x) (fun x => ‖w n x‖)
      (fun x => Set.indicator_nonneg (fun _ _ => norm_nonneg _) x) (fun x => norm_nonneg _)
      (by rw [hsq1]; exact (memLp_two_integrable_norm_sq hf).indicator measurableSet_ball.compl)
      (memLp_two_integrable_norm_sq (hw_L2 n))
      (by rw [← heq]; exact hprod_int.indicator measurableSet_ball.compl)
    rw [hsq1, hw_unit n, Real.sqrt_one, mul_one] at hcs
    have hsqrt_lt : Real.sqrt (∫ x : E3, Bᶜ.indicator (fun x => ‖f x‖ ^ 2) x) < η / 2 := by
      rw [Real.sqrt_lt' (by linarith)]
      exact htail_R
    exact lt_of_le_of_lt hcs hsqrt_lt
  have hB_lt : ε n * Real.sqrt (ε n) * A < η / 2 := by
    have h := hN0 n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp only [A]; positivity)] at h
    exact h
  linarith

-- Single-orbital Gram-Schmidt step: appending one dilated orthogonal orbital raises energy by ≤ η
theorem hf_energy_antitone_step {k : ℕ} {Z : ℝ} (hZ : 0 ≤ Z)
    {φ : Fin k → E3 → Fin 2 → ℂ} {g : Fin k → Fin 2 → Fin 3 → E3 → ℂ}
    (hadm : IsAdmissible φ g) {η : ℝ} (hη : 0 < η) :
    ∃ (φ' : Fin (k + 1) → E3 → Fin 2 → ℂ) (g' : Fin (k + 1) → Fin 2 → Fin 3 → E3 → ℂ),
      IsAdmissible φ' g' ∧ hfEnergy Z φ' g' ≤ hfEnergy Z φ g + η := by
  obtain ⟨χ, dχ, C, hχ_H1, hχ_unit, hC_pos, hχ_bdd⟩ := exists_unit_bounded_H1
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => by dsimp only [ε]; positivity
  let w : ℕ → E3 → ℂ := fun n x => ((ε n * Real.sqrt (ε n) : ℝ) : ℂ) * χ (ε n • x)
  let dw : ℕ → Fin 3 → E3 → ℂ := fun n α x => ((ε n ^ 2 * Real.sqrt (ε n) : ℝ) : ℂ) * dχ α (ε n • x)
  have hw_H1 : ∀ n : ℕ, IsH1 (w n) (dw n) := fun n => isH1_dilate hχ_H1 (hε_pos n)
  have hw_unit : ∀ n : ℕ, (∫ x : E3, ‖w n x‖ ^ 2) = 1 := by
    intro n
    have heq : (fun x : E3 => ‖w n x‖ ^ 2) = fun x => (ε n) ^ 3 * ‖χ (ε n • x)‖ ^ 2 := by
      ext x
      simp only [w, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ ε n * Real.sqrt (ε n)), mul_pow,
        Real.sq_sqrt (hε_pos n).le]
      ring
    rw [heq, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg volume (fun y : E3 => ‖χ y‖ ^ 2) (ε n) (hR := (hε_pos n).le),
      finrank_E3, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 (hε_pos n).ne'),
      one_mul, hχ_unit]
  have hdw_norm : ∀ n : ℕ, (∑ α : Fin 3, ∫ x : E3, ‖dw n α x‖ ^ 2) =
      (ε n) ^ 2 * (∑ α : Fin 3, ∫ x : E3, ‖dχ α x‖ ^ 2) := by
    intro n
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have heq : (fun x : E3 => ‖dw n α x‖ ^ 2) = fun x => (ε n) ^ 5 * ‖dχ α (ε n • x)‖ ^ 2 := by
      ext x
      simp only [dw, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ ε n ^ 2 * Real.sqrt (ε n)), mul_pow,
        Real.sq_sqrt (hε_pos n).le]
      ring
    rw [heq, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg volume (fun y : E3 => ‖dχ α y‖ ^ 2) (ε n) (hR := (hε_pos n).le),
      finrank_E3, smul_eq_mul, ← mul_assoc]
    congr 1
    have hne : (ε n) ^ 3 ≠ 0 := pow_ne_zero 3 (hε_pos n).ne'
    field_simp [hne]
  -- Spinor lift W n (in spin 0) and overlap coefficients c n i = ⟨φ i, W n⟩ → 0
  let W : ℕ → E3 → Fin 2 → ℂ := fun n x σ => if σ = 0 then w n x else 0
  let dW : ℕ → Fin 2 → Fin 3 → E3 → ℂ := fun n σ α x => if σ = 0 then dw n α x else 0
  have hW_H1 : ∀ n σ, IsH1 (fun x => W n x σ) (dW n σ) := fun n σ => by
    by_cases hσ : σ = 0
    · subst hσ; simpa [W, dW] using hw_H1 n
    · simpa [W, dW, hσ] using isH1_zero
  let c : ℕ → Fin k → ℂ := fun n i => ∫ x : E3, starRingEnd ℂ (φ i x 0) * w n x
  have hc_tendsto : ∀ i : Fin k, Tendsto (fun n => c n i) atTop (nhds 0) := fun i =>
    inner_dilate_tendsto_zero (hadm.1 i 0).1 hχ_H1.1 hχ_unit hC_pos hχ_bdd
  have hsum_c_tendsto : Tendsto (fun n => ∑ i : Fin k, ‖c n i‖ ^ 2) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ _i : Fin k, (0 : ℝ) := by simp
    rw [h0]
    exact tendsto_finset_sum Finset.univ fun i _ => by
      simpa using ((hc_tendsto i).norm).pow 2
  -- Gram-Schmidt projection p n = W n - ∑ i, c n i * φ i
  let p : ℕ → E3 → Fin 2 → ℂ := fun n x σ => W n x σ - ∑ i : Fin k, c n i * φ i x σ
  let dp : ℕ → Fin 2 → Fin 3 → E3 → ℂ := fun n σ α x => dW n σ α x - ∑ i : Fin k, c n i * g i σ α x
  have hp_H1 : ∀ n σ, IsH1 (fun x => p n x σ) (dp n σ) := fun n σ =>
    isH1_sub (hW_H1 n σ) (isH1_sum Finset.univ (fun i x => c n i * φ i x σ)
      (fun i α x => c n i * g i σ α x) (fun i _ => isH1_const_mul (hadm.1 i σ) (c n i)))
  have hW_inner : ∀ n (i : Fin k), (∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (φ i x σ) * W n x σ) = c n i := by
    intro n i
    rw [Fin.sum_univ_two]
    simp [W, c]
  have hp_orth : ∀ n (i : Fin k), (∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (φ i x σ) * p n x σ) = 0 := by
    intro n i
    have h1 : ∀ σ : Fin 2,
        (∫ x : E3, starRingEnd ℂ (φ i x σ) * p n x σ) =
        (∫ x : E3, starRingEnd ℂ (φ i x σ) * W n x σ) -
        ∑ j : Fin k, c n j * (∫ x : E3, starRingEnd ℂ (φ i x σ) * φ j x σ) := by
      intro σ
      have hintW : Integrable (fun x : E3 => starRingEnd ℂ (φ i x σ) * W n x σ) :=
        memLp_two_integrable_conj_mul (hadm.1 i σ).1 (hW_H1 n σ).1
      have hintj : ∀ j : Fin k, Integrable (fun x : E3 => c n j * (starRingEnd ℂ (φ i x σ) * φ j x σ)) :=
        fun j => (memLp_two_integrable_conj_mul (hadm.1 i σ).1 (hadm.1 j σ).1).const_mul (c n j)
      have heq : (fun x : E3 => starRingEnd ℂ (φ i x σ) * p n x σ) =
          fun x => starRingEnd ℂ (φ i x σ) * W n x σ -
            ∑ j : Fin k, c n j * (starRingEnd ℂ (φ i x σ) * φ j x σ) := by
        ext x; simp only [p, mul_sub, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      rw [heq, integral_sub hintW (integrable_sum_univ_complex (fun j x => c n j * (starRingEnd ℂ (φ i x σ) * φ j x σ)) hintj),
        integral_sum_univ_complex (fun j x => c n j * (starRingEnd ℂ (φ i x σ) * φ j x σ)) hintj]
      congr 1
      refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    simp_rw [h1, Finset.sum_sub_distrib, hW_inner]
    rw [Finset.sum_comm]
    have h2 : (∑ j : Fin k, ∑ σ : Fin 2, c n j * ∫ x : E3, starRingEnd ℂ (φ i x σ) * φ j x σ) = c n i := by
      have h3 : ∀ j : Fin k,
          (∑ σ : Fin 2, c n j * ∫ x : E3, starRingEnd ℂ (φ i x σ) * φ j x σ) =
          c n j * (if i = j then 1 else 0) := by
        intro j; rw [← Finset.mul_sum, hadm.2 i j]
      simp_rw [h3]
      simp
    rw [h2, sub_self]
  have hp_norm_sq : ∀ n : ℕ, (∑ σ : Fin 2, ∫ x : E3, ‖p n x σ‖ ^ 2) = 1 - ∑ i : Fin k, ‖c n i‖ ^ 2 := by
    intro n
    -- ⟨p n, p n⟩ = ⟨W n, p n⟩ - ∑ i, conj(c n i) * ⟨φ i, p n⟩ = ⟨W n, W n⟩ - ∑ i, |c n i|²
    have hinner : (∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (p n x σ) * p n x σ) =
        ((1 - ∑ i : Fin k, ‖c n i‖ ^ 2 : ℝ) : ℂ) := by
      have hstep1 : ∀ σ : Fin 2,
          (∫ x : E3, starRingEnd ℂ (p n x σ) * p n x σ) =
          (∫ x : E3, starRingEnd ℂ (W n x σ) * p n x σ) -
          ∑ i : Fin k, starRingEnd ℂ (c n i) * (∫ x : E3, starRingEnd ℂ (φ i x σ) * p n x σ) := by
        intro σ
        have h1 : Integrable (fun x : E3 => starRingEnd ℂ (W n x σ) * p n x σ) :=
          memLp_two_integrable_conj_mul (hW_H1 n σ).1 (hp_H1 n σ).1
        have h2 : ∀ i : Fin k, Integrable (fun x : E3 => starRingEnd ℂ (c n i) * (starRingEnd ℂ (φ i x σ) * p n x σ)) :=
          fun i => (memLp_two_integrable_conj_mul (hadm.1 i σ).1 (hp_H1 n σ).1).const_mul _
        have heq : (fun x : E3 => starRingEnd ℂ (p n x σ) * p n x σ) =
            fun x => starRingEnd ℂ (W n x σ) * p n x σ -
              ∑ i : Fin k, starRingEnd ℂ (c n i) * (starRingEnd ℂ (φ i x σ) * p n x σ) := by
          ext x
          simp only [p, map_sub, map_sum, map_mul, sub_mul, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun i _ => by ring
        rw [heq, integral_sub h1 (integrable_sum_univ_complex (fun i x => starRingEnd ℂ (c n i) * (starRingEnd ℂ (φ i x σ) * p n x σ)) h2),
          integral_sum_univ_complex (fun i x => starRingEnd ℂ (c n i) * (starRingEnd ℂ (φ i x σ) * p n x σ)) h2]
        congr 1; refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
      simp_rw [hstep1, Finset.sum_sub_distrib]
      have hkill : (∑ σ : Fin 2, ∑ i : Fin k, starRingEnd ℂ (c n i) * ∫ x : E3, starRingEnd ℂ (φ i x σ) * p n x σ) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Finset.mul_sum, hp_orth n i, mul_zero]
      rw [hkill, sub_zero]
      -- Expand ⟨W n, p n⟩ = ⟨W n, W n⟩ - ∑ i, c n i * ⟨W n, φ i⟩
      have hstep2 : ∀ σ : Fin 2,
          (∫ x : E3, starRingEnd ℂ (W n x σ) * p n x σ) =
          (∫ x : E3, starRingEnd ℂ (W n x σ) * W n x σ) -
          ∑ i : Fin k, c n i * (∫ x : E3, starRingEnd ℂ (W n x σ) * φ i x σ) := by
        intro σ
        have h1 : Integrable (fun x : E3 => starRingEnd ℂ (W n x σ) * W n x σ) :=
          memLp_two_integrable_conj_mul (hW_H1 n σ).1 (hW_H1 n σ).1
        have h2 : ∀ i : Fin k, Integrable (fun x : E3 => c n i * (starRingEnd ℂ (W n x σ) * φ i x σ)) :=
          fun i => (memLp_two_integrable_conj_mul (hW_H1 n σ).1 (hadm.1 i σ).1).const_mul _
        have heq : (fun x : E3 => starRingEnd ℂ (W n x σ) * p n x σ) =
            fun x => starRingEnd ℂ (W n x σ) * W n x σ -
              ∑ i : Fin k, c n i * (starRingEnd ℂ (W n x σ) * φ i x σ) := by
          ext x; simp only [p, mul_sub, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun i _ => by ring
        rw [heq, integral_sub h1 (integrable_sum_univ_complex (fun i x => c n i * (starRingEnd ℂ (W n x σ) * φ i x σ)) h2),
          integral_sum_univ_complex (fun i x => c n i * (starRingEnd ℂ (W n x σ) * φ i x σ)) h2]
        congr 1; refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
      simp_rw [hstep2, Finset.sum_sub_distrib]
      have hWW : (∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (W n x σ) * W n x σ) = 1 := by
        rw [Fin.sum_univ_two]
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [W, ite_true, h10, ite_false, mul_zero, integral_zero, add_zero]
        have heq : (fun x : E3 => starRingEnd ℂ (w n x) * w n x) = fun x => ((‖w n x‖ ^ 2 : ℝ) : ℂ) := by
          ext x; exact (norm_sq_ofReal_eq_conj_mul _).symm
        rw [heq, integral_complex_ofReal]
        rw [hw_unit n, Complex.ofReal_one]
      have hWφ : (∑ σ : Fin 2, ∑ i : Fin k, c n i * ∫ x : E3, starRingEnd ℂ (W n x σ) * φ i x σ) =
          ((∑ i : Fin k, ‖c n i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.sum_comm, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, Fin.sum_univ_two]
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [W, ite_true, h10, ite_false, map_zero, zero_mul, integral_zero, add_zero]
        have hconj : (∫ x : E3, starRingEnd ℂ (w n x) * φ i x 0) = starRingEnd ℂ (c n i) := by
          change (∫ x : E3, starRingEnd ℂ (w n x) * φ i x 0) =
            Complex.conjCLE (∫ x : E3, starRingEnd ℂ (φ i x 0) * w n x)
          rw [← Complex.conjCLE.integral_comp_comm (fun x : E3 => starRingEnd ℂ (φ i x 0) * w n x)]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          change starRingEnd ℂ (w n x) * φ i x 0 = starRingEnd ℂ (starRingEnd ℂ (φ i x 0) * w n x)
          dsimp only [w]
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
          ring
        rw [hconj, mul_comm, ← norm_sq_ofReal_eq_conj_mul]
      rw [hWW, hWφ]
      push_cast; ring
    have hre := congrArg Complex.re hinner
    rw [Complex.ofReal_re, Complex.re_sum] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hint := memLp_two_integrable_conj_mul (hp_H1 n σ).1 (hp_H1 n σ).1
    change (∫ x : E3, ‖p n x σ‖ ^ 2) = Complex.reCLM (∫ x : E3, starRingEnd ℂ (p n x σ) * p n x σ)
    rw [← Complex.reCLM.integral_comp_comm hint]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ‖p n x σ‖ ^ 2 = (starRingEnd ℂ (p n x σ) * p n x σ).re
    rw [← norm_sq_ofReal_eq_conj_mul, Complex.ofReal_re]
  -- Gradient norm² of p n vanishes as n → ∞
  let Kp : ℕ → ℝ := fun n => ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖dp n σ α x‖ ^ 2
  have hKp_bound : ∀ n : ℕ, Kp n ≤
      2 * (ε n) ^ 2 * (∑ α : Fin 3, ∫ x : E3, ‖dχ α x‖ ^ 2) +
      2 * (k : ℝ) * (∑ i : Fin k, ‖c n i‖ ^ 2 * (∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖g i σ α x‖ ^ 2)) := by
    intro n
    have hpt : ∀ σ α x, ‖dp n σ α x‖ ^ 2 ≤
        2 * ‖dW n σ α x‖ ^ 2 + 2 * (k : ℝ) * ∑ i : Fin k, ‖c n i‖ ^ 2 * ‖g i σ α x‖ ^ 2 := by
      intro σ α x
      have h1 : ‖dp n σ α x‖ ≤ ‖dW n σ α x‖ + ‖∑ i : Fin k, c n i * g i σ α x‖ := norm_sub_le _ _
      have h2 : ‖dp n σ α x‖ ^ 2 ≤ 2 * ‖dW n σ α x‖ ^ 2 + 2 * ‖∑ i : Fin k, c n i * g i σ α x‖ ^ 2 := by
        have hsq : ‖dp n σ α x‖ ^ 2 ≤ (‖dW n σ α x‖ + ‖∑ i : Fin k, c n i * g i σ α x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖dW n σ α x‖ - ‖∑ i : Fin k, c n i * g i σ α x‖)]
      have h3 : ‖∑ i : Fin k, c n i * g i σ α x‖ ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, ‖c n i‖ ^ 2 * ‖g i σ α x‖ ^ 2 := by
        have htri : ‖∑ i : Fin k, c n i * g i σ α x‖ ≤ ∑ i : Fin k, ‖c n i * g i σ α x‖ :=
          norm_sum_le _ _
        have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
          (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin k => ‖c n i * g i σ α x‖))
        simp only [Finset.card_univ, Fintype.card_fin, norm_mul, mul_pow] at hsq
        exact hsq
      linarith
    have hint_rhs : ∀ σ α, Integrable (fun p : E3 =>
        2 * ‖dW n σ α p‖ ^ 2 + 2 * (k : ℝ) * ∑ i : Fin k, ‖c n i‖ ^ 2 * ‖g i σ α p‖ ^ 2) := fun σ α =>
      ((memLp_two_integrable_norm_sq ((hW_H1 n σ).2.1 α)).const_mul 2).add
        ((integrable_sum_univ_real (fun i x => ‖c n i‖ ^ 2 * ‖g i σ α x‖ ^ 2) fun i =>
          (memLp_two_integrable_norm_sq ((hadm.1 i σ).2.1 α)).const_mul (‖c n i‖ ^ 2)).const_mul (2 * (k : ℝ)))
    have hstep : Kp n ≤
        (∑ σ : Fin 2, ∑ α : Fin 3, 2 * ∫ x : E3, ‖dW n σ α x‖ ^ 2) +
        (∑ σ : Fin 2, ∑ α : Fin 3, 2 * (k : ℝ) * ∑ i : Fin k, ‖c n i‖ ^ 2 * ∫ x : E3, ‖g i σ α x‖ ^ 2) := by
      dsimp only [Kp]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun α _ => ?_
      have hi_sum : Integrable (fun x : E3 => ∑ i : Fin k, ‖c n i‖ ^ 2 * ‖g i σ α x‖ ^ 2) :=
        integrable_sum_univ_real (fun i x => ‖c n i‖ ^ 2 * ‖g i σ α x‖ ^ 2) fun i =>
          (memLp_two_integrable_norm_sq ((hadm.1 i σ).2.1 α)).const_mul (‖c n i‖ ^ 2)
      have hmono := integral_mono (memLp_two_integrable_norm_sq ((hp_H1 n σ).2.1 α)) (hint_rhs σ α) (hpt σ α)
      rw [integral_add ((memLp_two_integrable_norm_sq ((hW_H1 n σ).2.1 α)).const_mul 2)
        (hi_sum.const_mul (2 * (k : ℝ))),
        integral_const_mul, integral_const_mul,
        integral_sum_univ_real (fun i x => ‖c n i‖ ^ 2 * ‖g i σ α x‖ ^ 2) fun i =>
          (memLp_two_integrable_norm_sq ((hadm.1 i σ).2.1 α)).const_mul (‖c n i‖ ^ 2)] at hmono
      simp_rw [integral_const_mul] at hmono
      exact hmono
    have hterm1 : (∑ σ : Fin 2, ∑ α : Fin 3, 2 * ∫ x : E3, ‖dW n σ α x‖ ^ 2) =
        2 * (ε n) ^ 2 * (∑ α : Fin 3, ∫ x : E3, ‖dχ α x‖ ^ 2) := by
      rw [Fin.sum_univ_two]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [dW, ite_true, h10, ite_false, norm_zero,
        zero_pow two_ne_zero, integral_zero, mul_zero, Finset.sum_const_zero, add_zero,
        ← Finset.mul_sum, hdw_norm n]
      ring
    have hterm2 : (∑ σ : Fin 2, ∑ α : Fin 3, 2 * (k : ℝ) * ∑ i : Fin k, ‖c n i‖ ^ 2 * ∫ x : E3, ‖g i σ α x‖ ^ 2) =
        2 * (k : ℝ) * (∑ i : Fin k, ‖c n i‖ ^ 2 * (∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖g i σ α x‖ ^ 2)) := by
      simp_rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      have hsw : (∑ α : Fin 3, ∑ σ : Fin 2, ∑ i : Fin k, ‖c n i‖ ^ 2 * ∫ x : E3, ‖g i σ α x‖ ^ 2) =
          ∑ i : Fin k, ∑ σ : Fin 2, ∑ α : Fin 3, ‖c n i‖ ^ 2 * ∫ x : E3, ‖g i σ α x‖ ^ 2 := by
        conv_lhs =>
          arg 2; ext α
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      rw [hsw]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => (Finset.mul_sum _ _ _).symm
    linarith [hstep, hterm1, hterm2]
  have hKp_tendsto : Tendsto Kp atTop (nhds 0) := by
    refine squeeze_zero (fun n => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => sq_nonneg _) hKp_bound ?_
    have h1 : Tendsto (fun n => 2 * (ε n) ^ 2 * (∑ α : Fin 3, ∫ x : E3, ‖dχ α x‖ ^ 2)) atTop (nhds 0) := by
      have hε0 : Tendsto ε atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds.mul (hε0.pow 2)).mul tendsto_const_nhds
    have h2 : Tendsto (fun n => 2 * (k : ℝ) *
        (∑ i : Fin k, ‖c n i‖ ^ 2 * (∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖g i σ α x‖ ^ 2))) atTop (nhds 0) := by
      have hsum : Tendsto (fun n => ∑ i : Fin k, ‖c n i‖ ^ 2 *
          (∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖g i σ α x‖ ^ 2)) atTop (nhds 0) := by
        have h0 : (0 : ℝ) = ∑ _i : Fin k, (0 : ℝ) := by simp
        rw [h0]
        exact tendsto_finset_sum Finset.univ fun i _ => by
          simpa using (((hc_tendsto i).norm).pow 2).mul tendsto_const_nhds
      simpa using tendsto_const_nhds.mul hsum
    simpa using h1.add h2
  -- Choose n sufficiently large so that 1/2 ≤ 1 - ∑ ‖c n i‖² and energy increment ≤ η
  have hev_norm : ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ 1 - ∑ i : Fin k, ‖c n i‖ ^ 2 := by
    have hlt := (tendsto_order.1 hsum_c_tendsto).2 (1 / 2 : ℝ) (by norm_num)
    filter_upwards [hlt] with n hn
    linarith
  have hev_err : ∀ᶠ n in atTop, Kp n + 2 * (k : ℝ) * Real.sqrt (2 * Kp n) ≤ η := by
    have hlim : Tendsto (fun n => Kp n + 2 * (k : ℝ) * Real.sqrt (2 * Kp n)) atTop (nhds 0) := by
      have hsq : Tendsto (fun n => Real.sqrt (2 * Kp n)) atTop (nhds 0) := by
        have h2 : Tendsto (fun n => 2 * Kp n) atTop (nhds 0) := by simpa using hKp_tendsto.const_mul 2
        have hc := (Real.continuous_sqrt.tendsto 0).comp h2
        rw [Real.sqrt_zero] at hc
        exact hc
      simpa using hKp_tendsto.add (tendsto_const_nhds.mul hsq)
    have hlt := (tendsto_order.1 hlim).2 η hη
    filter_upwards [hlt] with n hn
    exact hn.le
  obtain ⟨n, hnorm_ge, herr_le⟩ := (hev_norm.and hev_err).exists
  -- Normalize v = (1/√(1 - ∑|c|²)) * p n
  set D : ℝ := 1 - ∑ i : Fin k, ‖c n i‖ ^ 2
  have hD_pos : 0 < D := by linarith
  let s : ℝ := (Real.sqrt D)⁻¹
  have hs_pos : 0 < s := inv_pos.2 (Real.sqrt_pos.2 hD_pos)
  have hs_sq : s ^ 2 = D⁻¹ := by dsimp only [s]; rw [inv_pow, Real.sq_sqrt hD_pos.le]
  let v : E3 → Fin 2 → ℂ := fun x σ => (s : ℂ) * p n x σ
  let dv : Fin 2 → Fin 3 → E3 → ℂ := fun σ α x => (s : ℂ) * dp n σ α x
  have hv_H1 : ∀ σ, IsH1 (fun x => v x σ) (dv σ) := fun σ => isH1_const_mul (hp_H1 n σ) (s : ℂ)
  have hv_orth : ∀ i : Fin k, (∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (φ i x σ) * v x σ) = 0 := by
    intro i
    have h1 : ∀ σ : Fin 2, (∫ x : E3, starRingEnd ℂ (φ i x σ) * v x σ) =
        (s : ℂ) * ∫ x : E3, starRingEnd ℂ (φ i x σ) * p n x σ := by
      intro σ
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [v]; ring
    simp_rw [h1, ← Finset.mul_sum, hp_orth n i, mul_zero]
  have hv_unit : (∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (v x σ) * v x σ) = 1 := by
    have h1 : ∀ σ : Fin 2, (∫ x : E3, starRingEnd ℂ (v x σ) * v x σ) =
        ((s ^ 2 : ℝ) : ℂ) * ((∫ x : E3, ‖p n x σ‖ ^ 2 : ℝ) : ℂ) := by
      intro σ
      have heq : (fun x : E3 => starRingEnd ℂ (v x σ) * v x σ) =
          fun x => ((s ^ 2 : ℝ) : ℂ) * ((‖p n x σ‖ ^ 2 : ℝ) : ℂ) := by
        ext x
        simp only [v, map_mul, Complex.conj_ofReal]
        calc (s : ℂ) * starRingEnd ℂ (p n x σ) * ((s : ℂ) * p n x σ)
            = ((s ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (p n x σ) * p n x σ) := by push_cast; ring
          _ = ((s ^ 2 : ℝ) : ℂ) * ((‖p n x σ‖ ^ 2 : ℝ) : ℂ) := by rw [← norm_sq_ofReal_eq_conj_mul]
      rw [heq, integral_const_mul, integral_complex_ofReal]
    calc ∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (v x σ) * v x σ
        = ∑ σ : Fin 2, ((s ^ 2 : ℝ) : ℂ) * ((∫ x : E3, ‖p n x σ‖ ^ 2 : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun σ _ => h1 σ
      _ = ((s ^ 2 : ℝ) : ℂ) * ((∑ σ : Fin 2, ∫ x : E3, ‖p n x σ‖ ^ 2 : ℝ) : ℂ) := by
          rw [← Finset.mul_sum, Complex.ofReal_sum]
      _ = 1 := by
          rw [hp_norm_sq n, ← Complex.ofReal_mul, hs_sq, inv_mul_cancel₀ hD_pos.ne', Complex.ofReal_one]
  -- Append v to φ via Fin.snoc
  let φ' : Fin (k + 1) → E3 → Fin 2 → ℂ := Fin.snoc φ v
  let g' : Fin (k + 1) → Fin 2 → Fin 3 → E3 → ℂ := Fin.snoc g dv
  have hadm' : IsAdmissible φ' g' := by
    refine ⟨fun i σ => ?_, fun i j => ?_⟩
    · refine Fin.lastCases ?_ (fun i0 => ?_) i
      · simpa [φ', g'] using hv_H1 σ
      · simpa [φ', g'] using hadm.1 i0 σ
    · refine Fin.lastCases ?_ (fun i0 => ?_) i
      · refine Fin.lastCases ?_ (fun j0 => ?_) j
        · simpa [φ'] using hv_unit
        · have hne : (Fin.last k : Fin (k + 1)) ≠ j0.castSucc := (Fin.castSucc_lt_last j0).ne'
          simp only [φ', Fin.snoc_last, Fin.snoc_castSucc, hne, ite_false]
          have hconj : (∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (v x σ) * φ j0 x σ) =
              starRingEnd ℂ (∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (φ j0 x σ) * v x σ) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            have hint := memLp_two_integrable_conj_mul (hadm.1 j0 σ).1 (hv_H1 σ).1
            change (∫ x : E3, starRingEnd ℂ (v x σ) * φ j0 x σ) =
              Complex.conjCLE (∫ x : E3, starRingEnd ℂ (φ j0 x σ) * v x σ)
            rw [← Complex.conjCLE.integral_comp_comm (fun x : E3 => starRingEnd ℂ (φ j0 x σ) * v x σ)]
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            change starRingEnd ℂ (v x σ) * φ j0 x σ = starRingEnd ℂ (starRingEnd ℂ (φ j0 x σ) * v x σ)
            simp only [v, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
          rw [hconj, hv_orth j0, map_zero]
      · refine Fin.lastCases ?_ (fun j0 => ?_) j
        · have hne : i0.castSucc ≠ (Fin.last k : Fin (k + 1)) := (Fin.castSucc_lt_last i0).ne
          simpa [φ', hne] using hv_orth i0
        · simpa [φ', Fin.castSucc_inj] using hadm.2 i0 j0
  -- Gradient norm² of v is ≤ 2 * Kp n
  set Kv : ℝ := ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖dv σ α x‖ ^ 2
  have hKv_le : Kv ≤ 2 * Kp n := by
    have hKv_eq : Kv = D⁻¹ * Kp n := by
      dsimp only [Kv, Kp]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      have heq : (fun x : E3 => ‖dv σ α x‖ ^ 2) = fun x => D⁻¹ * ‖dp n σ α x‖ ^ 2 := by
        ext x
        simp only [dv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, mul_pow, hs_sq]
      rw [heq, integral_const_mul]
    rw [hKv_eq]
    have hinv_le : D⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hD_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hKp_nn : 0 ≤ Kp n := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => sq_nonneg _
    exact mul_le_mul_of_nonneg_right hinv_le hKp_nn
  -- Bound energy increment hfEnergy Z φ' g' - hfEnergy Z φ g ≤ Kv / 2 + 2 k √Kv ≤ η
  have h1body_le :
      (∑ i : Fin (k + 1), ∑ σ : Fin 2,
        ∫ x : E3, ((∑ α : Fin 3, ‖g' i σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖φ' i x σ‖ ^ 2)) ≤
      (∑ i : Fin k, ∑ σ : Fin 2,
        ∫ x : E3, ((∑ α : Fin 3, ‖g i σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖φ i x σ‖ ^ 2)) + Kv / 2 := by
    rw [Fin.sum_univ_castSucc]
    simp only [φ', g', Fin.snoc_castSucc, Fin.snoc_last]
    have hv1 : (∑ σ : Fin 2, ∫ x : E3, ((∑ α : Fin 3, ‖dv σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖v x σ‖ ^ 2)) ≤ Kv / 2 := by
      have heach : ∀ σ : Fin 2,
          (∫ x : E3, ((∑ α : Fin 3, ‖dv σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖v x σ‖ ^ 2)) ≤
          (∑ α : Fin 3, ∫ x : E3, ‖dv σ α x‖ ^ 2) / 2 := by
        intro σ
        have hkin_int : Integrable (fun x : E3 => (∑ α : Fin 3, ‖dv σ α x‖ ^ 2) / 2) :=
          (integrable_sum_univ_real (fun α x => ‖dv σ α x‖ ^ 2) fun α => memLp_two_integrable_norm_sq ((hv_H1 σ).2.1 α)).div_const 2
        have hmono := integral_mono (hf_one_body_integrable (Z := Z) (hv_H1 σ)) hkin_int (fun x => by
          have hnuc : 0 ≤ Z / ‖x‖ * ‖v x σ‖ ^ 2 := mul_nonneg (div_nonneg hZ (norm_nonneg x)) (sq_nonneg _)
          linarith)
        rw [integral_div, integral_sum_univ_real (fun α x => ‖dv σ α x‖ ^ 2) fun α => memLp_two_integrable_norm_sq ((hv_H1 σ).2.1 α)] at hmono
        exact hmono
      calc (∑ σ : Fin 2, ∫ x : E3, ((∑ α : Fin 3, ‖dv σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖v x σ‖ ^ 2))
          ≤ ∑ σ : Fin 2, (∑ α : Fin 3, ∫ x : E3, ‖dv σ α x‖ ^ 2) / 2 := Finset.sum_le_sum fun σ _ => heach σ
        _ = Kv / 2 := by rw [← Finset.sum_div]
    linarith
  -- Pair energy increment: pointwise ≤ (2 ρ_φ x ρ_v y + 2 ρ_v x ρ_φ y) / dist x y
  let ρv : E3 → ℝ := fun x => ∑ σ : Fin 2, ‖v x σ‖ ^ 2
  have hdens' : ∀ x : E3, density φ' x = density φ x + ρv x := fun x => by
    unfold density
    rw [Fin.sum_univ_castSucc]
    simp [φ', ρv]
  have hdm' : ∀ x y σ τ, densityMatrix φ' x σ y τ = densityMatrix φ x σ y τ + v x σ * starRingEnd ℂ (v y τ) :=
    fun x y σ τ => by
      unfold densityMatrix
      rw [Fin.sum_univ_castSucc]
      simp [φ']
  have hpair_pt : ∀ x y : E3,
      (density φ' x * density φ' y - ∑ σ, ∑ τ, ‖densityMatrix φ' x σ y τ‖ ^ 2) / dist x y -
      (density φ x * density φ y - ∑ σ, ∑ τ, ‖densityMatrix φ x σ y τ‖ ^ 2) / dist x y ≤
      (2 * density φ x * ρv y + 2 * ρv x * density φ y) / dist x y := by
    intro x y
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ dist_nonneg
    rw [hdens' x, hdens' y]
    have hv_self : (∑ σ : Fin 2, ∑ τ : Fin 2, ‖v x σ * starRingEnd ℂ (v y τ)‖ ^ 2) = ρv x * ρv y := by
      dsimp only [ρv]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => by simp [norm_mul, mul_pow]
    have hex_ge : ∀ σ τ : Fin 2,
        ‖densityMatrix φ x σ y τ‖ ^ 2 + ‖v x σ * starRingEnd ℂ (v y τ)‖ ^ 2 -
          2 * ‖densityMatrix φ x σ y τ‖ * ‖v x σ * starRingEnd ℂ (v y τ)‖ ≤
        ‖densityMatrix φ' x σ y τ‖ ^ 2 := by
      intro σ τ
      rw [hdm' x y σ τ]
      have htri := norm_sub_norm_le (densityMatrix φ x σ y τ) (-(v x σ * starRingEnd ℂ (v y τ)))
      rw [sub_neg_eq_add, norm_neg] at htri
      have hsq : (‖densityMatrix φ x σ y τ‖ - ‖v x σ * starRingEnd ℂ (v y τ)‖) ^ 2 ≤
          ‖densityMatrix φ x σ y τ + v x σ * starRingEnd ℂ (v y τ)‖ ^ 2 := by
        rw [← sq_abs]
        have h3 := abs_norm_sub_norm_le (densityMatrix φ x σ y τ) (-(v x σ * starRingEnd ℂ (v y τ)))
        rw [sub_neg_eq_add, norm_neg] at h3
        exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      linarith
    have hsum_ex :
        (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix φ x σ y τ‖ ^ 2) + ρv x * ρv y -
        2 * (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix φ x σ y τ‖ * ‖v x σ * starRingEnd ℂ (v y τ)‖) ≤
        ∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix φ' x σ y τ‖ ^ 2 := by
      have h1 := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) =>
        Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) => hex_ge σ τ
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc] at h1
      rw [hv_self] at h1
      exact h1
    -- Bound cross sum by Cauchy-Schwarz + AM-GM: 2 ∑ ‖γ_φ‖ ‖γ_v‖ ≤ ρ_φ x ρ_v y + ρ_v x ρ_φ y
    have hcross : 2 * (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix φ x σ y τ‖ * ‖v x σ * starRingEnd ℂ (v y τ)‖) ≤
        density φ x * ρv y + ρv x * density φ y := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2 × Fin 2))
        (fun p => ‖densityMatrix φ x p.1 y p.2‖) (fun p => ‖v x p.1 * starRingEnd ℂ (v y p.2)‖)
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, hv_self] at hcs
      have hφ_le := exchange_le_direct_pointwise φ x y
      have hρv_nn : 0 ≤ ρv x * ρv y := mul_nonneg
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hsq : (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix φ x σ y τ‖ * ‖v x σ * starRingEnd ℂ (v y τ)‖) ^ 2 ≤
          (density φ x * ρv y) * (ρv x * density φ y) := by
        have h1 := hcs.trans (mul_le_mul_of_nonneg_right hφ_le hρv_nn)
        linarith
      have hA_nn : 0 ≤ density φ x * ρv y := mul_nonneg
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hB_nn : 0 ≤ ρv x * density φ y := mul_nonneg
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hS_nn : 0 ≤ ∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix φ x σ y τ‖ * ‖v x σ * starRingEnd ℂ (v y τ)‖ :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hamgm : 4 * ((density φ x * ρv y) * (ρv x * density φ y)) ≤
          (density φ x * ρv y + ρv x * density φ y) ^ 2 := by
        nlinarith [sq_nonneg (density φ x * ρv y - ρv x * density φ y)]
      have hsq2 : (2 * ∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix φ x σ y τ‖ * ‖v x σ * starRingEnd ℂ (v y τ)‖) ^ 2 ≤
          (density φ x * ρv y + ρv x * density φ y) ^ 2 := by nlinarith
      nlinarith
    linarith
  -- Integrate the pair increment bound using density_coulomb_bound on the 1-orbital family v
  have hv1_adm : IsAdmissible (fun (_ : Fin 1) => v) (fun (_ : Fin 1) => dv) := by
    refine ⟨fun _ σ => hv_H1 σ, fun i j => ?_⟩
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simpa using hv_unit
  have hv_coul : ∀ x : E3, (∫ y : E3, ρv y / dist x y) ≤ Real.sqrt Kv := by
    intro x
    have h := (density_coulomb_bound hv1_adm x).2
    simpa [density, ρv, Kv] using h
  have hpair_le :
      (∫ x : E3, ∫ y : E3,
        (density φ' x * density φ' y - ∑ σ, ∑ τ, ‖densityMatrix φ' x σ y τ‖ ^ 2) / dist x y) -
      (∫ x : E3, ∫ y : E3,
        (density φ x * density φ y - ∑ σ, ∑ τ, ‖densityMatrix φ x σ y τ‖ ^ 2) / dist x y) ≤
      4 * (k : ℝ) * Real.sqrt Kv := by
    have hint_φ' : Integrable (fun p : E3 × E3 =>
        (density φ' p.1 * density φ' p.2 - ∑ σ, ∑ τ, ‖densityMatrix φ' p.1 σ p.2 τ‖ ^ 2) / dist p.1 p.2)
        (volume.prod volume) := by
      have heq : (fun p : E3 × E3 =>
            (density φ' p.1 * density φ' p.2 - ∑ σ, ∑ τ, ‖densityMatrix φ' p.1 σ p.2 τ‖ ^ 2) / dist p.1 p.2) =
          fun p => density φ' p.1 * density φ' p.2 / dist p.1 p.2 -
            ∑ σ, ∑ τ, ‖densityMatrix φ' p.1 σ p.2 τ‖ ^ 2 / dist p.1 p.2 := by
        ext p; simp only [Finset.sum_div, sub_div]
      rw [heq]
      exact (density_prod_integrable hadm'.1 hadm'.1).sub
        (integrable_finset_sum Finset.univ fun σ _ =>
          integrable_finset_sum Finset.univ fun τ _ =>
            densityMatrix_norm_sq_prod_integrable hadm'.1 σ τ)
    have hint_φ : Integrable (fun p : E3 × E3 =>
        (density φ p.1 * density φ p.2 - ∑ σ, ∑ τ, ‖densityMatrix φ p.1 σ p.2 τ‖ ^ 2) / dist p.1 p.2)
        (volume.prod volume) := by
      have heq : (fun p : E3 × E3 =>
            (density φ p.1 * density φ p.2 - ∑ σ, ∑ τ, ‖densityMatrix φ p.1 σ p.2 τ‖ ^ 2) / dist p.1 p.2) =
          fun p => density φ p.1 * density φ p.2 / dist p.1 p.2 -
            ∑ σ, ∑ τ, ‖densityMatrix φ p.1 σ p.2 τ‖ ^ 2 / dist p.1 p.2 := by
        ext p; simp only [Finset.sum_div, sub_div]
      rw [heq]
      exact (density_prod_integrable hadm.1 hadm.1).sub
        (integrable_finset_sum Finset.univ fun σ _ =>
          integrable_finset_sum Finset.univ fun τ _ =>
            densityMatrix_norm_sq_prod_integrable hadm.1 σ τ)
    have hint_φv : Integrable (fun p : E3 × E3 => density φ p.1 * ρv p.2 / dist p.1 p.2) (volume.prod volume) := by
      simpa [density, ρv] using density_prod_integrable hadm.1 hv1_adm.1
    have hint_vφ : Integrable (fun p : E3 × E3 => ρv p.1 * density φ p.2 / dist p.1 p.2) (volume.prod volume) := by
      simpa [density, ρv] using density_prod_integrable hv1_adm.1 hadm.1
    have hint_rhs : Integrable (fun p : E3 × E3 =>
        (2 * density φ p.1 * ρv p.2 + 2 * ρv p.1 * density φ p.2) / dist p.1 p.2) (volume.prod volume) := by
      have heq : (fun p : E3 × E3 =>
            (2 * density φ p.1 * ρv p.2 + 2 * ρv p.1 * density φ p.2) / dist p.1 p.2) =
          fun p => 2 * (density φ p.1 * ρv p.2 / dist p.1 p.2) + 2 * (ρv p.1 * density φ p.2 / dist p.1 p.2) := by
        ext p; ring
      rw [heq]; exact (hint_φv.const_mul 2).add (hint_vφ.const_mul 2)
    rw [← integral_prod _ hint_φ', ← integral_prod _ hint_φ, ← integral_sub hint_φ' hint_φ]
    have hmono := integral_mono (hint_φ'.sub hint_φ) hint_rhs (fun p => hpair_pt p.1 p.2)
    have hsymm : (∫ p : E3 × E3, ρv p.1 * density φ p.2 / dist p.1 p.2) =
        ∫ p : E3 × E3, density φ p.1 * ρv p.2 / dist p.1 p.2 := by
      have hswap := Measure.measurePreserving_swap (μ := (volume : Measure E3)) (ν := (volume : Measure E3))
      have h := hswap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
        (fun p : E3 × E3 => density φ p.1 * ρv p.2 / dist p.1 p.2)
      refine Eq.trans ?_ h
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp [dist_comm, mul_comm]
    have hrhs_eq : (∫ p : E3 × E3,
          (2 * density φ p.1 * ρv p.2 + 2 * ρv p.1 * density φ p.2) / dist p.1 p.2) =
        4 * ∫ x : E3, density φ x * ∫ y : E3, ρv y / dist x y := by
      have heq : (fun p : E3 × E3 =>
            (2 * density φ p.1 * ρv p.2 + 2 * ρv p.1 * density φ p.2) / dist p.1 p.2) =
          fun p => 2 * (density φ p.1 * ρv p.2 / dist p.1 p.2) + 2 * (ρv p.1 * density φ p.2 / dist p.1 p.2) := by
        ext p; ring
      have hadd := integral_add (hint_φv.const_mul 2) (hint_vφ.const_mul 2)
      have hip := integral_prod (fun p : E3 × E3 => density φ p.1 * ρv p.2 / dist p.1 p.2) hint_φv
      dsimp only at hip
      rw [heq, show (∫ p : E3 × E3, 2 * (density φ p.1 * ρv p.2 / dist p.1 p.2) + 2 * (ρv p.1 * density φ p.2 / dist p.1 p.2)) =
          (∫ p : E3 × E3, 2 * (density φ p.1 * ρv p.2 / dist p.1 p.2)) +
          (∫ p : E3 × E3, 2 * (ρv p.1 * density φ p.2 / dist p.1 p.2)) from hadd,
        integral_const_mul, integral_const_mul, hsymm]
      rw [show (2 * ∫ a : E3 × E3, density φ a.1 * ρv a.2 / dist a.1 a.2) +
            2 * (∫ p : E3 × E3, density φ p.1 * ρv p.2 / dist p.1 p.2) =
          4 * ∫ z : E3 × E3, density φ z.1 * ρv z.2 / dist z.1 z.2 by ring,
        show (∫ z : E3 × E3, density φ z.1 * ρv z.2 / dist z.1 z.2) =
          ∫ x : E3, ∫ y : E3, density φ x * ρv y / dist x y from hip]
      have hpull : (∫ x : E3, ∫ y : E3, density φ x * ρv y / dist x y) =
          ∫ x : E3, density φ x * ∫ y : E3, ρv y / dist x y := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        have : (fun y : E3 => density φ x * ρv y / dist x y) = fun y => density φ x * (ρv y / dist x y) := by
          ext y; ring
        rw [this, integral_const_mul]
      rw [hpull]
    have hdens_int : Integrable (density φ) :=
      integrable_sum_univ_real (fun i x => ∑ σ : Fin 2, ‖φ i x σ‖ ^ 2) fun i =>
        integrable_sum_univ_real (fun σ x => ‖φ i x σ‖ ^ 2) fun σ =>
          memLp_two_integrable_norm_sq (hadm.1 i σ).1
    have hdens_val : ∫ x : E3, density φ x = (k : ℝ) := by
      unfold density
      rw [integral_sum_univ_real (fun i x => ∑ σ : Fin 2, ‖φ i x σ‖ ^ 2) fun i =>
        integrable_sum_univ_real (fun σ x => ‖φ i x σ‖ ^ 2) fun σ =>
          memLp_two_integrable_norm_sq (hadm.1 i σ).1]
      have h1 : ∀ i : Fin k, (∫ x : E3, ∑ σ : Fin 2, ‖φ i x σ‖ ^ 2) =
          ∑ σ : Fin 2, ∫ x : E3, ‖φ i x σ‖ ^ 2 := fun i =>
        integral_sum_univ_real (fun σ x => ‖φ i x σ‖ ^ 2) fun σ => memLp_two_integrable_norm_sq (hadm.1 i σ).1
      simp_rw [h1]
      exact sum_norm_sq_eq_card hadm
    have hbound_x : (∫ x : E3, density φ x * ∫ y : E3, ρv y / dist x y) ≤ (k : ℝ) * Real.sqrt Kv := by
      have hint_x : Integrable (fun x : E3 => density φ x * ∫ y : E3, ρv y / dist x y) := by
        have h1 := hint_φv.integral_prod_left
        refine h1.congr (Eventually.of_forall fun x => ?_)
        dsimp only
        have : (fun y : E3 => density φ x * ρv y / dist x y) = fun y => density φ x * (ρv y / dist x y) := by
          ext y; ring
        rw [this, integral_const_mul]
      have h2 := integral_mono hint_x (hdens_int.mul_const (Real.sqrt Kv)) fun x =>
        mul_le_mul_of_nonneg_left (hv_coul x)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [integral_mul_const, hdens_val] at h2
      exact h2
    change (∫ a : E3 × E3,
        (density φ' a.1 * density φ' a.2 - ∑ σ, ∑ τ, ‖densityMatrix φ' a.1 σ a.2 τ‖ ^ 2) / dist a.1 a.2 -
        (density φ a.1 * density φ a.2 - ∑ σ, ∑ τ, ‖densityMatrix φ a.1 σ a.2 τ‖ ^ 2) / dist a.1 a.2 ∂volume.prod volume) ≤
      ∫ p : E3 × E3, (2 * density φ p.1 * ρv p.2 + 2 * ρv p.1 * density φ p.2) / dist p.1 p.2 at hmono
    linarith only [hmono, hrhs_eq, hbound_x]
  have hsqrt_le : Real.sqrt Kv ≤ Real.sqrt (2 * Kp n) := Real.sqrt_le_sqrt hKv_le
  refine ⟨φ', g', hadm', ?_⟩
  unfold hfEnergy
  have hincr : Kv / 2 + 2 * (k : ℝ) * Real.sqrt Kv ≤ η := by
    have h1 : Kv / 2 ≤ Kp n := by linarith
    have h2 : 2 * (k : ℝ) * Real.sqrt Kv ≤ 2 * (k : ℝ) * Real.sqrt (2 * Kp n) :=
      mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    linarith [h1, h2, herr_le]
  linarith [h1body_le, hpair_le, hincr]

-- Induction: any admissible k-orbital family (k ≤ M) has energy ≥ every lower bound b on M-orbital families
theorem hf_energy_ge_of_card_le {M k : ℕ} {Z b : ℝ} (hZ : 0 ≤ Z) (hkm : k ≤ M)
    (hlb : ∀ (φ : Fin M → E3 → Fin 2 → ℂ) (g : Fin M → Fin 2 → Fin 3 → E3 → ℂ),
      IsAdmissible φ g → b ≤ hfEnergy Z φ g)
    {φ : Fin k → E3 → Fin 2 → ℂ} {g : Fin k → Fin 2 → Fin 3 → E3 → ℂ}
    (hadm : IsAdmissible φ g) :
    b ≤ hfEnergy Z φ g := by
  -- Induction on d: for any k, k + d = M implies b ≤ hfEnergy Z φ g
  have hpad : ∀ (d : ℕ) (k0 : ℕ) (φ0 : Fin k0 → E3 → Fin 2 → ℂ) (g0 : Fin k0 → Fin 2 → Fin 3 → E3 → ℂ),
      IsAdmissible φ0 g0 → k0 + d = M → ∀ η : ℝ, 0 < η →
      ∃ (ψ : Fin M → E3 → Fin 2 → ℂ) (h : Fin M → Fin 2 → Fin 3 → E3 → ℂ),
        IsAdmissible ψ h ∧ hfEnergy Z ψ h ≤ hfEnergy Z φ0 g0 + η := by
    intro d
    induction d with
    | zero =>
      intro k0 φ0 g0 hadm0 hkd η hη
      have hkm0 : k0 = M := by omega
      subst hkm0
      exact ⟨φ0, g0, hadm0, by linarith⟩
    | succ d ih =>
      intro k0 φ0 g0 hadm0 hkd η hη
      obtain ⟨ψ1, h1, hadm1, hE1⟩ := hf_energy_antitone_step hZ hadm0 (by linarith : 0 < η / 2)
      obtain ⟨ψ2, h2, hadm2, hE2⟩ := ih (k0 + 1) ψ1 h1 hadm1 (by omega) (η / 2) (by linarith)
      exact ⟨ψ2, h2, hadm2, by linarith⟩
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ψ, h, hadm_ψ, hE_ψ⟩ := hpad (M - k) k φ g hadm (Nat.add_sub_of_le hkm) η hη
  exact (hlb ψ h hadm_ψ).trans hE_ψ


-- =========================================================================
-- Section 8: Main Theorem (Direct Method -> Lieb -> Antitone Step)
-- =========================================================================

theorem hf_h1_main : OMA.R_hartree_fock_binds_a_negative_atomic_ion_R1.H1 := by
  intro M N Z a b hM hN hZ hab ⟨φ_init, g_init, hadm_init, hE_init⟩ hlb
  have hZ_nn : 0 ≤ Z := by rw [hZ]; exact Nat.cast_nonneg M
  let S : Set ℝ := {e : ℝ | ∃ (φ : Fin N → E3 → Fin 2 → ℂ) (g : Fin N → Fin 2 → Fin 3 → E3 → ℂ),
    IsAdmissible φ g ∧ hfEnergy Z φ g = e}
  have hS_ne : S.Nonempty := ⟨hfEnergy Z φ_init g_init, φ_init, g_init, hadm_init, rfl⟩
  have hS_bdd : BddBelow S := hf_bddBelow hZ_nn
  let E0 : ℝ := sInf S
  have hE0_le_a : E0 ≤ a := le_trans (csInf_le hS_bdd ⟨φ_init, g_init, hadm_init, rfl⟩) hE_init
  -- Step 1: Minimizing sequence with hfEnergy Z (φ n) (g n) ≤ E0 + 1 / (n + 1)
  have hmin_seq : ∀ n : ℕ, ∃ (φ : Fin N → E3 → Fin 2 → ℂ) (g : Fin N → Fin 2 → Fin 3 → E3 → ℂ),
      IsAdmissible φ g ∧ hfEnergy Z φ g < E0 + 1 / ((n : ℝ) + 1) := fun n => by
    have hlt : E0 < E0 + 1 / ((n : ℝ) + 1) := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨e, ⟨φ, g, hadm, rfl⟩, he⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨φ, g, hadm, he⟩
  choose φ g hadm hE_lt using hmin_seq
  -- Energy converges to E0
  have hE_ge : ∀ n, E0 ≤ hfEnergy Z (φ n) (g n) := fun n =>
    csInf_le hS_bdd ⟨φ n, g n, hadm n, rfl⟩
  have hE_tend : Tendsto (fun n => hfEnergy Z (φ n) (g n)) atTop (nhds E0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      hE_ge (fun n => (hE_lt n).le)
  -- Uniform H¹ bounds from coercivity
  let K : ℝ := 4 * (E0 + 1 + (N : ℝ) * Z ^ 2)
  have hK_tot : ∀ n, ∑ i : Fin N, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x, ‖g n i σ α x‖ ^ 2 ≤ K := fun n => by
    have hc := hf_coercivity hZ_nn (hadm n)
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact div_le_one_of_le₀ this (by positivity)
    linarith [hE_lt n]
  have hK_nn : 0 ≤ K := le_trans
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun α _ =>
      integral_nonneg fun _ => sq_nonneg _) (hK_tot 0)
  have hK_iσ : ∀ n i σ, ∑ α : Fin 3, ∫ x, ‖g n i σ α x‖ ^ 2 ≤ K := fun n i σ =>
    le_trans
      (Finset.single_le_sum (f := fun σ' : Fin 2 => ∑ α : Fin 3, ∫ x, ‖g n i σ' α x‖ ^ 2)
        (fun σ' _ => Finset.sum_nonneg fun α _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ σ))
      (le_trans
        (Finset.single_le_sum (f := fun i' : Fin N => ∑ σ' : Fin 2, ∑ α : Fin 3, ∫ x, ‖g n i' σ' α x‖ ^ 2)
          (fun i' _ => Finset.sum_nonneg fun σ' _ => Finset.sum_nonneg fun α _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i))
        (hK_tot n))
  have hK_iσα : ∀ n i σ α, ∫ x, ‖g n i σ α x‖ ^ 2 ≤ K := fun n i σ α =>
    le_trans
      (Finset.single_le_sum (f := fun α' : Fin 3 => ∫ x, ‖g n i σ α' x‖ ^ 2)
        (fun α' _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ α))
      (hK_iσ n i σ)
  have hM_iσ : ∀ n i σ, ∫ x, ‖φ n i x σ‖ ^ 2 ≤ 1 := fun n i σ => by
    have hdiag := (hadm n).2 i i
    simp only [if_true] at hdiag
    have hre := congrArg Complex.re hdiag
    have h1 : (∑ σ' : Fin 2, ∫ x, starRingEnd ℂ (φ n i x σ') * φ n i x σ').re =
        ∑ σ' : Fin 2, ∫ x, ‖φ n i x σ'‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun σ' _ => ?_
      have heq : (fun x => starRingEnd ℂ (φ n i x σ') * φ n i x σ') = fun x => ((‖φ n i x σ'‖ ^ 2 : ℝ) : ℂ) := by
        ext x; rw [norm_sq_ofReal_eq_conj_mul]
      rw [heq, integral_complex_ofReal]; rfl
    rw [h1, Complex.one_re] at hre
    have hle := Finset.single_le_sum (f := fun σ' : Fin 2 => ∫ x, ‖φ n i x σ'‖ ^ 2)
      (fun σ' _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ σ)
    linarith
  -- Step 2: Weak sequential compactness in L² for φ and all weak gradient components
  let uφ : Fin N → Fin 2 → ℕ → L2E3 := fun i σ n => ((hadm n).1 i σ).1.toLp (fun x => φ n i x σ)
  let ug : Fin N → Fin 2 → Fin 3 → ℕ → L2E3 := fun i σ α n => ((hadm n).1 i σ).2.1 α |>.toLp (g n i σ α)
  -- Pack into a single Fin (N * 2 + N * 2 * 3) family? Even simpler: nest two calls to hilbert_weak_seq_compact_fin!
  let uφ_flat : Fin (N * 2) → ℕ → L2E3 := fun p n =>
    uφ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 n
  have hbd_φ : ∀ p n, ‖uφ_flat p n‖ ≤ 1 := fun p n => by
    have hsq : ‖uφ_flat p n‖ ^ 2 ≤ 1 ^ 2 := by
      dsimp only [uφ_flat, uφ]
      rw [l2_norm_sq_eq_integral ((hadm n).1 _ _).1]; simpa using hM_iσ n _ _
    nlinarith [norm_nonneg (uφ_flat p n)]
  obtain ⟨σ1, vφ_flat, hσ1, _, hvφ_flat⟩ :=
    hilbert_weak_seq_compact_fin (N * 2) uφ_flat (by norm_num) hbd_φ
  let ug_flat : Fin (N * 2 * 3) → ℕ → L2E3 := fun q k =>
    let p := (finProdFinEquiv.symm q).1
    let α := (finProdFinEquiv.symm q).2
    ug (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 α (σ1 k)
  have hbd_g : ∀ q k, ‖ug_flat q k‖ ≤ Real.sqrt K := fun q k => by
    have hsq : ‖ug_flat q k‖ ^ 2 ≤ (Real.sqrt K) ^ 2 := by
      dsimp only [ug_flat, ug]
      rw [Real.sq_sqrt hK_nn, l2_norm_sq_eq_integral (((hadm (σ1 k)).1 _ _).2.1 _)]
      exact hK_iσα (σ1 k) _ _ _
    nlinarith [norm_nonneg (ug_flat q k), Real.sqrt_nonneg K]
  obtain ⟨σ2, vg_flat, hσ2, _, hvg_flat⟩ :=
    hilbert_weak_seq_compact_fin (N * 2 * 3) ug_flat (Real.sqrt_nonneg K) hbd_g
  let τ : ℕ → ℕ := σ1 ∘ σ2
  have hτ : StrictMono τ := hσ1.comp hσ2
  let vφ : Fin N → Fin 2 → L2E3 := fun i σ => vφ_flat (finProdFinEquiv (i, σ))
  let vg : Fin N → Fin 2 → Fin 3 → L2E3 := fun i σ α =>
    vg_flat (finProdFinEquiv (finProdFinEquiv (i, σ), α))
  let φ0 : Fin N → E3 → Fin 2 → ℂ := fun i x σ => (vφ i σ : E3 → ℂ) x
  let g0 : Fin N → Fin 2 → Fin 3 → E3 → ℂ := fun i σ α x => (vg i σ α : E3 → ℂ) x
  have hwf_φ : ∀ i σ (w : L2E3),
      Tendsto (fun k => @inner ℂ L2E3 _ w (uφ i σ (τ k))) atTop (nhds (@inner ℂ L2E3 _ w (vφ i σ))) := fun i σ w => by
    have h := (hvφ_flat (finProdFinEquiv (i, σ)) w).comp hσ2.tendsto_atTop
    convert h using 1
    ext k
    dsimp only [uφ_flat, τ, Function.comp_def]
    rw [finProdFinEquiv.symm_apply_apply]
  have hwf_g : ∀ i σ α (w : L2E3),
      Tendsto (fun k => @inner ℂ L2E3 _ w (ug i σ α (τ k))) atTop (nhds (@inner ℂ L2E3 _ w (vg i σ α))) := fun i σ α w => by
    have h := hvg_flat (finProdFinEquiv (finProdFinEquiv (i, σ), α)) w
    convert h using 1
    ext k
    dsimp only [ug_flat, τ, Function.comp_def]
    rw [finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]
  -- Step 3: Limit (φ0, g0) is in H¹
  have hH1_0 : ∀ i σ, IsH1 (fun x => φ0 i x σ) (g0 i σ) := fun i σ =>
    isH1_of_weak_limit (fun k => (hadm (τ k)).1 i σ)
      (fun k => uφ i σ (τ k)) (fun k α => ug i σ α (τ k)) (vφ i σ) (vg i σ)
      (fun k => ((hadm (τ k)).1 i σ).1.coeFn_toLp)
      (fun k α => (((hadm (τ k)).1 i σ).2.1 α).coeFn_toLp)
      (EventuallyEq.rfl) (fun _ => EventuallyEq.rfl)
      (hwf_φ i σ) (hwf_g i σ)
  -- Step 4: Strong L² convergence on balls, nuclear convergence, and a.e. subsequence
  have hL2_ball : ∀ (R : ℝ) i σ,
      Tendsto (fun k => ∫ x in Metric.closedBall (0 : E3) R, ‖φ (τ k) i x σ - φ0 i x σ‖ ^ 2) atTop (nhds 0) :=
    fun R i σ => h1_strong_L2_ball (fun k => (hadm (τ k)).1 i σ) (hH1_0 i σ)
      (fun k => uφ i σ (τ k)) (vφ i σ)
      (fun k => ((hadm (τ k)).1 i σ).1.coeFn_toLp) EventuallyEq.rfl
      (hwf_φ i σ) zero_le_one hK_nn (fun k => hM_iσ (τ k) i σ) (fun k => hK_iσ (τ k) i σ) R
  have hnuc_tend : ∀ i σ,
      Tendsto (fun k => ∫ x, ‖φ (τ k) i x σ‖ ^ 2 / ‖x‖) atTop (nhds (∫ x, ‖φ0 i x σ‖ ^ 2 / ‖x‖)) :=
    fun i σ => nuclear_tendsto_of_h1_weak (fun k => (hadm (τ k)).1 i σ) (hH1_0 i σ)
      (fun k => uφ i σ (τ k)) (vφ i σ)
      (fun k => ((hadm (τ k)).1 i σ).1.coeFn_toLp) EventuallyEq.rfl
      (hwf_φ i σ) zero_le_one hK_nn (fun k => hM_iσ (τ k) i σ) (fun k => hK_iσ (τ k) i σ)
  obtain ⟨ρ, hρ_mono, hae⟩ := exists_ae_subseq_from_L2_balls
    (fun k i σ => ((hadm (τ k)).1 i σ).1) (fun i σ => (hH1_0 i σ).1) hL2_ball
  let ι : ℕ → ℕ := τ ∘ ρ
  -- Step 5: Kinetic norms converge along a further subsequence (bounded in [0, K])
  let kin : ℕ → Fin N → Fin 2 → Fin 3 → ℝ := fun k i σ α => ∫ x, ‖g (ι k) i σ α x‖ ^ 2
  let pairSeq : ℕ → ℝ := fun k =>
    ∫ x, ∫ y, (density (φ (ι k)) x * density (φ (ι k)) y -
      ∑ σ, ∑ τ', ‖densityMatrix (φ (ι k)) x σ y τ'‖ ^ 2) / dist x y
  -- Compactness of pairSeq and each kin term
  have hpair_bd : ∀ k, 0 ≤ pairSeq k ∧ pairSeq k ≤ 2 * (E0 + 1 + (N : ℝ) * Z ^ 2) := fun k => by
    refine ⟨hf_pair_energy_nonneg (φ (ι k)), ?_⟩
    have hc := hf_coercivity hZ_nn (hadm (ι k))
    have h1 : 1 / ((ι k : ℝ) + 1) ≤ 1 := by
      have : (1 : ℝ) ≤ (ι k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (ι k)]
      exact div_le_one_of_le₀ this (by positivity)
    have hkin_nn : 0 ≤ ∑ i : Fin N, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x, ‖g (ι k) i σ α x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        integral_nonneg fun _ => sq_nonneg _
    have hnuc_sum : ∑ i : Fin N, ∑ σ : Fin 2, ∫ x, Z / ‖x‖ * ‖φ (ι k) i x σ‖ ^ 2 ≤
        (1 / 4 : ℝ) * (∑ i : Fin N, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x, ‖g (ι k) i σ α x‖ ^ 2) + (N : ℝ) * Z ^ 2 := by
      have h1i : ∀ i σ, ∫ x, Z / ‖x‖ * ‖φ (ι k) i x σ‖ ^ 2 ≤
          (1 / 4 : ℝ) * (∑ α, ∫ x, ‖g (ι k) i σ α x‖ ^ 2) + Z ^ 2 * ∫ x, ‖φ (ι k) i x σ‖ ^ 2 := fun i σ => by
        by_cases hZ0 : Z = 0
        · subst hZ0
          simp only [zero_div, zero_mul, integral_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
          exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
        · have hcb := (coulomb_grad_bound_param ((hadm (ι k)).1 i σ) (0 : E3) (c := 2 * Z)
            (by have := lt_of_le_of_ne hZ_nn (Ne.symm hZ0); linarith)).2
          simp_rw [sub_zero] at hcb
          have hlhs : ∫ x, Z / ‖x‖ * ‖φ (ι k) i x σ‖ ^ 2 = Z * ∫ x, ‖φ (ι k) i x σ‖ ^ 2 / ‖x‖ := by
            rw [show (fun x : E3 => Z / ‖x‖ * ‖φ (ι k) i x σ‖ ^ 2) = fun x => Z * (‖φ (ι k) i x σ‖ ^ 2 / ‖x‖) by ext x; ring,
                integral_const_mul]
          rw [hlhs]
          have hmul := mul_le_mul_of_nonneg_left hcb hZ_nn
          have halg := nuc_alg Z (∫ x, ‖φ (ι k) i x σ‖ ^ 2) (∑ α, ∫ x, ‖g (ι k) i σ α x‖ ^ 2) hZ0
          linarith only [hlhs, hmul, halg]
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => h1i i σ
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
      rw [sum_norm_sq_eq_card (hadm (ι k))] at hs
      linarith only [hs]
    have hsplit : hfEnergy Z (φ (ι k)) (g (ι k)) =
        (1 / 2 : ℝ) * (∑ i : Fin N, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x, ‖g (ι k) i σ α x‖ ^ 2) -
        (∑ i : Fin N, ∑ σ : Fin 2, ∫ x, Z / ‖x‖ * ‖φ (ι k) i x σ‖ ^ 2) +
        (1 / 2 : ℝ) * pairSeq k := by
      unfold hfEnergy
      congr 1
      have hterm : ∀ i σ, ∫ x, ((∑ α, ‖g (ι k) i σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖φ (ι k) i x σ‖ ^ 2) =
          (1 / 2 : ℝ) * (∑ α, ∫ x, ‖g (ι k) i σ α x‖ ^ 2) - ∫ x, Z / ‖x‖ * ‖φ (ι k) i x σ‖ ^ 2 := fun i σ => by
        have hkf : Integrable (fun x => (∑ α, ‖g (ι k) i σ α x‖ ^ 2) / 2) :=
          (integrable_sum_univ_real (fun α x => ‖g (ι k) i σ α x‖ ^ 2) fun α => memLp_two_integrable_norm_sq (((hadm (ι k)).1 i σ).2.1 α)).div_const 2
        have hnf : Integrable (fun x => Z / ‖x‖ * ‖φ (ι k) i x σ‖ ^ 2) := by
          have h0 := (coulomb_grad_bound ((hadm (ι k)).1 i σ) (0 : E3)).1
          rw [show (fun x : E3 => Z / ‖x‖ * ‖φ (ι k) i x σ‖ ^ 2) = fun x => Z * (‖φ (ι k) i x σ‖ ^ 2 / dist x 0) by ext x; simp [dist_zero_right]; ring]
          exact h0.const_mul Z
        rw [integral_sub hkf hnf, integral_div, integral_sum_univ_real (fun α x => ‖g (ι k) i σ α x‖ ^ 2) fun α => memLp_two_integrable_norm_sq (((hadm (ι k)).1 i σ).2.1 α)]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith [hE_lt (ι k)]
  have hpair_compact : IsCompact (Set.Icc (0 : ℝ) (2 * (E0 + 1 + (N : ℝ) * Z ^ 2))) := isCompact_Icc
  obtain ⟨Lpair, _, ν1, hν1, hpair_lim⟩ := hpair_compact.tendsto_subseq hpair_bd
  -- Extract one common subsequence for all (i, σ, α) simultaneously via compactness of the finite product
  have hkin_all : ∃ (μs : ℕ → ℕ) (Lkin : Fin N → Fin 2 → Fin 3 → ℝ), StrictMono μs ∧
      ∀ i σ α, Tendsto (fun k => ∫ x, ‖g (ι (ν1 (μs k))) i σ α x‖ ^ 2) atTop (nhds (Lkin i σ α)) := by
    let Sprod : Set (Fin N → Fin 2 → Fin 3 → ℝ) :=
      Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc 0 K
    have hcp : IsCompact Sprod := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have hmem : ∀ k, (fun i σ α => ∫ x, ‖g (ι (ν1 k)) i σ α x‖ ^ 2) ∈ Sprod := fun k _ _ _ _ _ _ =>
      ⟨integral_nonneg fun _ => sq_nonneg _, hK_iσα (ι (ν1 k)) _ _ _⟩
    obtain ⟨Lkin, _, μs, hμs, hL⟩ := hcp.tendsto_subseq hmem
    refine ⟨μs, Lkin, hμs, fun i σ α => ?_⟩
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hL i) σ) α
  obtain ⟨μs, Lkin, hμs, hLkin⟩ := hkin_all
  have hkin_lsc : ∑ i : Fin N, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x, ‖g0 i σ α x‖ ^ 2 ≤
      ∑ i : Fin N, ∑ σ : Fin 2, ∑ α : Fin 3, Lkin i σ α := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun α _ => ?_
    have h1 := l2_norm_sq_weak_lsc (u := fun k => ug i σ α (ι (ν1 (μs k)))) (v := vg i σ α) (L := Lkin i σ α)
      (fun w => (hwf_g i σ α w).comp (hρ_mono.comp (hν1.comp hμs)).tendsto_atTop)
      ((hLkin i σ α).congr fun k => (l2_norm_sq_eq_integral (((hadm (ι (ν1 (μs k)))).1 i σ).2.1 α)).symm)
    have hv_eq : ‖vg i σ α‖ ^ 2 = ∫ x, ‖g0 i σ α x‖ ^ 2 := by
      have h := l2_norm_sq_eq_integral ((hH1_0 i σ).2.1 α)
      have hto : ((hH1_0 i σ).2.1 α).toLp (g0 i σ α) = vg i σ α := by
        apply Lp.ext; exact ((hH1_0 i σ).2.1 α).coeFn_toLp
      rwa [hto] at h
    linarith
  -- Step 6: Pair energy weak lower semicontinuity
  have hpair_prod_int : ∀ (ψ : Fin N → E3 → Fin 2 → ℂ) (h : Fin N → Fin 2 → Fin 3 → E3 → ℂ),
      (∀ i σ, IsH1 (fun x => ψ i x σ) (h i σ)) →
      Integrable (fun p : E3 × E3 =>
        (density ψ p.1 * density ψ p.2 - ∑ σ, ∑ τ', ‖densityMatrix ψ p.1 σ p.2 τ'‖ ^ 2) / dist p.1 p.2)
        (volume.prod volume) := fun ψ h hH => by
    have hd := density_prod_integrable hH hH
    have he : Integrable (fun p : E3 × E3 => ∑ σ, ∑ τ', ‖densityMatrix ψ p.1 σ p.2 τ'‖ ^ 2 / dist p.1 p.2) (volume.prod volume) :=
      integrable_finsetSum Finset.univ fun σ _ =>
        integrable_finsetSum Finset.univ fun τ' _ =>
          densityMatrix_norm_sq_prod_integrable hH σ τ'
    exact (hd.sub he).congr (Eventually.of_forall fun p => by
      dsimp only [Pi.sub_apply]; simp only [Finset.sum_div, sub_div])
  have hpair_lsc : ∫ x, ∫ y,
      (density φ0 x * density φ0 y - ∑ σ, ∑ τ', ‖densityMatrix φ0 x σ y τ'‖ ^ 2) / dist x y ≤ Lpair :=
    pair_energy_weak_lsc
      (fun k => hpair_prod_int (φ (ι (ν1 (μs k)))) (g (ι (ν1 (μs k)))) (hadm (ι (ν1 (μs k)))).1)
      (hpair_prod_int φ0 g0 hH1_0)
      (fun i σ => by
        filter_upwards [hae i σ] with x hx
        exact hx.comp (hν1.comp hμs).tendsto_atTop)
      (hpair_lim.comp hμs.tendsto_atTop)
  -- Step 7: Combine kinetic + nuclear + pair to get hfEnergy Z φ0 g0 ≤ E0
  have hE0_lim : (1 / 2 : ℝ) * (∑ i : Fin N, ∑ σ : Fin 2, ∑ α : Fin 3, Lkin i σ α) -
      (∑ i : Fin N, ∑ σ : Fin 2, ∫ x, Z / ‖x‖ * ‖φ0 i x σ‖ ^ 2) + (1 / 2 : ℝ) * Lpair = E0 := by
    have hkin_t : Tendsto (fun k => (1 / 2 : ℝ) * ∑ i : Fin N, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x, ‖g (ι (ν1 (μs k))) i σ α x‖ ^ 2)
        atTop (nhds ((1 / 2 : ℝ) * ∑ i : Fin N, ∑ σ : Fin 2, ∑ α : Fin 3, Lkin i σ α)) :=
      (tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun σ _ =>
        tendsto_finsetSum Finset.univ fun α _ => hLkin i σ α).const_mul (1 / 2)
    have hnuc_t : Tendsto (fun k => ∑ i : Fin N, ∑ σ : Fin 2, ∫ x, Z / ‖x‖ * ‖φ (ι (ν1 (μs k))) i x σ‖ ^ 2)
        atTop (nhds (∑ i : Fin N, ∑ σ : Fin 2, ∫ x, Z / ‖x‖ * ‖φ0 i x σ‖ ^ 2)) := by
      refine tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun σ _ => ?_
      have h := ((hnuc_tend i σ).comp (hρ_mono.comp (hν1.comp hμs)).tendsto_atTop).const_mul Z
      have heq_f : ∀ (ψ : E3 → ℂ), Z * (∫ x, ‖ψ x‖ ^ 2 / ‖x‖) = ∫ x, Z / ‖x‖ * ‖ψ x‖ ^ 2 := fun ψ => by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => by ring)
      rw [heq_f (fun x => φ0 i x σ)] at h
      exact h.congr fun k => heq_f (fun x => φ (ι (ν1 (μs k))) i x σ)
    have hpair_t : Tendsto (fun k => (1 / 2 : ℝ) * pairSeq (ν1 (μs k))) atTop (nhds ((1 / 2 : ℝ) * Lpair)) :=
      (hpair_lim.comp hμs.tendsto_atTop).const_mul (1 / 2)
    have hcomb := (hkin_t.sub hnuc_t).add hpair_t
    have heq_seq : ∀ k, hfEnergy Z (φ (ι (ν1 (μs k)))) (g (ι (ν1 (μs k)))) =
        (1 / 2 : ℝ) * (∑ i : Fin N, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x, ‖g (ι (ν1 (μs k))) i σ α x‖ ^ 2) -
        (∑ i : Fin N, ∑ σ : Fin 2, ∫ x, Z / ‖x‖ * ‖φ (ι (ν1 (μs k))) i x σ‖ ^ 2) +
        (1 / 2 : ℝ) * pairSeq (ν1 (μs k)) := fun k => by
      unfold hfEnergy; congr 1
      have hterm : ∀ i σ, ∫ x, ((∑ α, ‖g (ι (ν1 (μs k))) i σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖φ (ι (ν1 (μs k))) i x σ‖ ^ 2) =
          (1 / 2 : ℝ) * (∑ α, ∫ x, ‖g (ι (ν1 (μs k))) i σ α x‖ ^ 2) - ∫ x, Z / ‖x‖ * ‖φ (ι (ν1 (μs k))) i x σ‖ ^ 2 := fun i σ => by
        have hkf : Integrable (fun x => (∑ α, ‖g (ι (ν1 (μs k))) i σ α x‖ ^ 2) / 2) :=
          (integrable_sum_univ_real (fun α x => ‖g (ι (ν1 (μs k))) i σ α x‖ ^ 2) fun α =>
            memLp_two_integrable_norm_sq (((hadm (ι (ν1 (μs k)))).1 i σ).2.1 α)).div_const 2
        have hnf : Integrable (fun x => Z / ‖x‖ * ‖φ (ι (ν1 (μs k))) i x σ‖ ^ 2) := by
          have h0 := (coulomb_grad_bound ((hadm (ι (ν1 (μs k)))).1 i σ) (0 : E3)).1
          rw [show (fun x : E3 => Z / ‖x‖ * ‖φ (ι (ν1 (μs k))) i x σ‖ ^ 2) =
            fun x => Z * (‖φ (ι (ν1 (μs k))) i x σ‖ ^ 2 / dist x 0) by ext x; simp [dist_zero_right]; ring]
          exact h0.const_mul Z
        rw [integral_sub hkf hnf, integral_div, integral_sum_univ_real (fun α x => ‖g (ι (ν1 (μs k))) i σ α x‖ ^ 2) fun α =>
          memLp_two_integrable_norm_sq (((hadm (ι (ν1 (μs k)))).1 i σ).2.1 α)]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hE_sub := hE_tend.comp (hτ.comp (hρ_mono.comp (hν1.comp hμs))).tendsto_atTop
    exact tendsto_nhds_unique (hcomb.congr fun k => (heq_seq k).symm) hE_sub
  have hE_φ0_eq : hfEnergy Z φ0 g0 =
      (1 / 2 : ℝ) * (∑ i : Fin N, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x, ‖g0 i σ α x‖ ^ 2) -
      (∑ i : Fin N, ∑ σ : Fin 2, ∫ x, Z / ‖x‖ * ‖φ0 i x σ‖ ^ 2) +
      (1 / 2 : ℝ) * ∫ x, ∫ y, (density φ0 x * density φ0 y - ∑ σ, ∑ τ', ‖densityMatrix φ0 x σ y τ'‖ ^ 2) / dist x y := by
    unfold hfEnergy; congr 1
    have hterm : ∀ i σ, ∫ x, ((∑ α, ‖g0 i σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖φ0 i x σ‖ ^ 2) =
        (1 / 2 : ℝ) * (∑ α, ∫ x, ‖g0 i σ α x‖ ^ 2) - ∫ x, Z / ‖x‖ * ‖φ0 i x σ‖ ^ 2 := fun i σ => by
      have hkf : Integrable (fun x => (∑ α, ‖g0 i σ α x‖ ^ 2) / 2) :=
        (integrable_sum_univ_real (fun α x => ‖g0 i σ α x‖ ^ 2) fun α => memLp_two_integrable_norm_sq ((hH1_0 i σ).2.1 α)).div_const 2
      have hnf : Integrable (fun x => Z / ‖x‖ * ‖φ0 i x σ‖ ^ 2) := by
        have h0 := (coulomb_grad_bound (hH1_0 i σ) (0 : E3)).1
        rw [show (fun x : E3 => Z / ‖x‖ * ‖φ0 i x σ‖ ^ 2) = fun x => Z * (‖φ0 i x σ‖ ^ 2 / dist x 0) by ext x; simp [dist_zero_right]; ring]
        exact h0.const_mul Z
      rw [integral_sub hkf hnf, integral_div, integral_sum_univ_real (fun α x => ‖g0 i σ α x‖ ^ 2) fun α => memLp_two_integrable_norm_sq ((hH1_0 i σ).2.1 α)]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hE_φ0_le : hfEnergy Z φ0 g0 ≤ E0 := by linarith
  -- Step 8: Gram matrix 0 ≤ G ≤ I_N and Lieb's variational principle
  have hGram_le : ∀ c : Fin N → ℂ,
      (∑ σ : Fin 2, ∫ x : E3, ‖∑ i : Fin N, c i * φ0 i x σ‖ ^ 2) ≤ ∑ i : Fin N, ‖c i‖ ^ 2 := fun c => by
    have hre_eq : (∑ σ : Fin 2, ∫ x : E3, ‖∑ i : Fin N, c i * φ0 i x σ‖ ^ 2) =
        (∑ i : Fin N, ∑ j : Fin N, starRingEnd ℂ (c i) * c j *
          ∑ σ : Fin 2, ∫ x, starRingEnd ℂ (φ0 i x σ) * φ0 j x σ).re := by
      have h1 : ((∑ σ : Fin 2, ∫ x : E3, ‖∑ i : Fin N, c i * φ0 i x σ‖ ^ 2 : ℝ) : ℂ) =
          ∑ i : Fin N, ∑ j : Fin N, starRingEnd ℂ (c i) * c j *
            ∑ σ : Fin 2, ∫ x, starRingEnd ℂ (φ0 i x σ) * φ0 j x σ := by
        rw [Complex.ofReal_sum]
        have hσ : ∀ σ : Fin 2,
            ((∫ x : E3, ‖∑ i : Fin N, c i * φ0 i x σ‖ ^ 2 : ℝ) : ℂ) =
            ∑ i : Fin N, ∑ j : Fin N, starRingEnd ℂ (c i) * c j *
              ∫ x, starRingEnd ℂ (φ0 i x σ) * φ0 j x σ := fun σ => by
          rw [← integral_complex_ofReal]
          have hpt : (fun x : E3 => ((‖∑ i : Fin N, c i * φ0 i x σ‖ ^ 2 : ℝ) : ℂ)) =
              fun x => ∑ i : Fin N, ∑ j : Fin N,
                starRingEnd ℂ (c i) * c j * (starRingEnd ℂ (φ0 i x σ) * φ0 j x σ) := by
            ext x; rw [norm_sq_ofReal_eq_conj_mul, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp [map_mul]; ring
          rw [hpt, integral_sum_univ_complex _ fun i => integrable_sum_univ_complex _ fun j =>
            (memLp_two_integrable_conj_mul (hH1_0 i σ).1 (hH1_0 j σ).1).const_mul _]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_sum_univ_complex _ fun j => (memLp_two_integrable_conj_mul (hH1_0 i σ).1 (hH1_0 j σ).1).const_mul _]
          refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
        simp_rw [hσ]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      rw [← h1, Complex.ofReal_re]
    rw [hre_eq]
    exact gram_le_one_of_weak_limit (fun i σ k => uφ i σ (τ k)) vφ
      (fun i σ k => ((hadm (τ k)).1 i σ).1.coeFn_toLp) (fun _ _ => EventuallyEq.rfl)
      (fun k => (hadm (τ k)).2) hwf_φ c
  obtain ⟨k, hkN, ψ, hψ, hadm_ψ, hE_ψ⟩ := lieb_variational_principle Z hH1_0 hGram_le
  -- Step 9: Rule out k ≤ M using Step 7 (hf_energy_ge_of_card_le)
  have hk_eq : k = N := by
    by_contra hne
    have hkm : k ≤ M := by omega
    have hb_le : b ≤ hfEnergy Z ψ hψ := hf_energy_ge_of_card_le hZ_nn hkm hlb hadm_ψ
    linarith
  subst hk_eq
  refine ⟨ψ, hψ, hadm_ψ, fun φ' g' hadm' => ?_⟩
  have hle_E0 : E0 ≤ hfEnergy Z φ' g' := csInf_le hS_bdd ⟨φ', g', hadm', rfl⟩
  linarith

end OMA.Proof_hartree_fock_binds_a_negative_atomic_ion_R1_H1

theorem OMA.solution : OMA.R_hartree_fock_binds_a_negative_atomic_ion_R1.H1 :=
  OMA.Proof_hartree_fock_binds_a_negative_atomic_ion_R1_H1.hf_h1_main

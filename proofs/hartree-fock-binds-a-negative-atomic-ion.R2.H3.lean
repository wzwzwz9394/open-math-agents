import OMAReductions.R_hartree_fock_binds_a_negative_atomic_ion_R2

/-!
# Proof of `hartree-fock-binds-a-negative-atomic-ion.R2.H3`

We prove weak-to-strong compactness and energy lower semicontinuity for tight,
kinetically bounded admissible Hartree-Fock sequences `(φ_j, g_j)` for `N ≥ 2` and `Z > 0`:
1. Diagonalization on the closed linear span of the sequence together with orthogonal
   projection (`weak_compact_hilbert`, `weak_compact_fin`) extracts a subsequence along
   which all orbitals `φ_j i · σ` and weak derivatives `g_j i σ α` converge weakly in `L²(ℝ³)`
   to limits `(u, v)`, and weak testing preserves the weak derivative relation (`IsH1 u v`).
2. Using the `H¹` translation estimate (`h1_translate_norm_sq_le`) and bump mollification
   approximation (`h1_mollify_error`), combined with dominated convergence on `closedBall 0 R`
   and the tightness hypothesis outside `closedBall 0 R`, we upgrade weak convergence to
   strong `L²(ℝ³)` convergence (`strong_L2_of_weak_H1_tight`), preserving orthonormality
   (`IsAdmissible u v`).
3. Strong `L²` convergence with uniform `H¹` bounds implies convergence of the nuclear
   attraction integral (`coulomb_tendsto_of_strong_L2_H1` via `coulomb_grad_bound`), while
   weak `L²` lower semicontinuity controls the kinetic energy and product-measure Fatou's
   lemma along an a.e.-convergent subsequence (`exists_ae_subseq_fin`, `two_body_lsc`)
   controls the nonnegative two-body direct-minus-exchange integral.

Attribution: Sections 1–3 (`coulomb_grad_bound_param`, `coulomb_grad_bound`,
`bump_conv_memLp_and_norm_sq_le`, `bump_conv_hasDerivAt_coord`,
`exchange_le_direct_pointwise`, `sum_norm_sq_eq_card`, `density_prod_integrable`,
`densityMatrix_norm_sq_prod_integrable`, and their helper lemmas) are adapted verbatim
from `proofs/hartree-fock-binds-a-negative-atomic-ion.R1.H3.R1.H3.lean` by `@Nyovelt`
(receipt `/r/151604`, merged on `lefttosolve2/open-math-agents` `main`, Apache-2.0 license).
-/

namespace HFR2H3Proof

open MeasureTheory Set Filter Topology
open scoped Convolution InnerProductSpace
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

-- =========================================================================
-- Section 4: Weak Sequential Compactness in Hilbert Space
-- =========================================================================

lemma exists_subseq_tendsto_nat (a : ℕ → ℕ → ℂ) {M : ℝ}
    (hbdd : ∀ m j, ‖a m j‖ ≤ M) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ m : ℕ, ∃ l : ℂ, Tendsto (fun k => a m (ns k)) atTop (𝓝 l) := by
  have hstep : ∀ (m : ℕ) (φ : ℕ → ℕ), StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ l : ℂ, Tendsto (fun k => a m (φ (ψ k))) atTop (𝓝 l) := by
    intro m φ _
    have hmem : ∀ k : ℕ, a m (φ k) ∈ Metric.closedBall (0 : ℂ) M := fun k => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hbdd m (φ k)
    obtain ⟨l, _, ψ, hψ, hl⟩ := (isCompact_closedBall (0 : ℂ) M).tendsto_subseq hmem
    exact ⟨ψ, hψ, l, hl⟩
  let next : ℕ → { φ : ℕ → ℕ // StrictMono φ } → { φ : ℕ → ℕ // StrictMono φ } :=
    fun m φ => ⟨φ.1 ∘ Classical.choose (hstep m φ.1 φ.2),
      φ.2.comp (Classical.choose_spec (hstep m φ.1 φ.2)).1⟩
  let seq : ℕ → { φ : ℕ → ℕ // StrictMono φ } :=
    Nat.rec ⟨id, strictMono_id⟩ next
  have hseq_sub : ∀ m : ℕ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (seq (m + 1)).1 = (seq m).1 ∘ ψ ∧
      ∃ l : ℂ, Tendsto (fun k => a m ((seq (m + 1)).1 k)) atTop (𝓝 l) := by
    intro m
    let ψ := Classical.choose (hstep m (seq m).1 (seq m).2)
    have hψ := Classical.choose_spec (hstep m (seq m).1 (seq m).2)
    exact ⟨ψ, hψ.1, rfl, hψ.2⟩
  have hsub_iter : ∀ (m d k : ℕ), ∃ r : ℕ, k ≤ r ∧ (seq (m + d)).1 k = (seq m).1 r := by
    intro m d
    induction d with
    | zero => intro k; exact ⟨k, le_rfl, rfl⟩
    | succ d ih =>
      intro k
      obtain ⟨ψ, hψ, heq, _⟩ := hseq_sub (m + d)
      have hψk : k ≤ ψ k := hψ.id_le k
      obtain ⟨r, hr, heq'⟩ := ih (ψ k)
      refine ⟨r, hψk.trans hr, ?_⟩
      change (seq (m + d + 1)).1 k = (seq m).1 r
      rw [heq, Function.comp_apply, heq']
  let ns : ℕ → ℕ := fun k => (seq (k + 1)).1 k
  have hns_mono : StrictMono ns := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    obtain ⟨ψ, hψ, heq, _⟩ := hseq_sub (k + 1)
    change (seq (k + 1)).1 k < (seq (k + 2)).1 (k + 1)
    rw [heq, Function.comp_apply]
    have hlt : k < ψ (k + 1) := lt_of_lt_of_le (Nat.lt_succ_self k) (hψ.id_le (k + 1))
    exact (seq (k + 1)).2 hlt
  refine ⟨ns, hns_mono, fun m => ?_⟩
  obtain ⟨_, _, _, l, hl⟩ := hseq_sub m
  refine ⟨l, ?_⟩
  rw [Metric.tendsto_atTop] at hl ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hl ε hε
  refine ⟨max N m, fun k hk => ?_⟩
  have hkm : m ≤ k := le_trans (le_max_right N m) hk
  have hkn : N ≤ k := le_trans (le_max_left N m) hk
  have hEq : k + 1 = (m + 1) + (k - m) := by omega
  obtain ⟨r, hr, hseqr⟩ := hsub_iter (m + 1) (k - m) k
  have hnsk : ns k = (seq (m + 1)).1 r := by
    dsimp only [ns]
    rw [hEq]
    exact hseqr
  rw [hnsk]
  exact hN r (hkn.trans hr)

lemma weak_compact_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (x : ℕ → H) {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ j, ‖x j‖ ≤ M) :
    ∃ (ns : ℕ → ℕ) (u : H), StrictMono ns ∧ ‖u‖ ≤ M ∧
      ∀ w : H, Tendsto (fun k => ⟪x (ns k), w⟫_ℂ) atTop (𝓝 ⟪u, w⟫_ℂ) := by
  have ha_bdd : ∀ m j, ‖⟪x j, x m⟫_ℂ‖ ≤ M * M := fun m j =>
    (norm_inner_le_norm (x j) (x m)).trans (mul_le_mul (hbdd j) (hbdd m) (norm_nonneg _) hM)
  obtain ⟨ns, hns, hconv_gen⟩ :=
    exists_subseq_tendsto_nat (fun m j => ⟪x j, x m⟫_ℂ) ha_bdd
  let S : Submodule ℂ H := Submodule.span ℂ (Set.range x)
  have hconv_S : ∀ w ∈ S, ∃ l : ℂ, Tendsto (fun k => ⟪x (ns k), w⟫_ℂ) atTop (𝓝 l) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m, rfl⟩ := hy
      exact hconv_gen m
    | zero =>
      exact ⟨0, by simp⟩
    | add y z _ _ ihy ihz =>
      obtain ⟨ly, hly⟩ := ihy
      obtain ⟨lz, hlz⟩ := ihz
      refine ⟨ly + lz, ?_⟩
      simp_rw [inner_add_right]
      exact hly.add hlz
    | smul c y _ ihy =>
      obtain ⟨ly, hly⟩ := ihy
      refine ⟨c * ly, ?_⟩
      simp_rw [inner_smul_right]
      exact hly.const_mul c
  let V : Submodule ℂ H := S.topologicalClosure
  have hV_closed : IsClosed (V : Set H) := S.isClosed_topologicalClosure
  have : CompleteSpace V := hV_closed.completeSpace_coe
  have hconv_V : ∀ w ∈ V, ∃ l : ℂ, Tendsto (fun k => ⟪x (ns k), w⟫_ℂ) atTop (𝓝 l) := by
    intro w hw
    refine cauchySeq_tendsto_of_complete ?_
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ : 0 < ε / (3 * (M + 1)) := by positivity
    have hcl : w ∈ closure (S : Set H) := hw
    rw [Metric.mem_closure_iff] at hcl
    obtain ⟨v, hvS, hvw⟩ := hcl (ε / (3 * (M + 1))) hδ
    obtain ⟨lv, hlv⟩ := hconv_S v hvS
    have hcauchy_v := hlv.cauchySeq
    rw [Metric.cauchySeq_iff] at hcauchy_v
    obtain ⟨N, hN⟩ := hcauchy_v (ε / 3) (by positivity)
    refine ⟨N, fun k₁ hk₁ k₂ hk₂ => ?_⟩
    have hv_diff : dist ⟪x (ns k₁), v⟫_ℂ ⟪x (ns k₂), v⟫_ℂ < ε / 3 := hN k₁ hk₁ k₂ hk₂
    have hdiff : ∀ k, ‖⟪x (ns k), w⟫_ℂ - ⟪x (ns k), v⟫_ℂ‖ < ε / 3 := by
      intro k
      rw [← inner_sub_right]
      calc ‖⟪x (ns k), w - v⟫_ℂ‖
          ≤ ‖x (ns k)‖ * ‖w - v‖ := norm_inner_le_norm _ _
        _ ≤ M * ‖w - v‖ := mul_le_mul_of_nonneg_right (hbdd _) (norm_nonneg _)
        _ < (M + 1) * (ε / (3 * (M + 1))) := by
            have hlt : ‖w - v‖ < ε / (3 * (M + 1)) := by simpa [dist_eq_norm] using hvw
            have h1 : M * ‖w - v‖ ≤ (M + 1) * ‖w - v‖ := by nlinarith [norm_nonneg (w - v)]
            have h2 : (M + 1) * ‖w - v‖ < (M + 1) * (ε / (3 * (M + 1))) :=
              mul_lt_mul_of_pos_left hlt (by linarith)
            linarith
        _ = ε / 3 := by field_simp [show (M + 1 : ℝ) ≠ 0 by linarith]
    rw [dist_eq_norm] at hv_diff ⊢
    have htri : ‖⟪x (ns k₁), w⟫_ℂ - ⟪x (ns k₂), w⟫_ℂ‖ ≤
        ‖⟪x (ns k₁), w⟫_ℂ - ⟪x (ns k₁), v⟫_ℂ‖ +
        ‖⟪x (ns k₁), v⟫_ℂ - ⟪x (ns k₂), v⟫_ℂ‖ +
        ‖⟪x (ns k₂), v⟫_ℂ - ⟪x (ns k₂), w⟫_ℂ‖ := by
      calc ‖⟪x (ns k₁), w⟫_ℂ - ⟪x (ns k₂), w⟫_ℂ‖
          = ‖(⟪x (ns k₁), w⟫_ℂ - ⟪x (ns k₁), v⟫_ℂ) +
              ((⟪x (ns k₁), v⟫_ℂ - ⟪x (ns k₂), v⟫_ℂ) +
              (⟪x (ns k₂), v⟫_ℂ - ⟪x (ns k₂), w⟫_ℂ))‖ := by congr 1; ring
        _ ≤ ‖⟪x (ns k₁), w⟫_ℂ - ⟪x (ns k₁), v⟫_ℂ‖ +
              ‖(⟪x (ns k₁), v⟫_ℂ - ⟪x (ns k₂), v⟫_ℂ) +
                (⟪x (ns k₂), v⟫_ℂ - ⟪x (ns k₂), w⟫_ℂ)‖ := norm_add_le _ _
        _ ≤ _ := by
          have hna := norm_add_le (⟪x (ns k₁), v⟫_ℂ - ⟪x (ns k₂), v⟫_ℂ)
            (⟪x (ns k₂), v⟫_ℂ - ⟪x (ns k₂), w⟫_ℂ)
          linarith
    have hsymm : ‖⟪x (ns k₂), v⟫_ℂ - ⟪x (ns k₂), w⟫_ℂ‖ =
        ‖⟪x (ns k₂), w⟫_ℂ - ⟪x (ns k₂), v⟫_ℂ‖ := norm_sub_rev _ _
    linarith [hdiff k₁, hdiff k₂]
  have hconv_all : ∀ w : H, ∃ l : ℂ, Tendsto (fun k => ⟪x (ns k), w⟫_ℂ) atTop (𝓝 l) := by
    intro w
    let w₁ : H := V.starProjection w
    have hw₁ : w₁ ∈ V := Submodule.coe_mem (V.orthogonalProjectionOnto w)
    have hw₂ : w - w₁ ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal w
    obtain ⟨l, hl⟩ := hconv_V w₁ hw₁
    refine ⟨l, ?_⟩
    have heq : ∀ k, ⟪x (ns k), w⟫_ℂ = ⟪x (ns k), w₁⟫_ℂ := by
      intro k
      have hxV : x (ns k) ∈ V := S.le_topologicalClosure (Submodule.subset_span ⟨ns k, rfl⟩)
      have hzero : ⟪x (ns k), w - w₁⟫_ℂ = 0 := hw₂ (x (ns k)) hxV
      rw [inner_sub_right] at hzero
      exact sub_eq_zero.mp hzero
    simp_rw [heq]
    exact hl
  let Lfun : H → ℂ := fun w => Classical.choose (hconv_all w)
  have hL_tendsto : ∀ w : H, Tendsto (fun k => ⟪x (ns k), w⟫_ℂ) atTop (𝓝 (Lfun w)) :=
    fun w => Classical.choose_spec (hconv_all w)
  let Llin : H →ₗ[ℂ] ℂ :=
    { toFun := Lfun
      map_add' := fun w₁ w₂ => by
        have h1 : Tendsto (fun k => ⟪x (ns k), w₁ + w₂⟫_ℂ) atTop (𝓝 (Lfun w₁ + Lfun w₂)) := by
          simp_rw [inner_add_right]
          exact (hL_tendsto w₁).add (hL_tendsto w₂)
        exact tendsto_nhds_unique (hL_tendsto (w₁ + w₂)) h1
      map_smul' := fun c w => by
        have h1 : Tendsto (fun k => ⟪x (ns k), c • w⟫_ℂ) atTop (𝓝 (c * Lfun w)) := by
          simp_rw [inner_smul_right]
          exact (hL_tendsto w).const_mul c
        exact tendsto_nhds_unique (hL_tendsto (c • w)) h1 }
  have hL_bdd : ∀ w : H, ‖Llin w‖ ≤ M * ‖w‖ := by
    intro w
    have hnorm : Tendsto (fun k => ‖⟪x (ns k), w⟫_ℂ‖) atTop (𝓝 ‖Llin w‖) :=
      (hL_tendsto w).norm
    exact le_of_tendsto' hnorm fun k =>
      (norm_inner_le_norm (x (ns k)) w).trans
        (mul_le_mul_of_nonneg_right (hbdd (ns k)) (norm_nonneg w))
  let L : StrongDual ℂ H := Llin.mkContinuous M hL_bdd
  let u : H := (InnerProductSpace.toDual ℂ H).symm L
  have hu_inner : ∀ w : H, ⟪u, w⟫_ℂ = L w := fun w => by
    change ((InnerProductSpace.toDual ℂ H) u) w = L w
    simp [u]
  have hu_norm : ‖u‖ ≤ M := by
    rw [show ‖u‖ = ‖L‖ from by simp [u]]
    exact LinearMap.mkContinuous_norm_le Llin hM hL_bdd
  refine ⟨ns, u, hns, hu_norm, fun w => ?_⟩
  rw [hu_inner w]
  exact hL_tendsto w

lemma weak_compact_fin {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    ∀ (m : ℕ) (x : Fin m → ℕ → H) (M : ℝ), 0 ≤ M → (∀ r j, ‖x r j‖ ≤ M) →
    ∃ (ns : ℕ → ℕ) (u : Fin m → H), StrictMono ns ∧ (∀ r, ‖u r‖ ≤ M) ∧
      ∀ r w, Tendsto (fun k => ⟪x r (ns k), w⟫_ℂ) atTop (𝓝 ⟪u r, w⟫_ℂ)
  | 0, _, _, _, _ => ⟨id, fun r => Fin.elim0 r, strictMono_id, fun r => Fin.elim0 r,
      fun r => Fin.elim0 r⟩
  | m + 1, x, M, hM, hbdd => by
    obtain ⟨ns₁, u₁, hns₁, hu₁, hconv₁⟩ :=
      weak_compact_fin m (fun r => x r.castSucc) M hM (fun r j => hbdd r.castSucc j)
    obtain ⟨ns₂, u₂, hns₂, hu₂, hconv₂⟩ :=
      weak_compact_hilbert (fun k => x (Fin.last m) (ns₁ k)) hM (fun k => hbdd (Fin.last m) (ns₁ k))
    refine ⟨ns₁ ∘ ns₂, Fin.snoc u₁ u₂, hns₁.comp hns₂, ?_, ?_⟩
    · intro r
      refine Fin.lastCases ?_ ?_ r
      · simpa [Fin.snoc_last] using hu₂
      · intro r'; simpa [Fin.snoc_castSucc] using hu₁ r'
    · intro r w
      refine Fin.lastCases ?_ ?_ r
      · simpa [Fin.snoc_last, Function.comp_def] using hconv₂ w
      · intro r'
        simpa [Fin.snoc_castSucc, Function.comp_def] using
          (hconv₁ r' w).comp hns₂.tendsto_atTop

lemma weak_lsc_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x : ℕ → H} {u : H}
    (hconv : Tendsto (fun k => ⟪x k, u⟫_ℂ) atTop (𝓝 ⟪u, u⟫_ℂ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ‖u‖ ^ 2 - ε ≤ ‖x k‖ ^ 2 := by
  intro ε hε
  have hre : Tendsto (fun k => (⟪x k, u⟫_ℂ).re) atTop (𝓝 (‖u‖ ^ 2)) := by
    have h1 := (Complex.continuous_re.tendsto _).comp hconv
    simpa [Function.comp_def, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow,
      Complex.ofReal_re] using h1
  filter_upwards [(tendsto_order.1 hre).1 (‖u‖ ^ 2 - ε / 2) (by linarith)] with k hk
  have hsub : 0 ≤ ‖x k - u‖ ^ 2 := sq_nonneg _
  have hexp : ‖x k - u‖ ^ 2 = ‖x k‖ ^ 2 - 2 * (⟪x k, u⟫_ℂ).re + ‖u‖ ^ 2 := by
    have h := @norm_sub_sq ℂ H _ _ _ (x k) u
    simpa [RCLike.re_to_complex] using h
  linarith

-- =========================================================================
-- Section 5: H¹ Translation Estimate and Mollification L² Approximation
-- =========================================================================

lemma interval_sq_integral_le {φ : ℝ → ℝ} (hφ : Continuous φ) :
    (∫ t in (0 : ℝ)..1, φ t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (φ t) ^ 2 := by
  set c : ℝ := ∫ t in (0 : ℝ)..1, φ t
  have h1 : IntervalIntegrable φ volume 0 1 := hφ.intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun t => (φ t) ^ 2) volume 0 1 := (hφ.pow 2).intervalIntegrable 0 1
  have h3 : IntervalIntegrable (fun _ => c ^ 2) volume 0 1 := continuous_const.intervalIntegrable 0 1
  have h4 : IntervalIntegrable (fun t => 2 * c * φ t) volume 0 1 := h1.const_mul (2 * c)
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (φ t - c) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  have hexp : (fun t : ℝ => (φ t - c) ^ 2) = fun t => ((φ t) ^ 2 - 2 * c * φ t) + c ^ 2 := by
    ext t; ring
  rw [hexp, intervalIntegral.integral_add (h2.sub h4) h3,
    intervalIntegral.integral_sub h2 h4, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hnonneg
  simp only [sub_zero, smul_eq_mul, one_mul] at hnonneg
  nlinarith

lemma bump_conv_translate_norm_sq_le (b : ContDiffBump (0 : E3)) {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ}
    (hf : IsH1 f g) (y : E3) :
    let η : E3 → ℝ := b.normed volume
    let w : E3 → ℂ := η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
    (∫ x : E3, ‖w (x - y) - w x‖ ^ 2) ≤ ‖y‖ ^ 2 * (∑ α : Fin 3, ∫ x : E3, ‖g α x‖ ^ 2) := by
  intro η w
  let dw : Fin 3 → E3 → ℂ := fun α => η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g α
  have hη_supp : HasCompactSupport η := b.hasCompactSupport_normed
  have hη_cd : ContDiff ℝ 1 η := b.contDiff_normed
  have hη_cont : Continuous η := b.continuous_normed
  have hdw_cont : ∀ α : Fin 3, Continuous (dw α) := fun α =>
    hη_supp.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hη_cont
      ((hf.2.1 α).locallyIntegrable (by norm_num))
  have hdw_memLp : ∀ α : Fin 3, MemLp (dw α) 2 ∧ (∫ x, ‖dw α x‖ ^ 2) ≤ ∫ x, ‖g α x‖ ^ 2 :=
    fun α => bump_conv_memLp_and_norm_sq_le b (hf.2.1 α)
  have hw_fderiv_single : ∀ (z : E3) (α : Fin 3),
      fderiv ℝ w z (EuclideanSpace.single α (1 : ℝ)) = dw α z := by
    intro z α
    have hfd := hη_supp.hasFDerivAt_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) hη_cd
      (hf.1.locallyIntegrable (by norm_num)) z
    have hline : HasDerivAt (fun t : ℝ => z + t • EuclideanSpace.single α (1 : ℝ))
        (EuclideanSpace.single α (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single α (1 : ℝ))).const_add z
    have h1 : HasDerivAt (fun t : ℝ => w (z + t • EuclideanSpace.single α (1 : ℝ)))
        (fderiv ℝ w z (EuclideanSpace.single α (1 : ℝ))) 0 := by
      have h0 : z + (0 : ℝ) • EuclideanSpace.single α (1 : ℝ) = z := by simp
      have hfd' : HasFDerivAt w (fderiv ℝ w z) (z + (0 : ℝ) • EuclideanSpace.single α (1 : ℝ)) := by
        rw [h0, hfd.fderiv]; exact hfd
      exact hfd'.comp_hasDerivAt 0 hline
    have h2 := bump_conv_hasDerivAt_coord b hf α z
    exact h1.unique h2
  have hw_fderiv_neg : ∀ z : E3,
      fderiv ℝ w z (-y) = -∑ α : Fin 3, (y α : ℝ) • dw α z := by
    intro z
    have hy_decomp : y = ∑ α : Fin 3, (y α : ℝ) • EuclideanSpace.single α (1 : ℝ) := by
      ext β
      simp [EuclideanSpace.single, Pi.single_apply]
    rw [map_neg]
    conv_lhs => rw [hy_decomp]
    rw [map_sum]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul, hw_fderiv_single z α]
  have hpt : ∀ x : E3, ‖w (x - y) - w x‖ ^ 2 ≤
      ‖y‖ ^ 2 * ∫ t in Ioc (0 : ℝ) 1, (∑ α : Fin 3, ‖dw α (x - t • y)‖ ^ 2) := by
    intro x
    let γ : ℝ → ℂ := fun t => w (x - t • y)
    let γ' : ℝ → ℂ := fun t => -∑ α : Fin 3, (y α : ℝ) • dw α (x - t • y)
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (γ' t) t := by
      intro t
      have hpath : HasDerivAt (fun s : ℝ => x - s • y) (-y) t := by
        have h1 : HasDerivAt (fun s : ℝ => s • y) y t := by
          simpa using (hasDerivAt_id t).smul_const y
        simpa using h1.const_sub x
      have hfd := hη_supp.hasFDerivAt_convolution_left
        (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) hη_cd
        (hf.1.locallyIntegrable (by norm_num)) (x - t • y)
      have hfd' : HasFDerivAt w (fderiv ℝ w (x - t • y)) (x - t • y) := by
        rw [hfd.fderiv]; exact hfd
      have hcomp := hfd'.comp_hasDerivAt t hpath
      rw [hw_fderiv_neg] at hcomp
      exact hcomp
    have hγ'_cont : Continuous γ' := by
      have h1 : Continuous (fun t : ℝ => ∑ α : Fin 3, (y α : ℝ) • dw α (x - t • y)) :=
        continuous_finsetSum Finset.univ fun α _ =>
          ((hdw_cont α).comp (continuous_const.sub (continuous_id.smul continuous_const))).const_smul (y α)
      exact h1.neg
    have hftc : ∫ t in (0 : ℝ)..1, γ' t = w (x - y) - w x := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hγ_deriv t)
        (hγ'_cont.intervalIntegrable 0 1)
      simpa [γ] using h
    have hnorm_le : ‖w (x - y) - w x‖ ≤ ∫ t in (0 : ℝ)..1, ‖γ' t‖ := by
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    have hcs_int : (∫ t in (0 : ℝ)..1, ‖γ' t‖) ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2 :=
      interval_sq_integral_le hγ'_cont.norm
    have hcs_pt : ∀ t : ℝ, ‖γ' t‖ ^ 2 ≤ ‖y‖ ^ 2 * ∑ α : Fin 3, ‖dw α (x - t • y)‖ ^ 2 := by
      intro t
      have htri : ‖γ' t‖ ≤ ∑ α : Fin 3, |y α| * ‖dw α (x - t • y)‖ := by
        dsimp only [γ']
        rw [norm_neg]
        refine (norm_sum_le _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun α _ => ?_
        simp
      have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun α => |y α|) (fun α => ‖dw α (x - t • y)‖))
      have hy_norm : (∑ α : Fin 3, |y α| ^ 2) = ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun α _ => by simp
      rw [hy_norm] at hsq
      exact hsq
    have hstep1 : ‖w (x - y) - w x‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs_int
    have hstep2 : (∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2) ≤
        ∫ t in (0 : ℝ)..1, (‖y‖ ^ 2 * ∑ α : Fin 3, ‖dw α (x - t • y)‖ ^ 2) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((hγ'_cont.norm.pow 2).intervalIntegrable 0 1) ?_ (fun t _ => hcs_pt t)
      exact (continuous_const.mul (continuous_finsetSum Finset.univ fun α _ =>
        ((hdw_cont α).comp (continuous_const.sub (continuous_id.smul continuous_const))).norm.pow 2)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_const_mul] at hstep2
    conv_rhs at hstep2 => rw [intervalIntegral.integral_of_le zero_le_one]
    exact hstep1.trans hstep2
  -- Tonelli in ENNReal
  let μI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have : SigmaFinite μI := inferInstance
  have hF_cont : Continuous (fun p : E3 × ℝ => ∑ α : Fin 3, ‖dw α (p.1 - p.2 • y)‖ ^ 2) :=
    continuous_finsetSum Finset.univ fun α _ =>
      ((hdw_cont α).comp (continuous_fst.sub (continuous_snd.smul continuous_const))).norm.pow 2
  have hF_meas : AEMeasurable
      (fun p : E3 × ℝ => ENNReal.ofReal (∑ α : Fin 3, ‖dw α (p.1 - p.2 • y)‖ ^ 2))
      (volume.prod μI) :=
    hF_cont.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hdw_sum_int : Integrable (fun x : E3 => ∑ α : Fin 3, ‖dw α x‖ ^ 2) :=
    integrable_finsetSum Finset.univ fun α _ => (hdw_memLp α).1.norm.integrable_sq
  have hlint : (∫⁻ x : E3, ENNReal.ofReal (‖w (x - y) - w x‖ ^ 2)) ≤
      ENNReal.ofReal (‖y‖ ^ 2 * ∑ α : Fin 3, ∫ x : E3, ‖dw α x‖ ^ 2) := by
    calc (∫⁻ x : E3, ENNReal.ofReal (‖w (x - y) - w x‖ ^ 2))
        ≤ ∫⁻ x : E3, ENNReal.ofReal (‖y‖ ^ 2 * ∫ t in Ioc (0 : ℝ) 1,
            ∑ α : Fin 3, ‖dw α (x - t • y)‖ ^ 2) :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)
      _ = ENNReal.ofReal (‖y‖ ^ 2) * ∫⁻ x : E3, ENNReal.ofReal (∫ t : ℝ,
            ∑ α : Fin 3, ‖dw α (x - t • y)‖ ^ 2 ∂μI) := by
          simp_rw [ENNReal.ofReal_mul (sq_nonneg ‖y‖)]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (‖y‖ ^ 2) * ∫⁻ x : E3, ∫⁻ t : ℝ,
            ENNReal.ofReal (∑ α : Fin 3, ‖dw α (x - t • y)‖ ^ 2) ∂μI := by
          congr 1
          refine lintegral_congr fun x => ?_
          have hint_t : Integrable (fun t : ℝ => ∑ α : Fin 3, ‖dw α (x - t • y)‖ ^ 2) μI := by
            have hc : Continuous (fun t : ℝ => ∑ α : Fin 3, ‖dw α (x - t • y)‖ ^ 2) :=
              continuous_finsetSum Finset.univ fun α _ =>
                ((hdw_cont α).comp (continuous_const.sub (continuous_id.smul continuous_const))).norm.pow 2
            exact hc.integrableOn_Ioc
          exact ofReal_integral_eq_lintegral_ofReal hint_t
            (Eventually.of_forall fun t => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = ENNReal.ofReal (‖y‖ ^ 2) * ∫⁻ t : ℝ, ∫⁻ x : E3,
            ENNReal.ofReal (∑ α : Fin 3, ‖dw α (x - t • y)‖ ^ 2) ∂volume ∂μI := by
          congr 1
          rw [← lintegral_prod _ hF_meas, lintegral_prod_symm _ hF_meas]
      _ = ENNReal.ofReal (‖y‖ ^ 2) * ∫⁻ _ : ℝ, ∫⁻ x : E3,
            ENNReal.ofReal (∑ α : Fin 3, ‖dw α x‖ ^ 2) ∂volume ∂μI := by
          congr 1
          refine lintegral_congr fun t => ?_
          exact (measurePreserving_sub_right volume (t • y)).lintegral_comp_emb
            (MeasurableEquiv.subRight (t • y)).measurableEmbedding
            (fun x => ENNReal.ofReal (∑ α : Fin 3, ‖dw α x‖ ^ 2))
      _ = ENNReal.ofReal (‖y‖ ^ 2) * (ENNReal.ofReal (∫ x : E3, ∑ α : Fin 3, ‖dw α x‖ ^ 2) * μI univ) := by
          congr 1
          rw [lintegral_const, ofReal_integral_eq_lintegral_ofReal hdw_sum_int
            (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      _ = ENNReal.ofReal (‖y‖ ^ 2 * ∑ α : Fin 3, ∫ x : E3, ‖dw α x‖ ^ 2) := by
          have hμI : μI univ = 1 := by
            simp [μI, Real.volume_Ioc]
          rw [hμI, mul_one, integral_finsetSum Finset.univ fun α _ => (hdw_memLp α).1.norm.integrable_sq,
            ← ENNReal.ofReal_mul (sq_nonneg ‖y‖)]
  have hw_memLp := (bump_conv_memLp_and_norm_sq_le b hf.1).1
  have hdiff_int : Integrable (fun x : E3 => ‖w (x - y) - w x‖ ^ 2) := by
    have hshift : MemLp (fun x : E3 => w (x - y)) 2 :=
      hw_memLp.comp_measurePreserving (measurePreserving_sub_right volume y)
    exact (hshift.sub hw_memLp).norm.integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int (Eventually.of_forall fun _ => sq_nonneg _)] at hlint
  have hle1 : (∫ x : E3, ‖w (x - y) - w x‖ ^ 2) ≤
      ‖y‖ ^ 2 * ∑ α : Fin 3, ∫ x : E3, ‖dw α x‖ ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _))).mp hlint
  have hsum_le : (∑ α : Fin 3, ∫ x : E3, ‖dw α x‖ ^ 2) ≤ ∑ α : Fin 3, ∫ x : E3, ‖g α x‖ ^ 2 :=
    Finset.sum_le_sum fun α _ => (hdw_memLp α).2
  exact hle1.trans (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _))

lemma h1_translate_norm_sq_le {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (hf : IsH1 f g) (y : E3) :
    (∫ x : E3, ‖f (x - y) - f x‖ ^ 2) ≤ ‖y‖ ^ 2 * (∑ α : Fin 3, ∫ x : E3, ‖g α x‖ ^ 2) := by
  let b : ℕ → ContDiffBump (0 : E3) := fun n =>
    { rIn := 1 / (2 * ((n : ℝ) + 1))
      rOut := 1 / ((n : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hn]
        linarith }
  let u : ℕ → E3 → ℂ := fun n => (b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have h_rOut : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h_ratio : ∀ᶠ n in atTop, (b n).rOut ≤ 2 * (b n).rIn := by
    refine Eventually.of_forall fun n => ?_
    simp only [b]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp [hn.ne']
    linarith
  have h_ae : ∀ᵐ x : E3, Tendsto (fun n => u n x) atTop (𝓝 (f x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (μ := volume) (φ := b) (K := 2) h_rOut h_ratio (hf.1.locallyIntegrable (by norm_num))
  have h_ae_shift : ∀ᵐ x : E3, Tendsto (fun n => u n (x - y)) atTop (𝓝 (f (x - y))) :=
    (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae h_ae
  set B : ℝ := ‖y‖ ^ 2 * (∑ α : Fin 3, ∫ x : E3, ‖g α x‖ ^ 2)
  have hB_nonneg : 0 ≤ B := mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  let F : ℕ → E3 → ENNReal := fun n x => ENNReal.ofReal (‖u n (x - y) - u n x‖ ^ 2)
  have hF_meas : ∀ n, AEMeasurable (F n) volume := by
    intro n
    have hu_cont : Continuous (u n) :=
      (b n).hasCompactSupport_normed.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (b n).continuous_normed (hf.1.locallyIntegrable (by norm_num))
    exact (((hu_cont.comp (continuous_id.sub continuous_const)).sub hu_cont).norm.pow 2).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hF_bound : ∀ n, ∫⁻ x : E3, F n x ≤ ENNReal.ofReal B := by
    intro n
    have hu_memLp := (bump_conv_memLp_and_norm_sq_le (b n) hf.1).1
    have hdiff_int : Integrable (fun x : E3 => ‖u n (x - y) - u n x‖ ^ 2) :=
      ((hu_memLp.comp_measurePreserving (measurePreserving_sub_right volume y)).sub hu_memLp).norm.integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (bump_conv_translate_norm_sq_le (b n) hf y)
  have h_lim : ∀ᵐ x : E3, Tendsto (fun n => F n x) atTop (𝓝 (ENNReal.ofReal (‖f (x - y) - f x‖ ^ 2))) := by
    filter_upwards [h_ae, h_ae_shift] with x hx1 hx2
    exact (ENNReal.continuous_ofReal.tendsto _).comp (((hx2.sub hx1).norm).pow 2)
  have h_fatou : ∫⁻ x : E3, ENNReal.ofReal (‖f (x - y) - f x‖ ^ 2) ≤ ENNReal.ofReal B := by
    calc ∫⁻ x : E3, ENNReal.ofReal (‖f (x - y) - f x‖ ^ 2)
        = ∫⁻ x : E3, liminf (fun n => F n x) atTop := by
          refine lintegral_congr_ae ?_
          filter_upwards [h_lim] with x hx
          exact hx.liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x : E3, F n x) atTop := lintegral_liminf_le' hF_meas
      _ ≤ ENNReal.ofReal B := liminf_le_of_frequently_le' (Eventually.of_forall hF_bound).frequently
  have hf_diff_int : Integrable (fun x : E3 => ‖f (x - y) - f x‖ ^ 2) :=
    ((hf.1.comp_measurePreserving (measurePreserving_sub_right volume y)).sub hf.1).norm.integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hf_diff_int (Eventually.of_forall fun _ => sq_nonneg _)] at h_fatou
  exact (ENNReal.ofReal_le_ofReal_iff hB_nonneg).mp h_fatou

lemma h1_mollify_error (b : ContDiffBump (0 : E3)) {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ}
    (hf : IsH1 f g) :
    let η : E3 → ℝ := b.normed volume
    let w : E3 → ℂ := η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
    (∫ x : E3, ‖w x - f x‖ ^ 2) ≤ b.rOut ^ 2 * (∑ α : Fin 3, ∫ x : E3, ‖g α x‖ ^ 2) := by
  intro η w
  have hη_nonneg : ∀ t, 0 ≤ η t := b.nonneg_normed
  have hη_int : Integrable η := b.integrable_normed
  have hη_one : ∫ t, η t = 1 := b.integral_normed
  have hη_cont : Continuous η := b.continuous_normed
  have hη_supp : HasCompactSupport η := b.hasCompactSupport_normed
  have hη_L2 : MemLp η 2 := hη_cont.memLp_of_hasCompactSupport hη_supp
  obtain ⟨Cη, hCη⟩ : ∃ C : ℝ, ∀ t : E3, η t ≤ C := by
    obtain ⟨C, hC⟩ := hη_cont.bounded_above_of_compact_support hη_supp
    exact ⟨C, fun t => by rw [← Real.norm_of_nonneg (hη_nonneg t)]; exact hC t⟩
  have hpt : ∀ x : E3, ‖w x - f x‖ ^ 2 ≤ ∫ t : E3, η t * ‖f (x - t) - f x‖ ^ 2 := by
    intro x
    have hshift : MemLp (fun t => f (x - t)) 2 :=
      hf.1.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
    have h_int_eta_f : Integrable (fun t : E3 => η t • f (x - t)) := by
      have hηC : MemLp (fun t : E3 => (η t : ℂ)) 2 :=
        (Complex.continuous_ofReal.comp hη_cont).memLp_of_hasCompactSupport
          (hη_supp.comp_left Complex.ofReal_zero)
      have h1 : Integrable (fun t : E3 => (η t : ℂ) * f (x - t)) :=
        hηC.integrable_mul hshift
      simpa [Complex.real_smul] using h1
    have h_int_eta_c : Integrable (fun t : E3 => η t • f x) := hη_int.smul_const (f x)
    have hdiff_eq : w x - f x = ∫ t : E3, η t • (f (x - t) - f x) := by
      have h1 : ∫ t : E3, η t • f x = f x := by
        rw [integral_smul_const, hη_one, one_smul]
      calc w x - f x
          = (∫ t : E3, η t • f (x - t)) - (∫ t : E3, η t • f x) := by rw [h1]; rfl
        _ = ∫ t : E3, (η t • f (x - t) - η t • f x) := (integral_sub h_int_eta_f h_int_eta_c).symm
        _ = ∫ t : E3, η t • (f (x - t) - f x) := by
            refine integral_congr_ae (Eventually.of_forall fun t => (smul_sub _ _ _).symm)
    have h_int_prod : Integrable (fun t : E3 => η t * ‖f (x - t) - f x‖) := by
      have h1 : Integrable (fun t : E3 => η t * (‖f (x - t)‖ + ‖f x‖)) := by
        simp_rw [mul_add]
        exact (hη_L2.integrable_mul hshift.norm).add (hη_int.mul_const ‖f x‖)
      refine h1.mono' (hη_cont.aestronglyMeasurable.mul
        (hshift.aestronglyMeasurable.sub aestronglyMeasurable_const).norm)
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hη_nonneg t) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hη_nonneg t)
    have h_int_sq : Integrable (fun t : E3 => η t * ‖f (x - t) - f x‖ ^ 2) := by
      have hdom : Integrable (fun t : E3 => 2 * Cη * ‖f (x - t)‖ ^ 2 + 2 * ‖f x‖ ^ 2 * η t) :=
        (hshift.norm.integrable_sq.const_mul (2 * Cη)).add (hη_int.const_mul (2 * ‖f x‖ ^ 2))
      refine hdom.mono' (hη_cont.aestronglyMeasurable.mul
        ((hshift.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2))
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hη_nonneg t) (sq_nonneg _))]
      have htri : ‖f (x - t) - f x‖ ^ 2 ≤ 2 * ‖f (x - t)‖ ^ 2 + 2 * ‖f x‖ ^ 2 := by
        have h1 : ‖f (x - t) - f x‖ ≤ ‖f (x - t)‖ + ‖f x‖ := norm_sub_le _ _
        nlinarith [sq_nonneg (‖f (x - t)‖ - ‖f x‖), pow_le_pow_left₀ (norm_nonneg _) h1 2]
      have h2 := mul_le_mul_of_nonneg_left htri (hη_nonneg t)
      have h3 : η t * (2 * ‖f (x - t)‖ ^ 2) ≤ 2 * Cη * ‖f (x - t)‖ ^ 2 := by
        nlinarith [hCη t, sq_nonneg ‖f (x - t)‖]
      linarith
    have hnorm_le : ‖w x - f x‖ ≤ ∫ t : E3, η t * ‖f (x - t) - f x‖ := by
      rw [hdiff_eq]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp [Real.norm_of_nonneg (hη_nonneg t)]
    set c : ℝ := ∫ t : E3, η t * ‖f (x - t) - f x‖
    have hsq_nonneg : 0 ≤ ∫ t : E3, η t * (‖f (x - t) - f x‖ - c) ^ 2 :=
      integral_nonneg fun t => mul_nonneg (hη_nonneg t) (sq_nonneg _)
    have hexp : (∫ t : E3, η t * (‖f (x - t) - f x‖ - c) ^ 2) =
        (∫ t : E3, η t * ‖f (x - t) - f x‖ ^ 2) - 2 * c * (∫ t : E3, η t * ‖f (x - t) - f x‖) +
          c ^ 2 * (∫ t : E3, η t) := by
      have h1 : (fun t : E3 => η t * (‖f (x - t) - f x‖ - c) ^ 2) =
          fun t => (η t * ‖f (x - t) - f x‖ ^ 2 - 2 * c * (η t * ‖f (x - t) - f x‖)) + c ^ 2 * η t := by
        ext t; ring
      have hA : Integrable (fun t : E3 => η t * ‖f (x - t) - f x‖ ^ 2 -
          2 * c * (η t * ‖f (x - t) - f x‖)) :=
        h_int_sq.sub (h_int_prod.const_mul (2 * c))
      rw [h1, integral_add hA (hη_int.const_mul (c ^ 2)),
        integral_sub h_int_sq (h_int_prod.const_mul (2 * c)), integral_const_mul, integral_const_mul]
    rw [hexp, hη_one] at hsq_nonneg
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans (by nlinarith)
  -- Tonelli in ENNReal
  have hmeas_pair : AEMeasurable
      (fun p : E3 × E3 => ENNReal.ofReal (η p.2 * ‖f (p.1 - p.2) - f p.1‖ ^ 2))
      (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : E3 × E3 => η p.2) (volume.prod volume) :=
      (hη_cont.comp continuous_snd).aestronglyMeasurable
    have hqmp : Measure.QuasiMeasurePreserving (fun p : E3 × E3 => p.1 - p.2)
        (volume.prod volume) volume :=
      Measure.quasiMeasurePreserving_fst.comp
        (measurePreserving_sub_prod (volume : Measure E3) (volume : Measure E3)).quasiMeasurePreserving
    have h2 : AEStronglyMeasurable (fun p : E3 × E3 => f (p.1 - p.2)) (volume.prod volume) :=
      hf.1.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
    have h3 : AEStronglyMeasurable (fun p : E3 × E3 => f p.1) (volume.prod volume) :=
      hf.1.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact (h1.mul ((h2.sub h3).norm.pow 2)).aemeasurable.ennreal_ofReal
  set G : ℝ := ∑ α : Fin 3, ∫ x : E3, ‖g α x‖ ^ 2
  have hG_nonneg : 0 ≤ G := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hlint : (∫⁻ x : E3, ENNReal.ofReal (‖w x - f x‖ ^ 2)) ≤ ENNReal.ofReal (b.rOut ^ 2 * G) := by
    calc (∫⁻ x : E3, ENNReal.ofReal (‖w x - f x‖ ^ 2))
        ≤ ∫⁻ x : E3, ENNReal.ofReal (∫ t : E3, η t * ‖f (x - t) - f x‖ ^ 2) :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)
      _ = ∫⁻ x : E3, ∫⁻ t : E3, ENNReal.ofReal (η t * ‖f (x - t) - f x‖ ^ 2) := by
          refine lintegral_congr fun x => ?_
          have hshift : MemLp (fun t => f (x - t)) 2 :=
            hf.1.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
          have h_int_sq : Integrable (fun t : E3 => η t * ‖f (x - t) - f x‖ ^ 2) := by
            have hdom : Integrable (fun t : E3 => 2 * Cη * ‖f (x - t)‖ ^ 2 + 2 * ‖f x‖ ^ 2 * η t) :=
              (hshift.norm.integrable_sq.const_mul (2 * Cη)).add (hη_int.const_mul (2 * ‖f x‖ ^ 2))
            refine hdom.mono' (hη_cont.aestronglyMeasurable.mul
              ((hshift.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2))
              (Eventually.of_forall fun t => ?_)
            rw [Real.norm_of_nonneg (mul_nonneg (hη_nonneg t) (sq_nonneg _))]
            have htri : ‖f (x - t) - f x‖ ^ 2 ≤ 2 * ‖f (x - t)‖ ^ 2 + 2 * ‖f x‖ ^ 2 := by
              have h1 : ‖f (x - t) - f x‖ ≤ ‖f (x - t)‖ + ‖f x‖ := norm_sub_le _ _
              nlinarith [sq_nonneg (‖f (x - t)‖ - ‖f x‖), pow_le_pow_left₀ (norm_nonneg _) h1 2]
            have h2 := mul_le_mul_of_nonneg_left htri (hη_nonneg t)
            have h3 : η t * (2 * ‖f (x - t)‖ ^ 2) ≤ 2 * Cη * ‖f (x - t)‖ ^ 2 := by
              nlinarith [hCη t, sq_nonneg ‖f (x - t)‖]
            linarith
          exact ofReal_integral_eq_lintegral_ofReal h_int_sq
            (Eventually.of_forall fun t => mul_nonneg (hη_nonneg t) (sq_nonneg _))
      _ = ∫⁻ t : E3, ∫⁻ x : E3, ENNReal.ofReal (η t * ‖f (x - t) - f x‖ ^ 2) := by
          rw [← lintegral_prod _ hmeas_pair, lintegral_prod_symm _ hmeas_pair]
      _ ≤ ∫⁻ t : E3, ENNReal.ofReal (η t) * ENNReal.ofReal (b.rOut ^ 2 * G) := by
          refine lintegral_mono fun t => ?_
          simp_rw [ENNReal.ofReal_mul (hη_nonneg t)]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          by_cases hη0 : η t = 0
          · simp [hη0]
          · have ht_mem : t ∈ Metric.ball (0 : E3) b.rOut := by
              have h1 : t ∈ Function.support η := hη0
              rwa [b.support_normed_eq] at h1
            have ht_le : ‖t‖ ≤ b.rOut := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using ht_mem)
            have hdiff_int : Integrable (fun x : E3 => ‖f (x - t) - f x‖ ^ 2) :=
              ((hf.1.comp_measurePreserving (measurePreserving_sub_right volume t)).sub hf.1).norm.integrable_sq
            rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int (Eventually.of_forall fun _ => sq_nonneg _)]
            refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le
            have h1 := h1_translate_norm_sq_le hf t
            have h2 : ‖t‖ ^ 2 ≤ b.rOut ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ht_le 2
            exact h1.trans (mul_le_mul_of_nonneg_right h2 hG_nonneg)
      _ = (∫⁻ t : E3, ENNReal.ofReal (η t)) * ENNReal.ofReal (b.rOut ^ 2 * G) :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (b.rOut ^ 2 * G) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hη_int (Eventually.of_forall hη_nonneg),
            hη_one, ENNReal.ofReal_one, one_mul]
  have hw_memLp := (bump_conv_memLp_and_norm_sq_le b hf.1).1
  have hwf_int : Integrable (fun x : E3 => ‖w x - f x‖ ^ 2) := (hw_memLp.sub hf.1).norm.integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hwf_int (Eventually.of_forall fun _ => sq_nonneg _)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) hG_nonneg)).mp hlint

-- =========================================================================
-- Section 6: L² Inner Product Bridge, Strong L² Compactness, Energy L.S.C.
-- =========================================================================

lemma toLp_inner_eq {f g : E3 → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ x : E3, starRingEnd ℂ (f x) * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx, RCLike.inner_apply, mul_comm]

lemma toLp_norm_sq_eq {f : E3 → ℂ} (hf : MemLp f 2) :
    ‖hf.toLp f‖ ^ 2 = ∫ x : E3, ‖f x‖ ^ 2 := by
  have h1 : (⟪hf.toLp f, hf.toLp f⟫_ℂ).re = ‖hf.toLp f‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖hf.toLp f‖ : ℂ) ^ 2).re = ‖hf.toLp f‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← h1, toLp_inner_eq hf hf, integral_re_eq (memLp_two_integrable_conj_mul hf hf)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
  ring

lemma weak_lsc_norm_sq_memLp {f : ℕ → E3 → ℂ} {u : E3 → ℂ}
    (hf : ∀ k, MemLp (f k) 2) (hu : MemLp u 2)
    (hweak : ∀ w : E3 → ℂ, MemLp w 2 →
      Tendsto (fun k => ∫ x : E3, starRingEnd ℂ (f k x) * w x) atTop
        (𝓝 (∫ x : E3, starRingEnd ℂ (u x) * w x))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, (∫ x : E3, ‖u x‖ ^ 2) - ε ≤ ∫ x : E3, ‖f k x‖ ^ 2 := by
  intro ε hε
  have hconv : Tendsto (fun k => ⟪(hf k).toLp (f k), hu.toLp u⟫_ℂ) atTop
      (𝓝 ⟪hu.toLp u, hu.toLp u⟫_ℂ) := by
    simp_rw [toLp_inner_eq]
    exact hweak u hu
  filter_upwards [weak_lsc_norm_sq hconv ε hε] with k hk
  rwa [toLp_norm_sq_eq hu, toLp_norm_sq_eq (hf k)] at hk

lemma weak_lsc_set_norm_sq {f : ℕ → E3 → ℂ} {u : E3 → ℂ} {s : Set E3}
    (hs : MeasurableSet s) (hf : ∀ k, MemLp (f k) 2) (hu : MemLp u 2)
    (hweak : ∀ w : E3 → ℂ, MemLp w 2 →
      Tendsto (fun k => ∫ x : E3, starRingEnd ℂ (f k x) * w x) atTop
        (𝓝 (∫ x : E3, starRingEnd ℂ (u x) * w x)))
    {B : ℝ} (hbdd : ∀ᶠ k in atTop, (∫ x in s, ‖f k x‖ ^ 2) ≤ B) :
    (∫ x in s, ‖u x‖ ^ 2) ≤ B := by
  let w : E3 → ℂ := s.indicator u
  have hw : MemLp w 2 := hu.indicator hs
  have hinner : Tendsto (fun k => ∫ x in s, starRingEnd ℂ (f k x) * u x) atTop
      (𝓝 (∫ x in s, starRingEnd ℂ (u x) * u x)) := by
    have heq_f : ∀ k, (∫ x : E3, starRingEnd ℂ (f k x) * w x) =
        ∫ x in s, starRingEnd ℂ (f k x) * u x := by
      intro k
      rw [← integral_indicator hs]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ s <;> simp [w, hx]
    have heq_u : (∫ x : E3, starRingEnd ℂ (u x) * w x) =
        ∫ x in s, starRingEnd ℂ (u x) * u x := by
      rw [← integral_indicator hs]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ s <;> simp [w, hx]
    simpa [heq_f, heq_u] using hweak w hw
  have hre : Tendsto (fun k => (∫ x in s, starRingEnd ℂ (f k x) * u x).re) atTop
      (𝓝 (∫ x in s, ‖u x‖ ^ 2)) := by
    have h1 := (Complex.continuous_re.tendsto _).comp hinner
    have hu_re : (∫ x in s, starRingEnd ℂ (u x) * u x).re = ∫ x in s, ‖u x‖ ^ 2 := by
      rw [integral_re_eq (memLp_two_integrable_conj_mul hu hu).integrableOn]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
      ring
    simpa [Function.comp_def, hu_re] using h1
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev : ∀ᶠ k in atTop, (∫ x in s, ‖f k x‖ ^ 2) ≤ B ∧
      (∫ x in s, ‖u x‖ ^ 2) - ε / 2 ≤ (∫ x in s, starRingEnd ℂ (f k x) * u x).re :=
    hbdd.and (((tendsto_order.1 hre).1 ((∫ x in s, ‖u x‖ ^ 2) - ε / 2) (by linarith)).mono fun _ h => h.le)
  obtain ⟨k, hk1, hk2⟩ := hev.exists
  have hdiff_nonneg : 0 ≤ ∫ x in s, ‖f k x - u x‖ ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hpt : ∀ x : E3, ‖f k x - u x‖ ^ 2 =
      ‖f k x‖ ^ 2 - 2 * (starRingEnd ℂ (f k x) * u x).re + ‖u x‖ ^ 2 := by
    intro x
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hint_fk : IntegrableOn (fun x : E3 => ‖f k x‖ ^ 2) s volume :=
    (memLp_two_integrable_norm_sq (hf k)).integrableOn
  have hint_u : IntegrableOn (fun x : E3 => ‖u x‖ ^ 2) s volume :=
    (memLp_two_integrable_norm_sq hu).integrableOn
  have hint_cross : IntegrableOn (fun x : E3 => (starRingEnd ℂ (f k x) * u x).re) s volume :=
    (integrable_re (memLp_two_integrable_conj_mul (hf k) hu)).integrableOn
  have hint_sub : IntegrableOn (fun x : E3 => ‖f k x‖ ^ 2 - 2 * (starRingEnd ℂ (f k x) * u x).re) s volume :=
    hint_fk.sub (hint_cross.const_mul 2)
  have hexp : (∫ x in s, ‖f k x - u x‖ ^ 2) =
      (∫ x in s, ‖f k x‖ ^ 2) - 2 * (∫ x in s, starRingEnd ℂ (f k x) * u x).re +
        (∫ x in s, ‖u x‖ ^ 2) := by
    simp_rw [hpt]
    rw [integral_add hint_sub hint_u,
      integral_sub hint_fk (hint_cross.const_mul 2), integral_const_mul,
      ← integral_re_eq (memLp_two_integrable_conj_mul (hf k) hu).integrableOn]
  linarith

lemma weak_limit_isH1 {f : ℕ → E3 → ℂ} {g : ℕ → Fin 3 → E3 → ℂ}
    {u : E3 → ℂ} {v : Fin 3 → E3 → ℂ}
    (hf : ∀ k, IsH1 (f k) (g k)) (hu : MemLp u 2) (hv : ∀ α, MemLp (v α) 2)
    (hweak_f : ∀ w : E3 → ℂ, MemLp w 2 →
      Tendsto (fun k => ∫ x : E3, starRingEnd ℂ (f k x) * w x) atTop
        (𝓝 (∫ x : E3, starRingEnd ℂ (u x) * w x)))
    (hweak_g : ∀ α : Fin 3, ∀ w : E3 → ℂ, MemLp w 2 →
      Tendsto (fun k => ∫ x : E3, starRingEnd ℂ (g k α x) * w x) atTop
        (𝓝 (∫ x : E3, starRingEnd ℂ (v α x) * w x))) :
    IsH1 u v := by
  refine ⟨hu, hv, ?_⟩
  intro ψ hψ1 hψ2 α
  have hψ_L2 : MemLp ψ 2 := hψ1.continuous.memLp_of_hasCompactSupport hψ2
  have hd_cont : Continuous (fun x : E3 => fderiv ℝ ψ x (EuclideanSpace.single α (1 : ℝ))) :=
    (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hd_supp : HasCompactSupport (fun x : E3 => fderiv ℝ ψ x (EuclideanSpace.single α (1 : ℝ))) :=
    (hψ2.fderiv ℝ).comp_left (g := fun L : E3 →L[ℝ] ℂ => L (EuclideanSpace.single α (1 : ℝ))) (by simp)
  have hd_L2 : MemLp (fun x : E3 => fderiv ℝ ψ x (EuclideanSpace.single α (1 : ℝ))) 2 :=
    hd_cont.memLp_of_hasCompactSupport hd_supp
  have h_conj_lim : ∀ {a : ℕ → E3 → ℂ} {b w : E3 → ℂ},
      (∀ k, MemLp (a k) 2) → MemLp b 2 → MemLp w 2 →
      Tendsto (fun k => ∫ x : E3, starRingEnd ℂ (a k x) * starRingEnd ℂ (w x)) atTop
        (𝓝 (∫ x : E3, starRingEnd ℂ (b x) * starRingEnd ℂ (w x))) →
      Tendsto (fun k => ∫ x : E3, a k x * w x) atTop (𝓝 (∫ x : E3, b x * w x)) := by
    intro a b w _ _ _ h
    have h1 := (Complex.continuous_conj.tendsto _).comp h
    have hrew : ∀ (p : E3 → ℂ),
        starRingEnd ℂ (∫ x : E3, starRingEnd ℂ (p x) * starRingEnd ℂ (w x)) =
        ∫ x : E3, p x * w x := by
      intro p
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp
    simpa [Function.comp_def, hrew] using h1
  have hL := h_conj_lim (fun k => (hf k).1) hu hd_L2
    (hweak_f _ (memLp_two_conj hd_L2))
  have hR := h_conj_lim (fun k => (hf k).2.1 α) (hv α) hψ_L2
    (hweak_g α _ (memLp_two_conj hψ_L2))
  have hR' : Tendsto (fun k => -(∫ x : E3, g k α x * ψ x)) atTop (𝓝 (-(∫ x : E3, v α x * ψ x))) :=
    hR.neg
  have heq : ∀ k, (∫ x : E3, f k x * fderiv ℝ ψ x (EuclideanSpace.single α (1 : ℝ))) =
      -(∫ x : E3, g k α x * ψ x) := fun k => (hf k).2.2 ψ hψ1 hψ2 α
  simp_rw [heq] at hL
  exact tendsto_nhds_unique hL hR'

lemma strong_L2_of_weak_H1_tight {f : ℕ → E3 → ℂ} {g : ℕ → Fin 3 → E3 → ℂ}
    {u : E3 → ℂ} {v : Fin 3 → E3 → ℂ} {M K : ℝ} (_hM : 0 ≤ M) (hK : 0 ≤ K)
    (hf : ∀ k, IsH1 (f k) (g k)) (hu : IsH1 u v)
    (hf_L2 : ∀ k, (∫ x : E3, ‖f k x‖ ^ 2) ≤ M)
    (hu_L2 : (∫ x : E3, ‖u x‖ ^ 2) ≤ M)
    (hf_grad : ∀ k, (∑ α : Fin 3, ∫ x : E3, ‖g k α x‖ ^ 2) ≤ K)
    (hu_grad : (∑ α : Fin 3, ∫ x : E3, ‖v α x‖ ^ 2) ≤ K)
    (hweak : ∀ w : E3 → ℂ, MemLp w 2 →
      Tendsto (fun k => ∫ x : E3, starRingEnd ℂ (f k x) * w x) atTop
        (𝓝 (∫ x : E3, starRingEnd ℂ (u x) * w x)))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ᶠ k in atTop, (∫ x in {x : E3 | R < ‖x‖}, ‖f k x‖ ^ 2) ≤ ε) :
    Tendsto (fun k => ∫ x : E3, ‖f k x - u x‖ ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR, htail_fk⟩ := htight (ε / 16) (by positivity)
  have hmeas_out : MeasurableSet {x : E3 | R < ‖x‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have htail_u : (∫ x in {x : E3 | R < ‖x‖}, ‖u x‖ ^ 2) ≤ ε / 16 :=
    weak_lsc_set_norm_sq hmeas_out (fun k => (hf k).1) hu.1 hweak htail_fk
  let δ : ℝ := Real.sqrt (ε / (100 * (K + 1)))
  have hδ_pos : 0 < δ := Real.sqrt_pos.2 (by positivity)
  have hδ_sq : δ ^ 2 * K ≤ ε / 100 := by
    have h1 : δ ^ 2 = ε / (100 * (K + 1)) := Real.sq_sqrt (by positivity)
    rw [h1]
    have h2 : K / (K + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc ε / (100 * (K + 1)) * K = (ε / 100) * (K / (K + 1)) := by
          field_simp [show (K + 1 : ℝ) ≠ 0 by linarith]
      _ ≤ (ε / 100) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ε / 100 := mul_one _
  let b : ContDiffBump (0 : E3) :=
    { rIn := δ / 2
      rOut := δ
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let η : E3 → ℝ := b.normed volume
  let wf : ℕ → E3 → ℂ := fun k => η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f k
  let wu : E3 → ℂ := η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  have hη_nonneg : ∀ t, 0 ≤ η t := b.nonneg_normed
  have hη_cont : Continuous η := b.continuous_normed
  have hη_supp : HasCompactSupport η := b.hasCompactSupport_normed
  obtain ⟨Cη, hCη⟩ : ∃ C : ℝ, ∀ t : E3, η t ≤ C := by
    obtain ⟨C, hC⟩ := hη_cont.bounded_above_of_compact_support hη_supp
    exact ⟨C, fun t => by rw [← Real.norm_of_nonneg (hη_nonneg t)]; exact hC t⟩
  have hCη_nonneg : 0 ≤ Cη := le_trans (hη_nonneg 0) (hCη 0)
  have hpt_conv : ∀ x : E3, Tendsto (fun k => wf k x) atTop (𝓝 (wu x)) := by
    intro x
    let w_x : E3 → ℂ := fun y => (η (x - y) : ℂ)
    have hw_x_L2 : MemLp w_x 2 :=
      (Complex.continuous_ofReal.comp (hη_cont.comp (continuous_const.sub continuous_id))).memLp_of_hasCompactSupport
        ((hη_supp.comp_homeomorph (Homeomorph.subLeft x)).comp_left Complex.ofReal_zero)
    have hconv_conj := (Complex.continuous_conj.tendsto _).comp (hweak w_x hw_x_L2)
    have heq_conv : ∀ (h : E3 → ℂ),
        starRingEnd ℂ (∫ y : E3, starRingEnd ℂ (h y) * w_x y) =
        (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x := by
      intro h
      rw [← integral_conj]
      have h1 : (∫ y : E3, starRingEnd ℂ (starRingEnd ℂ (h y) * w_x y)) =
          ∫ y : E3, (η (x - y) : ℂ) * h y := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp [w_x, mul_comm]
      rw [h1]
      have h2 := (Measure.measurePreserving_sub_left volume x).integral_comp
        (MeasurableEquiv.subLeft x).measurableEmbedding
        (fun t : E3 => (η (x - t) : ℂ) * h t)
      simpa [convolution_def, ContinuousLinearMap.lsmul_apply, Complex.real_smul,
        sub_sub_cancel] using h2.symm
    simpa [Function.comp_def, wf, wu, heq_conv] using hconv_conj
  have hconv_bdd : ∀ (h : E3 → ℂ), MemLp h 2 → (∫ y : E3, ‖h y‖ ^ 2) ≤ M → ∀ x : E3,
      ‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x‖ ^ 2 ≤ Cη * M := by
    intro h hh hM_h x
    have hshift : MemLp (fun t => h (x - t)) 2 :=
      hh.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
    have hη_L2 : MemLp η 2 := hη_cont.memLp_of_hasCompactSupport hη_supp
    have h_int_prod : Integrable (fun t => η t * ‖h (x - t)‖) := hη_L2.integrable_mul hshift.norm
    have h_int_sq : Integrable (fun t => η t * ‖h (x - t)‖ ^ 2) := by
      refine (hshift.norm.integrable_sq.const_mul Cη).mono'
        (hη_cont.aestronglyMeasurable.mul hshift.norm.integrable_sq.aestronglyMeasurable)
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hη_nonneg t) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hCη t) (sq_nonneg _)
    have hnorm_le : ‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x‖ ≤
        ∫ t : E3, η t * ‖h (x - t)‖ := by
      change ‖∫ t, η t • h (x - t)‖ ≤ ∫ t, η t * ‖h (x - t)‖
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp [Real.norm_of_nonneg (hη_nonneg t)]
    set c : ℝ := ∫ t : E3, η t * ‖h (x - t)‖
    have hsq_nonneg : 0 ≤ ∫ t : E3, η t * (‖h (x - t)‖ - c) ^ 2 :=
      integral_nonneg fun t => mul_nonneg (hη_nonneg t) (sq_nonneg _)
    have hexp : (∫ t : E3, η t * (‖h (x - t)‖ - c) ^ 2) =
        (∫ t : E3, η t * ‖h (x - t)‖ ^ 2) - 2 * c * c + c ^ 2 * 1 := by
      have h1 : (fun t : E3 => η t * (‖h (x - t)‖ - c) ^ 2) =
          fun t => (η t * ‖h (x - t)‖ ^ 2 - 2 * c * (η t * ‖h (x - t)‖)) + c ^ 2 * η t := by
        ext t; ring
      have hA : Integrable (fun t : E3 => η t * ‖h (x - t)‖ ^ 2 - 2 * c * (η t * ‖h (x - t)‖)) :=
        h_int_sq.sub (h_int_prod.const_mul (2 * c))
      rw [h1, integral_add hA (b.integrable_normed.const_mul (c ^ 2)),
        integral_sub h_int_sq (h_int_prod.const_mul (2 * c)), integral_const_mul,
        integral_const_mul, b.integral_normed]
    have hle1 : ‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x‖ ^ 2 ≤
        ∫ t : E3, η t * ‖h (x - t)‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans (by linarith)
    have hle2 : (∫ t : E3, η t * ‖h (x - t)‖ ^ 2) ≤ Cη * ∫ t : E3, ‖h (x - t)‖ ^ 2 := by
      rw [← integral_const_mul]
      exact integral_mono h_int_sq (hshift.norm.integrable_sq.const_mul Cη) fun t =>
        mul_le_mul_of_nonneg_right (hCη t) (sq_nonneg _)
    have hshift_eq : (∫ t : E3, ‖h (x - t)‖ ^ 2) = ∫ y : E3, ‖h y‖ ^ 2 :=
      (Measure.measurePreserving_sub_left volume x).integral_comp
        (MeasurableEquiv.subLeft x).measurableEmbedding (fun y => ‖h y‖ ^ 2)
    rw [hshift_eq] at hle2
    exact hle1.trans (hle2.trans (mul_le_mul_of_nonneg_left hM_h hCη_nonneg))
  -- Dominated convergence on closedBall 0 R
  have hball_conv : Tendsto (fun k => ∫ x in Metric.closedBall (0 : E3) R, ‖wf k x - wu x‖ ^ 2)
      atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∫ _ in Metric.closedBall (0 : E3) R, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_integral_of_dominated_convergence (fun _ => 4 * (Cη * M)) ?_ ?_ ?_ ?_
    · intro k
      have hc1 : Continuous (wf k) :=
        hη_supp.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hη_cont
          ((hf k).1.locallyIntegrable (by norm_num))
      have hc2 : Continuous wu :=
        hη_supp.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hη_cont
          (hu.1.locallyIntegrable (by norm_num))
      exact ((hc1.sub hc2).norm.pow 2).aestronglyMeasurable
    · exact integrableOn_const (by exact measure_closedBall_lt_top.ne)
    · intro k
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := hconv_bdd (f k) (hf k).1 (hf_L2 k) x
      have h2 := hconv_bdd u hu.1 hu_L2 x
      have htri : ‖wf k x - wu x‖ ≤ ‖wf k x‖ + ‖wu x‖ := norm_sub_le _ _
      have hsq : ‖wf k x - wu x‖ ^ 2 ≤ 2 * ‖wf k x‖ ^ 2 + 2 * ‖wu x‖ ^ 2 := by
        nlinarith [sq_nonneg (‖wf k x‖ - ‖wu x‖), pow_le_pow_left₀ (norm_nonneg _) htri 2]
      linarith
    · refine Eventually.of_forall fun x => ?_
      have h1 : Tendsto (fun k => ‖wf k x - wu x‖ ^ 2) atTop (𝓝 (‖wu x - wu x‖ ^ 2)) :=
        (((hpt_conv x).sub tendsto_const_nhds).norm).pow 2
      simpa using h1
  have hev_all : ∀ᶠ k in atTop,
      (∫ x in {x : E3 | R < ‖x‖}, ‖f k x‖ ^ 2) ≤ ε / 16 ∧
      (∫ x in Metric.closedBall (0 : E3) R, ‖wf k x - wu x‖ ^ 2) ≤ ε / 100 :=
    htail_fk.and (((tendsto_order.1 hball_conv).2 (ε / 100) (by positivity)).mono fun _ h => h.le)
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨N₀, hN₀⟩ := hev_all
  refine ⟨N₀, fun k hk => ?_⟩
  obtain ⟨hk_tail, hk_ball⟩ := hN₀ k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  have hdiff_int : Integrable (fun x : E3 => ‖f k x - u x‖ ^ 2) :=
    ((hf k).1.sub hu.1).norm.integrable_sq
  have hcompl : (Metric.closedBall (0 : E3) R)ᶜ = {x : E3 | R < ‖x‖} := by
    ext x; simp [Metric.mem_closedBall, dist_zero_right]
  rw [← integral_add_compl measurableSet_closedBall hdiff_int, hcompl]
  -- Bound on exterior {R < ‖x‖}
  have hout : (∫ x in {x : E3 | R < ‖x‖}, ‖f k x - u x‖ ^ 2) ≤ ε / 4 := by
    have hint1 : IntegrableOn (fun x : E3 => 2 * ‖f k x‖ ^ 2 + 2 * ‖u x‖ ^ 2)
        {x : E3 | R < ‖x‖} volume :=
      ((memLp_two_integrable_norm_sq (hf k).1).const_mul 2).integrableOn.add
        ((memLp_two_integrable_norm_sq hu.1).const_mul 2).integrableOn
    have hle : (∫ x in {x : E3 | R < ‖x‖}, ‖f k x - u x‖ ^ 2) ≤
        ∫ x in {x : E3 | R < ‖x‖}, (2 * ‖f k x‖ ^ 2 + 2 * ‖u x‖ ^ 2) := by
      refine integral_mono hdiff_int.integrableOn hint1 fun x => ?_
      have htri : ‖f k x - u x‖ ≤ ‖f k x‖ + ‖u x‖ := norm_sub_le _ _
      nlinarith [sq_nonneg (‖f k x‖ - ‖u x‖), pow_le_pow_left₀ (norm_nonneg _) htri 2]
    rw [integral_add ((memLp_two_integrable_norm_sq (hf k).1).const_mul 2).integrableOn
        ((memLp_two_integrable_norm_sq hu.1).const_mul 2).integrableOn,
      integral_const_mul, integral_const_mul] at hle
    linarith
  -- Bound on closedBall 0 R via 3-term split
  have hwf_memLp := (bump_conv_memLp_and_norm_sq_le b (hf k).1).1
  have hwu_memLp := (bump_conv_memLp_and_norm_sq_le b hu.1).1
  have hm1_int : Integrable (fun x : E3 => ‖wf k x - f k x‖ ^ 2) :=
    (hwf_memLp.sub (hf k).1).norm.integrable_sq
  have hm2_int : Integrable (fun x : E3 => ‖wf k x - wu x‖ ^ 2) :=
    (hwf_memLp.sub hwu_memLp).norm.integrable_sq
  have hm3_int : Integrable (fun x : E3 => ‖wu x - u x‖ ^ 2) :=
    (hwu_memLp.sub hu.1).norm.integrable_sq
  have hm1 : (∫ x in Metric.closedBall (0 : E3) R, ‖wf k x - f k x‖ ^ 2) ≤ ε / 100 := by
    have h1 := setIntegral_le_integral (s := Metric.closedBall (0 : E3) R) hm1_int
      (Eventually.of_forall fun _ => sq_nonneg _)
    have h2 := (h1_mollify_error b (hf k)).trans (mul_le_mul_of_nonneg_left (hf_grad k) (sq_nonneg _))
    exact h1.trans (h2.trans hδ_sq)
  have hm3 : (∫ x in Metric.closedBall (0 : E3) R, ‖wu x - u x‖ ^ 2) ≤ ε / 100 := by
    have h1 := setIntegral_le_integral (s := Metric.closedBall (0 : E3) R) hm3_int
      (Eventually.of_forall fun _ => sq_nonneg _)
    have h2 := (h1_mollify_error b hu).trans (mul_le_mul_of_nonneg_left hu_grad (sq_nonneg _))
    exact h1.trans (h2.trans hδ_sq)
  have hin : (∫ x in Metric.closedBall (0 : E3) R, ‖f k x - u x‖ ^ 2) ≤ 9 * ε / 100 := by
    have hdom_int : IntegrableOn (fun x : E3 =>
        3 * ‖wf k x - f k x‖ ^ 2 + 3 * ‖wf k x - wu x‖ ^ 2 + 3 * ‖wu x - u x‖ ^ 2)
        (Metric.closedBall (0 : E3) R) volume :=
      ((hm1_int.const_mul 3).integrableOn.add (hm2_int.const_mul 3).integrableOn).add
        (hm3_int.const_mul 3).integrableOn
    have hle : (∫ x in Metric.closedBall (0 : E3) R, ‖f k x - u x‖ ^ 2) ≤
        ∫ x in Metric.closedBall (0 : E3) R,
          (3 * ‖wf k x - f k x‖ ^ 2 + 3 * ‖wf k x - wu x‖ ^ 2 + 3 * ‖wu x - u x‖ ^ 2) := by
      refine integral_mono hdiff_int.integrableOn hdom_int fun x => ?_
      have htri : ‖f k x - u x‖ ≤ ‖wf k x - f k x‖ + ‖wf k x - wu x‖ + ‖wu x - u x‖ := by
        calc ‖f k x - u x‖
            = ‖-(wf k x - f k x) + ((wf k x - wu x) + (wu x - u x))‖ := by congr 1; ring
          _ ≤ ‖-(wf k x - f k x)‖ + ‖(wf k x - wu x) + (wu x - u x)‖ := norm_add_le _ _
          _ ≤ ‖wf k x - f k x‖ + (‖wf k x - wu x‖ + ‖wu x - u x‖) := by
              rw [norm_neg]; linarith [norm_add_le (wf k x - wu x) (wu x - u x)]
          _ = _ := by ring
      set a1 := ‖wf k x - f k x‖
      set a2 := ‖wf k x - wu x‖
      set a3 := ‖wu x - u x‖
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a2 - a3), sq_nonneg (a3 - a1)]
    have hdom12 : IntegrableOn (fun x : E3 =>
        3 * ‖wf k x - f k x‖ ^ 2 + 3 * ‖wf k x - wu x‖ ^ 2)
        (Metric.closedBall (0 : E3) R) volume :=
      (hm1_int.const_mul 3).integrableOn.add (hm2_int.const_mul 3).integrableOn
    rw [integral_add hdom12 (hm3_int.const_mul 3).integrableOn,
      integral_add (hm1_int.const_mul 3).integrableOn (hm2_int.const_mul 3).integrableOn,
      integral_const_mul, integral_const_mul, integral_const_mul] at hle
    linarith
  linarith

lemma coulomb_tendsto_of_strong_L2_H1 {f : ℕ → E3 → ℂ} {g : ℕ → Fin 3 → E3 → ℂ}
    {u : E3 → ℂ} {v : Fin 3 → E3 → ℂ} {M K : ℝ} (_hM : 0 ≤ M) (_hK : 0 ≤ K)
    (hf : ∀ k, IsH1 (f k) (g k)) (hu : IsH1 u v)
    (hf_L2 : ∀ k, (∫ x : E3, ‖f k x‖ ^ 2) ≤ M)
    (hu_L2 : (∫ x : E3, ‖u x‖ ^ 2) ≤ M)
    (hf_grad : ∀ k, (∑ α : Fin 3, ∫ x : E3, ‖g k α x‖ ^ 2) ≤ K)
    (hu_grad : (∑ α : Fin 3, ∫ x : E3, ‖v α x‖ ^ 2) ≤ K)
    (hstrong : Tendsto (fun k => ∫ x : E3, ‖f k x - u x‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x : E3, ‖f k x‖ ^ 2 / ‖x‖) atTop (𝓝 (∫ x : E3, ‖u x‖ ^ 2 / ‖x‖)) := by
  have hcoul_u := coulomb_grad_bound hu (0 : E3)
  have hcoul_fk : ∀ k, Integrable (fun x : E3 => ‖f k x‖ ^ 2 / ‖x‖) ∧
      (∫ x : E3, ‖f k x‖ ^ 2 / ‖x‖) ≤ Real.sqrt K * Real.sqrt M := by
    intro k
    have h := coulomb_grad_bound (hf k) (0 : E3)
    have hrew : (fun x : E3 => ‖f k x‖ ^ 2 / ‖x - (0 : E3)‖) = fun x => ‖f k x‖ ^ 2 / ‖x‖ := by
      ext x; simp
    rw [hrew] at h
    refine ⟨h.1, h.2.trans (mul_le_mul (Real.sqrt_le_sqrt (hf_grad k))
      (Real.sqrt_le_sqrt (hf_L2 k)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))⟩
  have hu_int : Integrable (fun x : E3 => ‖u x‖ ^ 2 / ‖x‖) := by
    simpa [sub_zero] using hcoul_u.1
  have hu_bound : (∫ x : E3, ‖u x‖ ^ 2 / ‖x‖) ≤ Real.sqrt K * Real.sqrt M := by
    have h := hcoul_u.2
    simp only [sub_zero] at h
    exact h.trans (mul_le_mul (Real.sqrt_le_sqrt hu_grad) (Real.sqrt_le_sqrt hu_L2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  set B : ℝ := 2 * (Real.sqrt K * Real.sqrt M) + 1
  have hB_pos : 0 < B := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  let t : ℝ := 2 * B / ε
  have ht_pos : 0 < t := by positivity
  have hdiff_coul_tendsto : Tendsto (fun k => ∫ x : E3, ‖f k x - u x‖ ^ 2 / ‖x‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => integral_nonneg fun x => div_nonneg (sq_nonneg _) (norm_nonneg _))
      (fun k => ?_) (show Tendsto (fun k => Real.sqrt (4 * K) * Real.sqrt (∫ x : E3, ‖f k x - u x‖ ^ 2)) atTop (𝓝 0) by
        simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hstrong).const_mul (Real.sqrt (4 * K)))
    have hsub_h1 : IsH1 (fun x => f k x - u x) (fun α x => g k α x - v α x) :=
      isH1_sub (hf k) hu
    have hc := (coulomb_grad_bound hsub_h1 (0 : E3)).2
    simp only [sub_zero] at hc
    have hgrad_sub : (∑ α : Fin 3, ∫ x : E3, ‖g k α x - v α x‖ ^ 2) ≤ 4 * K := by
      have heach : ∀ α : Fin 3, (∫ x : E3, ‖g k α x - v α x‖ ^ 2) ≤
          2 * (∫ x : E3, ‖g k α x‖ ^ 2) + 2 * (∫ x : E3, ‖v α x‖ ^ 2) := by
        intro α
        have h1 : Integrable (fun x : E3 => ‖g k α x - v α x‖ ^ 2) :=
          ((hf k).2.1 α |>.sub (hu.2.1 α)).norm.integrable_sq
        have h2 : Integrable (fun x : E3 => 2 * ‖g k α x‖ ^ 2 + 2 * ‖v α x‖ ^ 2) :=
          ((memLp_two_integrable_norm_sq ((hf k).2.1 α)).const_mul 2).add
            ((memLp_two_integrable_norm_sq (hu.2.1 α)).const_mul 2)
        have hle := integral_mono h1 h2 fun x => by
          have htri : ‖g k α x - v α x‖ ≤ ‖g k α x‖ + ‖v α x‖ := norm_sub_le _ _
          nlinarith [sq_nonneg (‖g k α x‖ - ‖v α x‖), pow_le_pow_left₀ (norm_nonneg _) htri 2]
        rw [integral_add ((memLp_two_integrable_norm_sq ((hf k).2.1 α)).const_mul 2)
            ((memLp_two_integrable_norm_sq (hu.2.1 α)).const_mul 2),
          integral_const_mul, integral_const_mul] at hle
        exact hle
      have hsum : (∑ α : Fin 3, ∫ x : E3, ‖g k α x - v α x‖ ^ 2) ≤
          ∑ α : Fin 3, (2 * (∫ x : E3, ‖g k α x‖ ^ 2) + 2 * (∫ x : E3, ‖v α x‖ ^ 2)) :=
        Finset.sum_le_sum fun α _ => heach α
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      linarith [hf_grad k, hu_grad]
    exact hc.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hgrad_sub) (Real.sqrt_nonneg _))
  have hev := (tendsto_order.1 hdiff_coul_tendsto).2 (ε / (2 * t)) (by positivity)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨N₀, fun k hk => ?_⟩
  have hsub_int : Integrable (fun x : E3 => ‖f k x - u x‖ ^ 2 / ‖x‖) := by
    simpa [sub_zero] using (coulomb_grad_bound (isH1_sub (hf k) hu) (0 : E3)).1
  have hdiff_eq : (∫ x : E3, ‖f k x‖ ^ 2 / ‖x‖) - (∫ x : E3, ‖u x‖ ^ 2 / ‖x‖) =
      ∫ x : E3, (‖f k x‖ ^ 2 / ‖x‖ - ‖u x‖ ^ 2 / ‖x‖) :=
    (integral_sub (hcoul_fk k).1 hu_int).symm
  rw [Real.dist_eq, hdiff_eq]
  have hdom_int : Integrable (fun x : E3 =>
      (t / 2) * (‖f k x - u x‖ ^ 2 / ‖x‖) +
      (1 / t) * (‖f k x‖ ^ 2 / ‖x‖ + ‖u x‖ ^ 2 / ‖x‖)) :=
    (hsub_int.const_mul (t / 2)).add (((hcoul_fk k).1.add hu_int).const_mul (1 / t))
  have habs_le : |∫ x : E3, (‖f k x‖ ^ 2 / ‖x‖ - ‖u x‖ ^ 2 / ‖x‖)| ≤
      ∫ x : E3, ((t / 2) * (‖f k x - u x‖ ^ 2 / ‖x‖) +
        (1 / t) * (‖f k x‖ ^ 2 / ‖x‖ + ‖u x‖ ^ 2 / ‖x‖)) := by
    calc |∫ x : E3, (‖f k x‖ ^ 2 / ‖x‖ - ‖u x‖ ^ 2 / ‖x‖)|
        ≤ ∫ x : E3, |‖f k x‖ ^ 2 / ‖x‖ - ‖u x‖ ^ 2 / ‖x‖| := abs_integral_le_integral_abs
      _ ≤ ∫ x : E3, ((t / 2) * (‖f k x - u x‖ ^ 2 / ‖x‖) +
            (1 / t) * (‖f k x‖ ^ 2 / ‖x‖ + ‖u x‖ ^ 2 / ‖x‖)) := by
          refine integral_mono ((hcoul_fk k).1.sub hu_int).abs hdom_int fun x => ?_
          rw [← sub_div, abs_div, abs_of_nonneg (norm_nonneg x)]
          have hnum : |‖f k x‖ ^ 2 - ‖u x‖ ^ 2| ≤
              (t / 2) * ‖f k x - u x‖ ^ 2 + (1 / t) * (‖f k x‖ ^ 2 + ‖u x‖ ^ 2) := by
            have hfac : |‖f k x‖ ^ 2 - ‖u x‖ ^ 2| = |‖f k x‖ - ‖u x‖| * (‖f k x‖ + ‖u x‖) := by
              rw [show ‖f k x‖ ^ 2 - ‖u x‖ ^ 2 = (‖f k x‖ - ‖u x‖) * (‖f k x‖ + ‖u x‖) by ring,
                abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
            have h1 : |‖f k x‖ - ‖u x‖| ≤ ‖f k x - u x‖ := abs_norm_sub_norm_le _ _
            have h2 : |‖f k x‖ ^ 2 - ‖u x‖ ^ 2| ≤ ‖f k x - u x‖ * (‖f k x‖ + ‖u x‖) := by
              rw [hfac]
              exact mul_le_mul_of_nonneg_right h1 (add_nonneg (norm_nonneg _) (norm_nonneg _))
            have h3 : ‖f k x - u x‖ * (‖f k x‖ + ‖u x‖) ≤
                (t / 2) * ‖f k x - u x‖ ^ 2 + (1 / (2 * t)) * (‖f k x‖ + ‖u x‖) ^ 2 := by
              have hsq : 0 ≤ (t * ‖f k x - u x‖ - (‖f k x‖ + ‖u x‖)) ^ 2 := sq_nonneg _
              have hmul : 2 * t * (‖f k x - u x‖ * (‖f k x‖ + ‖u x‖)) ≤
                  2 * t * ((t / 2) * ‖f k x - u x‖ ^ 2 + (1 / (2 * t)) * (‖f k x‖ + ‖u x‖) ^ 2) := by
                have hid : 2 * t * ((t / 2) * ‖f k x - u x‖ ^ 2 +
                    (1 / (2 * t)) * (‖f k x‖ + ‖u x‖) ^ 2) =
                    t ^ 2 * ‖f k x - u x‖ ^ 2 + (‖f k x‖ + ‖u x‖) ^ 2 := by
                  field_simp [ht_pos.ne']
                rw [hid]
                nlinarith
              exact le_of_mul_le_mul_left hmul (by positivity)
            have h4 : (‖f k x‖ + ‖u x‖) ^ 2 ≤ 2 * (‖f k x‖ ^ 2 + ‖u x‖ ^ 2) := by
              nlinarith [sq_nonneg (‖f k x‖ - ‖u x‖)]
            have h5 : (1 / (2 * t)) * (‖f k x‖ + ‖u x‖) ^ 2 ≤
                (1 / t) * (‖f k x‖ ^ 2 + ‖u x‖ ^ 2) := by
              have : (1 / (2 * t)) * (2 * (‖f k x‖ ^ 2 + ‖u x‖ ^ 2)) =
                  (1 / t) * (‖f k x‖ ^ 2 + ‖u x‖ ^ 2) := by field_simp [ht_pos.ne']
              nlinarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 / (2 * t) by positivity)]
            linarith
          have hdiv := div_le_div_of_nonneg_right hnum (norm_nonneg x)
          have hrew : ((t / 2) * ‖f k x - u x‖ ^ 2 + (1 / t) * (‖f k x‖ ^ 2 + ‖u x‖ ^ 2)) / ‖x‖ =
              (t / 2) * (‖f k x - u x‖ ^ 2 / ‖x‖) + (1 / t) * (‖f k x‖ ^ 2 / ‖x‖ + ‖u x‖ ^ 2 / ‖x‖) := by
            ring
          rwa [hrew] at hdiv
  have hdom_r : Integrable (fun x : E3 =>
      (1 / t) * (‖f k x‖ ^ 2 / ‖x‖ + ‖u x‖ ^ 2 / ‖x‖)) :=
    ((hcoul_fk k).1.add hu_int).const_mul (1 / t)
  rw [integral_add (hsub_int.const_mul (t / 2)) hdom_r,
    integral_const_mul, integral_const_mul, integral_add (hcoul_fk k).1 hu_int] at habs_le
  have hk_small : (t / 2) * (∫ x : E3, ‖f k x - u x‖ ^ 2 / ‖x‖) < ε / 4 := by
    have hlt := hN₀ k hk
    have hmul := mul_lt_mul_of_pos_left hlt (show 0 < t / 2 by positivity)
    have hid : (t / 2) * (ε / (2 * t)) = ε / 4 := by field_simp [ht_pos.ne']; ring
    linarith
  have hk_tail : (1 / t) * ((∫ x : E3, ‖f k x‖ ^ 2 / ‖x‖) + ∫ x : E3, ‖u x‖ ^ 2 / ‖x‖) ≤ ε / 2 := by
    have hsum_le : (∫ x : E3, ‖f k x‖ ^ 2 / ‖x‖) + (∫ x : E3, ‖u x‖ ^ 2 / ‖x‖) ≤ B := by
      linarith [(hcoul_fk k).2, hu_bound]
    have hid : (1 / t) * B = ε / 2 := by
      dsimp only [t]
      field_simp [hB_pos.ne', hε.ne']
    have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 1 / t by positivity)
    linarith
  linarith

lemma exists_ae_subseq_fin :
    ∀ (m : ℕ) (f : Fin m → ℕ → E3 → ℂ) (u : Fin m → E3 → ℂ),
    (∀ r k, MemLp (f r k) 2) → (∀ r, MemLp (u r) 2) →
    (∀ r, Tendsto (fun k => ∫ x : E3, ‖f r k x - u r x‖ ^ 2) atTop (𝓝 0)) →
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ r : Fin m, ∀ᵐ x : E3, Tendsto (fun k => f r (ns k) x) atTop (𝓝 (u r x))
  | 0, _, _, _, _, _ => ⟨id, strictMono_id, fun r => Fin.elim0 r⟩
  | m + 1, f, u, hf, hu, hstrong => by
    obtain ⟨ns₁, hns₁, hae₁⟩ := exists_ae_subseq_fin m (fun r => f r.castSucc) (fun r => u r.castSucc)
      (fun r k => hf r.castSucc k) (fun r => hu r.castSucc) (fun r => hstrong r.castSucc)
    have hstrong_last : Tendsto (fun k => ∫ x : E3, ‖f (Fin.last m) (ns₁ k) x - u (Fin.last m) x‖ ^ 2)
        atTop (𝓝 0) :=
      (hstrong (Fin.last m)).comp hns₁.tendsto_atTop
    have heLp : Tendsto (fun k => eLpNorm (f (Fin.last m) (ns₁ k) - u (Fin.last m)) 2 volume)
        atTop (𝓝 0) := by
      have hnorm : Tendsto (fun k => ‖((hf (Fin.last m) (ns₁ k)).sub (hu (Fin.last m))).toLp
          (f (Fin.last m) (ns₁ k) - u (Fin.last m))‖) atTop (𝓝 0) := by
        have hsqrt : Tendsto (fun k => Real.sqrt (∫ x : E3, ‖f (Fin.last m) (ns₁ k) x - u (Fin.last m) x‖ ^ 2))
            atTop (𝓝 0) := by
          simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hstrong_last
        refine hsqrt.congr fun k => ?_
        have hsq := toLp_norm_sq_eq ((hf (Fin.last m) (ns₁ k)).sub (hu (Fin.last m)))
        change Real.sqrt (∫ x : E3, ‖(f (Fin.last m) (ns₁ k) - u (Fin.last m)) x‖ ^ 2) = _
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have heq : ∀ k, eLpNorm (f (Fin.last m) (ns₁ k) - u (Fin.last m)) 2 volume =
          ENNReal.ofReal ‖((hf (Fin.last m) (ns₁ k)).sub (hu (Fin.last m))).toLp
            (f (Fin.last m) (ns₁ k) - u (Fin.last m))‖ := by
        intro k
        have hsub := (hf (Fin.last m) (ns₁ k)).sub (hu (Fin.last m))
        rw [Lp.norm_def, ENNReal.ofReal_toReal]
        · exact (eLpNorm_congr_ae hsub.coeFn_toLp).symm
        · exact (eLpNorm_congr_ae hsub.coeFn_toLp).trans_lt hsub.eLpNorm_lt_top |>.ne
      simp_rw [heq]
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
    have htm := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
      (fun k => (hf (Fin.last m) (ns₁ k)).aestronglyMeasurable)
      (hu (Fin.last m)).aestronglyMeasurable heLp
    obtain ⟨ns₂, hns₂, hae₂⟩ := htm.exists_seq_tendsto_ae
    refine ⟨ns₁ ∘ ns₂, hns₁.comp hns₂, fun r => ?_⟩
    refine Fin.lastCases ?_ ?_ r
    · exact hae₂
    · intro r'
      filter_upwards [hae₁ r'] with x hx
      exact hx.comp hns₂.tendsto_atTop

lemma two_body_lsc {N : ℕ} {φ : ℕ → Fin N → E3 → Fin 2 → ℂ}
    {g : ℕ → Fin N → Fin 2 → Fin 3 → E3 → ℂ}
    {u : Fin N → E3 → Fin 2 → ℂ} {v : Fin N → Fin 2 → Fin 3 → E3 → ℂ}
    (hφ : ∀ k i σ, IsH1 (fun x => φ k i x σ) (g k i σ))
    (hu : ∀ i σ, IsH1 (fun x => u i x σ) (v i σ))
    (hae : ∀ i σ, ∀ᵐ x : E3, Tendsto (fun k => φ k i x σ) atTop (𝓝 (u i x σ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      (∫ x : E3, ∫ y : E3,
        (density u x * density u y -
          ∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix u x σ y τ‖ ^ 2) / dist x y) - ε ≤
      ∫ x : E3, ∫ y : E3,
        (density (φ k) x * density (φ k) y -
          ∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix (φ k) x σ y τ‖ ^ 2) / dist x y := by
  intro ε hε
  let F : (Fin N → E3 → Fin 2 → ℂ) → E3 × E3 → ℝ := fun ψ p =>
    (density ψ p.1 * density ψ p.2 -
      ∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix ψ p.1 σ p.2 τ‖ ^ 2) / dist p.1 p.2
  have hF_nonneg : ∀ (ψ : Fin N → E3 → Fin 2 → ℂ) (p : E3 × E3), 0 ≤ F ψ p := fun ψ p =>
    div_nonneg (sub_nonneg.mpr (exchange_le_direct_pointwise ψ p.1 p.2)) dist_nonneg
  have hF_int : ∀ (ψ : Fin N → E3 → Fin 2 → ℂ) (h : Fin N → Fin 2 → Fin 3 → E3 → ℂ),
      (∀ i σ, IsH1 (fun x => ψ i x σ) (h i σ)) → Integrable (F ψ) (volume.prod volume) := by
    intro ψ h hψ
    have h1 := density_prod_integrable hψ hψ
    have h2 : Integrable (fun p : E3 × E3 =>
        (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix ψ p.1 σ p.2 τ‖ ^ 2) / dist p.1 p.2)
        (volume.prod volume) := by
      have hrew : (fun p : E3 × E3 =>
          (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix ψ p.1 σ p.2 τ‖ ^ 2) / dist p.1 p.2) =
          fun p => ∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix ψ p.1 σ p.2 τ‖ ^ 2 / dist p.1 p.2 := by
        ext p
        simp only [Finset.sum_div]
      rw [hrew]
      exact integrable_sum_univ_real _ fun σ => integrable_sum_univ_real _ fun τ =>
        densityMatrix_norm_sq_prod_integrable hψ σ τ
    refine (h1.sub h2).congr (Eventually.of_forall fun p => ?_)
    simp only [F, Pi.sub_apply, sub_div]
  have hFu_int := hF_int u v hu
  have hFk_int : ∀ k, Integrable (F (φ k)) (volume.prod volume) := fun k => hF_int (φ k) (g k) (hφ k)
  have hae_all : ∀ᵐ x : E3, ∀ i σ, Tendsto (fun k => φ k i x σ) atTop (𝓝 (u i x σ)) := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro σ; exact hae i σ
  have hae_fst : ∀ᵐ p : E3 × E3 ∂(volume.prod volume),
      ∀ i σ, Tendsto (fun k => φ k i p.1 σ) atTop (𝓝 (u i p.1 σ)) :=
    Measure.quasiMeasurePreserving_fst.ae hae_all
  have hae_snd : ∀ᵐ p : E3 × E3 ∂(volume.prod volume),
      ∀ i σ, Tendsto (fun k => φ k i p.2 σ) atTop (𝓝 (u i p.2 σ)) :=
    Measure.quasiMeasurePreserving_snd.ae hae_all
  have hae_F : ∀ᵐ p : E3 × E3 ∂(volume.prod volume),
      Tendsto (fun k => ENNReal.ofReal (F (φ k) p)) atTop (𝓝 (ENNReal.ofReal (F u p))) := by
    filter_upwards [hae_fst, hae_snd] with p hp1 hp2
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have hd1 : Tendsto (fun k => density (φ k) p.1) atTop (𝓝 (density u p.1)) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun σ _ => ((hp1 i σ).norm).pow 2
    have hd2 : Tendsto (fun k => density (φ k) p.2) atTop (𝓝 (density u p.2)) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun σ _ => ((hp2 i σ).norm).pow 2
    have hex : Tendsto (fun k => ∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix (φ k) p.1 σ p.2 τ‖ ^ 2)
        atTop (𝓝 (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix u p.1 σ p.2 τ‖ ^ 2)) :=
      tendsto_finsetSum _ fun σ _ => tendsto_finsetSum _ fun τ _ =>
        (((tendsto_finsetSum _ fun i _ =>
          (hp1 i σ).mul ((Complex.continuous_conj.tendsto _).comp (hp2 i τ))).norm).pow 2)
    exact ((hd1.mul hd2).sub hex).div_const (dist p.1 p.2)
  have hfatou : ∫⁻ p : E3 × E3, ENNReal.ofReal (F u p) ∂(volume.prod volume) ≤
      liminf (fun k => ∫⁻ p : E3 × E3, ENNReal.ofReal (F (φ k) p) ∂(volume.prod volume)) atTop := by
    calc ∫⁻ p : E3 × E3, ENNReal.ofReal (F u p) ∂(volume.prod volume)
        = ∫⁻ p : E3 × E3, liminf (fun k => ENNReal.ofReal (F (φ k) p)) atTop ∂(volume.prod volume) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae_F] with p hp
          exact hp.liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ p : E3 × E3, ENNReal.ofReal (F (φ k) p) ∂(volume.prod volume)) atTop :=
          lintegral_liminf_le' fun k => (hFk_int k).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  set Au : ℝ := ∫ p : E3 × E3, F u p ∂(volume.prod volume)
  let Ak : ℕ → ℝ := fun k => ∫ p : E3 × E3, F (φ k) p ∂(volume.prod volume)
  have hAu_eq : Au = ∫ x : E3, ∫ y : E3, F u (x, y) := integral_prod _ hFu_int
  have hAk_eq : ∀ k, Ak k = ∫ x : E3, ∫ y : E3, F (φ k) (x, y) := fun k => integral_prod _ (hFk_int k)
  change ∀ᶠ k in atTop, (∫ x : E3, ∫ y : E3, F u (x, y)) - ε ≤ ∫ x : E3, ∫ y : E3, F (φ k) (x, y)
  rw [← hAu_eq]
  simp_rw [← hAk_eq]
  have hAu_nonneg : 0 ≤ Au := integral_nonneg fun p => hF_nonneg u p
  have hAk_nonneg : ∀ k, 0 ≤ Ak k := fun k => integral_nonneg fun p => hF_nonneg (φ k) p
  by_cases hneg : Au - ε ≤ 0
  · exact Eventually.of_forall fun k => hneg.trans (hAk_nonneg k)
  · push Not at hneg
    have hlt : ENNReal.ofReal (Au - ε) <
        liminf (fun k => ENNReal.ofReal (Ak k)) atTop := by
      have h1 : ENNReal.ofReal (Au - ε) < ENNReal.ofReal Au :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      have h2 : ENNReal.ofReal Au = ∫⁻ p : E3 × E3, ENNReal.ofReal (F u p) ∂(volume.prod volume) :=
        ofReal_integral_eq_lintegral_ofReal hFu_int (Eventually.of_forall (hF_nonneg u))
      have h3 : ∀ k, ENNReal.ofReal (Ak k) =
          ∫⁻ p : E3 × E3, ENNReal.ofReal (F (φ k) p) ∂(volume.prod volume) :=
        fun k => ofReal_integral_eq_lintegral_ofReal (hFk_int k) (Eventually.of_forall (hF_nonneg (φ k)))
      simp_rw [h3]
      exact h1.trans_le (h2.symm ▸ hfatou)
    filter_upwards [Filter.eventually_lt_of_lt_liminf hlt] with k hk
    exact ((ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le hneg (le_of_lt (by
      by_contra hle; push Not at hle
      exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hk)))).mp hk).le

-- =========================================================================
-- Section 7: Proof of H3
-- =========================================================================

theorem H3_proof : OMA.R_hartree_fock_binds_a_negative_atomic_ion_R2.H3 := by
  intro N hN Z hZ φ g hadm ⟨K, hK⟩ htight
  have hK_nonneg : 0 ≤ K := by
    have h0 : 0 ≤ ∑ i : Fin N, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖g 0 i σ α x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    exact h0.trans (hK 0)
  have hφ_norm_le : ∀ j i σ, (∫ x : E3, ‖φ j i x σ‖ ^ 2) ≤ 1 := by
    intro j i σ
    have hi := (hadm j).2 i i
    simp only [ite_true] at hi
    have hre := congrArg Complex.re hi
    rw [Complex.one_re, Complex.re_sum] at hre
    have heach : ∀ τ : Fin 2, (∫ x : E3, starRingEnd ℂ (φ j i x τ) * φ j i x τ).re =
        ∫ x : E3, ‖φ j i x τ‖ ^ 2 := by
      intro τ
      rw [integral_re_eq (memLp_two_integrable_conj_mul ((hadm j).1 i τ).1 ((hadm j).1 i τ).1)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
      ring
    simp_rw [heach] at hre
    have hle : (∫ x : E3, ‖φ j i x σ‖ ^ 2) ≤ ∑ τ : Fin 2, ∫ x : E3, ‖φ j i x τ‖ ^ 2 :=
      Finset.single_le_sum (f := fun τ => ∫ x : E3, ‖φ j i x τ‖ ^ 2)
        (fun τ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ σ)
    linarith
  have hg_norm_le : ∀ j i σ α, (∫ x : E3, ‖g j i σ α x‖ ^ 2) ≤ K := by
    intro j i σ α
    have h1 : (∫ x : E3, ‖g j i σ α x‖ ^ 2) ≤ ∑ β : Fin 3, ∫ x : E3, ‖g j i σ β x‖ ^ 2 :=
      Finset.single_le_sum (f := fun β => ∫ x : E3, ‖g j i σ β x‖ ^ 2)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ α)
    have h2 : (∑ β : Fin 3, ∫ x : E3, ‖g j i σ β x‖ ^ 2) ≤
        ∑ τ : Fin 2, ∑ β : Fin 3, ∫ x : E3, ‖g j i τ β x‖ ^ 2 :=
      Finset.single_le_sum (f := fun τ => ∑ β : Fin 3, ∫ x : E3, ‖g j i τ β x‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
        (Finset.mem_univ σ)
    have h3 : (∑ τ : Fin 2, ∑ β : Fin 3, ∫ x : E3, ‖g j i τ β x‖ ^ 2) ≤
        ∑ l : Fin N, ∑ τ : Fin 2, ∑ β : Fin 3, ∫ x : E3, ‖g j l τ β x‖ ^ 2 :=
      Finset.single_le_sum (f := fun l => ∑ τ : Fin 2, ∑ β : Fin 3, ∫ x : E3, ‖g j l τ β x‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)
    exact h1.trans (h2.trans (h3.trans (hK j)))
  -- Pack all 2*N + 6*N = 8*N sequences in Lp ℂ 2 volume
  let e1 : (Fin N × Fin 2) ≃ Fin (N * 2) := finProdFinEquiv
  let e2 : ((Fin N × Fin 2) × Fin 3) ≃ Fin (N * 2 * 3) :=
    (Equiv.prodCongr e1 (Equiv.refl (Fin 3))).trans finProdFinEquiv
  let eAll : ((Fin N × Fin 2) ⊕ ((Fin N × Fin 2) × Fin 3)) ≃ Fin (N * 2 + N * 2 * 3) :=
    (Equiv.sumCongr e1 e2).trans finSumFinEquiv
  let seqAll : Fin (N * 2 + N * 2 * 3) → ℕ → Lp ℂ 2 (volume : Measure E3) := fun r j =>
    match eAll.symm r with
    | Sum.inl (i, σ) => ((hadm j).1 i σ).1.toLp (fun x => φ j i x σ)
    | Sum.inr ((i, σ), α) => (((hadm j).1 i σ).2.1 α).toLp (g j i σ α)
  let Mbound : ℝ := Real.sqrt (max 1 K)
  have hMbound_nonneg : 0 ≤ Mbound := Real.sqrt_nonneg _
  have hseq_bdd : ∀ r j, ‖seqAll r j‖ ≤ Mbound := by
    intro r j
    dsimp only [seqAll]
    cases h : eAll.symm r with
    | inl p =>
      rcases p with ⟨i, σ⟩
      have hsq : ‖((hadm j).1 i σ).1.toLp (fun x => φ j i x σ)‖ ^ 2 ≤ max 1 K := by
        rw [toLp_norm_sq_eq]; exact (hφ_norm_le j i σ).trans (le_max_left 1 K)
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    | inr p =>
      rcases p with ⟨⟨i, σ⟩, α⟩
      have hsq : ‖(((hadm j).1 i σ).2.1 α).toLp (g j i σ α)‖ ^ 2 ≤ max 1 K := by
        rw [toLp_norm_sq_eq]; exact (hg_norm_le j i σ α).trans (le_max_right 1 K)
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
  obtain ⟨ns, limAll, hns_mono, _, hweak_all⟩ :=
    weak_compact_fin (N * 2 + N * 2 * 3) seqAll Mbound hMbound_nonneg hseq_bdd
  let uLp : Fin N → Fin 2 → Lp ℂ 2 (volume : Measure E3) :=
    fun i σ => limAll (eAll (Sum.inl (i, σ)))
  let vLp : Fin N → Fin 2 → Fin 3 → Lp ℂ 2 (volume : Measure E3) :=
    fun i σ α => limAll (eAll (Sum.inr ((i, σ), α)))
  let u : Fin N → E3 → Fin 2 → ℂ := fun i x σ => (uLp i σ : E3 → ℂ) x
  let v : Fin N → Fin 2 → Fin 3 → E3 → ℂ := fun i σ α x => (vLp i σ α : E3 → ℂ) x
  have hu_memLp : ∀ i σ, MemLp (fun x => u i x σ) 2 := fun i σ => Lp.memLp (uLp i σ)
  have hv_memLp : ∀ i σ α, MemLp (v i σ α) 2 := fun i σ α => Lp.memLp (vLp i σ α)
  have hweak_φ : ∀ i σ, ∀ w : E3 → ℂ, MemLp w 2 →
      Tendsto (fun k => ∫ x : E3, starRingEnd ℂ (φ (ns k) i x σ) * w x) atTop
        (𝓝 (∫ x : E3, starRingEnd ℂ (u i x σ) * w x)) := by
    intro i σ w hw
    have h1 := hweak_all (eAll (Sum.inl (i, σ))) (hw.toLp w)
    have hseq_eq : ∀ k, seqAll (eAll (Sum.inl (i, σ))) (ns k) =
        ((hadm (ns k)).1 i σ).1.toLp (fun x => φ (ns k) i x σ) := by
      intro k; simp [seqAll]
    simp_rw [hseq_eq, toLp_inner_eq] at h1
    have hu_eq : ⟪uLp i σ, hw.toLp w⟫_ℂ = ∫ x : E3, starRingEnd ℂ (u i x σ) * w x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hw.coeFn_toLp] with x hwx
      rw [hwx, RCLike.inner_apply, mul_comm]
    simpa [uLp, hu_eq] using h1
  have hweak_g : ∀ i σ α, ∀ w : E3 → ℂ, MemLp w 2 →
      Tendsto (fun k => ∫ x : E3, starRingEnd ℂ (g (ns k) i σ α x) * w x) atTop
        (𝓝 (∫ x : E3, starRingEnd ℂ (v i σ α x) * w x)) := by
    intro i σ α w hw
    have h1 := hweak_all (eAll (Sum.inr ((i, σ), α))) (hw.toLp w)
    have hseq_eq : ∀ k, seqAll (eAll (Sum.inr ((i, σ), α))) (ns k) =
        (((hadm (ns k)).1 i σ).2.1 α).toLp (g (ns k) i σ α) := by
      intro k; simp [seqAll]
    simp_rw [hseq_eq, toLp_inner_eq] at h1
    have hv_eq : ⟪vLp i σ α, hw.toLp w⟫_ℂ = ∫ x : E3, starRingEnd ℂ (v i σ α x) * w x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hw.coeFn_toLp] with x hwx
      rw [hwx, RCLike.inner_apply, mul_comm]
    simpa [vLp, hv_eq] using h1
  have hu_isH1 : ∀ i σ, IsH1 (fun x => u i x σ) (v i σ) := fun i σ =>
    weak_limit_isH1 (fun k => (hadm (ns k)).1 i σ) (hu_memLp i σ) (hv_memLp i σ)
      (hweak_φ i σ) (hweak_g i σ)
  have hu_L2_le : ∀ i σ, (∫ x : E3, ‖u i x σ‖ ^ 2) ≤ 1 := by
    intro i σ
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := (weak_lsc_norm_sq_memLp (fun k => ((hadm (ns k)).1 i σ).1)
      (hu_memLp i σ) (hweak_φ i σ) ε hε).exists
    linarith [hφ_norm_le (ns k) i σ]
  have hv_grad_le : ∀ i σ, (∑ α : Fin 3, ∫ x : E3, ‖v i σ α x‖ ^ 2) ≤ K := by
    intro i σ
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev : ∀ α : Fin 3, ∀ᶠ k in atTop,
        (∫ x : E3, ‖v i σ α x‖ ^ 2) - ε / 3 ≤ ∫ x : E3, ‖g (ns k) i σ α x‖ ^ 2 :=
      fun α => weak_lsc_norm_sq_memLp (fun k => ((hadm (ns k)).1 i σ).2.1 α)
        (hv_memLp i σ α) (hweak_g i σ α) (ε / 3) (by positivity)
    have hall : ∀ᶠ k in atTop, ∀ α : Fin 3,
        (∫ x : E3, ‖v i σ α x‖ ^ 2) - ε / 3 ≤ ∫ x : E3, ‖g (ns k) i σ α x‖ ^ 2 := by
      rw [Filter.eventually_all]
      exact hev
    obtain ⟨k, hk⟩ := hall.exists
    have hsum : (∑ α : Fin 3, ((∫ x : E3, ‖v i σ α x‖ ^ 2) - ε / 3)) ≤
        ∑ α : Fin 3, ∫ x : E3, ‖g (ns k) i σ α x‖ ^ 2 :=
      Finset.sum_le_sum fun α _ => hk α
    have hg_le : (∑ α : Fin 3, ∫ x : E3, ‖g (ns k) i σ α x‖ ^ 2) ≤ K := by
      have h2 : (∑ α : Fin 3, ∫ x : E3, ‖g (ns k) i σ α x‖ ^ 2) ≤
          ∑ τ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖g (ns k) i τ α x‖ ^ 2 :=
        Finset.single_le_sum (f := fun τ => ∑ α : Fin 3, ∫ x : E3, ‖g (ns k) i τ α x‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
          (Finset.mem_univ σ)
      have h3 : (∑ τ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖g (ns k) i τ α x‖ ^ 2) ≤
          ∑ l : Fin N, ∑ τ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖g (ns k) l τ α x‖ ^ 2 :=
        Finset.single_le_sum (f := fun l => ∑ τ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖g (ns k) l τ α x‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)
      exact h2.trans (h3.trans (hK (ns k)))
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    linarith
  have hφ_grad_le : ∀ k i σ, (∑ α : Fin 3, ∫ x : E3, ‖g (ns k) i σ α x‖ ^ 2) ≤ K := by
    intro k i σ
    have h2 : (∑ α : Fin 3, ∫ x : E3, ‖g (ns k) i σ α x‖ ^ 2) ≤
        ∑ τ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖g (ns k) i τ α x‖ ^ 2 :=
      Finset.single_le_sum (f := fun τ => ∑ α : Fin 3, ∫ x : E3, ‖g (ns k) i τ α x‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
        (Finset.mem_univ σ)
    have h3 : (∑ τ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖g (ns k) i τ α x‖ ^ 2) ≤
        ∑ l : Fin N, ∑ τ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖g (ns k) l τ α x‖ ^ 2 :=
      Finset.single_le_sum (f := fun l => ∑ τ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖g (ns k) l τ α x‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)
    exact h2.trans (h3.trans (hK (ns k)))
  -- Strong L² convergence of every component (i, σ)
  have hstrong_φ : ∀ i σ, Tendsto (fun k => ∫ x : E3, ‖φ (ns k) i x σ - u i x σ‖ ^ 2) atTop (𝓝 0) := by
    intro i σ
    refine strong_L2_of_weak_H1_tight (M := 1) (K := K) zero_le_one hK_nonneg
      (fun k => (hadm (ns k)).1 i σ) (hu_isH1 i σ)
      (fun k => hφ_norm_le (ns k) i σ) (hu_L2_le i σ)
      (fun k => hφ_grad_le k i σ) (hv_grad_le i σ)
      (hweak_φ i σ) ?_
    intro ε hε
    obtain ⟨R, hR, hR_ev⟩ := htight ε hε
    refine ⟨R, hR, ?_⟩
    filter_upwards [hns_mono.tendsto_atTop.eventually hR_ev] with k hk
    have hdens_int : Integrable (density (φ (ns k))) :=
      integrable_sum_univ_real _ fun l => integrable_sum_univ_real _ fun τ =>
        memLp_two_integrable_norm_sq ((hadm (ns k)).1 l τ).1
    have hle_pt : ∀ x : E3, ‖φ (ns k) i x σ‖ ^ 2 ≤ density (φ (ns k)) x := by
      intro x
      dsimp only [density]
      have h1 : ‖φ (ns k) i x σ‖ ^ 2 ≤ ∑ τ : Fin 2, ‖φ (ns k) i x τ‖ ^ 2 :=
        Finset.single_le_sum (f := fun τ => ‖φ (ns k) i x τ‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ σ)
      have h2 : (∑ τ : Fin 2, ‖φ (ns k) i x τ‖ ^ 2) ≤
          ∑ l : Fin N, ∑ τ : Fin 2, ‖φ (ns k) l x τ‖ ^ 2 :=
        Finset.single_le_sum (f := fun l => ∑ τ : Fin 2, ‖φ (ns k) l x τ‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact h1.trans h2
    exact (integral_mono (memLp_two_integrable_norm_sq ((hadm (ns k)).1 i σ).1).integrableOn
      hdens_int.integrableOn hle_pt).trans hk
  -- Orthonormality of u
  have hu_orth : ∀ i j : Fin N,
      (∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (u i x σ) * u j x σ) = if i = j then 1 else 0 := by
    intro i j
    have hterm : ∀ σ : Fin 2,
        Tendsto (fun k => ∫ x : E3, starRingEnd ℂ (φ (ns k) i x σ) * φ (ns k) j x σ) atTop
          (𝓝 (∫ x : E3, starRingEnd ℂ (u i x σ) * u j x σ)) := by
      intro σ
      have h1 : Tendsto (fun k => ∫ x : E3, starRingEnd ℂ (φ (ns k) i x σ) * u j x σ) atTop
          (𝓝 (∫ x : E3, starRingEnd ℂ (u i x σ) * u j x σ)) :=
        hweak_φ i σ (fun x => u j x σ) (hu_memLp j σ)
      have h2 : Tendsto (fun k => ∫ x : E3, starRingEnd ℂ (φ (ns k) i x σ) *
          (φ (ns k) j x σ - u j x σ)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
          (show Tendsto (fun k => Real.sqrt (∫ x : E3, ‖φ (ns k) j x σ - u j x σ‖ ^ 2)) atTop (𝓝 0) by
            simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp (hstrong_φ j σ))
        have hcs := norm_inner_le_norm (𝕜 := ℂ)
          (((hadm (ns k)).1 i σ).1.toLp (fun x => φ (ns k) i x σ))
          ((((hadm (ns k)).1 j σ).1.sub (hu_memLp j σ)).toLp (fun x => φ (ns k) j x σ - u j x σ))
        rw [toLp_inner_eq] at hcs
        have hn1 : ‖((hadm (ns k)).1 i σ).1.toLp (fun x => φ (ns k) i x σ)‖ ≤ 1 := by
          rw [← Real.sqrt_sq (norm_nonneg _), toLp_norm_sq_eq]
          exact (Real.sqrt_le_sqrt (hφ_norm_le (ns k) i σ)).trans_eq Real.sqrt_one
        have hn2 : ‖(((hadm (ns k)).1 j σ).1.sub (hu_memLp j σ)).toLp
            (fun x => φ (ns k) j x σ - u j x σ)‖ =
            Real.sqrt (∫ x : E3, ‖φ (ns k) j x σ - u j x σ‖ ^ 2) := by
          rw [← Real.sqrt_sq (norm_nonneg _), toLp_norm_sq_eq]
        rw [hn2] at hcs
        exact hcs.trans (by nlinarith [Real.sqrt_nonneg (∫ x : E3, ‖φ (ns k) j x σ - u j x σ‖ ^ 2)])
      have hadd := h1.add h2
      rw [add_zero] at hadd
      refine hadd.congr fun k => ?_
      have hint2 : Integrable (fun x : E3 => starRingEnd ℂ (φ (ns k) i x σ) * (φ (ns k) j x σ - u j x σ)) :=
        memLp_two_integrable_conj_mul ((hadm (ns k)).1 i σ).1
          (((hadm (ns k)).1 j σ).1.sub (hu_memLp j σ))
      rw [← integral_add (memLp_two_integrable_conj_mul ((hadm (ns k)).1 i σ).1 (hu_memLp j σ)) hint2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      ring
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin 2)) fun σ _ => hterm σ
    have hconst : ∀ k, (∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (φ (ns k) i x σ) * φ (ns k) j x σ) =
        if i = j then 1 else 0 := fun k => (hadm (ns k)).2 i j
    simp_rw [hconst] at hsum
    exact tendsto_nhds_unique hsum tendsto_const_nhds
  have hu_adm : IsAdmissible u v := ⟨hu_isH1, hu_orth⟩
  -- Pass to pointwise a.e. convergent subsequence ms
  obtain ⟨ms, hms_mono, hae_fin⟩ := exists_ae_subseq_fin (N * 2)
    (fun r k x => φ (ns k) (e1.symm r).1 x (e1.symm r).2)
    (fun r x => u (e1.symm r).1 x (e1.symm r).2)
    (fun r k => ((hadm (ns k)).1 (e1.symm r).1 (e1.symm r).2).1)
    (fun r => hu_memLp (e1.symm r).1 (e1.symm r).2)
    (fun r => hstrong_φ (e1.symm r).1 (e1.symm r).2)
  let idx : ℕ → ℕ := ns ∘ ms
  have hidx_mono : StrictMono idx := hns_mono.comp hms_mono
  have hae_idx : ∀ i σ, ∀ᵐ x : E3, Tendsto (fun k => φ (idx k) i x σ) atTop (𝓝 (u i x σ)) := by
    intro i σ
    have h := hae_fin (e1 (i, σ))
    simpa [idx, e1.symm_apply_apply] using h
  refine ⟨u, v, hu_adm, ?_⟩
  intro b hb
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- Split hfEnergy into 3 terms: kinetic (l.s.c.), nuclear (converges), two-body (l.s.c.)
  have h1body_split : ∀ (ψ : Fin N → E3 → Fin 2 → ℂ) (h : Fin N → Fin 2 → Fin 3 → E3 → ℂ),
      (∀ i σ, IsH1 (fun x => ψ i x σ) (h i σ)) →
      (∑ i : Fin N, ∑ σ : Fin 2, ∫ x : E3, ((∑ α : Fin 3, ‖h i σ α x‖ ^ 2) / 2 -
        Z / ‖x‖ * ‖ψ i x σ‖ ^ 2)) =
      (1 / 2) * (∑ i : Fin N, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖h i σ α x‖ ^ 2) -
      Z * (∑ i : Fin N, ∑ σ : Fin 2, ∫ x : E3, ‖ψ i x σ‖ ^ 2 / ‖x‖) := by
    intro ψ h hψ
    have heach : ∀ i σ,
        (∫ x : E3, ((∑ α : Fin 3, ‖h i σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖ψ i x σ‖ ^ 2)) =
        (1 / 2) * (∑ α : Fin 3, ∫ x : E3, ‖h i σ α x‖ ^ 2) -
        Z * (∫ x : E3, ‖ψ i x σ‖ ^ 2 / ‖x‖) := by
      intro i σ
      have hk_each : ∀ α : Fin 3, Integrable (fun x : E3 => ‖h i σ α x‖ ^ 2) :=
        fun α => memLp_two_integrable_norm_sq ((hψ i σ).2.1 α)
      have hk_int : Integrable (fun x : E3 => (∑ α : Fin 3, ‖h i σ α x‖ ^ 2) / 2) :=
        (integrable_finsetSum Finset.univ fun α _ => hk_each α).div_const 2
      have hcoul : Integrable (fun x : E3 => ‖ψ i x σ‖ ^ 2 / ‖x‖) := by
        simpa [sub_zero] using (coulomb_grad_bound (hψ i σ) (0 : E3)).1
      have hrew : (fun x : E3 => Z / ‖x‖ * ‖ψ i x σ‖ ^ 2) = fun x => Z * (‖ψ i x σ‖ ^ 2 / ‖x‖) := by
        ext x; ring
      have hnuc_int : Integrable (fun x : E3 => Z / ‖x‖ * ‖ψ i x σ‖ ^ 2) := by
        rw [hrew]; exact hcoul.const_mul Z
      rw [integral_sub hk_int hnuc_int, integral_div, integral_finsetSum Finset.univ fun α _ => hk_each α,
        hrew, integral_const_mul]
      ring
    simp_rw [heach, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  -- Eventual kinetic l.s.c.
  have hkin_ev : ∀ᶠ k in atTop,
      (1 / 2) * (∑ i : Fin N, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖v i σ α x‖ ^ 2) - ε / 3 ≤
      (1 / 2) * (∑ i : Fin N, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖g (idx k) i σ α x‖ ^ 2) := by
    have heach : ∀ i σ α, ∀ᶠ k in atTop,
        (∫ x : E3, ‖v i σ α x‖ ^ 2) - ε / (9 * (N : ℝ)) ≤
        ∫ x : E3, ‖g (idx k) i σ α x‖ ^ 2 := by
      intro i σ α
      exact hms_mono.tendsto_atTop.eventually
        (weak_lsc_norm_sq_memLp (fun k => ((hadm (ns k)).1 i σ).2.1 α)
          (hv_memLp i σ α) (hweak_g i σ α) (ε / (9 * (N : ℝ))) (by positivity))
    have hall : ∀ᶠ k in atTop, ∀ i σ α,
        (∫ x : E3, ‖v i σ α x‖ ^ 2) - ε / (9 * (N : ℝ)) ≤
        ∫ x : E3, ‖g (idx k) i σ α x‖ ^ 2 := by
      rw [Filter.eventually_all]; intro i
      rw [Filter.eventually_all]; intro σ
      rw [Filter.eventually_all]; intro α
      exact heach i σ α
    filter_upwards [hall] with k hk
    have hsum : (∑ i : Fin N, ∑ σ : Fin 2, ∑ α : Fin 3,
        ((∫ x : E3, ‖v i σ α x‖ ^ 2) - ε / (9 * (N : ℝ)))) ≤
        ∑ i : Fin N, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖g (idx k) i σ α x‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun α _ => hk i σ α
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have hcancel : (N : ℝ) * (2 * (3 * (ε / (9 * (N : ℝ))))) = 2 * ε / 3 := by
      field_simp [hN_pos.ne']
      ring
    linarith
  -- Eventual nuclear convergence
  have hnuc_ev : ∀ᶠ k in atTop,
      Z * (∑ i : Fin N, ∑ σ : Fin 2, ∫ x : E3, ‖φ (idx k) i x σ‖ ^ 2 / ‖x‖) -
      Z * (∑ i : Fin N, ∑ σ : Fin 2, ∫ x : E3, ‖u i x σ‖ ^ 2 / ‖x‖) ≤ ε / 3 := by
    have hconv : Tendsto (fun k => Z * (∑ i : Fin N, ∑ σ : Fin 2,
        ∫ x : E3, ‖φ (idx k) i x σ‖ ^ 2 / ‖x‖)) atTop
        (𝓝 (Z * (∑ i : Fin N, ∑ σ : Fin 2, ∫ x : E3, ‖u i x σ‖ ^ 2 / ‖x‖))) := by
      refine Tendsto.const_mul Z (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun σ _ => ?_)
      exact (coulomb_tendsto_of_strong_L2_H1 (M := 1) (K := K) zero_le_one hK_nonneg
        (fun k => (hadm (ns k)).1 i σ) (hu_isH1 i σ)
        (fun k => hφ_norm_le (ns k) i σ) (hu_L2_le i σ)
        (fun k => hφ_grad_le k i σ) (hv_grad_le i σ) (hstrong_φ i σ)).comp hms_mono.tendsto_atTop
    filter_upwards [(tendsto_order.1 hconv).2
      (Z * (∑ i : Fin N, ∑ σ : Fin 2, ∫ x : E3, ‖u i x σ‖ ^ 2 / ‖x‖) + ε / 3) (by linarith)] with k hk
    linarith
  -- Eventual two-body l.s.c.
  have h2body_ev : ∀ᶠ k in atTop,
      (1 / 2) * (∫ x : E3, ∫ y : E3,
        (density u x * density u y -
          ∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix u x σ y τ‖ ^ 2) / dist x y) - ε / 3 ≤
      (1 / 2) * (∫ x : E3, ∫ y : E3,
        (density (φ (idx k)) x * density (φ (idx k)) y -
          ∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix (φ (idx k)) x σ y τ‖ ^ 2) / dist x y) := by
    filter_upwards [two_body_lsc (fun k => (hadm (idx k)).1) hu_isH1 hae_idx (2 * ε / 3) (by positivity)] with k hk
    linarith
  have hb_ev : ∀ᶠ k in atTop, hfEnergy Z (φ (idx k)) (g (idx k)) ≤ b :=
    hidx_mono.tendsto_atTop.eventually hb
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := (hkin_ev.and (hnuc_ev.and (h2body_ev.and hb_ev))).exists
  unfold hfEnergy at hk4 ⊢
  rw [h1body_split u v hu_isH1]
  rw [h1body_split (φ (idx k)) (g (idx k)) (hadm (idx k)).1] at hk4
  linarith

end HFR2H3Proof

theorem OMA.solution : OMA.R_hartree_fock_binds_a_negative_atomic_ion_R2.H3 :=
  HFR2H3Proof.H3_proof

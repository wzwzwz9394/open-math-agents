import OMAReductions.R_hartree_fock_binds_a_negative_atomic_ion_R2

/-!
# Proof of `hartree-fock-binds-a-negative-atomic-ion.R2.H1`

We prove stability (uniform lower bound on the Hartree-Fock energy) and existence of a
kinetically bounded minimizing sequence for every `N ≥ 2` and `Z > 0`:
1. Using the sharp Coulomb-gradient inequality `coulomb_grad_bound_param` (with `c = 2 * Z`)
   and the pointwise direct-vs-exchange inequality `exchange_le_direct_pointwise`, every
   admissible configuration `(u, v)` satisfies
   `(1 / 4) * (∑ i, ∑ σ, ∑ α, ∫ x, ‖v i σ α x‖ ^ 2) - N * Z ^ 2 ≤ hfEnergy Z u v`.
2. Translating an `L²`-normalized smooth compactly supported bump function to `N`
   pairwise disjoint balls of radius `1` spaced by `3` produces an admissible family
   for every `N : ℕ`, showing the energy set is nonempty and bounded below.
3. Extracting elements within `1 / (j + 1)` of `hfGroundEnergy N Z = sInf S` yields a
   minimizing sequence whose kinetic energies are uniformly bounded by
   `4 * (hfGroundEnergy N Z + 1 + N * Z ^ 2)`.

Attribution: Sections 1, 2, `exchange_le_direct_pointwise`, and `sum_norm_sq_eq_card` below
are adapted verbatim from `proofs/hartree-fock-binds-a-negative-atomic-ion.R1.H3.R1.H3.lean`
by `@Nyovelt` (receipt `/r/151604`, merged on `lefttosolve2/open-math-agents` `main`,
Apache-2.0 license).
-/

namespace HFR2H1Proof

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



-- =========================================================================
-- Section 3: Coercivity, Nonemptiness, and Minimizing Sequence (R2.H1)
-- =========================================================================

lemma hfEnergy_coercive {N : ℕ} {Z : ℝ} (hZ : 0 < Z)
    {u : Fin N → E3 → Fin 2 → ℂ} {v : Fin N → Fin 2 → Fin 3 → E3 → ℂ}
    (huv : IsAdmissible u v) :
    (1 / 4) * (∑ i : Fin N, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖v i σ α x‖ ^ 2) -
      (N : ℝ) * Z ^ 2 ≤ hfEnergy Z u v := by
  have h2body_nonneg :
      0 ≤ (1 / 2) * (∫ x : E3, ∫ y : E3,
        (density u x * density u y -
          (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix u x σ y τ‖ ^ 2)) / dist x y) := by
    refine mul_nonneg (by norm_num) (integral_nonneg fun x => integral_nonneg fun y => ?_)
    exact div_nonneg (sub_nonneg.mpr (exchange_le_direct_pointwise u x y)) dist_nonneg
  have hone_each : ∀ (i : Fin N) (σ : Fin 2),
      (1 / 4) * (∑ α : Fin 3, ∫ x : E3, ‖v i σ α x‖ ^ 2) -
        Z ^ 2 * (∫ x : E3, ‖u i x σ‖ ^ 2) ≤
      ∫ x : E3, ((∑ α : Fin 3, ‖v i σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖u i x σ‖ ^ 2) := by
    intro i σ
    have hkin_each : ∀ α : Fin 3, Integrable (fun x : E3 => ‖v i σ α x‖ ^ 2) :=
      fun α => memLp_two_integrable_norm_sq ((huv.1 i σ).2.1 α)
    have hkin_sum : Integrable (fun x : E3 => ∑ α : Fin 3, ‖v i σ α x‖ ^ 2) :=
      integrable_finsetSum Finset.univ fun α _ => hkin_each α
    have hkin_int : Integrable (fun x : E3 => (∑ α : Fin 3, ‖v i σ α x‖ ^ 2) / 2) :=
      hkin_sum.div_const 2
    have hcoul := coulomb_grad_bound_param (huv.1 i σ) (0 : E3) (c := 2 * Z) (by positivity)
    have hrew : (fun x : E3 => Z / ‖x‖ * ‖u i x σ‖ ^ 2) =
        fun x : E3 => Z * (‖u i x σ‖ ^ 2 / ‖x - (0 : E3)‖) := by
      ext x
      simp only [sub_zero]
      ring
    have hnuc_int : Integrable (fun x : E3 => Z / ‖x‖ * ‖u i x σ‖ ^ 2) := by
      rw [hrew]
      exact hcoul.1.const_mul Z
    have hkin_eval : (∫ x : E3, (∑ α : Fin 3, ‖v i σ α x‖ ^ 2) / 2) =
        (1 / 2) * (∑ α : Fin 3, ∫ x : E3, ‖v i σ α x‖ ^ 2) := by
      rw [integral_div, integral_finsetSum Finset.univ fun α _ => hkin_each α]
      ring
    have hnuc_bound : (∫ x : E3, Z / ‖x‖ * ‖u i x σ‖ ^ 2) ≤
        Z ^ 2 * (∫ x : E3, ‖u i x σ‖ ^ 2) +
          (1 / 4) * (∑ α : Fin 3, ∫ x : E3, ‖v i σ α x‖ ^ 2) := by
      rw [hrew, integral_const_mul]
      have hmul := mul_le_mul_of_nonneg_left hcoul.2 hZ.le
      have hident :
          Z * ((2 * Z / 2) * (∫ x : E3, ‖u i x σ‖ ^ 2) +
            (1 / (2 * (2 * Z))) * (∑ α : Fin 3, ∫ x : E3, ‖v i σ α x‖ ^ 2)) =
          Z ^ 2 * (∫ x : E3, ‖u i x σ‖ ^ 2) +
            (1 / 4) * (∑ α : Fin 3, ∫ x : E3, ‖v i σ α x‖ ^ 2) := by
        field_simp [hZ.ne']
        ring
      linarith
    rw [integral_sub hkin_int hnuc_int, hkin_eval]
    linarith
  have h1body :
      (1 / 4) * (∑ i : Fin N, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖v i σ α x‖ ^ 2) -
        (N : ℝ) * Z ^ 2 ≤
      ∑ i : Fin N, ∑ σ : Fin 2,
        ∫ x : E3, ((∑ α : Fin 3, ‖v i σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖u i x σ‖ ^ 2) := by
    have hsum :
        (∑ i : Fin N, ∑ σ : Fin 2,
          ((1 / 4) * (∑ α : Fin 3, ∫ x : E3, ‖v i σ α x‖ ^ 2) -
            Z ^ 2 * (∫ x : E3, ‖u i x σ‖ ^ 2))) ≤
        ∑ i : Fin N, ∑ σ : Fin 2,
          ∫ x : E3, ((∑ α : Fin 3, ‖v i σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖u i x σ‖ ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun σ _ => hone_each i σ
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    rw [sum_norm_sq_eq_card huv] at hsum
    linarith
  unfold hfEnergy
  linarith

lemma bump_translated_isH1 (b : ContDiffBump (0 : E3)) (c : ℝ) (a : E3) :
    IsH1 (fun x : E3 => ((c * b (x - a) : ℝ) : ℂ))
      (fun α x => ((c * fderiv ℝ b (x - a) (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ)) := by
  have hsub_cont : Continuous (fun x : E3 => x - a) := continuous_id.sub continuous_const
  have hb_diff : ContDiff ℝ 1 b := b.contDiff
  have hfb_cont : Continuous (fun x : E3 => c * b (x - a)) :=
    continuous_const.mul (b.continuous.comp hsub_cont)
  have hfb_supp : HasCompactSupport (fun x : E3 => c * b (x - a)) :=
    (b.hasCompactSupport.comp_homeomorph (Homeomorph.subRight a)).comp_left
      (g := fun r : ℝ => c * r) (by simp)
  have hf_memLp : MemLp (fun x : E3 => ((c * b (x - a) : ℝ) : ℂ)) 2 :=
    (Complex.continuous_ofReal.comp hfb_cont).memLp_of_hasCompactSupport
      (hfb_supp.comp_left (g := Complex.ofReal) (by simp))
  have hg_cont : ∀ α : Fin 3,
      Continuous (fun x : E3 => c * fderiv ℝ b (x - a) (EuclideanSpace.single α (1 : ℝ))) :=
    fun α => continuous_const.mul
      (((hb_diff.continuous_fderiv one_ne_zero).comp hsub_cont).clm_apply continuous_const)
  have hg_supp : ∀ α : Fin 3,
      HasCompactSupport (fun x : E3 => c * fderiv ℝ b (x - a) (EuclideanSpace.single α (1 : ℝ))) := by
    intro α
    have h1 : HasCompactSupport (fun x : E3 => fderiv ℝ b x (EuclideanSpace.single α (1 : ℝ))) :=
      (b.hasCompactSupport.fderiv ℝ).comp_left
        (g := fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single α (1 : ℝ))) (by simp)
    exact (h1.comp_homeomorph (Homeomorph.subRight a)).comp_left
      (g := fun r : ℝ => c * r) (by simp)
  have hg_memLp : ∀ α : Fin 3,
      MemLp (fun x : E3 => ((c * fderiv ℝ b (x - a) (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ)) 2 :=
    fun α => (Complex.continuous_ofReal.comp (hg_cont α)).memLp_of_hasCompactSupport
      ((hg_supp α).comp_left (g := Complex.ofReal) (by simp))
  refine ⟨hf_memLp, hg_memLp, ?_⟩
  intro ψ hψ1 hψ2 α
  set e : E3 := EuclideanSpace.single α (1 : ℝ)
  set F : E3 → ℂ := fun x => ((c * b (x - a) : ℝ) : ℂ) * ψ x
  set G1 : E3 → ℂ := fun x =>
    ((c * fderiv ℝ b (x - a) e : ℝ) : ℂ) * ψ x
  set G2 : E3 → ℂ := fun x =>
    ((c * b (x - a) : ℝ) : ℂ) * fderiv ℝ ψ x e
  have hG1_cont : Continuous G1 :=
    (Complex.continuous_ofReal.comp (hg_cont α)).mul hψ1.continuous
  have hG1_supp : HasCompactSupport G1 := hψ2.mul_left
  have hG1_int : Integrable G1 := hG1_cont.integrable_of_hasCompactSupport hG1_supp
  have hG2_cont : Continuous G2 :=
    (Complex.continuous_ofReal.comp hfb_cont).mul
      ((hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hG2_supp : HasCompactSupport G2 :=
    ((hψ2.fderiv ℝ).comp_left (g := fun L : E3 →L[ℝ] ℂ => L e) (by simp)).mul_left
  have hG2_int : Integrable G2 := hG2_cont.integrable_of_hasCompactSupport hG2_supp
  have hF_cont : Continuous F :=
    (Complex.continuous_ofReal.comp hfb_cont).mul hψ1.continuous
  have hF_supp : HasCompactSupport F := hψ2.mul_left
  have hF_int : Integrable F := hF_cont.integrable_of_hasCompactSupport hF_supp
  have hderiv_line : ∀ x : E3,
      HasDerivAt (fun t : ℝ => F (x + t • e)) (G1 x + G2 x) 0 := by
    intro x
    have hline : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    have hline_sub : HasDerivAt (fun t : ℝ => (x + t • e) - a) e 0 := by
      simpa using hline.sub_const a
    have hb_line : HasDerivAt (fun t : ℝ => b ((x + t • e) - a))
        (fderiv ℝ b (x - a) e) 0 := by
      have h := (hb_diff.differentiable one_ne_zero ((x + (0 : ℝ) • e) - a)).hasFDerivAt.comp_hasDerivAt
        (f := fun t : ℝ => (x + t • e) - a) 0 hline_sub
      simpa [Function.comp_def, zero_smul, add_zero] using h
    have hcb_line : HasDerivAt (fun t : ℝ => ((c * b ((x + t • e) - a) : ℝ) : ℂ))
        ((c * fderiv ℝ b (x - a) e : ℝ) : ℂ) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => c * b ((x + t • e) - a))
          (c * fderiv ℝ b (x - a) e) 0 := hb_line.const_mul c
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1
    have hψ_line : HasDerivAt (fun t : ℝ => ψ (x + t • e)) (fderiv ℝ ψ x e) 0 := by
      have h := (hψ1.differentiable one_ne_zero (x + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt
        (f := fun t : ℝ => x + t • e) 0 hline
      simpa [Function.comp_def, zero_smul, add_zero] using h
    have hmul := hcb_line.fun_mul hψ_line
    simpa [F, G1, G2, zero_smul, add_zero] using hmul
  have hG_int : Integrable (fun x : E3 => G1 x + G2 x) := hG1_int.add hG2_int
  have hre_zero : ∫ x : E3, (G1 x + G2 x).re = 0 := by
    refine integral_eq_zero_of_partial_hasDerivAt α
      (Complex.reCLM.integrable_comp hF_int)
      (Complex.reCLM.integrable_comp hG_int) ?_
    intro x
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hderiv_line x)
  have him_zero : ∫ x : E3, (G1 x + G2 x).im = 0 := by
    refine integral_eq_zero_of_partial_hasDerivAt α
      (Complex.imCLM.integrable_comp hF_int)
      (Complex.imCLM.integrable_comp hG_int) ?_
    intro x
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hderiv_line x)
  have hsum_zero : ∫ x : E3, (G1 x + G2 x) = 0 := by
    apply Complex.ext
    · change Complex.reCLM (∫ x : E3, (G1 x + G2 x)) = 0
      rw [← Complex.reCLM.integral_comp_comm hG_int]
      exact hre_zero
    · change Complex.imCLM (∫ x : E3, (G1 x + G2 x)) = 0
      rw [← Complex.imCLM.integral_comp_comm hG_int]
      exact him_zero
  rw [integral_add hG1_int hG2_int] at hsum_zero
  exact eq_neg_of_add_eq_zero_right hsum_zero

lemma exists_isAdmissible (N : ℕ) :
    ∃ (φ : Fin N → E3 → Fin 2 → ℂ) (g : Fin N → Fin 2 → Fin 3 → E3 → ℂ),
      IsAdmissible φ g := by
  let b : ContDiffBump (0 : E3) :=
    { rIn := 1 / 2
      rOut := 1
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  let I : ℝ := ∫ x : E3, (b x) ^ 2
  have hb2_int : Integrable (fun x : E3 => (b x) ^ 2) := by
    have hmul : Integrable (fun x : E3 => b x * b x) :=
      (b.continuous.mul b.continuous).integrable_of_hasCompactSupport b.hasCompactSupport.mul_left
    simpa [sq] using hmul
  have hI_pos : 0 < I := by
    have hball_pos : 0 < (volume (Metric.ball (0 : E3) (1 / 2))).toReal :=
      ENNReal.toReal_pos
        (Metric.measure_ball_pos volume (0 : E3) (by norm_num)).ne'
        measure_ball_lt_top.ne
    have hball_eq : ∫ x in Metric.ball (0 : E3) (1 / 2), (b x) ^ 2 =
        (volume (Metric.ball (0 : E3) (1 / 2))).toReal := by
      have hcongr : ∫ x in Metric.ball (0 : E3) (1 / 2), (b x) ^ 2 =
          ∫ _ in Metric.ball (0 : E3) (1 / 2), (1 : ℝ) := by
        refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
        have hmem : x ∈ Metric.closedBall (0 : E3) b.rIn :=
          Metric.ball_subset_closedBall hx
        rw [b.one_of_mem_closedBall hmem, one_pow]
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    have hle : ∫ x in Metric.ball (0 : E3) (1 / 2), (b x) ^ 2 ≤ I :=
      setIntegral_le_integral hb2_int (Eventually.of_forall fun x => sq_nonneg (b x))
    linarith
  let c : ℝ := (Real.sqrt I)⁻¹
  have hc_sq : c ^ 2 * I = 1 := by
    have hs : Real.sqrt I ≠ 0 := (Real.sqrt_pos.2 hI_pos).ne'
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt hI_pos.le]
    exact inv_mul_cancel₀ hI_pos.ne'
  let e0 : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let a : Fin N → E3 := fun i => (3 * (i.val : ℝ)) • e0
  let φ : Fin N → E3 → Fin 2 → ℂ := fun i x σ =>
    if σ = 0 then ((c * b (x - a i) : ℝ) : ℂ) else 0
  let g : Fin N → Fin 2 → Fin 3 → E3 → ℂ := fun i σ α x =>
    if σ = 0 then ((c * fderiv ℝ b (x - a i) (EuclideanSpace.single α (1 : ℝ)) : ℝ) : ℂ) else 0
  refine ⟨φ, g, ?_, ?_⟩
  · intro i σ
    by_cases hσ : σ = 0
    · subst hσ
      simpa [φ, g] using bump_translated_isH1 b c (a i)
    · have hφ0 : (fun x : E3 => φ i x σ) = fun _ => (0 : ℂ) := by
        ext x; simp [φ, hσ]
      have hg0 : g i σ = fun _ _ => (0 : ℂ) := by
        ext α x; simp [g, hσ]
      rw [hφ0, hg0]
      exact isH1_zero
  · intro i j
    rw [Fin.sum_univ_two]
    have hσ1 : (∫ x : E3, starRingEnd ℂ (φ i x 1) * φ j x 1) = 0 := by
      simp [φ]
    rw [hσ1, add_zero]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, φ, ite_true]
      have hre : ∀ x : E3,
          starRingEnd ℂ ((c * b (x - a i) : ℝ) : ℂ) * ((c * b (x - a i) : ℝ) : ℂ) =
          (((c ^ 2 * (b (x - a i)) ^ 2 : ℝ)) : ℂ) := by
        intro x
        rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
        congr 1
        ring
      simp_rw [hre]
      have hreal_int : Integrable (fun x : E3 => c ^ 2 * (b (x - a i)) ^ 2) :=
        (hb2_int.comp_sub_right (a i)).const_mul (c ^ 2)
      change (∫ x : E3, Complex.ofRealCLM (c ^ 2 * (b (x - a i)) ^ 2)) = 1
      rw [Complex.ofRealCLM.integral_comp_comm hreal_int]
      have hshift : (∫ x : E3, c ^ 2 * (b (x - a i)) ^ 2) = c ^ 2 * I := by
        rw [integral_const_mul, integral_sub_right_eq_self (fun x => (b x) ^ 2) (a i)]
      rw [hshift, hc_sq]
      simp
    · simp only [hij, ite_false, φ, ite_true]
      have hdisj : ∀ x : E3,
          starRingEnd ℂ ((c * b (x - a i) : ℝ) : ℂ) * ((c * b (x - a j) : ℝ) : ℂ) = 0 := by
        intro x
        by_cases hbi : b (x - a i) = 0
        · simp [hbi]
        · by_cases hbj : b (x - a j) = 0
          · simp [hbj]
          · exfalso
            have hi_mem : x - a i ∈ Metric.ball (0 : E3) 1 := by
              have hmem : x - a i ∈ Function.support b := hbi
              rwa [b.support_eq] at hmem
            have hj_mem : x - a j ∈ Metric.ball (0 : E3) 1 := by
              have hmem : x - a j ∈ Function.support b := hbj
              rwa [b.support_eq] at hmem
            have hi_lt : ‖x - a i‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hi_mem
            have hj_lt : ‖x - a j‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hj_mem
            have htri : ‖a i - a j‖ < 2 := by
              calc ‖a i - a j‖ = ‖(x - a j) - (x - a i)‖ := by congr 1; abel
                _ ≤ ‖x - a j‖ + ‖x - a i‖ := norm_sub_le _ _
                _ < 1 + 1 := add_lt_add hj_lt hi_lt
                _ = 2 := by norm_num
            have hdiff_ge : (3 : ℝ) ≤ ‖a i - a j‖ := by
              have he0 : ‖e0‖ = 1 := by
                simp [e0]
              have hsub : a i - a j = (3 * ((i.val : ℝ) - (j.val : ℝ))) • e0 := by
                dsimp only [a]
                rw [← sub_smul]
                congr 1
                ring
              rw [hsub, norm_smul, he0, mul_one, Real.norm_eq_abs, abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 3)]
              have hne_val : (i.val : ℤ) ≠ (j.val : ℤ) := by
                intro h
                exact hij (Fin.ext (Int.ofNat.inj h))
              have habs_int : (1 : ℤ) ≤ |(i.val : ℤ) - (j.val : ℤ)| := by
                exact Int.one_le_abs (sub_ne_zero.mpr hne_val)
              have habs_real : (1 : ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
                exact_mod_cast habs_int
              linarith
            linarith
      simp_rw [hdisj, integral_zero]

theorem H1_proof : OMA.R_hartree_fock_binds_a_negative_atomic_ion_R2.H1 := by
  intro N hN Z hZ
  let S : Set ℝ :=
    {e : ℝ | ∃ (φ : Fin N → E3 → Fin 2 → ℂ) (g : Fin N → Fin 2 → Fin 3 → E3 → ℂ),
      IsAdmissible φ g ∧ hfEnergy Z φ g = e}
  have hS_ne : S.Nonempty := by
    obtain ⟨φ₀, g₀, h₀⟩ := exists_isAdmissible N
    exact ⟨hfEnergy Z φ₀ g₀, φ₀, g₀, h₀, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨-(N : ℝ) * Z ^ 2, ?_⟩
    rintro e ⟨u, v, huv, rfl⟩
    have hcoer := hfEnergy_coercive hZ huv
    have hkin_nonneg :
        0 ≤ ∑ i : Fin N, ∑ σ : Fin 2, ∑ α : Fin 3, ∫ x : E3, ‖v i σ α x‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun σ _ =>
        Finset.sum_nonneg fun α _ => integral_nonneg fun x => sq_nonneg _
    linarith
  have hlower : ∀ (u : Fin N → E3 → Fin 2 → ℂ) (v : Fin N → Fin 2 → Fin 3 → E3 → ℂ),
      IsAdmissible u v → hfGroundEnergy N Z ≤ hfEnergy Z u v := by
    intro u v huv
    exact csInf_le hS_bdd ⟨u, v, huv, rfl⟩
  refine ⟨hlower, ?_⟩
  have hex : ∀ j : ℕ, ∃ (u : Fin N → E3 → Fin 2 → ℂ) (v : Fin N → Fin 2 → Fin 3 → E3 → ℂ),
      IsAdmissible u v ∧ hfEnergy Z u v < hfGroundEnergy N Z + 1 / ((j : ℝ) + 1) := by
    intro j
    have hlt : hfGroundEnergy N Z < hfGroundEnergy N Z + 1 / ((j : ℝ) + 1) :=
      lt_add_of_pos_right _ (by positivity)
    obtain ⟨e, ⟨u, v, huv, rfl⟩, he⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨u, v, huv, he⟩
  choose φ g hadm hlt using hex
  refine ⟨φ, g, hadm, ?_, ?_⟩
  · refine ⟨4 * (hfGroundEnergy N Z + 1 + (N : ℝ) * Z ^ 2), fun j => ?_⟩
    have hcoer := hfEnergy_coercive hZ (hadm j)
    have h1 : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 := by
      have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      exact div_le_one_of_le₀ hj (by positivity)
    have hltj := hlt j
    linarith
  · have hupper : Tendsto (fun j : ℕ => hfGroundEnergy N Z + 1 / ((j : ℝ) + 1))
        atTop (𝓝 (hfGroundEnergy N Z)) := by
      simpa using (tendsto_const_nhds (x := hfGroundEnergy N Z)).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun j => hlower (φ j) (g j) (hadm j))
      (fun j => (hlt j).le)

end HFR2H1Proof

theorem OMA.solution : OMA.R_hartree_fock_binds_a_negative_atomic_ion_R2.H1 :=
  HFR2H1Proof.H1_proof

import OMAReductions.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2

open OMA.S_mo_373510 IsManifold MeasureTheory ContinuousAlternatingMap ContinuousLinearMap
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev C2 := ComplexCoordinates 2
private abbrev M2 := ClosedComplexManifold.{0} 2

private def frame4 : Fin 4 → C2 :=
  ![![1, 0], Complex.I • ![1, 0], ![0, 1], Complex.I • ![0, 1]]

/-! Part 1: Real smooth manifold structure and real basis determinant of C-linear maps -/

private lemma closedComplexManifold_isManifoldReal (Y : M2) :
    IsManifold 𝓘(ℝ, C2) ∞ Y.carrier := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, C2) ∞ Y.carrier fun e e' he he' => ?_
  have hcomp :=
    (HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ, C2)) he he').1
  have hcont : ContDiffOn ℂ ω (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
    simpa [contDiffGroupoid, contDiffPregroupoid] using hcomp
  simpa only [mfld_simps] using (hcont.restrict_scalars ℝ).of_le (show (∞ : ℕ∞ω) ≤ ω from le_top)

private lemma complexChart_mem_realMaximalAtlas {Y : M2}
    {c : OpenPartialHomeomorph Y.carrier C2}
    (hc : c ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier) :
    letI : IsManifold 𝓘(ℝ, C2) ∞ Y.carrier := closedComplexManifold_isManifoldReal Y
    c ∈ maximalAtlas 𝓘(ℝ, C2) ∞ Y.carrier := by
  letI : IsManifold 𝓘(ℝ, C2) ∞ Y.carrier := closedComplexManifold_isManifoldReal Y
  rw [IsManifold.mem_maximalAtlas_iff, _root_.mem_maximalAtlas_iff] at hc ⊢
  intro e' he'
  have restrict (f : OpenPartialHomeomorph C2 C2)
      (hf : f ∈ contDiffGroupoid ω 𝓘(ℂ, C2)) :
      f ∈ contDiffGroupoid ∞ 𝓘(ℝ, C2) := by
    simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
      mfld_simps] at hf ⊢
    exact ⟨(hf.1.restrict_scalars ℝ).of_le le_top, (hf.2.restrict_scalars ℝ).of_le le_top⟩
  exact ⟨restrict _ (hc e' he').1, restrict _ (hc e' he').2⟩

private lemma complexTransition_contDiffOn {Y : M2}
    {e₁ e₂ : OpenPartialHomeomorph Y.carrier C2}
    (he₁ : e₁ ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier)
    (he₂ : e₂ ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier) :
    ContDiffOn ℂ ω (fun w => e₂ (e₁.symm w)) (e₁.target ∩ e₁.symm ⁻¹' e₂.source) := by
  have hcomp := (StructureGroupoid.compatible_of_mem_maximalAtlas he₁ he₂).1
  simpa [contDiffGroupoid, contDiffPregroupoid, Function.comp_def] using hcomp

private def basisC2 : Module.Basis (Fin 4) ℝ C2 :=
  Module.Basis.ofEquivFun
    { toFun := fun u => ![(u 0).re, (u 0).im, (u 1).re, (u 1).im]
      invFun := fun c => ![⟨c 0, c 1⟩, ⟨c 2, c 3⟩]
      map_add' := fun u v => by ext k; fin_cases k <;> simp
      map_smul' := fun r u => by ext k; fin_cases k <;> simp
      left_inv := fun u => by ext k; fin_cases k <;> apply Complex.ext <;> simp
      right_inv := fun c => by ext k; fin_cases k <;> simp }

private lemma basisC2_eq_frame4 : (basisC2 : Fin 4 → C2) = frame4 := by
  ext i k
  fin_cases i <;> fin_cases k <;> apply Complex.ext <;>
    simp [basisC2, frame4, Module.Basis.coe_ofEquivFun]

private lemma alt4_comp_frame4 (Φ : C2 [⋀^Fin 4]→L[ℝ] ℝ) (M : C2 →L[ℝ] C2) :
    Φ.compContinuousLinearMap M frame4 = M.det * Φ frame4 := by
  have h1 := congr_arg (fun f : C2 [⋀^Fin 4]→ₗ[ℝ] ℝ => f (M ∘ frame4))
    (Φ.toAlternatingMap.eq_smul_basis_det basisC2)
  change Φ (M ∘ frame4) = Φ basisC2 * basisC2.det (M ∘ frame4) at h1
  have hdet : basisC2.det (M ∘ frame4) = M.det := by
    rw [← basisC2_eq_frame4, basisC2.det_apply]
    have hmat : basisC2.toMatrix (M ∘ basisC2) = LinearMap.toMatrix basisC2 basisC2 M.toLinearMap := by
      ext i j
      rw [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
      rfl
    rw [hmat, LinearMap.det_toMatrix]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, h1, basisC2_eq_frame4, hdet, mul_comm]

private lemma det_restrictScalars_nonneg (L : C2 →L[ℂ] C2) :
    0 ≤ (L.restrictScalars ℝ).det := by
  change 0 ≤ LinearMap.det (L.restrictScalars ℝ).toLinearMap
  rw [← LinearMap.det_toMatrix basisC2]
  let a := L (frame4 0) 0
  let b := L (frame4 2) 0
  let c := L (frame4 0) 1
  let d := L (frame4 2) 1
  have h1 : L (frame4 1) = Complex.I • L (frame4 0) := by
    change L (Complex.I • frame4 0) = _
    exact L.map_smul Complex.I (frame4 0)
  have h3 : L (frame4 3) = Complex.I • L (frame4 2) := by
    change L (Complex.I • frame4 2) = _
    exact L.map_smul Complex.I (frame4 2)
  have hM : ∀ i j : Fin 4,
      LinearMap.toMatrix basisC2 basisC2 (L.restrictScalars ℝ).toLinearMap i j =
        (![(L (frame4 j) 0).re, (L (frame4 j) 0).im,
           (L (frame4 j) 1).re, (L (frame4 j) 1).im] : Fin 4 → ℝ) i := by
    intro i j
    rw [LinearMap.toMatrix_apply, basisC2_eq_frame4]
    rfl
  have hdet_eq :
      (LinearMap.toMatrix basisC2 basisC2 (L.restrictScalars ℝ).toLinearMap).det =
        (a.re * d.re - a.im * d.im - (b.re * c.re - b.im * c.im)) ^ 2 +
        (a.re * d.im + a.im * d.re - (b.re * c.im + b.im * c.re)) ^ 2 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, hM]
    have s00 : (0 : Fin 4).succAbove 0 = 1 := by decide
    have s01 : (0 : Fin 4).succAbove 1 = 2 := by decide
    have s02 : (0 : Fin 4).succAbove 2 = 3 := by decide
    have s10 : (1 : Fin 4).succAbove 0 = 0 := by decide
    have s11 : (1 : Fin 4).succAbove 1 = 2 := by decide
    have s12 : (1 : Fin 4).succAbove 2 = 3 := by decide
    have s20 : (2 : Fin 4).succAbove 0 = 0 := by decide
    have s21 : (2 : Fin 4).succAbove 1 = 1 := by decide
    have s22 : (2 : Fin 4).succAbove 2 = 3 := by decide
    have s30 : (3 : Fin 4).succAbove 0 = 0 := by decide
    have s31 : (3 : Fin 4).succAbove 1 = 1 := by decide
    have s32 : (3 : Fin 4).succAbove 2 = 2 := by decide
    have sf2 : (2 : Fin 3).succ = 3 := by decide
    have hv0 : ∀ x y z w : ℝ, (![x, y, z, w] : Fin 4 → ℝ) 0 = x := fun _ _ _ _ => rfl
    have hv1 : ∀ x y z w : ℝ, (![x, y, z, w] : Fin 4 → ℝ) 1 = y := fun _ _ _ _ => rfl
    have hv2 : ∀ x y z w : ℝ, (![x, y, z, w] : Fin 4 → ℝ) 2 = z := fun _ _ _ _ => rfl
    have hv3 : ∀ x y z w : ℝ, (![x, y, z, w] : Fin 4 → ℝ) 3 = w := fun _ _ _ _ => rfl
    have hp0 : ((-1 : ℝ) ^ ((0 : Fin 4) : ℕ)) = 1 := by norm_num
    have hp1 : ((-1 : ℝ) ^ ((1 : Fin 4) : ℕ)) = -1 := by norm_num
    have hp2 : ((-1 : ℝ) ^ ((2 : Fin 4) : ℕ)) = 1 := by norm_num
    have hp3 : ((-1 : ℝ) ^ ((3 : Fin 4) : ℕ)) = -1 := by norm_num
    rw [s00, s01, s02, s10, s11, s12, s20, s21, s22, s30, s31, s32, sf2,
      hp0, hp1, hp2, hp3]
    simp only [hv0, hv1, hv2, hv3, h1, h3, Pi.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    change _ = (a.re * d.re - a.im * d.im - (b.re * c.re - b.im * c.im)) ^ 2 +
      (a.re * d.im + a.im * d.re - (b.re * c.im + b.im * c.re)) ^ 2
    dsimp only [a, b, c, d]
    ring
  rw [hdet_eq]
  positivity

/-! Part 2: Euclidean Stokes theorem on C^2 for compactly supported smooth 3-forms -/

private lemma integral_deriv_eq_zero_of_compact {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f) :
    ∫ x : ℝ, deriv f x = 0 := by
  have hd : ∀ x, HasDerivAt f (deriv f x) x := fun x =>
    (hf.differentiable one_ne_zero x).hasDerivAt
  have hcont_d : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hcs_d : HasCompactSupport (deriv f) := hcs.deriv
  have hint : Integrable (deriv f) volume := hcont_d.integrable_of_hasCompactSupport hcs_d
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hbot_ev : f =ᶠ[Filter.atBot] 0 := by
    rw [Filter.EventuallyEq, Filter.eventually_atBot]
    refine ⟨-(|R| + 1), fun x hx => ?_⟩
    refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
    have h1 := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
    have h2 : |x| = -x := abs_of_neg (by linarith [abs_nonneg R])
    linarith [le_abs_self R]
  have htop_ev : f =ᶠ[Filter.atTop] 0 := by
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨|R| + 1, fun x hx => ?_⟩
    refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
    have h1 := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
    have h2 : |x| = x := abs_of_pos (by linarith [abs_nonneg R])
    linarith [le_abs_self R]
  have hbot : Filter.Tendsto f Filter.atBot (𝓝 0) :=
    tendsto_const_nhds.congr' hbot_ev.symm
  have htop : Filter.Tendsto f Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.congr' htop_ev.symm
  simpa using integral_of_hasDerivAt_of_tendsto hd hint hbot htop

private def eC2 : C2 ≃ᵐ ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (MeasurableEquiv.finTwoArrow (α := ℂ)).trans
    (Complex.measurableEquivRealProd.prodCongr Complex.measurableEquivRealProd)

private lemma volume_preserving_eC2 : MeasurePreserving eC2 volume volume :=
  (Complex.volume_preserving_equiv_real_prod.prod Complex.volume_preserving_equiv_real_prod).comp
    (volume_preserving_finTwoArrow ℂ)

private lemma integral_fderiv_frame4_eq_zero {g : C2 → ℝ}
    (hg : ContDiff ℝ ∞ g) (hcs : HasCompactSupport g) (k : Fin 4) :
    ∫ z : C2, fderiv ℝ g z (frame4 k) = 0 := by
  have hcont_fd : Continuous (fun z : C2 => fderiv ℝ g z (frame4 k)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (frame4 k)).continuous).comp
      (hg.continuous_fderiv (by simp))
  have hcs_fd : HasCompactSupport (fun z : C2 => fderiv ℝ g z (frame4 k)) := by
    refine hcs.fderiv ℝ |>.mono ?_
    intro z hz
    simp only [Function.mem_support, ne_eq] at hz ⊢
    intro h0; exact hz (by simp [h0])
  have hint_g' : Integrable (fun z : C2 => fderiv ℝ g z (frame4 k)) volume :=
    hcont_fd.integrable_of_hasCompactSupport hcs_fd
  have hmp := volume_preserving_eC2
  have hsymm_eq : (fun z => fderiv ℝ g (eC2.symm (eC2 z)) (frame4 k)) =
      fun z => fderiv ℝ g z (frame4 k) := by funext z; simp
  rw [← hsymm_eq, hmp.integral_comp eC2.measurableEmbedding (fun p => fderiv ℝ g (eC2.symm p) (frame4 k))]
  have hint_p : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => fderiv ℝ g (eC2.symm p) (frame4 k)) volume :=
    (hmp.integrable_comp_emb eC2.measurableEmbedding).mp
      (by simpa only [Function.comp_def, hsymm_eq] using hint_g')
  have hsymm_apply : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
      eC2.symm p = ![⟨p.1.1, p.1.2⟩, ⟨p.2.1, p.2.2⟩] := by
    intro p; ext i; fin_cases i <;> rfl
  have hsymm_cont : Continuous eC2.symm := by
    have : eC2.symm = fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        (![Complex.equivRealProdCLM.symm p.1, Complex.equivRealProdCLM.symm p.2] : C2) := by
      funext p; rw [hsymm_apply]; ext i; fin_cases i <;> apply Complex.ext <;> simp
    rw [this]
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact Complex.equivRealProdCLM.symm.continuous.comp continuous_fst
    · exact Complex.equivRealProdCLM.symm.continuous.comp continuous_snd
  have h1d : ∀ (γ : ℝ → C2), (∀ t, HasDerivAt γ (frame4 k) t) →
      (∃ R : ℝ, ∀ t, R < |t| → γ t ∉ tsupport g) →
      ∫ t : ℝ, fderiv ℝ g (γ t) (frame4 k) = 0 := by
    intro γ hγ hbdd
    have hcomp_deriv : ∀ t, HasDerivAt (g ∘ γ) (fderiv ℝ g (γ t) (frame4 k)) t := fun t =>
      (hg.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)
    have hcomp_cd : ContDiff ℝ 1 (g ∘ γ) := by
      have hderiv_eq : deriv (g ∘ γ) = fun t => fderiv ℝ g (γ t) (frame4 k) :=
        funext fun t => (hcomp_deriv t).deriv
      have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
      rw [contDiff_one_iff_deriv]
      exact ⟨fun t => (hcomp_deriv t).differentiableAt, hderiv_eq ▸ hcont_fd.comp hγ_cont⟩
    have hcomp_cs : HasCompactSupport (g ∘ γ) := by
      rcases hbdd with ⟨R, hR⟩
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -|R|) (b := |R|)) ?_
      intro t ht
      rw [Set.mem_Icc]
      by_contra hnot
      have hgt : R < |t| := by
        have habs : |R| < |t| := by
          by_contra hle
          push Not at hle
          exact hnot (abs_le.mp hle)
        linarith [le_abs_self R]
      exact hR t hgt (subset_tsupport g ht)
    have hderiv_eq : ∀ t, fderiv ℝ g (γ t) (frame4 k) = deriv (g ∘ γ) t := fun t =>
      (hcomp_deriv t).deriv.symm
    simp_rw [hderiv_eq]
    exact integral_deriv_eq_zero_of_compact hcomp_cd hcomp_cs
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : C2)
  have hts_sub : ∀ z : C2, R < ‖z‖ → z ∉ tsupport g := fun z hz hmem => by
    have := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  have hslice1 : ∀ p₂ : ℝ × ℝ,
      Integrable (fun p₁ : ℝ × ℝ => fderiv ℝ g (eC2.symm (p₁, p₂)) (frame4 k)) volume := by
    intro p₂
    have hcs1 : HasCompactSupport (fun p₁ : ℝ × ℝ => fderiv ℝ g (eC2.symm (p₁, p₂)) (frame4 k)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := -|R|) (b := |R|)).prod (isCompact_Icc (a := -|R|) (b := |R|))) ?_
      intro p₁ hp₁
      have hmem : eC2.symm (p₁, p₂) ∈ tsupport g :=
        tsupport_fderiv_subset ℝ (subset_tsupport (fderiv ℝ g) fun h0 => hp₁ (by simp [h0]))
      have h0 : ‖(eC2.symm (p₁, p₂)) 0‖ ≤ R :=
        le_trans (norm_le_pi_norm _ 0) (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem)
      rw [hsymm_apply] at h0
      have hre : |p₁.1| ≤ R := by
        exact le_trans (Complex.abs_re_le_norm (⟨p₁.1, p₁.2⟩ : ℂ)) (by simpa using h0)
      have him : |p₁.2| ≤ R := by
        exact le_trans (Complex.abs_im_le_norm (⟨p₁.1, p₁.2⟩ : ℂ)) (by simpa using h0)
      exact ⟨abs_le.mp (le_trans hre (le_abs_self R)), abs_le.mp (le_trans him (le_abs_self R))⟩
    exact (hcont_fd.comp (hsymm_cont.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport hcs1
  have hslice2 : ∀ p₁ : ℝ × ℝ,
      Integrable (fun p₂ : ℝ × ℝ => fderiv ℝ g (eC2.symm (p₁, p₂)) (frame4 k)) volume := by
    intro p₁
    have hcs2 : HasCompactSupport (fun p₂ : ℝ × ℝ => fderiv ℝ g (eC2.symm (p₁, p₂)) (frame4 k)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := -|R|) (b := |R|)).prod (isCompact_Icc (a := -|R|) (b := |R|))) ?_
      intro p₂ hp₂
      have hmem : eC2.symm (p₁, p₂) ∈ tsupport g :=
        tsupport_fderiv_subset ℝ (subset_tsupport (fderiv ℝ g) fun h0 => hp₂ (by simp [h0]))
      have h1 : ‖(eC2.symm (p₁, p₂)) 1‖ ≤ R :=
        le_trans (norm_le_pi_norm _ 1) (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem)
      rw [hsymm_apply] at h1
      have hre : |p₂.1| ≤ R := by
        exact le_trans (Complex.abs_re_le_norm (⟨p₂.1, p₂.2⟩ : ℂ)) (by simpa using h1)
      have him : |p₂.2| ≤ R := by
        exact le_trans (Complex.abs_im_le_norm (⟨p₂.1, p₂.2⟩ : ℂ)) (by simpa using h1)
      exact ⟨abs_le.mp (le_trans hre (le_abs_self R)), abs_le.mp (le_trans him (le_abs_self R))⟩
    exact (hcont_fd.comp (hsymm_cont.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport hcs2
  fin_cases k
  · rw [Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p₂ => ?_)
    change (∫ p₁ : ℝ × ℝ, fderiv ℝ g (eC2.symm (p₁, p₂)) (frame4 0)) = 0
    rw [Measure.volume_eq_prod, integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact hslice1 p₂)]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y₁ => ?_)
    refine h1d (fun x₁ => eC2.symm ((x₁, y₁), p₂)) (fun x₁ => ?_) ⟨|R|, fun x₁ hx₁ => ?_⟩
    · have heq : (fun t : ℝ => eC2.symm ((t, y₁), p₂)) =
          fun t : ℝ => eC2.symm ((0, y₁), p₂) + t • frame4 0 := by
        funext t; rw [hsymm_apply, hsymm_apply]; ext i; fin_cases i <;> apply Complex.ext <;> simp [frame4]
      rw [heq]
      simpa using ((hasDerivAt_id x₁).smul_const (frame4 0)).const_add (eC2.symm ((0, y₁), p₂))
    · refine hts_sub _ ?_
      have h0 : |x₁| ≤ ‖eC2.symm ((x₁, y₁), p₂)‖ := by
        calc |x₁| = |((eC2.symm ((x₁, y₁), p₂)) 0).re| := by rw [hsymm_apply]; simp
          _ ≤ ‖(eC2.symm ((x₁, y₁), p₂)) 0‖ := Complex.abs_re_le_norm _
          _ ≤ ‖eC2.symm ((x₁, y₁), p₂)‖ := norm_le_pi_norm _ 0
      linarith [le_abs_self R]
  · rw [Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p₂ => ?_)
    change (∫ p₁ : ℝ × ℝ, fderiv ℝ g (eC2.symm (p₁, p₂)) (frame4 1)) = 0
    rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hslice1 p₂)]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x₁ => ?_)
    refine h1d (fun y₁ => eC2.symm ((x₁, y₁), p₂)) (fun y₁ => ?_) ⟨|R|, fun y₁ hy₁ => ?_⟩
    · have heq : (fun t : ℝ => eC2.symm ((x₁, t), p₂)) =
          fun t : ℝ => eC2.symm ((x₁, 0), p₂) + t • frame4 1 := by
        funext t; rw [hsymm_apply, hsymm_apply]; ext i; fin_cases i <;> apply Complex.ext <;> simp [frame4]
      rw [heq]
      simpa using ((hasDerivAt_id y₁).smul_const (frame4 1)).const_add (eC2.symm ((x₁, 0), p₂))
    · refine hts_sub _ ?_
      have h0 : |y₁| ≤ ‖eC2.symm ((x₁, y₁), p₂)‖ := by
        calc |y₁| = |((eC2.symm ((x₁, y₁), p₂)) 0).im| := by rw [hsymm_apply]; simp
          _ ≤ ‖(eC2.symm ((x₁, y₁), p₂)) 0‖ := Complex.abs_im_le_norm _
          _ ≤ ‖eC2.symm ((x₁, y₁), p₂)‖ := norm_le_pi_norm _ 0
      linarith [le_abs_self R]
  · rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p₁ => ?_)
    change (∫ p₂ : ℝ × ℝ, fderiv ℝ g (eC2.symm (p₁, p₂)) (frame4 2)) = 0
    rw [Measure.volume_eq_prod, integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact hslice2 p₁)]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y₂ => ?_)
    refine h1d (fun x₂ => eC2.symm (p₁, (x₂, y₂))) (fun x₂ => ?_) ⟨|R|, fun x₂ hx₂ => ?_⟩
    · have heq : (fun t : ℝ => eC2.symm (p₁, (t, y₂))) =
          fun t : ℝ => eC2.symm (p₁, (0, y₂)) + t • frame4 2 := by
        funext t; rw [hsymm_apply, hsymm_apply]; ext i; fin_cases i <;> apply Complex.ext <;> simp [frame4]
      rw [heq]
      simpa using ((hasDerivAt_id x₂).smul_const (frame4 2)).const_add (eC2.symm (p₁, (0, y₂)))
    · refine hts_sub _ ?_
      have h1 : |x₂| ≤ ‖eC2.symm (p₁, (x₂, y₂))‖ := by
        calc |x₂| = |((eC2.symm (p₁, (x₂, y₂))) 1).re| := by rw [hsymm_apply]; simp
          _ ≤ ‖(eC2.symm (p₁, (x₂, y₂))) 1‖ := Complex.abs_re_le_norm _
          _ ≤ ‖eC2.symm (p₁, (x₂, y₂))‖ := norm_le_pi_norm _ 1
      linarith [le_abs_self R]
  · rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p₁ => ?_)
    change (∫ p₂ : ℝ × ℝ, fderiv ℝ g (eC2.symm (p₁, p₂)) (frame4 3)) = 0
    rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hslice2 p₁)]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x₂ => ?_)
    refine h1d (fun y₂ => eC2.symm (p₁, (x₂, y₂))) (fun y₂ => ?_) ⟨|R|, fun y₂ hy₂ => ?_⟩
    · have heq : (fun t : ℝ => eC2.symm (p₁, (x₂, t))) =
          fun t : ℝ => eC2.symm (p₁, (x₂, 0)) + t • frame4 3 := by
        funext t; rw [hsymm_apply, hsymm_apply]; ext i; fin_cases i <;> apply Complex.ext <;> simp [frame4]
      rw [heq]
      simpa using ((hasDerivAt_id y₂).smul_const (frame4 3)).const_add (eC2.symm (p₁, (x₂, 0)))
    · refine hts_sub _ ?_
      have h1 : |y₂| ≤ ‖eC2.symm (p₁, (x₂, y₂))‖ := by
        calc |y₂| = |((eC2.symm (p₁, (x₂, y₂))) 1).im| := by rw [hsymm_apply]; simp
          _ ≤ ‖(eC2.symm (p₁, (x₂, y₂))) 1‖ := Complex.abs_im_le_norm _
          _ ≤ ‖eC2.symm (p₁, (x₂, y₂))‖ := norm_le_pi_norm _ 1
      linarith [le_abs_self R]

private lemma integral_extDeriv_eq_zero {η : C2 → C2 [⋀^Fin 3]→L[ℝ] ℝ}
    (hη : ContDiff ℝ ∞ η) (hcs : HasCompactSupport η) :
    ∫ z : C2, extDeriv η z frame4 = 0 := by
  have heq : (fun z : C2 => extDeriv η z frame4) =
      fun z : C2 => ∑ k : Fin 4, ((-1 : ℝ) ^ (k : ℕ)) *
        fderiv ℝ (fun x => η x (k.removeNth frame4)) z (frame4 k) := by
    funext z
    rw [← extDerivWithin_univ,
      extDerivWithin_apply (hs := uniqueDiffWithinAt_univ)
        ((hη.differentiable (by simp) z).differentiableWithinAt) frame4]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fderivWithin_univ, zsmul_eq_mul]
    push_cast
    rfl
  rw [heq]
  have hterm_cd : ∀ k : Fin 4, ContDiff ℝ ∞ (fun x => η x (k.removeNth frame4)) := fun k =>
    (ContinuousAlternatingMap.apply ℝ C2 ℝ (k.removeNth frame4)).contDiff.comp hη
  have hterm_cs : ∀ k : Fin 4, HasCompactSupport (fun x => η x (k.removeNth frame4)) := fun k =>
    hcs.mono fun x hx h0 => hx (by simp [h0])
  have hterm_int : ∀ k : Fin 4,
      Integrable (fun z : C2 => ((-1 : ℝ) ^ (k : ℕ)) *
        fderiv ℝ (fun x => η x (k.removeNth frame4)) z (frame4 k)) volume := fun k => by
    have hcont : Continuous (fun z : C2 => fderiv ℝ (fun x => η x (k.removeNth frame4)) z (frame4 k)) :=
      ((ContinuousLinearMap.apply ℝ ℝ (frame4 k)).continuous).comp
        ((hterm_cd k).continuous_fderiv (by simp))
    have hcs' : HasCompactSupport (fun z : C2 => fderiv ℝ (fun x => η x (k.removeNth frame4)) z (frame4 k)) :=
      (hterm_cs k).fderiv ℝ |>.mono fun z hz h0 => hz (by simp [h0])
    exact (hcont.integrable_of_hasCompactSupport hcs').const_mul _
  rw [integral_finsetSum _ fun k _ => hterm_int k]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [integral_const_mul, integral_fderiv_frame4_eq_zero (hterm_cd k) (hterm_cs k) k, mul_zero]

/-! Part 3: Change of variables on overlaps and partition-of-unity Stokes theorem -/

private lemma change_of_vars_overlap {Y : M2}
    {e : Y.carrier → OpenPartialHomeomorph Y.carrier C2}
    (he : ∀ y, e y ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier)
    {Φ : Y.carrier → C2 → C2 [⋀^Fin 4]→L[ℝ] ℝ}
    (hΦ_tr : ∀ a b, ∀ z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source,
      (Φ b (e b ((e a).symm z))).compContinuousLinearMap
        (fderiv ℝ (fun w => e b ((e a).symm w)) z) = Φ a z)
    (a b : Y.carrier) {f : Y.carrier → ℝ}
    (hvan_b : ∀ w ∈ (e b).target, (e b).symm w ∉ (e a).source →
      f ((e b).symm w) * Φ b w frame4 = 0)
    (hvan_a : ∀ z ∈ (e a).target, (e a).symm z ∉ (e b).source →
      f ((e a).symm z) * Φ a z frame4 = 0) :
    ∫ w in (e b).target, f ((e b).symm w) * Φ b w frame4 =
    ∫ z in (e a).target, f ((e a).symm z) * Φ a z frame4 := by
  let φ : OpenPartialHomeomorph C2 C2 := (e a).symm ≫ₕ (e b)
  have hφ_src : φ.source = (e a).target ∩ (e a).symm ⁻¹' (e b).source := rfl
  have hφ_tar : φ.target = (e b).target ∩ (e b).symm ⁻¹' (e a).source := by
    ext w; simp [φ, OpenPartialHomeomorph.trans_target, Set.mem_inter_iff]
  have hstep_b :
      ∫ w in (e b).target, f ((e b).symm w) * Φ b w frame4 =
      ∫ w in φ.target, f ((e b).symm w) * Φ b w frame4 := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (e b).open_target.measurableSet
      (by rw [hφ_tar]; exact Set.inter_subset_left) fun w hw => ?_
    have hnot : (e b).symm w ∉ (e a).source := fun hmem =>
      hw.2 (by rw [hφ_tar]; exact ⟨hw.1, hmem⟩)
    exact hvan_b w hw.1 hnot
  have hstep_a :
      ∫ z in (e a).target, f ((e a).symm z) * Φ a z frame4 =
      ∫ z in φ.source, f ((e a).symm z) * Φ a z frame4 := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (e a).open_target.measurableSet
      (by rw [hφ_src]; exact Set.inter_subset_left) fun z hz => ?_
    have hnot : (e a).symm z ∉ (e b).source := fun hmem =>
      hz.2 (by rw [hφ_src]; exact ⟨hz.1, hmem⟩)
    exact hvan_a z hz.1 hnot
  rw [hstep_b, hstep_a]
  have hT_hol : ContDiffOn ℂ ω (fun w => e b ((e a).symm w)) φ.source :=
    complexTransition_contDiffOn (he a) (he b)
  have hφ_deriv : ∀ z ∈ φ.source, HasFDerivAt φ (fderiv ℝ (fun w => e b ((e a).symm w)) z) z := by
    intro z hz
    have hT_dC : DifferentiableAt ℂ (fun w => e b ((e a).symm w)) z :=
      (hT_hol.contDiffAt (φ.open_source.mem_nhds hz)).differentiableAt (by simp)
    exact (hT_dC.restrictScalars ℝ).hasFDerivAt
  rw [integral_target_eq_integral_abs_det_fderiv_smul volume hφ_deriv]
  refine setIntegral_congr_fun φ.open_source.measurableSet fun z hz => ?_
  have hT_dC : DifferentiableAt ℂ (fun w => e b ((e a).symm w)) z :=
    (hT_hol.contDiffAt (φ.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hfd_eq : fderiv ℝ (fun w => e b ((e a).symm w)) z =
      (fderiv ℂ (fun w => e b ((e a).symm w)) z).restrictScalars ℝ :=
    (hT_dC.hasFDerivAt.restrictScalars ℝ).fderiv
  have hdet_nn : 0 ≤ (fderiv ℝ (fun w => e b ((e a).symm w)) z).det := by
    rw [hfd_eq]; exact det_restrictScalars_nonneg _
  have hsymm_eq : (e b).symm (φ z) = (e a).symm z := (e b).left_inv hz.2
  simp only [smul_eq_mul, abs_of_nonneg hdet_nn, hsymm_eq]
  change (fderiv ℝ (fun w => e b ((e a).symm w)) z).det *
      (f ((e a).symm z) * Φ b (e b ((e a).symm z)) frame4) = _
  have htr := congr_arg (fun (η : C2 [⋀^Fin 4]→L[ℝ] ℝ) => η frame4) (hΦ_tr a b z hz)
  rw [alt4_comp_frame4] at htr
  rw [← htr]
  ring

private lemma extDerivWithin_finset_sum {ι : Type*} [DecidableEq ι] {k : ℕ} {U : Set C2} (hU : IsOpen U)
    (s : Finset ι) {f : ι → C2 → C2 [⋀^Fin k]→L[ℝ] ℝ}
    (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) U) {z : C2} (hz : z ∈ U) :
    extDerivWithin (fun w => ∑ i ∈ s, f i w) U z = ∑ i ∈ s, extDerivWithin (f i) U z := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext v
    simp [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  | insert a s ha ih =>
    have heq : (fun w => ∑ i ∈ insert a s, f i w) = fun w => f a w + ∑ i ∈ s, f i w := by
      funext w; exact Finset.sum_insert ha
    have hfa : DifferentiableWithinAt ℝ (f a) U z :=
      ((hf a (Finset.mem_insert_self a s)).contDiffWithinAt hz).differentiableWithinAt (by simp)
    have hfs_sm : ContDiffOn ℝ ∞ (fun w => ∑ i ∈ s, f i w) U :=
      ContDiffOn.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfs : DifferentiableWithinAt ℝ (fun w => ∑ i ∈ s, f i w) U z :=
      (hfs_sm.contDiffWithinAt hz).differentiableWithinAt (by simp)
    rw [heq, extDerivWithin_fun_add (hU.uniqueDiffWithinAt hz) hfa hfs,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

end

end OMA.P_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2

set_option maxHeartbeats 1000000 in
theorem OMA.solution :
    OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  open OMA.P_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2
    OMA.S_mo_373510 IsManifold MeasureTheory ContinuousAlternatingMap ContinuousLinearMap in
  open scoped ContDiff Manifold Topology in
  unfold OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2
  intro Y e he vol hvol_F hvol_nonneg ⟨y₀, hvol_pos⟩ ⟨ξ, hξ_F, hξ⟩
  have hexact a z (hz : z ∈ (e a).target) :
      extDerivWithin (ξ a) (e a).target z frame4 = vol a z frame4 :=
    congrFun (congrFun hξ a) ⟨z, hz⟩
  letI : IsManifold 𝓘(ℝ, C2) ∞ Y.carrier := closedComplexManifold_isManifoldReal Y
  classical
  -- Finite subcover and smooth partition of unity on Y
  have hcov : (Set.univ : Set Y.carrier) ⊆ ⋃ a : Y.carrier, (e a).source := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, (he x).2.1⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun a => (e a).source)
    (fun a => (e a).open_source) hcov
  have hcovS : (Set.univ : Set Y.carrier) ⊆ ⋃ i : S, (e i.1).source := by
    intro x hx
    have hx' := hS hx
    simp only [Set.mem_iUnion, exists_prop] at hx' ⊢
    rcases hx' with ⟨a, haS, hxa⟩
    exact ⟨⟨a, haS⟩, hxa⟩
  obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, C2))
    (M := Y.carrier) isClosed_univ (fun i : S => (e i.1).source)
    (fun i => (e i.1).open_source) hcovS
  have hρ_sum : ∀ y : Y.carrier, ∑ i : S, ρ i y = 1 := fun y => by
    have h1 := ρ.sum_eq_one (x := y) (Set.mem_univ y)
    rwa [finsum_eq_sum_of_fintype] at h1
  have hsymm_cd : ∀ a z, z ∈ (e a).target → ContMDiffAt 𝓘(ℝ, C2) 𝓘(ℝ, C2) ∞ (e a).symm z :=
    fun a z hz => contMDiffAt_symm_of_mem_maximalAtlas (complexChart_mem_realMaximalAtlas (he a).1) hz
  have hρ_cdOn : ∀ (i : S) (a : Y.carrier), ContDiffOn ℝ ∞ (fun z => ρ i ((e a).symm z)) (e a).target :=
    fun i a z hz => (((ρ i).contMDiff.contMDiffAt).comp z (hsymm_cd a z hz)).contDiffAt.contDiffWithinAt
  -- Partitioned 3-forms ξ_i and their exterior derivatives Φ_i = d ξ_i
  let ξ_i : S → Y.carrier → C2 → C2 [⋀^Fin 3]→L[ℝ] ℝ :=
    fun i a z => ρ i ((e a).symm z) • ξ a z
  let Φ_i : S → Y.carrier → C2 → C2 [⋀^Fin 4]→L[ℝ] ℝ :=
    fun i a => extDerivWithin (ξ_i i a) (e a).target
  have hξ_i_sm : ∀ (i : S) (a : Y.carrier), ContDiffOn ℝ ∞ (ξ_i i a) (e a).target :=
    fun i a => (hρ_cdOn i a).smul (hξ_F.1 a)
  have hξ_i_tr : ∀ (i : S) (a b : Y.carrier), ∀ z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source,
      (ξ_i i b (e b ((e a).symm z))).compContinuousLinearMap
        (fderiv ℝ (fun w => e b ((e a).symm w)) z) = ξ_i i a z := by
    intro i a b z hz; ext v
    have h1 := congr_arg (fun (η : C2 [⋀^Fin 3]→L[ℝ] ℝ) => η v) (hξ_F.2 a b z hz)
    simp only [ξ_i, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, (e b).left_inv hz.2] at h1 ⊢
    exact congrArg (fun t : ℝ => ρ i ((e a).symm z) * t) h1
  have hΦ_i_sm : ∀ (i : S) (a : Y.carrier), ContDiffOn ℝ ∞ (Φ_i i a) (e a).target := by
    intro i a
    change ContDiffOn ℝ ∞
      (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ C2 ℝ (n := 3) ∘
        fderivWithin ℝ (ξ_i i a) (e a).target) (e a).target
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ C2 ℝ (n := 3)).contDiff.comp_contDiffOn
      ((hξ_i_sm i a).fderivWithin (m := ∞) (e a).open_target.uniqueDiffOn (by simp))
  have hΦ_i_tr : ∀ (i : S) (a b : Y.carrier), ∀ z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source,
      (Φ_i i b (e b ((e a).symm z))).compContinuousLinearMap
        (fderiv ℝ (fun w => e b ((e a).symm w)) z) = Φ_i i a z := by
    intro i a b z hz
    have hOab : IsOpen ((e a).target ∩ (e a).symm ⁻¹' (e b).source) :=
      (e a).continuousOn_symm.isOpen_inter_preimage (e a).open_target (e b).open_source
    let T := fun w => e b ((e a).symm w)
    have hT_sm : ContDiffOn ℝ ∞ T ((e a).target ∩ (e a).symm ⁻¹' (e b).source) :=
      ((complexTransition_contDiffOn (he a).1 (he b).1).restrict_scalars ℝ).of_le le_top
    have hT_maps : Set.MapsTo T ((e a).target ∩ (e a).symm ⁻¹' (e b).source) (e b).target :=
      fun w hw => (e b).map_source hw.2
    have hξb_d : DifferentiableWithinAt ℝ (ξ_i i b) (e b).target (T z) :=
      ((hξ_i_sm i b).contDiffWithinAt (hT_maps hz)).differentiableWithinAt (by simp)
    have hpb := extDerivWithin_pullback hξb_d (hT_sm.contDiffWithinAt hz)
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
      hOab.uniqueDiffOn (by rw [hOab.interior_eq]; exact subset_closure hz) hz hT_maps
    rw [fderivWithin_of_isOpen hOab hz] at hpb
    rw [← hpb]
    have heq_ov : Set.EqOn
        (fun w => (ξ_i i b (T w)).compContinuousLinearMap
          (fderivWithin ℝ T ((e a).target ∩ (e a).symm ⁻¹' (e b).source) w))
        (ξ_i i a) ((e a).target ∩ (e a).symm ⁻¹' (e b).source) := fun w hw => by
      dsimp only; rw [fderivWithin_of_isOpen hOab hw]; exact hξ_i_tr i a b w hw
    rw [extDerivWithin_congr' heq_ov hz]
    dsimp only [Φ_i]
    rw [extDerivWithin, extDerivWithin, fderivWithin_of_isOpen hOab hz,
      fderivWithin_of_isOpen (e a).open_target hz.1]
  have hΦ_i_van : ∀ (i : S) (a : Y.carrier) (z : C2),
      z ∈ (e a).target → (e a).symm z ∉ tsupport (ρ i) → Φ_i i a z = 0 := by
    intro i a z hz hnot
    have hopen : IsOpen ((e a).target ∩ (e a).symm ⁻¹' (tsupport (ρ i))ᶜ) :=
      (e a).continuousOn_symm.isOpen_inter_preimage (e a).open_target isClosed_closure.isOpen_compl
    have hev : ξ_i i a =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds ⟨hz, hnot⟩] with w hw
      have h0 : ρ i ((e a).symm w) = 0 := image_eq_zero_of_notMem_tsupport hw.2
      simp [ξ_i, h0]
    dsimp only [Φ_i]
    rw [extDerivWithin, fderivWithin_of_isOpen (e a).open_target hz, hev.fderiv_eq]
    ext v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  have hΦ_sum_vol : ∀ (a : Y.carrier) (z : C2), z ∈ (e a).target →
      ∑ i : S, Φ_i i a z frame4 = vol a z frame4 := by
    intro a z hz
    have hsum_ξ : (fun w => ∑ i : S, ξ_i i a w) = ξ a := by
      funext w; simp only [ξ_i, ← Finset.sum_smul, hρ_sum, one_smul]
    have h1 := extDerivWithin_finset_sum (e a).open_target Finset.univ
      (fun i _ => hξ_i_sm i a) hz
    rw [hsum_ξ] at h1
    have h2 := congr_arg (fun (η : C2 [⋀^Fin 4]→L[ℝ] ℝ) => η frame4) h1.symm
    simp only [ContinuousAlternatingMap.sum_apply] at h2
    rw [h2]
    exact hexact a z hz
  -- Compactly supported integrability helper on chart targets
  have hcompact_img : ∀ i : S, IsCompact ((e i.1) '' tsupport (ρ i)) ∧
      ((e i.1) '' tsupport (ρ i)) ⊆ (e i.1).target := fun i => by
    have hK_Y : IsCompact (tsupport (ρ i)) := isClosed_closure.isCompact
    refine ⟨hK_Y.image_of_continuousOn ((e i.1).continuousOn.mono (hρ_sub i)), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (e i.1).map_source (hρ_sub i hy)
  have hint_chart : ∀ (i : S) (g : C2 → ℝ), ContinuousOn g (e i.1).target →
      (∀ z ∈ (e i.1).target, (e i.1).symm z ∉ tsupport (ρ i) → g z = 0) →
      IntegrableOn g (e i.1).target volume := by
    intro i g hg_cont hg_van
    let g0 : C2 → ℝ := fun z => if z ∈ (e i.1).target then g z else 0
    have hK := hcompact_img i
    have hg0_cont : Continuous g0 := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ (e i.1).target
      · have hev : g0 =ᶠ[𝓝 z] g := by
          filter_upwards [(e i.1).open_target.mem_nhds hz] with w hw; simp [g0, hw]
        exact (hg_cont.continuousAt ((e i.1).open_target.mem_nhds hz)).congr hev.symm
      · have hz_notK : z ∉ (e i.1) '' tsupport (ρ i) := fun h => hz (hK.2 h)
        have hev : g0 =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [hK.1.isClosed.isOpen_compl.mem_nhds hz_notK] with w hw
          by_cases hw_tar : w ∈ (e i.1).target
          · simp only [g0, hw_tar, ↓reduceIte]
            refine hg_van w hw_tar fun hts => hw ⟨(e i.1).symm w, hts, (e i.1).right_inv hw_tar⟩
          · simp [g0, hw_tar]
        exact continuousAt_const.congr hev.symm
    have hg0_cs : HasCompactSupport g0 := by
      refine HasCompactSupport.of_support_subset_isCompact hK.1 ?_
      intro z hz
      simp only [Function.mem_support, ne_eq, g0] at hz
      by_cases hzt : z ∈ (e i.1).target
      · simp only [hzt, ↓reduceIte] at hz
        by_contra hnot
        exact hz (hg_van z hzt fun hts => hnot ⟨(e i.1).symm z, hts, (e i.1).right_inv hzt⟩)
      · simp [hzt] at hz
    have hint_g0 : Integrable g0 volume := hg0_cont.integrable_of_hasCompactSupport hg0_cs
    refine hint_g0.integrableOn.congr_fun (fun z hz => by simp [g0, hz]) (e i.1).open_target.measurableSet
  -- Step 1: For every i : S, integral of d(ξ_i) over (e i.1).target is 0 via Euclidean Stokes
  have hstokes_i : ∀ i : S, ∫ z in (e i.1).target, Φ_i i i.1 z frame4 = 0 := by
    intro i
    let η0 : C2 → C2 [⋀^Fin 3]→L[ℝ] ℝ := fun z => if z ∈ (e i.1).target then ξ_i i i.1 z else 0
    have hK := hcompact_img i
    have hη0_cd : ContDiff ℝ ∞ η0 := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hz : z ∈ (e i.1).target
      · have hev : η0 =ᶠ[𝓝 z] ξ_i i i.1 := by
          filter_upwards [(e i.1).open_target.mem_nhds hz] with w hw; simp [η0, hw]
        exact ((hξ_i_sm i i.1).contDiffAt ((e i.1).open_target.mem_nhds hz)).congr_of_eventuallyEq hev
      · have hz_notK : z ∉ (e i.1) '' tsupport (ρ i) := fun h => hz (hK.2 h)
        have hev : η0 =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [hK.1.isClosed.isOpen_compl.mem_nhds hz_notK] with w hw
          by_cases hw_tar : w ∈ (e i.1).target
          · simp only [η0, hw_tar, ↓reduceIte, ξ_i]
            have h0 : ρ i ((e i.1).symm w) = 0 := image_eq_zero_of_notMem_tsupport
              fun hts => hw ⟨(e i.1).symm w, hts, (e i.1).right_inv hw_tar⟩
            simp [h0]
          · simp [η0, hw_tar]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hη0_cs : HasCompactSupport η0 := by
      refine HasCompactSupport.of_support_subset_isCompact hK.1 ?_
      intro z hz
      simp only [Function.mem_support, ne_eq, η0] at hz
      by_cases hzt : z ∈ (e i.1).target
      · simp only [hzt, ↓reduceIte, ξ_i] at hz
        by_contra hnot
        have h0 : ρ i ((e i.1).symm z) = 0 := image_eq_zero_of_notMem_tsupport
          fun hts => hnot ⟨(e i.1).symm z, hts, (e i.1).right_inv hzt⟩
        exact hz (by simp [h0])
      · simp [hzt] at hz
    have hη0_eq_in : ∀ z ∈ (e i.1).target, extDeriv η0 z frame4 = Φ_i i i.1 z frame4 := by
      intro z hz
      have hev : η0 =ᶠ[𝓝 z] ξ_i i i.1 := by
        filter_upwards [(e i.1).open_target.mem_nhds hz] with w hw; simp [η0, hw]
      dsimp only [Φ_i]
      rw [← extDerivWithin_univ, extDerivWithin, extDerivWithin, fderivWithin_univ,
        fderivWithin_of_isOpen (e i.1).open_target hz, hev.fderiv_eq]
    have hη0_eq_out : ∀ z ∉ (e i.1).target, extDeriv η0 z frame4 = 0 := by
      intro z hz
      have hz_notK : z ∉ (e i.1) '' tsupport (ρ i) := fun h => hz (hK.2 h)
      have hev : η0 =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hK.1.isClosed.isOpen_compl.mem_nhds hz_notK] with w hw
        by_cases hw_tar : w ∈ (e i.1).target
        · simp only [η0, hw_tar, ↓reduceIte, ξ_i]
          have h0 : ρ i ((e i.1).symm w) = 0 := image_eq_zero_of_notMem_tsupport
            fun hts => hw ⟨(e i.1).symm w, hts, (e i.1).right_inv hw_tar⟩
          simp [h0]
        · simp [η0, hw_tar]
      rw [← extDerivWithin_univ, extDerivWithin, fderivWithin_univ, hev.fderiv_eq]
      simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    have hset_eq : ∫ z in (e i.1).target, Φ_i i i.1 z frame4 = ∫ z : C2, extDeriv η0 z frame4 := by
      calc ∫ z in (e i.1).target, Φ_i i i.1 z frame4
          = ∫ z in (e i.1).target, extDeriv η0 z frame4 :=
            setIntegral_congr_fun (e i.1).open_target.measurableSet fun z hz => (hη0_eq_in z hz).symm
        _ = ∫ z in Set.univ, extDeriv η0 z frame4 :=
            (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
              (Set.subset_univ _) fun z hz => hη0_eq_out z hz.2).symm
        _ = _ := setIntegral_univ
    rw [hset_eq]
    exact integral_extDeriv_eq_zero hη0_cd hη0_cs
  -- Step 2: Global manifold integral of vol is 0
  have hglobal_zero :
      ∑ j : S, ∫ w in (e j.1).target, ρ j ((e j.1).symm w) * vol j.1 w frame4 = 0 := by
    have hvol_split : ∀ j : S,
        ∫ w in (e j.1).target, ρ j ((e j.1).symm w) * vol j.1 w frame4 =
        ∑ i : S, ∫ w in (e j.1).target, ρ j ((e j.1).symm w) * Φ_i i j.1 w frame4 := by
      intro j
      have hcongr : ∫ w in (e j.1).target, ρ j ((e j.1).symm w) * vol j.1 w frame4 =
          ∫ w in (e j.1).target, ∑ i : S, ρ j ((e j.1).symm w) * Φ_i i j.1 w frame4 := by
        refine setIntegral_congr_fun (e j.1).open_target.measurableSet fun w hw => ?_
        rw [← Finset.mul_sum, hΦ_sum_vol j.1 w hw]
      rw [hcongr]
      refine integral_finsetSum _ fun i _ => ?_
      refine hint_chart j _ ?_ (fun w hw hnot => by simp [image_eq_zero_of_notMem_tsupport hnot])
      exact ((hρ_cdOn j j.1).continuousOn).mul
        (((ContinuousAlternatingMap.apply ℝ C2 ℝ frame4).continuous).comp_continuousOn
          ((hΦ_i_sm i j.1).continuousOn))
    simp_rw [hvol_split]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hcov_ij : ∀ j : S,
        ∫ w in (e j.1).target, ρ j ((e j.1).symm w) * Φ_i i j.1 w frame4 =
        ∫ z in (e i.1).target, ρ j ((e i.1).symm z) * Φ_i i i.1 z frame4 := fun j =>
      change_of_vars_overlap (fun y => (he y).1) (hΦ_i_tr i) i.1 j.1
        (fun w hw hnot => by
          have hnot_ts : (e j.1).symm w ∉ tsupport (ρ i) := fun hts => hnot (hρ_sub i hts)
          rw [hΦ_i_van i j.1 w hw hnot_ts]; simp)
        (fun z hz hnot => by
          have hnot_ts : (e i.1).symm z ∉ tsupport (ρ j) := fun hts => hnot (hρ_sub j hts)
          rw [image_eq_zero_of_notMem_tsupport hnot_ts, zero_mul])
    simp_rw [hcov_ij]
    rw [← integral_finsetSum]
    · have hcongr : ∫ z in (e i.1).target, ∑ j : S, ρ j ((e i.1).symm z) * Φ_i i i.1 z frame4 =
          ∫ z in (e i.1).target, Φ_i i i.1 z frame4 := by
        refine setIntegral_congr_fun (e i.1).open_target.measurableSet fun z _ => ?_
        rw [← Finset.sum_mul, hρ_sum, one_mul]
      rw [hcongr, hstokes_i i]
    · intro j _
      refine hint_chart i _ ?_ (fun z hz hnot => by rw [hΦ_i_van i i.1 z hz hnot]; simp)
      exact ((hρ_cdOn j i.1).continuousOn).mul
        (((ContinuousAlternatingMap.apply ℝ C2 ℝ frame4).continuous).comp_continuousOn
          ((hΦ_i_sm i i.1).continuousOn))
  -- Step 3: Global manifold integral of vol is strictly positive
  have hglobal_pos :
      0 < ∑ j : S, ∫ w in (e j.1).target, ρ j ((e j.1).symm w) * vol j.1 w frame4 := by
    have hex_j : ∃ j₀ : S, 0 < ρ j₀ y₀ := by
      by_contra hall
      push Not at hall
      have hle : ∑ j : S, ρ j y₀ ≤ 0 := Finset.sum_nonpos fun j _ => hall j
      linarith [hρ_sum y₀]
    rcases hex_j with ⟨j₀, hj₀_pos⟩
    have hy₀_src : y₀ ∈ (e j₀.1).source :=
      hρ_sub j₀ (subset_closure (Function.mem_support.mpr hj₀_pos.ne'))
    let z₀ : C2 := e j₀.1 y₀
    have hz₀_tar : z₀ ∈ (e j₀.1).target := (e j₀.1).map_source hy₀_src
    have hnn : ∀ j : S, 0 ≤ ∫ w in (e j.1).target, ρ j ((e j.1).symm w) * vol j.1 w frame4 := by
      intro j
      refine setIntegral_nonneg (e j.1).open_target.measurableSet fun w hw => ?_
      exact mul_nonneg (ρ.nonneg j _) (hvol_nonneg j.1 w hw)
    have hpos_j₀ : 0 < ∫ w in (e j₀.1).target, ρ j₀ ((e j₀.1).symm w) * vol j₀.1 w frame4 := by
      let g : C2 → ℝ := fun w => ρ j₀ ((e j₀.1).symm w) * vol j₀.1 w frame4
      have hg_cont : ContinuousOn g (e j₀.1).target :=
        ((hρ_cdOn j₀ j₀.1).continuousOn).mul
          (((ContinuousAlternatingMap.apply ℝ C2 ℝ frame4).continuous).comp_continuousOn
            ((hvol_F.1 j₀.1).continuousOn))
      have hg_int : IntegrableOn g (e j₀.1).target volume :=
        hint_chart j₀ g hg_cont (fun w _ hnot => by simp [g, image_eq_zero_of_notMem_tsupport hnot])
      have hg_z₀ : 0 < g z₀ := by
        dsimp only [g, z₀]
        rw [(e j₀.1).left_inv hy₀_src]
        exact mul_pos hj₀_pos (hvol_pos j₀.1 hy₀_src)
      let c : ℝ := g z₀ / 2
      have hc_pos : 0 < c := half_pos hg_z₀
      have hnhds : ∀ᶠ w in 𝓝 z₀, w ∈ (e j₀.1).target ∧ c < g w :=
        Filter.Eventually.and ((e j₀.1).open_target.mem_nhds hz₀_tar)
          ((hg_cont.continuousAt ((e j₀.1).open_target.mem_nhds hz₀_tar)).eventually
            (Ioi_mem_nhds (half_lt_self hg_z₀ : c < g z₀)))
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff_ball.mp hnhds
      have hball_sub : Metric.ball z₀ δ ⊆ (e j₀.1).target := fun w hw => (hδ_ball w hw).1
      have hball_pos : 0 < volume.real (Metric.ball z₀ δ) := by
        rw [Measure.real_def]
        exact ENNReal.toReal_pos (Metric.measure_ball_pos volume z₀ hδ_pos).ne'
          (measure_ball_lt_top.ne)
      have hle1 : c * volume.real (Metric.ball z₀ δ) ≤ ∫ w in Metric.ball z₀ δ, g w := by
        have hconst : ∫ _ in Metric.ball z₀ δ, c = c * volume.real (Metric.ball z₀ δ) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        rw [← hconst]
        refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
          (hg_int.mono_set hball_sub) measurableSet_ball fun w hw => (hδ_ball w hw).2.le
      have hle2 : ∫ w in Metric.ball z₀ δ, g w ≤ ∫ w in (e j₀.1).target, g w :=
        setIntegral_mono_set hg_int
          (ae_restrict_of_forall_mem (e j₀.1).open_target.measurableSet fun w hw =>
            mul_nonneg (ρ.nonneg j₀ _) (hvol_nonneg j₀.1 w hw))
          (Filter.Eventually.of_forall hball_sub)
      have hprod_pos : 0 < c * volume.real (Metric.ball z₀ δ) := mul_pos hc_pos hball_pos
      linarith
    exact Finset.sum_pos' (fun j _ => hnn j) ⟨j₀, Finset.mem_univ j₀, hpos_j₀⟩
  linarith

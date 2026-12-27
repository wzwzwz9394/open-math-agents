import OMAReductions.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4

open OMA.S_mo_373510 IsManifold Function ContinuousAlternatingMap ContinuousLinearMap
open scoped Classical ContDiff Manifold Topology Real NNReal ENNReal

noncomputable section

private abbrev C := Fin 2 → ℂ
private abbrev Surface := ClosedComplexManifold.{0} 2
private abbrev RealAlt (k : ℕ) := C [⋀^Fin k]→L[ℝ] ℝ
private abbrev Charts (Y : Surface) := Y.carrier → OpenPartialHomeomorph Y.carrier C
private abbrev RealForm (Y : Surface) (k : ℕ) := Y.carrier → C → RealAlt k

private def frame : Fin 4 → C :=
  ![![1,0], Complex.I • ![1,0], ![0,1], Complex.I • ![0,1]]

private def transition {Y : Surface} (e : Charts Y) (a b : Y.carrier) (z : C) : C :=
  e b ((e a).symm z)

private def overlap {Y : Surface} (e : Charts Y) (a b : Y.carrier) : Set C :=
  (e a).target ∩ (e a).symm ⁻¹' (e b).source

private def ChartCover {Y : Surface} (e : Charts Y) : Prop :=
  ∀ a, e a ∈ maximalAtlas 𝓘(ℂ,C) ω Y.carrier ∧ a ∈ (e a).source ∧
    ∃ z r, 0 < r ∧ (e a).target = Metric.ball z r

private def GlobalForm {Y : Surface} (e : Charts Y) {k : ℕ} (f : RealForm Y k) : Prop :=
  (∀ a, ContDiffOn ℝ ∞ (f a) (e a).target) ∧
    ∀ a b, ∀ z ∈ overlap e a b,
      (f b (transition e a b z)).compContinuousLinearMap
        (fderiv ℝ (transition e a b) z) = f a z

private noncomputable def exterior {Y : Surface} (e : Charts Y) {k : ℕ}
    (f : RealForm Y k) : RealForm Y (k + 1) :=
  fun a => extDerivWithin (f a) (e a).target

private abbrev C2 := C
private abbrev M2 := Surface
private abbrev o1 : (C2 →L[ℝ] ℝ) → C2 [⋀^Fin 1]→L[ℝ] ℝ :=
  ofSubsingleton ℝ C2 ℝ (0 : Fin 1)

private lemma gauge_form_closed {U : Set C2} (hU : IsOpen U) {lam : C2 → ℂ}
    (hlam_sm : ContDiffOn ℝ ∞ lam U) (hlam_norm : ∀ z ∈ U, ‖lam z‖ = 1)
    {z : C2} (hz : z ∈ U) :
    extDerivWithin (fun w => o1 (Complex.reCLM.comp
      ((2 * Complex.I * (lam w)⁻¹) • fderiv ℝ lam w))) U z = 0 := by
  have hlam_c : ContDiffAt ℝ ∞ lam z := hlam_sm.contDiffAt (hU.mem_nhds hz)
  have hlam_ne : ∀ w ∈ U, lam w ≠ 0 := fun w hw => by
    intro h0; have := hlam_norm w hw; rw [h0, norm_zero] at this; norm_num at this
  have hsymm := hlam_c.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  have hlam_d : DifferentiableAt ℝ lam z := hlam_c.differentiableAt (by simp)
  have hfd_d : DifferentiableAt ℝ (fderiv ℝ lam) z :=
    (hlam_c.fderiv_right (m := (1 : ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero
  have hinv_d : DifferentiableAt ℝ (fun w => 2 * Complex.I * (lam w)⁻¹) z :=
    (hlam_d.inv (hlam_ne z hz)).const_mul (2 * Complex.I)
  have hgamma_d : DifferentiableAt ℝ
      (fun w => o1 (Complex.reCLM.comp ((2 * Complex.I * (lam w)⁻¹) • fderiv ℝ lam w))) z := by
    let smulBL : ℂ →L[ℝ] (C2 →L[ℝ] ℂ) →L[ℝ] (C2 →L[ℝ] ℂ) := ContinuousLinearMap.lsmul ℝ ℂ
    have h1 : DifferentiableAt ℝ (fun w => (2 * Complex.I * (lam w)⁻¹) • fderiv ℝ lam w) z :=
      (smulBL.isBoundedBilinearMap.differentiableAt (2 * Complex.I * (lam z)⁻¹, fderiv ℝ lam z)).comp z
        (hinv_d.prodMk hfd_d)
    let L1 : (C2 →L[ℝ] ℂ) →L[ℝ] (C2 →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ C2 ℂ ℝ) Complex.reCLM
    let L2 : (C2 →L[ℝ] ℝ) →L[ℝ] (C2 [⋀^Fin 1]→L[ℝ] ℝ) :=
      (ofSubsingletonLIE (𝕜 := ℝ) (E := C2) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap
    exact (L2.comp L1).differentiableAt.comp z h1
  ext v
  have hv : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
  rw [hv, extDerivWithin_apply (hs := hU.uniqueDiffWithinAt hz) hgamma_d.differentiableWithinAt ![v 0, v 1],
    Fin.sum_univ_two]
  have r0 : (0 : Fin 2).removeNth ![v 0, v 1] = ![v 1] := by ext k; fin_cases k; rfl
  have r1 : (1 : Fin 2).removeNth ![v 0, v 1] = ![v 0] := by ext k; fin_cases k; rfl
  rw [r0, r1, fderivWithin_of_isOpen hU hz, fderivWithin_of_isOpen hU hz]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hterm : ∀ a b : C2,
      fderiv ℝ (fun w => o1 (Complex.reCLM.comp ((2 * Complex.I * (lam w)⁻¹) • fderiv ℝ lam w)) ![b]) z a =
        (2 * Complex.I * (-(lam z ^ 2)⁻¹ * fderiv ℝ lam z a * fderiv ℝ lam z b +
          (lam z)⁻¹ * fderiv ℝ (fderiv ℝ lam) z a b)).re := by
    intro a b
    have heq : (fun w => o1 (Complex.reCLM.comp ((2 * Complex.I * (lam w)⁻¹) • fderiv ℝ lam w)) ![b]) =
        fun w => (2 * Complex.I * ((lam w)⁻¹ * fderiv ℝ lam w b)).re := by
      funext w; simp [o1, mul_assoc]
    rw [heq]
    have h1 : HasFDerivAt (fun w => (lam w)⁻¹) ((-(lam z ^ 2)⁻¹) • fderiv ℝ lam z) z := by
      have hi := ((hasDerivAt_inv (hlam_ne z hz)).hasFDerivAt.restrictScalars ℝ).comp z hlam_d.hasFDerivAt
      exact hi.congr_fderiv (by ext x; simp [mul_comm])
    have h2 : HasFDerivAt (fun w => fderiv ℝ lam w b)
        ((ContinuousLinearMap.apply ℝ ℂ b).comp (fderiv ℝ (fderiv ℝ lam) z)) z :=
      (ContinuousLinearMap.apply ℝ ℂ b).hasFDerivAt.comp z hfd_d.hasFDerivAt
    have h3 := (h1.mul h2).const_mul (2 * Complex.I)
    have h4 := Complex.reCLM.hasFDerivAt.comp z h3
    have h5 := congr_arg (fun L : C2 →L[ℝ] ℝ => L a) h4.fderiv
    change fderiv ℝ (fun w => (2 * Complex.I * ((lam w)⁻¹ * fderiv ℝ lam w b)).re) z a = _ at h5
    rw [h5]
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, _root_.add_apply,
      Complex.reCLM_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
    congr 1; ring
  change fderiv ℝ (fun x => (o1 (Complex.reCLM.comp ((2 * Complex.I * (lam x)⁻¹) • fderiv ℝ lam x))) ![v 1]) z (v 0) +
    -(fderiv ℝ (fun x => (o1 (Complex.reCLM.comp ((2 * Complex.I * (lam x)⁻¹) • fderiv ℝ lam x))) ![v 0]) z (v 1)) = 0
  rw [hterm (v 0) (v 1), hterm (v 1) (v 0), hsymm.eq (v 0) (v 1),
    mul_right_comm _ (fderiv ℝ lam z (v 0)) (fderiv ℝ lam z (v 1))]
  ring

private lemma gauge_form_contDiffOn {U : Set C2} (hU : IsOpen U) {lam : C2 → ℂ}
    (hlam_sm : ContDiffOn ℝ ∞ lam U) (hlam_norm : ∀ z ∈ U, ‖lam z‖ = 1) :
    ContDiffOn ℝ ∞ (fun w => o1 (Complex.reCLM.comp
      ((2 * Complex.I * (lam w)⁻¹) • fderiv ℝ lam w))) U := by
  have hlam_ne : ∀ w ∈ U, lam w ≠ 0 := fun w hw h0 => by
    have := hlam_norm w hw; rw [h0, norm_zero] at this; norm_num at this
  have hinv_sm : ContDiffOn ℝ ∞ (fun w => 2 * Complex.I * (lam w)⁻¹) U :=
    contDiffOn_const.mul (hlam_sm.inv hlam_ne)
  have hfd_sm : ContDiffOn ℝ ∞ (fderiv ℝ lam) U :=
    (hlam_sm.fderivWithin (m := ∞) hU.uniqueDiffOn (by simp)).congr fun w hw =>
      (fderivWithin_of_isOpen hU hw).symm
  let smulBL : ℂ →L[ℝ] (C2 →L[ℝ] ℂ) →L[ℝ] (C2 →L[ℝ] ℂ) := ContinuousLinearMap.lsmul ℝ ℂ
  have h1 : ContDiffOn ℝ ∞ (fun w => (2 * Complex.I * (lam w)⁻¹) • fderiv ℝ lam w) U :=
    smulBL.isBoundedBilinearMap.contDiff.comp_contDiffOn (hinv_sm.prodMk hfd_sm)
  let L1 : (C2 →L[ℝ] ℂ) →L[ℝ] (C2 →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ C2 ℂ ℝ) Complex.reCLM
  let L2 : (C2 →L[ℝ] ℝ) →L[ℝ] (C2 [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := C2) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap
  exact (L2.comp L1).contDiff.comp_contDiffOn h1

/-! Part 4: Complex manifold transition smoothness -/

private lemma complexTransition_contDiffOn {Y : M2}
    {e₁ e₂ : OpenPartialHomeomorph Y.carrier C2}
    (he₁ : e₁ ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier)
    (he₂ : e₂ ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier) :
    ContDiffOn ℂ ω (fun w => e₂ (e₁.symm w)) (e₁.target ∩ e₁.symm ⁻¹' e₂.source) := by
  have hcomp := (StructureGroupoid.compatible_of_mem_maximalAtlas he₁ he₂).1
  simpa [contDiffGroupoid, contDiffPregroupoid, Function.comp_def] using hcomp

private lemma complexTransition_contDiffOn_R {Y : M2}
    {e₁ e₂ : OpenPartialHomeomorph Y.carrier C2}
    (he₁ : e₁ ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier)
    (he₂ : e₂ ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier) :
    ContDiffOn ℝ ∞ (fun w => e₂ (e₁.symm w)) (e₁.target ∩ e₁.symm ⁻¹' e₂.source) :=
  ((complexTransition_contDiffOn he₁ he₂).restrict_scalars ℝ).of_le le_top

private lemma curv_global_form {Y : M2}
    {e : Y.carrier → OpenPartialHomeomorph Y.carrier C2}
    (he : ∀ y, e y ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier)
    {u : Y.carrier → Y.carrier → C2 → ℂ} {α : Y.carrier → C2 → C2 →L[ℝ] ℝ}
    (hu_sm : ∀ a b, ContDiffOn ℝ ∞ (u a b) ((e a).target ∩ (e a).symm ⁻¹' (e b).source))
    (hu_norm : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source → ‖u a b z‖ = 1)
    (hα_sm : ∀ a, ContDiffOn ℝ ∞ (α a) (e a).target)
    (hu_conn : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source → ∀ v,
      fderiv ℝ (u a b) z v = -(Complex.I / 2) * u a b z *
        ((α b (e b ((e a).symm z)) (fderiv ℝ (fun w => e b ((e a).symm w)) z v) - α a z v : ℝ) : ℂ)) :
    let Θ a := extDerivWithin (o1 ∘ α a) (e a).target
    (∀ a, ContDiffOn ℝ ∞ (Θ a) (e a).target) ∧
    (∀ a b, ∀ z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source,
      (Θ b (e b ((e a).symm z))).compContinuousLinearMap
        (fderiv ℝ (fun w => e b ((e a).symm w)) z) = Θ a z) ∧
    ∀ a, ∀ z ∈ (e a).target, extDerivWithin (Θ a) (e a).target z = 0 := by
  intro Θ
  let oCLM : (C2 →L[ℝ] ℝ) →L[ℝ] (C2 [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := C2) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap
  refine ⟨fun a => ?_, fun a b z hz => ?_, fun a z hz => ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (o1 ∘ α a) (e a).target := oCLM.contDiff.comp_contDiffOn (hα_sm a)
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ C2 ℝ (n := 1)).contDiff.comp_contDiffOn
      (h1.fderivWithin (m := ∞) (e a).open_target.uniqueDiffOn (by simp))
  · have hOab : IsOpen ((e a).target ∩ (e a).symm ⁻¹' (e b).source) :=
      (e a).continuousOn_symm.isOpen_inter_preimage (e a).open_target (e b).open_source
    let T := fun w => e b ((e a).symm w)
    have hT_sm : ContDiffOn ℝ ∞ T ((e a).target ∩ (e a).symm ⁻¹' (e b).source) :=
      complexTransition_contDiffOn_R (he a) (he b)
    have hT_maps : Set.MapsTo T ((e a).target ∩ (e a).symm ⁻¹' (e b).source) (e b).target :=
      fun w hw => (e b).map_source hw.2
    have hαb_d : DifferentiableWithinAt ℝ (o1 ∘ α b) (e b).target (T z) :=
      ((oCLM.contDiff.comp_contDiffOn (hα_sm b)).contDiffWithinAt (hT_maps hz)).differentiableWithinAt (by simp)
    have hpb := extDerivWithin_pullback hαb_d (hT_sm.contDiffWithinAt hz)
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
      hOab.uniqueDiffOn (by rw [hOab.interior_eq]; exact subset_closure hz) hz hT_maps
    rw [fderivWithin_of_isOpen hOab hz] at hpb
    rw [← hpb]
    let g_u : C2 → C2 [⋀^Fin 1]→L[ℝ] ℝ := fun w =>
      o1 (Complex.reCLM.comp ((2 * Complex.I * (u a b w)⁻¹) • fderiv ℝ (u a b) w))
    have heq_ov : Set.EqOn
        (fun w => ((o1 ∘ α b) (T w)).compContinuousLinearMap
          (fderivWithin ℝ T ((e a).target ∩ (e a).symm ⁻¹' (e b).source) w))
        (fun w => (o1 ∘ α a) w + g_u w) ((e a).target ∩ (e a).symm ⁻¹' (e b).source) := by
      intro w hw; ext v
      dsimp only
      rw [fderivWithin_of_isOpen hOab hw]
      change α b (T w) (fderiv ℝ T w (v 0)) =
        α a w (v 0) + (2 * Complex.I * (u a b w)⁻¹ * fderiv ℝ (u a b) w (v 0)).re
      rw [hu_conn a b w hw (v 0)]
      have hu_ne : u a b w ≠ 0 := fun h0 => by
        have := hu_norm a b w hw; rw [h0, norm_zero] at this; norm_num at this
      have hcalc : 2 * Complex.I * (u a b w)⁻¹ * (-(Complex.I / 2) * u a b w *
          ((α b (T w) (fderiv ℝ T w (v 0)) - α a w (v 0) : ℝ) : ℂ)) =
          ((α b (T w) (fderiv ℝ T w (v 0)) - α a w (v 0) : ℝ) : ℂ) := by
        have hI : 2 * Complex.I * (u a b w)⁻¹ * (-(Complex.I / 2) * u a b w) = 1 := by
          calc 2 * Complex.I * (u a b w)⁻¹ * (-(Complex.I / 2) * u a b w)
              = -(Complex.I * Complex.I) * ((u a b w)⁻¹ * u a b w) := by ring
            _ = 1 := by rw [Complex.I_mul_I, inv_mul_cancel₀ hu_ne]; ring
        rw [← mul_assoc, hI, one_mul]
      rw [hcalc, Complex.ofReal_re]; ring
    rw [extDerivWithin_congr' heq_ov hz]
    have hd1 : DifferentiableWithinAt ℝ (o1 ∘ α a) ((e a).target ∩ (e a).symm ⁻¹' (e b).source) z :=
      (((oCLM.contDiff.comp_contDiffOn (hα_sm a)).mono Set.inter_subset_left).contDiffWithinAt hz).differentiableWithinAt (by simp)
    have hd2 : DifferentiableWithinAt ℝ g_u ((e a).target ∩ (e a).symm ⁻¹' (e b).source) z :=
      ((gauge_form_contDiffOn hOab (hu_sm a b) (hu_norm a b)).contDiffWithinAt hz).differentiableWithinAt (by simp)
    rw [extDerivWithin_fun_add (hOab.uniqueDiffWithinAt hz) hd1 hd2,
      gauge_form_closed hOab (hu_sm a b) (hu_norm a b) hz, add_zero]
    dsimp only [Θ]
    rw [extDerivWithin, extDerivWithin, fderivWithin_of_isOpen hOab hz,
      fderivWithin_of_isOpen (e a).open_target hz.1]
  · exact extDerivWithin_extDerivWithin_apply
      ((oCLM.contDiff.comp_contDiffOn (hα_sm a)).contDiffWithinAt hz)
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
      (e a).open_target.uniqueDiffOn (by rw [(e a).open_target.interior_eq]; exact subset_closure hz) hz

private abbrev frame4 := frame

private def toRealAlt2 (s : C2 [⋀^Fin 2]→L[ℂ] ℂ) : C2 [⋀^Fin 2]→L[ℝ] ℂ :=
  s.restrictScalars ℝ

private def toRealAlt2CLM : (C2 [⋀^Fin 2]→L[ℂ] ℂ) →L[ℝ] (C2 [⋀^Fin 2]→L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := toRealAlt2
      map_add' := fun σ₁ σ₂ => by ext v; rfl
      map_smul' := fun r σ => by
        ext v
        change (r • σ) v = (r : ℝ) • σ v
        simp }
    1
    (fun σ => by
      refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v => ?_
      change ‖σ v‖ ≤ 1 * ‖σ‖ * ∏ i, ‖v i‖
      simpa [one_mul] using σ.le_opNorm v)

private lemma hol2Form_apply (σ : C2 [⋀^Fin 2]→L[ℂ] ℂ) (u v : C2) :
    σ ![u, v] = (u 0 * v 1 - u 1 * v 0) * σ ![frame4 0, frame4 2] := by
  have hu : u = u 0 • frame4 0 + u 1 • frame4 2 := by
    ext k; fin_cases k <;> simp [frame4, frame]
  have hv : v = v 0 • frame4 0 + v 1 • frame4 2 := by
    ext k; fin_cases k <;> simp [frame4, frame]
  have hadd0 : ∀ x y z : C2, σ ![x + y, z] = σ ![x, z] + σ ![y, z] := fun x y z => by
    have h := σ.toContinuousMultilinearMap.map_update_add ![x, z] 0 x y
    have u0 : Function.update ![x, z] 0 (x + y) = ![x + y, z] := by ext k; fin_cases k <;> simp
    have u1 : Function.update ![x, z] 0 x = ![x, z] := by ext k; fin_cases k <;> simp
    have u2 : Function.update ![x, z] 0 y = ![y, z] := by ext k; fin_cases k <;> simp
    rw [u0, u1, u2] at h; exact h
  have hadd1 : ∀ x y z : C2, σ ![x, y + z] = σ ![x, y] + σ ![x, z] := fun x y z => by
    have h := σ.toContinuousMultilinearMap.map_update_add ![x, y] 1 y z
    have u0 : Function.update ![x, y] 1 (y + z) = ![x, y + z] := by ext k; fin_cases k <;> simp
    have u1 : Function.update ![x, y] 1 y = ![x, y] := by ext k; fin_cases k <;> simp
    have u2 : Function.update ![x, y] 1 z = ![x, z] := by ext k; fin_cases k <;> simp
    rw [u0, u1, u2] at h; exact h
  have hsmul0 : ∀ (c : ℂ) (x y : C2), σ ![c • x, y] = c * σ ![x, y] := fun c x y => by
    have h := σ.toContinuousMultilinearMap.map_update_smul ![x, y] 0 c x
    have u0 : Function.update ![x, y] 0 (c • x) = ![c • x, y] := by ext k; fin_cases k <;> simp
    have u1 : Function.update ![x, y] 0 x = ![x, y] := by ext k; fin_cases k <;> simp
    rw [u0, u1] at h; simpa using h
  have hsmul1 : ∀ (c : ℂ) (x y : C2), σ ![x, c • y] = c * σ ![x, y] := fun c x y => by
    have h := σ.toContinuousMultilinearMap.map_update_smul ![x, y] 1 c y
    have u0 : Function.update ![x, y] 1 (c • y) = ![x, c • y] := by ext k; fin_cases k <;> simp
    have u1 : Function.update ![x, y] 1 y = ![x, y] := by ext k; fin_cases k <;> simp
    rw [u0, u1] at h; simpa using h
  have hself : ∀ x : C2, σ ![x, x] = 0 := fun x =>
    σ.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)
  have hswap : ∀ x y : C2, σ ![x, y] = - σ ![y, x] := fun x y => by
    have h := σ.map_swap ![x, y] (show (0 : Fin 2) ≠ 1 by decide)
    have h1 : ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by ext k; fin_cases k <;> rfl
    rw [h1] at h; change σ ![y, x] = - σ ![x, y] at h; rw [h, neg_neg]
  conv_lhs => rw [hu, hv]
  rw [hadd0, hadd1, hadd1, hsmul0, hsmul0, hsmul0, hsmul0,
    hsmul1, hsmul1, hsmul1, hsmul1, hself, hself, hswap (frame4 2) (frame4 0)]
  ring

private lemma hol2Form_closed {U : Set C2} (hU : IsOpen U)
    {s : C2 → C2 [⋀^Fin 2]→L[ℂ] ℂ} (hs : AnalyticOnNhd ℂ s U)
    {z : C2} (hz : z ∈ U) :
    extDerivWithin (fun w => toRealAlt2 (s w)) U z = 0 := by
  have hs_dC : DifferentiableAt ℂ s z := (hs z hz).differentiableAt
  have hs_dR : DifferentiableAt ℝ (fun w => toRealAlt2 (s w)) z :=
    toRealAlt2CLM.differentiableAt.comp z (hs_dC.restrictScalars ℝ)
  let f : C2 → ℂ := fun w => s w ![frame4 0, frame4 2]
  have hf_dC : DifferentiableAt ℂ f z :=
    (ContinuousAlternatingMap.apply ℂ C2 ℂ ![frame4 0, frame4 2]).differentiableAt.comp z hs_dC
  have hfd_eval : ∀ (u v w : C2),
      fderiv ℝ (fun x => toRealAlt2 (s x) ![v, w]) z u =
        (v 0 * w 1 - v 1 * w 0) *
          (u 0 * fderiv ℂ f z (frame4 0) + u 1 * fderiv ℂ f z (frame4 2)) := by
    intro u v w
    have heq : (fun x => toRealAlt2 (s x) ![v, w]) = fun x => (v 0 * w 1 - v 1 * w 0) * f x := by
      funext x; exact hol2Form_apply (s x) v w
    rw [heq]
    have hhas : HasFDerivAt (fun x => (v 0 * w 1 - v 1 * w 0) * f x)
        (((v 0 * w 1 - v 1 * w 0) • fderiv ℂ f z).restrictScalars ℝ) z :=
      (hf_dC.hasFDerivAt.const_mul (v 0 * w 1 - v 1 * w 0)).restrictScalars ℝ
    rw [hhas.fderiv]
    have hu : u = u 0 • frame4 0 + u 1 • frame4 2 := by
      ext k; fin_cases k <;> simp [frame4, frame]
    change (v 0 * w 1 - v 1 * w 0) * fderiv ℂ f z u = _
    conv_lhs => rw [hu]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ext v
  rw [extDerivWithin_apply (hs := hU.uniqueDiffWithinAt hz) hs_dR.differentiableWithinAt v,
    Fin.sum_univ_three]
  have r0 : (0 : Fin 3).removeNth v = ![v 1, v 2] := by ext k; fin_cases k <;> rfl
  have r1 : (1 : Fin 3).removeNth v = ![v 0, v 2] := by ext k; fin_cases k <;> rfl
  have r2 : (2 : Fin 3).removeNth v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
  rw [r0, r1, r2, fderivWithin_of_isOpen hU hz, fderivWithin_of_isOpen hU hz,
    fderivWithin_of_isOpen hU hz]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, neg_one_sq,
    one_smul, neg_smul]
  rw [hfd_eval (v 0) (v 1) (v 2), hfd_eval (v 1) (v 0) (v 2), hfd_eval (v 2) (v 0) (v 1)]
  change _ = (0 : ℂ)
  ring

private def postCompCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} (L : E →L[ℝ] F) :
    (C2 [⋀^Fin k]→L[ℝ] E) →L[ℝ] (C2 [⋀^Fin k]→L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fun η => L.compContinuousAlternatingMap η
      map_add' := fun η₁ η₂ => by ext v; simp
      map_smul' := fun r η => by ext v; simp }
    ‖L‖
    (fun η => by
      refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v => ?_
      change ‖L (η v)‖ ≤ ‖L‖ * ‖η‖ * ∏ i, ‖v i‖
      calc ‖L (η v)‖ ≤ ‖L‖ * ‖η v‖ := L.le_opNorm (η v)
        _ ≤ ‖L‖ * (‖η‖ * ∏ i, ‖v i‖) := mul_le_mul_of_nonneg_left (η.le_opNorm v) (norm_nonneg L)
        _ = ‖L‖ * ‖η‖ * ∏ i, ‖v i‖ := by ring)

private lemma extDerivWithin_postCompCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} (L : E →L[ℝ] F)
    {U : Set C2} (hU : IsOpen U) {η : C2 → C2 [⋀^Fin k]→L[ℝ] E}
    (hη : ContDiffOn ℝ ∞ η U) {z : C2} (hz : z ∈ U) (v : Fin (k + 1) → C2) :
    extDerivWithin (fun w => postCompCLM L (η w)) U z v = L (extDerivWithin η U z v) := by
  have hd : DifferentiableAt ℝ η z := (hη.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ (fun w => postCompCLM L (η w)) z :=
    (postCompCLM L).differentiableAt.comp z hd
  have h1 := extDerivWithin_apply (hs := hU.uniqueDiffWithinAt hz) hd'.differentiableWithinAt v
  have h2 := extDerivWithin_apply (hs := hU.uniqueDiffWithinAt hz) hd.differentiableWithinAt v
  rw [h1, h2, _root_.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, fderivWithin_of_isOpen hU hz, fderivWithin_of_isOpen hU hz]
  congr 1
  have happ : DifferentiableAt ℝ (fun w => η w (i.removeNth v)) z :=
    (ContinuousAlternatingMap.apply ℝ C2 E (i.removeNth v)).differentiableAt.comp z hd
  have hcomp : HasFDerivAt (fun w => L (η w (i.removeNth v)))
      (L.comp (fderiv ℝ (fun w => η w (i.removeNth v)) z)) z :=
    L.hasFDerivAt.comp z happ.hasFDerivAt
  have hfeq : (fun x => (postCompCLM L (η x)) (i.removeNth v)) =
      fun x => L (η x (i.removeNth v)) := rfl
  rw [hfeq, hcomp.fderiv]
  rfl



private theorem real_component_global_closed (Y : Surface) (e : Charts Y) (he : ChartCover e)
    (s : Y.carrier → C → C [⋀^Fin 2]→L[ℂ] ℂ)
    (hsa : ∀ a, AnalyticOnNhd ℂ (s a) (e a).target)
    (hst : ∀ a b, ∀ z ∈ overlap e a b,
      (s b (transition e a b z)).compContinuousLinearMap
        (fderiv ℂ (transition e a b) z) = s a z)
    (ℓ : ℂ →L[ℝ] ℝ) :
    let f : RealForm Y 2 := fun a z => ℓ.compContinuousAlternatingMap ((s a z).restrictScalars ℝ)
    GlobalForm e f ∧ ∀ a z, z ∈ (e a).target → exterior e f a z = 0 := by
  intro f
  have hReal (a : Y.carrier) : ContDiffOn ℝ ∞ (fun z => toRealAlt2 (s a z)) (e a).target :=
    toRealAlt2CLM.contDiff.comp_contDiffOn
      (((hsa a).contDiffOn (e a).open_target.uniqueDiffOn).restrict_scalars ℝ |>.of_le le_top)
  refine ⟨⟨fun a => (postCompCLM ℓ).contDiff.comp_contDiffOn (hReal a), ?_⟩, ?_⟩
  · intro a b z hz
    have hOpen : IsOpen (overlap e a b) :=
      (e a).continuousOn_symm.isOpen_inter_preimage (e a).open_target (e b).open_source
    have hd : DifferentiableAt ℂ (transition e a b) z :=
      ((complexTransition_contDiffOn (he a).1 (he b).1).contDiffAt
        (hOpen.mem_nhds hz)).differentiableAt (by simp)
    have hDerivative := (hd.hasFDerivAt.restrictScalars ℝ).fderiv
    ext v
    change ℓ (s b (transition e a b z) (fderiv ℝ (transition e a b) z ∘ v)) = ℓ (s a z v)
    rw [hDerivative]
    exact congrArg (fun form : C [⋀^Fin 2]→L[ℂ] ℂ => ℓ (form v)) (hst a b z hz)
  · intro a z hz
    ext v
    change extDerivWithin (fun w => postCompCLM ℓ (toRealAlt2 (s a w))) (e a).target z v = 0
    rw [extDerivWithin_postCompCLM ℓ (e a).open_target (hReal a) hz v,
      hol2Form_closed (e a).open_target (hsa a) hz]
    simp

end

end OMA.P_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4

open OMA.P_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4 in
theorem OMA.solution : OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro Y e he
  constructor
  · intro u α h
    have hg := curv_global_form (fun a => (he a).1) (fun a b => (h.1 a b).1)
      (fun a b => (h.1 a b).2) h.2.2.2.1 h.2.2.2.2
    exact ⟨⟨hg.1, hg.2.1⟩, hg.2.2⟩
  · intro s hs ℓ
    exact real_component_global_closed Y e he s hs.1 hs.2 ℓ


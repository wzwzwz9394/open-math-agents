import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3

open Function Manifold Set Metric Filter
open scoped Topology ContDiff Manifold

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def scale (ρ : Plane → ℝ) (x : Plane) : ℝ :=
  1 + Real.smoothTransition (2 * ‖x‖ - 1) * (ρ x - 1)

private theorem scale_contDiff {ρ : Plane → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ ({0}ᶜ : Set Plane)) :
    ContDiff ℝ ∞ (scale ρ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : Plane) (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
    have hy' := mem_ball_zero_iff.mp hy
    simp [scale, Real.smoothTransition.zero_of_nonpos (show 2 * ‖y‖ - 1 ≤ 0 by linarith)]
  · have hρx := hρ.contDiffAt (isOpen_compl_singleton.mem_nhds hx)
    have hnorm : ContDiffAt ℝ ∞ (fun y : Plane => ‖y‖) x :=
      contDiffAt_norm ℝ hx
    exact contDiffAt_const.add ((Real.smoothTransition.contDiffAt.comp x
      ((contDiffAt_const.mul hnorm).sub contDiffAt_const)).mul
      (hρx.sub contDiffAt_const))

private theorem scale_ge_one {ρ : Plane → ℝ} (hρ : ∀ x, 1 ≤ ρ x) (x : Plane) :
    1 ≤ scale ρ x := by
  unfold scale
  exact le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (hρ x)))

private theorem scale_ray {ρ : Plane → ℝ}
    (hρ : ∀ t : ℝ, 0 < t → ∀ x, ρ (t • x) = ρ x)
    (x : Plane) {t : ℝ} (ht : 0 ≤ t) :
    scale ρ (t • x) = 1 + Real.smoothTransition (2 * (t * ‖x‖) - 1) * (ρ x - 1) := by
  rcases ht.eq_or_lt with ht | ht
  · simp [← ht, scale, Real.smoothTransition.zero_of_nonpos]
  · simp [scale, hρ t ht x, norm_smul, Real.norm_eq_abs, abs_of_pos ht]

private theorem ray_mono {ρ : Plane → ℝ}
    (hρ : ∀ x, 1 ≤ ρ x)
    (hh : ∀ t : ℝ, 0 < t → ∀ x, ρ (t • x) = ρ x)
    (x : Plane) :
    StrictMonoOn (fun t : ℝ => t * scale ρ (t • x)) (Ici 0) := by
  intro a ha b hb hab
  have hle : scale ρ (a • x) ≤ scale ρ (b • x) := by
    rw [scale_ray hh x ha, scale_ray hh x hb]
    gcongr
    · exact sub_nonneg.mpr (hρ x)
    · exact Real.smoothTransition.monotone (by gcongr)
  exact mul_lt_mul_of_pos_right hab (zero_lt_one.trans_le (scale_ge_one hρ _)) |>.trans_le
    (mul_le_mul_of_nonneg_left hle hb)

private theorem scale_deriv_ray {ρ : Plane → ℝ}
    (hρ : ∀ x, 1 ≤ ρ x)
    (hh : ∀ t : ℝ, 0 < t → ∀ x, ρ (t • x) = ρ x)
    (hs : ContDiff ℝ ∞ (scale ρ)) (x : Plane) :
    0 ≤ fderiv ℝ (scale ρ) x x := by
  let φ : ℝ → ℝ := fun t => 1 + Real.smoothTransition (2 * (t * ‖x‖) - 1) * (ρ x - 1)
  have hφ : Monotone φ := by
    intro a b hab
    dsimp [φ]
    gcongr
    · exact sub_nonneg.mpr (hρ x)
    · exact Real.smoothTransition.monotone (by gcongr)
  have hd := ((hs.differentiable (by simp) (x := x)).hasFDerivAt).comp_hasDerivAt_of_eq
    1 ((hasDerivAt_id (1 : ℝ)).smul_const x) (one_smul ℝ x).symm
  have he : φ =ᶠ[𝓝 1] (fun t : ℝ => scale ρ (t • x)) := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact (scale_ray hh x (le_of_lt ht)).symm
  have hdφ : HasDerivAt φ (fderiv ℝ (scale ρ) x x) 1 := by
    simpa only [one_smul] using hd.congr_of_eventuallyEq he
  exact hdφ.nonneg_of_monotone hφ

private theorem radial_bijective {ρ : Plane → ℝ}
    (hρ : ∀ x, 1 ≤ ρ x)
    (hh : ∀ t : ℝ, 0 < t → ∀ x, ρ (t • x) = ρ x)
    (hs : Continuous (scale ρ)) :
    Bijective (fun x : Plane => scale ρ x • x) := by
  have hp (x : Plane) : 0 < scale ρ x := zero_lt_one.trans_le (scale_ge_one hρ x)
  constructor
  · intro x y he
    change scale ρ x • x = scale ρ y • y at he
    let c := scale ρ y / scale ρ x
    have hc : 0 < c := div_pos (hp y) (hp x)
    have hx : x = c • y := by
      calc
        x = (scale ρ x)⁻¹ • (scale ρ x • x) := by simp [smul_smul, (hp x).ne']
        _ = c • y := by rw [he, smul_smul]; simp [c, div_eq_mul_inv, mul_comm]
    by_cases hy : y = 0
    · simpa [hy] using hx
    have he' : (c * scale ρ (c • y)) • y = (1 * scale ρ ((1 : ℝ) • y)) • y := by
      calc
        _ = scale ρ (c • y) • (c • y) := by rw [smul_smul, mul_comm]
        _ = scale ρ x • x := by rw [← hx]
        _ = _ := by simpa using he
    have hceq := (ray_mono hρ hh y).injOn (show c ∈ Ici (0 : ℝ) from hc.le)
      (show (1 : ℝ) ∈ Ici 0 by norm_num) (smul_left_injective ℝ hy he')
    simpa [hceq] using hx
  · intro y
    let φ : ℝ → ℝ := fun t => t * scale ρ (t • y)
    have hφ : Continuous φ := continuous_id.mul (hs.comp (continuous_id.smul continuous_const))
    have hzero : φ 0 = 0 := by simp [φ]
    have hone : 1 ≤ φ 1 := by simpa [φ] using scale_ge_one hρ y
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
      hφ.continuousOn (show (1 : ℝ) ∈ Icc (φ 0) (φ 1) from ⟨by rw [hzero]; norm_num, hone⟩)
    refine ⟨t • y, ?_⟩
    change scale ρ (t • y) • (t • y) = y
    rw [smul_smul, mul_comm, show t * scale ρ (t • y) = 1 from ht, one_smul]

private theorem radial_deriv_injective {ρ : Plane → ℝ}
    (hρ : ∀ x, 1 ≤ ρ x)
    (hh : ∀ t : ℝ, 0 < t → ∀ x, ρ (t • x) = ρ x)
    (hs : ContDiff ℝ ∞ (scale ρ)) (x : Plane) :
    Injective (fderiv ℝ (fun y : Plane => scale ρ y • y) x) := by
  let k := scale ρ x
  let A := fderiv ℝ (scale ρ) x
  let B := fderiv ℝ (fun y : Plane => scale ρ y • y) x
  have hB (v : Plane) : B v = A v • x + k • v := by
    have hd := ((hs.differentiable (by simp) (x := x)).hasFDerivAt).smul (hasFDerivAt_id x)
    change HasFDerivAt (fun y => scale ρ y • y) _ x at hd
    simp [B, hd.fderiv, A, k, add_comm]
  have hk : 0 < k := zero_lt_one.trans_le (scale_ge_one hρ x)
  have hAx : 0 ≤ A x := scale_deriv_ray hρ hh hs x
  apply (B.toLinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro v hv
  change B v = 0 at hv
  rw [hB] at hv
  have hv' : k • v = -(A v • x) := eq_neg_of_add_eq_zero_right hv
  have hscalar : (A x + k) * A v = 0 := by
    have h := congrArg A hv
    simp only [map_add, map_smul, map_zero, smul_eq_mul] at h
    linear_combination h
  have hAv : A v = 0 := (mul_eq_zero.mp hscalar).resolve_left (by linarith)
  simp [hAv, hk.ne'] at hv'
  exact hv'

theorem radial_straightening (ρ : Plane → ℝ)
    (hs : ContDiffOn ℝ ∞ ρ ({0}ᶜ : Set Plane)) (hρ : ∀ x, 1 ≤ ρ x)
    (hh : ∀ t : ℝ, 0 < t → ∀ x, ρ (t • x) = ρ x) :
    ∃ d : Diffeomorph (𝓡 2) (𝓡 2) Plane Plane ∞,
      d '' sphere 0 1 = (fun x => ρ x • x) '' sphere 0 1 := by
  let f := fun x : Plane => scale ρ x • x
  have hscale := scale_contDiff hs
  have hf : ContDiff ℝ ∞ f := hscale.smul contDiff_id
  have hb : Bijective f := radial_bijective hρ hh hscale.continuous
  let D (x : Plane) : Plane ≃L[ℝ] Plane :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ f x).toLinearMap
      (radial_deriv_injective hρ hh hscale x)).toContinuousLinearEquiv
  have hd (x : Plane) : HasFDerivAt f (D x : Plane →L[ℝ] Plane) x :=
    (hf.differentiable (by simp) x).hasFDerivAt
  have hopen : IsOpenMap f := isOpenMap_of_hasStrictFDerivAt_equiv
    (fun x => hf.contDiffAt.hasStrictFDerivAt' (hd x) (by simp))
  let e := (Equiv.ofBijective f hb).toHomeomorphOfContinuousOpen hf.continuous hopen
  let d : Diffeomorph (𝓡 2) (𝓡 2) Plane Plane ∞ :=
    { toEquiv := e.toEquiv
      contMDiff_toFun := hf.contMDiff
      contMDiff_invFun := (e.contDiff_symm hd hf).contMDiff }
  refine ⟨d, image_congr ?_⟩
  intro x hx
  have hn := mem_sphere_zero_iff_norm.mp hx
  change scale ρ x • x = ρ x • x
  have harg : 2 * ‖x‖ - 1 = 1 := by rw [hn]; norm_num
  simp [scale, harg]

end

end OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3

open OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3 in
theorem OMA.solution : OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 :=
  radial_straightening

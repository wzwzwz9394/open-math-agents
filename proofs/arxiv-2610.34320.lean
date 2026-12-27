import OMAStatements.S_arxiv_2610_34320
import Mathlib

section
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal

namespace RobinDisproof.PolarHausdorff

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Construct a point in `Plane = EuclideanSpace ℝ (Fin 2)` from `(x, y)`. -/
def vec2 (x y : ℝ) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

@[simp] lemma vec2_zero (x y : ℝ) : vec2 x y 0 = x := rfl
@[simp] lemma vec2_one (x y : ℝ) : vec2 x y 1 = y := rfl

lemma plane_eta (p : Plane) : vec2 (p 0) (p 1) = p := by
  ext i; fin_cases i <;> rfl

@[simp] lemma vec2_add (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> simp [vec2]

@[simp] lemma vec2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) := by
  ext i; fin_cases i <;> simp [vec2]

@[simp] lemma vec2_smul (c x y : ℝ) :
    c • vec2 x y = vec2 (c * x) (c * y) := by
  ext i; fin_cases i <;> simp [vec2]

lemma norm_vec2_sq (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, vec2]

lemma norm_vec2 (x y : ℝ) : ‖vec2 x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (vec2 x y)), norm_vec2_sq]

lemma dist_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (vec2 x₁ y₁) (vec2 x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [dist_eq_norm, vec2_sub, norm_vec2]

lemma norm_plane_sq (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← plane_eta p, norm_vec2_sq]; simp

lemma continuous_vec2 : Continuous (fun p : ℝ × ℝ => vec2 p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => vec2 p.1 p.2) =
      fun p => p.1 • vec2 1 0 + p.2 • vec2 0 1 := by
    ext p i; fin_cases i <;> simp [vec2]
  rw [heq]
  exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

/-- Polar point `(r cos θ, r sin θ)` in `Plane`. -/
noncomputable def polarPt (r θ : ℝ) : Plane := vec2 (r * Real.cos θ) (r * Real.sin θ)

lemma norm_polarPt (r θ : ℝ) : ‖polarPt r θ‖ = |r| := by
  rw [polarPt, norm_vec2]
  have h : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    have := Real.cos_sq_add_sin_sq θ; nlinarith
  rw [h, Real.sqrt_sq_eq_abs]

lemma norm_polarPt_of_nonneg {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polarPt r θ‖ = r := by
  rw [norm_polarPt, abs_of_nonneg hr]

/-- Measure-preserving measurable equivalence `Plane ≃ᵐ ℝ × ℝ`. -/
def planeToProd : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)

@[simp] lemma planeToProd_apply (p : Plane) : planeToProd p = (p 0, p 1) := rfl
@[simp] lemma planeToProd_symm_apply (q : ℝ × ℝ) : planeToProd.symm q = vec2 q.1 q.2 := by
  ext i; fin_cases i <;> rfl

lemma volume_preserving_planeToProd : MeasurePreserving planeToProd volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (ι := Fin 2))

lemma volume_preserving_planeToProd_symm : MeasurePreserving planeToProd.symm volume volume :=
  volume_preserving_planeToProd.symm

/-- Integral over `Plane` equals integral over `ℝ × ℝ` via `vec2`. -/
lemma integral_plane_eq_prod (f : Plane → ℝ) :
    ∫ x : Plane, f x = ∫ q : ℝ × ℝ, f (vec2 q.1 q.2) := by
  have := volume_preserving_planeToProd_symm.integral_comp' f
  simpa [planeToProd_symm_apply] using this.symm

/-- Set integral over `Plane` equals set integral over `ℝ × ℝ`. -/
lemma setIntegral_plane_eq_prod {s : Set Plane} (hs : MeasurableSet s) (f : Plane → ℝ) :
    ∫ x in s, f x = ∫ q in planeToProd '' s, f (vec2 q.1 q.2) := by
  have himg : MeasurableSet (planeToProd '' s) := planeToProd.measurableSet_image.mpr hs
  rw [← integral_indicator hs, ← integral_indicator himg, integral_plane_eq_prod]
  congr 1; ext q
  by_cases hq : q ∈ planeToProd '' s
  · have hmem : vec2 q.1 q.2 ∈ s := by
      rcases hq with ⟨x, hx, rfl⟩; simpa [plane_eta] using hx
    simp [hq, hmem]
  · have hmem : vec2 q.1 q.2 ∉ s := by
      intro h; exact hq ⟨vec2 q.1 q.2, h, by simp [planeToProd_apply]⟩
    simp [hq, hmem]

/-- Polar coordinate integration on `Plane` centered at `c`:
`∫ x : Plane, f x = ∫ p in Ioi 0 ×ˢ Ioo (-π) π, p.1 * f (c + polarPt p.1 p.2)`. -/
lemma integral_plane_polar (c : Plane) (f : Plane → ℝ) :
    ∫ x : Plane, f x =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, p.1 * f (c + polarPt p.1 p.2) := by
  have hshift : ∫ x : Plane, f x = ∫ x : Plane, f (c + x) :=
    (integral_add_left_eq_self f c).symm
  rw [hshift, integral_plane_eq_prod]
  have hpol := integral_comp_polarCoord_symm (fun q : ℝ × ℝ => f (c + vec2 q.1 q.2))
  rw [← hpol]
  rfl

/-- Exact Euclidean operator norm squared of `fderiv ℝ u x` on `Plane`:
`‖fderiv ℝ u x‖ ^ 2 = (fderiv ℝ u x (vec2 1 0)) ^ 2 + (fderiv ℝ u x (vec2 0 1)) ^ 2`. -/
lemma norm_fderiv_sq_eq (u : Plane → ℝ) (x : Plane) :
    ‖fderiv ℝ u x‖ ^ 2 =
      (fderiv ℝ u x (vec2 1 0)) ^ 2 + (fderiv ℝ u x (vec2 0 1)) ^ 2 := by
  set L := fderiv ℝ u x
  set a := L (vec2 1 0)
  set b := L (vec2 0 1)
  have hL : ∀ v : Plane, L v = a * v 0 + b * v 1 := by
    intro v
    have hv : v = v 0 • vec2 1 0 + v 1 • vec2 0 1 := by
      ext i; fin_cases i <;> simp [vec2]
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hle : ‖L‖ ^ 2 ≤ a ^ 2 + b ^ 2 := by
    have hnorm_le : ‖L‖ ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
      refine ContinuousLinearMap.opNorm_le_bound L (Real.sqrt_nonneg _) (fun v => ?_)
      rw [Real.norm_eq_abs, hL v]
      have hcs : (a * v 0 + b * v 1) ^ 2 ≤ (a ^ 2 + b ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
        nlinarith [sq_nonneg (a * v 1 - b * v 0)]
      have h1 : |a * v 0 + b * v 1| = Real.sqrt ((a * v 0 + b * v 1) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
      rw [h1]
      have hcs' : (a * v 0 + b * v 1) ^ 2 ≤ (a ^ 2 + b ^ 2) * ‖v‖ ^ 2 := by
        rw [norm_plane_sq]; exact hcs
      calc Real.sqrt ((a * v 0 + b * v 1) ^ 2)
          ≤ Real.sqrt ((a ^ 2 + b ^ 2) * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hcs'
        _ = Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (‖v‖ ^ 2) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (a ^ 2 + b ^ 2) * ‖v‖ := by rw [Real.sqrt_sq (norm_nonneg v)]
    calc ‖L‖ ^ 2 ≤ Real.sqrt (a ^ 2 + b ^ 2) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg L, Real.sqrt_nonneg (a ^ 2 + b ^ 2)]) hnorm_le
      _ = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hge : a ^ 2 + b ^ 2 ≤ ‖L‖ ^ 2 := by
    by_cases hab : a ^ 2 + b ^ 2 = 0
    · rw [hab]; exact sq_nonneg _
    · have hab_pos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
      have hbound := L.le_opNorm (vec2 a b)
      have haa : 0 ≤ a * a + b * b := by nlinarith [sq_nonneg a, sq_nonneg b]
      rw [hL (vec2 a b), vec2_zero, vec2_one, Real.norm_eq_abs,
          abs_of_nonneg haa, norm_vec2] at hbound
      have hsq : (a ^ 2 + b ^ 2) ^ 2 ≤ (‖L‖ * Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by
        have h' : a ^ 2 + b ^ 2 ≤ ‖L‖ * Real.sqrt (a ^ 2 + b ^ 2) := by linarith
        exact sq_le_sq' (by linarith [hab_pos]) h'
      rw [mul_pow, Real.sq_sqrt hab_pos.le] at hsq
      nlinarith
  exact le_antisymm hle hge

/-- Partial derivatives of `u : Plane → ℝ` in Cartesian and polar coordinates. -/
lemma hasDerivAt_coord_x {u : Plane → ℝ} {x y : ℝ} (hu : DifferentiableAt ℝ u (vec2 x y)) :
    HasDerivAt (fun t => u (vec2 t y)) (fderiv ℝ u (vec2 x y) (vec2 1 0)) x := by
  have hline : HasDerivAt (fun t : ℝ => vec2 t y) (vec2 1 0) x := by
    have heq : (fun t : ℝ => vec2 t y) = fun t => t • vec2 1 0 + vec2 0 y := by
      ext t i; fin_cases i <;> simp [vec2]
    rw [heq]
    simpa using ((hasDerivAt_id x).smul_const (vec2 1 0)).add_const (vec2 0 y)
  exact hu.hasFDerivAt.comp_hasDerivAt x hline

lemma hasDerivAt_coord_y {u : Plane → ℝ} {x y : ℝ} (hu : DifferentiableAt ℝ u (vec2 x y)) :
    HasDerivAt (fun t => u (vec2 x t)) (fderiv ℝ u (vec2 x y) (vec2 0 1)) y := by
  have hline : HasDerivAt (fun t : ℝ => vec2 x t) (vec2 0 1) y := by
    have heq : (fun t : ℝ => vec2 x t) = fun t => t • vec2 0 1 + vec2 x 0 := by
      ext t i; fin_cases i <;> simp [vec2]
    rw [heq]
    simpa using ((hasDerivAt_id y).smul_const (vec2 0 1)).add_const (vec2 x 0)
  exact hu.hasFDerivAt.comp_hasDerivAt y hline

lemma hasDerivAt_polar_r {u : Plane → ℝ} {c : Plane} {r θ : ℝ}
    (hu : DifferentiableAt ℝ u (c + polarPt r θ)) :
    HasDerivAt (fun ρ => u (c + polarPt ρ θ))
      (fderiv ℝ u (c + polarPt r θ) (polarPt 1 θ)) r := by
  have hline : HasDerivAt (fun ρ : ℝ => c + polarPt ρ θ) (polarPt 1 θ) r := by
    have heq : (fun ρ : ℝ => c + polarPt ρ θ) = fun ρ => c + ρ • polarPt 1 θ := by
      ext ρ i; fin_cases i <;> simp [polarPt, vec2]
    rw [heq]
    exact (((hasDerivAt_id r).smul_const (polarPt 1 θ)).const_add c).congr_deriv (one_smul ℝ _)
  exact hu.hasFDerivAt.comp_hasDerivAt r hline

lemma hasDerivAt_polar_theta {u : Plane → ℝ} {c : Plane} {r θ : ℝ}
    (hu : DifferentiableAt ℝ u (c + polarPt r θ)) :
    HasDerivAt (fun φ => u (c + polarPt r φ))
      (fderiv ℝ u (c + polarPt r θ) (vec2 (-r * Real.sin θ) (r * Real.cos θ))) θ := by
  have hline : HasDerivAt (fun φ : ℝ => c + polarPt r φ)
      (vec2 (-r * Real.sin θ) (r * Real.cos θ)) θ := by
    have heq : (fun φ : ℝ => c + polarPt r φ) =
        fun φ => c + ((r * Real.cos φ) • vec2 1 0 + (r * Real.sin φ) • vec2 0 1) := by
      ext φ i; fin_cases i <;> simp [polarPt, vec2]
    rw [heq]
    have h1 := ((Real.hasDerivAt_cos θ).const_mul r).smul_const (vec2 1 0)
    have h2 := ((Real.hasDerivAt_sin θ).const_mul r).smul_const (vec2 0 1)
    exact ((h1.add h2).const_add c).congr_deriv (by ext i; fin_cases i <;> simp [vec2])
  exact hu.hasFDerivAt.comp_hasDerivAt θ hline

/-- Exact gradient norm squared in polar coordinates:
`‖fderiv ℝ u (c + polarPt r θ)‖ ^ 2 = (∂_r u)^2 + (∂_θ u)^2 / r^2` for `r ≠ 0`. -/
lemma norm_fderiv_sq_polar {u : Plane → ℝ} {c : Plane} {r θ : ℝ} (hr : r ≠ 0)
    (hu : DifferentiableAt ℝ u (c + polarPt r θ)) :
    ‖fderiv ℝ u (c + polarPt r θ)‖ ^ 2 =
      (deriv (fun ρ => u (c + polarPt ρ θ)) r) ^ 2 +
        (deriv (fun φ => u (c + polarPt r φ)) θ) ^ 2 / r ^ 2 := by
  rw [(hasDerivAt_polar_r hu).deriv, (hasDerivAt_polar_theta hu).deriv, norm_fderiv_sq_eq]
  set L := fderiv ℝ u (c + polarPt r θ)
  have hL : ∀ x y : ℝ, L (vec2 x y) = x * L (vec2 1 0) + y * L (vec2 0 1) := by
    intro x y
    have h : vec2 x y = x • vec2 1 0 + y • vec2 0 1 := by
      ext i; fin_cases i <;> simp [vec2]
    rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 : L (polarPt 1 θ) = Real.cos θ * L (vec2 1 0) + Real.sin θ * L (vec2 0 1) := by
    simpa [polarPt] using hL (Real.cos θ) (Real.sin θ)
  have h2 : L (vec2 (-r * Real.sin θ) (r * Real.cos θ)) =
      -r * Real.sin θ * L (vec2 1 0) + r * Real.cos θ * L (vec2 0 1) :=
    hL (-r * Real.sin θ) (r * Real.cos θ)
  rw [h1, h2]
  have hcs := Real.cos_sq_add_sin_sq θ
  field_simp [hr]
  nlinarith [hcs]

/-! ### 1D Hausdorff measure on Lipschitz curves, segments, and circular arcs -/

/-- Upper bound on `μH[1]` restricted to the image of a Lipschitz curve on `[a, b]`:
`μH[1].restrict (γ '' Icc a b) ≤ K • Measure.map γ (volume.restrict (Icc a b))`. -/
lemma hausdorffMeasure_restrict_image_le {a b : ℝ} {K : ℝ≥0} {γ : ℝ → Plane}
    (hLip : LipschitzOnWith K γ (Icc a b)) (hmeas : Measurable γ) :
    (μH[1] : Measure Plane).restrict (γ '' Icc a b) ≤
      (K : ℝ≥0∞) • Measure.map γ (volume.restrict (Icc a b)) := by
  have hcomp_img : IsCompact (γ '' Icc a b) := isCompact_Icc.image_of_continuousOn hLip.continuousOn
  intro A
  rw [Measure.restrict_apply' hcomp_img.measurableSet, Measure.smul_apply, smul_eq_mul]
  by_cases hAm : MeasurableSet A
  · rw [Measure.map_apply hmeas hAm, Measure.restrict_apply (hmeas hAm)]
    have hsub : A ∩ γ '' Icc a b = γ '' (γ ⁻¹' A ∩ Icc a b) := by
      ext x; constructor
      · rintro ⟨hxA, t, ht, rfl⟩; exact ⟨t, ⟨hxA, ht⟩, rfl⟩
      · rintro ⟨t, ⟨htA, htI⟩, rfl⟩; exact ⟨htA, t, htI, rfl⟩
    rw [hsub]
    have hLip' : LipschitzOnWith K γ (γ ⁻¹' A ∩ Icc a b) :=
      hLip.mono Set.inter_subset_right
    have h := hLip'.hausdorffMeasure_image_le (d := 1) zero_le_one
    rw [ENNReal.rpow_one, hausdorffMeasure_real] at h
    exact h
  · have h1 := measure_mono (μ := (μH[1] : Measure Plane)) (Set.inter_subset_inter_left (γ '' Icc a b) (subset_toMeasurable (Measure.map γ (volume.restrict (Icc a b))) A))
    have h2 : (Measure.map γ (volume.restrict (Icc a b))) (toMeasurable (Measure.map γ (volume.restrict (Icc a b))) A) =
        (Measure.map γ (volume.restrict (Icc a b))) A :=
      measure_toMeasurable A
    rw [← h2]
    have hm : MeasurableSet (toMeasurable (Measure.map γ (volume.restrict (Icc a b))) A) :=
      measurableSet_toMeasurable _ _
    rw [Measure.map_apply hmeas hm, Measure.restrict_apply (hmeas hm)]
    have hsub : toMeasurable (Measure.map γ (volume.restrict (Icc a b))) A ∩ γ '' Icc a b =
        γ '' (γ ⁻¹' toMeasurable (Measure.map γ (volume.restrict (Icc a b))) A ∩ Icc a b) := by
      ext x; constructor
      · rintro ⟨hxA, t, ht, rfl⟩; exact ⟨t, ⟨hxA, ht⟩, rfl⟩
      · rintro ⟨t, ⟨htA, htI⟩, rfl⟩; exact ⟨htA, t, htI, rfl⟩
    refine h1.trans ?_
    rw [hsub]
    have hLip' : LipschitzOnWith K γ
        (γ ⁻¹' toMeasurable (Measure.map γ (volume.restrict (Icc a b))) A ∩ Icc a b) :=
      hLip.mono Set.inter_subset_right
    have h := hLip'.hausdorffMeasure_image_le (d := 1) zero_le_one
    rw [ENNReal.rpow_one, hausdorffMeasure_real] at h
    exact h

/-- Upper bound for the Bochner integral of a nonnegative continuous function over a Lipschitz curve:
`∫ x in γ '' Icc a b, g x ∂μH[1] ≤ K * ∫ t in a..b, g (γ t)`. -/
lemma setIntegral_hausdorff_le_lipschitz {a b : ℝ} (hab : a ≤ b) {K : ℝ≥0} {γ : ℝ → Plane}
    (hLip : LipschitzOnWith K γ (Icc a b)) (hmeas : Measurable γ)
    {g : Plane → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x) :
    ∫ x in γ '' Icc a b, g x ∂μH[1] ≤ (K : ℝ) * ∫ t in a..b, g (γ t) := by
  have hle := hausdorffMeasure_restrict_image_le hLip hmeas
  have hcomp_img : IsCompact (γ '' Icc a b) := isCompact_Icc.image_of_continuousOn hLip.continuousOn
  have hfin_map : (Measure.map γ (volume.restrict (Icc a b))) univ < ⊤ := by
    rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ,
        univ_inter, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hfin_H : (μH[1] : Measure Plane) (γ '' Icc a b) < ⊤ := by
    have := hle univ
    simp only [Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.smul_apply, smul_eq_mul] at this
    exact lt_of_le_of_lt this (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin_map)
  have hgi_H : IntegrableOn g (γ '' Icc a b) μH[1] := by
    have : IsFiniteMeasure ((μH[1] : Measure Plane).restrict (γ '' Icc a b)) :=
      ⟨by simp [hfin_H]⟩
    obtain ⟨C, hC⟩ := hcomp_img.exists_bound_of_continuousOn hg_cont.continuousOn
    refine Integrable.mono' (integrable_const C) hg_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hcomp_img.measurableSet] with x hx
    exact hC x hx
  have hgi_R : IntegrableOn (fun t => g (γ t)) (Icc a b) volume :=
    (hg_cont.comp_continuousOn hLip.continuousOn).integrableOn_Icc
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn) hgi_H.aestronglyMeasurable]
  have hRHS : ∫ t in a..b, g (γ t) = (∫⁻ t in Icc a b, ENNReal.ofReal (g (γ t))).toReal := by
    rw [intervalIntegral.integral_of_le hab,
        ← integral_Icc_eq_integral_Ioc,
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t => hg_nn (γ t))
          hgi_R.aestronglyMeasurable]
  rw [hRHS]
  have hlint : ∫⁻ x in γ '' Icc a b, ENNReal.ofReal (g x) ∂μH[1] ≤
      (K : ℝ≥0∞) * ∫⁻ t in Icc a b, ENNReal.ofReal (g (γ t)) := by
    calc ∫⁻ x in γ '' Icc a b, ENNReal.ofReal (g x) ∂μH[1]
        ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂((K : ℝ≥0∞) • Measure.map γ (volume.restrict (Icc a b))) :=
          lintegral_mono' hle le_rfl
      _ = (K : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (g x) ∂(Measure.map γ (volume.restrict (Icc a b))) := by
          rw [lintegral_smul_measure, smul_eq_mul]
      _ = (K : ℝ≥0∞) * ∫⁻ t in Icc a b, ENNReal.ofReal (g (γ t)) := by
          have hm : Measurable (fun x => ENNReal.ofReal (g x)) := ENNReal.continuous_ofReal.measurable.comp hg_cont.measurable
          rw [lintegral_map hm hmeas]
  have hlint_fin : ∫⁻ t in Icc a b, ENNReal.ofReal (g (γ t)) ≠ ⊤ := by
    have := hgi_R.2
    refine ne_top_of_le_ne_top this.ne ?_
    refine lintegral_mono fun t => ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (hg_nn (γ t))]
  have hmul_toReal : ((K : ℝ≥0∞) * ∫⁻ t in Icc a b, ENNReal.ofReal (g (γ t))).toReal =
      (K : ℝ) * (∫⁻ t in Icc a b, ENNReal.ofReal (g (γ t))).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
  rw [← hmul_toReal]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hlint_fin) hlint

/-- Exact 1D Hausdorff measure and integral on a horizontal segment `[a, b] × {y₀}`: -/
lemma isometry_horiz (y₀ : ℝ) : Isometry (fun t : ℝ => vec2 t y₀) := by
  intro s t
  rw [edist_dist, edist_dist, dist_vec2, Real.dist_eq]
  simp [Real.sqrt_sq_eq_abs]

lemma isometry_vert (x₀ : ℝ) : Isometry (fun t : ℝ => vec2 x₀ t) := by
  intro s t
  rw [edist_dist, edist_dist, dist_vec2, Real.dist_eq]
  simp [Real.sqrt_sq_eq_abs]

lemma hausdorffMeasure_horiz_segment {a b : ℝ} (_hab : a ≤ b) (y₀ : ℝ) :
    (μH[1] : Measure Plane) ((fun t => vec2 t y₀) '' Icc a b) = ENNReal.ofReal (b - a) := by
  rw [(isometry_horiz y₀).hausdorffMeasure_image (Or.inl zero_le_one),
      hausdorffMeasure_real, Real.volume_Icc]

lemma hausdorffMeasure_vert_segment {a b : ℝ} (_hab : a ≤ b) (x₀ : ℝ) :
    (μH[1] : Measure Plane) ((fun t => vec2 x₀ t) '' Icc a b) = ENNReal.ofReal (b - a) := by
  rw [(isometry_vert x₀).hausdorffMeasure_image (Or.inl zero_le_one),
      hausdorffMeasure_real, Real.volume_Icc]

lemma setIntegral_hausdorff_horiz {a b : ℝ} (hab : a ≤ b) (y₀ : ℝ)
    {g : Plane → ℝ} (hg : Continuous g) :
    ∫ x in (fun t => vec2 t y₀) '' Icc a b, g x ∂μH[1] = ∫ t in a..b, g (vec2 t y₀) := by
  have hiso := isometry_horiz y₀
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  have hmap : Measure.map (fun t => vec2 t y₀) (volume.restrict (Icc a b)) =
      (μH[1] : Measure Plane).restrict ((fun t => vec2 t y₀) '' Icc a b) := by
    ext s hs
    rw [Measure.map_apply hiso.continuous.measurable hs, Measure.restrict_apply (hiso.continuous.measurable hs),
        Measure.restrict_apply hs]
    have hsub : s ∩ (fun t => vec2 t y₀) '' Icc a b = (fun t => vec2 t y₀) '' ((fun t => vec2 t y₀) ⁻¹' s ∩ Icc a b) := by
      ext x; constructor
      · rintro ⟨hxs, t, ht, rfl⟩; exact ⟨t, ⟨hxs, ht⟩, rfl⟩
      · rintro ⟨t, ⟨hts, htI⟩, rfl⟩; exact ⟨hts, t, htI, rfl⟩
    rw [hsub, hiso.hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real]
  rw [← hmap, integral_map hiso.continuous.measurable.aemeasurable hg.aestronglyMeasurable]

lemma setIntegral_hausdorff_vert {a b : ℝ} (hab : a ≤ b) (x₀ : ℝ)
    {g : Plane → ℝ} (hg : Continuous g) :
    ∫ x in (fun t => vec2 x₀ t) '' Icc a b, g x ∂μH[1] = ∫ t in a..b, g (vec2 x₀ t) := by
  have hiso := isometry_vert x₀
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  have hmap : Measure.map (fun t => vec2 x₀ t) (volume.restrict (Icc a b)) =
      (μH[1] : Measure Plane).restrict ((fun t => vec2 x₀ t) '' Icc a b) := by
    ext s hs
    rw [Measure.map_apply hiso.continuous.measurable hs, Measure.restrict_apply (hiso.continuous.measurable hs),
        Measure.restrict_apply hs]
    have hsub : s ∩ (fun t => vec2 x₀ t) '' Icc a b = (fun t => vec2 x₀ t) '' ((fun t => vec2 x₀ t) ⁻¹' s ∩ Icc a b) := by
      ext x; constructor
      · rintro ⟨hxs, t, ht, rfl⟩; exact ⟨t, ⟨hxs, ht⟩, rfl⟩
      · rintro ⟨t, ⟨hts, htI⟩, rfl⟩; exact ⟨hts, t, htI, rfl⟩
    rw [hsub, hiso.hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real]
  rw [← hmap, integral_map hiso.continuous.measurable.aemeasurable hg.aestronglyMeasurable]

/-- Chord length formula for circular arc `γ(θ) = c + polarPt R θ`:
`dist (γ θ₁) (γ θ₂) = 2 * R * |sin ((θ₁ - θ₂) / 2)|`. -/
lemma dist_circle_arc {c : Plane} {R : ℝ} (hR : 0 ≤ R) (θ₁ θ₂ : ℝ) :
    dist (c + polarPt R θ₁) (c + polarPt R θ₂) = 2 * R * |Real.sin ((θ₁ - θ₂) / 2)| := by
  rw [dist_add_left, dist_eq_norm, polarPt, polarPt, vec2_sub, norm_vec2]
  have hid : (R * Real.cos θ₁ - R * Real.cos θ₂) ^ 2 + (R * Real.sin θ₁ - R * Real.sin θ₂) ^ 2 =
      (2 * R * Real.sin ((θ₁ - θ₂) / 2)) ^ 2 := by
    have hc1 := Real.cos_sq_add_sin_sq θ₁
    have hc2 := Real.cos_sq_add_sin_sq θ₂
    have hsub := Real.cos_sub θ₁ θ₂
    have hhalf : Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      have := Real.cos_two_mul ((θ₁ - θ₂) / 2)
      have h2 : 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ := by ring
      rw [h2] at this
      have hcs := Real.cos_sq_add_sin_sq ((θ₁ - θ₂) / 2)
      linarith
    linear_combination R ^ 2 * hc1 + R ^ 2 * hc2 + 2 * R ^ 2 * hsub - 2 * R ^ 2 * hhalf
  rw [hid, Real.sqrt_sq_eq_abs, abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hR]

/-- `γ(θ) = c + polarPt R θ` is `R`-Lipschitz on `ℝ`. -/
lemma lipschitzWith_circle_arc (c : Plane) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith ⟨R, hR⟩ (fun θ => c + polarPt R θ) := by
  refine LipschitzWith.of_dist_le_mul (fun θ₁ θ₂ => ?_)
  rw [dist_circle_arc hR, Real.dist_eq]
  have hsin : |Real.sin ((θ₁ - θ₂) / 2)| ≤ |(θ₁ - θ₂) / 2| := Real.abs_sin_le_abs
  have habs : |(θ₁ - θ₂) / 2| = |θ₁ - θ₂| / 2 := by rw [abs_div, abs_of_pos (zero_lt_two (α := ℝ))]
  rw [habs] at hsin
  change 2 * R * |Real.sin ((θ₁ - θ₂) / 2)| ≤ R * |θ₁ - θ₂|
  nlinarith

/-- Concavity lower bound for `sin` on `[0, δ]`: for `0 ≤ t ≤ δ ≤ π/2`,
`sin t ≥ (sin δ / δ) * t` (if `0 < δ`). -/
lemma sin_ge_secant {t δ : ℝ} (ht0 : 0 ≤ t) (htδ : t ≤ δ) (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi / 2) :
    (Real.sin δ / δ) * t ≤ Real.sin t := by
  by_cases ht_eq : t = 0
  · subst ht_eq; simp
  have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
  -- Show x ↦ sin x / x is antitone on (0, π/2]: derivative is (x cos x - sin x) / x^2 ≤ 0
  have hnum : ∀ x ∈ Icc (0 : ℝ) (Real.pi / 2), x * Real.cos x - Real.sin x ≤ 0 := by
    have hanti : AntitoneOn (fun x => x * Real.cos x - Real.sin x) (Icc 0 (Real.pi / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
      · exact ((continuous_id.mul Real.continuous_cos).sub Real.continuous_sin).continuousOn
      · exact fun x _ => (((hasDerivAt_id x).mul (Real.hasDerivAt_cos x)).sub
          (Real.hasDerivAt_sin x)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hd : HasDerivAt (fun y => y * Real.cos y - Real.sin y) (-x * Real.sin x) x :=
          (((hasDerivAt_id x).mul (Real.hasDerivAt_cos x)).sub (Real.hasDerivAt_sin x)).congr_deriv (by
            simp only [id_eq]; ring)
        rw [hd.deriv]
        have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, Real.pi_pos])
        nlinarith [hx.1]
    intro x hx
    have h0 := hanti (left_mem_Icc.mpr (by linarith [Real.pi_pos])) hx hx.1
    simpa using h0
  have hanti_q : AntitoneOn (fun x => Real.sin x / x) (Ioc 0 (Real.pi / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _) ?_ ?_ ?_
    · exact Real.continuous_sin.continuousOn.div continuousOn_id (fun x hx => hx.1.ne')
    · intro x hx
      rw [interior_Ioc] at hx
      exact ((Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx.1.ne').differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have hd : HasDerivAt (fun y => Real.sin y / y) ((x * Real.cos x - Real.sin x) / x ^ 2) x :=
        ((Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx.1.ne').congr_deriv (by simp only [id_eq]; ring)
      rw [hd.deriv]
      exact div_nonpos_of_nonpos_of_nonneg (hnum x ⟨hx.1.le, hx.2.le⟩) (sq_nonneg x)
  have hq := hanti_q ⟨htpos, htδ.trans hδpi⟩ ⟨hδ0, hδpi⟩ htδ
  have := mul_le_mul_of_nonneg_right hq htpos.le
  rwa [div_mul_cancel₀ _ htpos.ne'] at this

/-- Exact 1D Hausdorff measure of a circular arc `γ '' Icc a b` for `R > 0`, `a ≤ b`, `b - a ≤ 2π`. -/
lemma hausdorffMeasure_circle_arc_eq (c : Plane) {R a b : ℝ} (hR : 0 < R) (hab : a ≤ b)
    (hle : b - a ≤ 2 * Real.pi) :
    (μH[1] : Measure Plane) ((fun θ => c + polarPt R θ) '' Icc a b) =
      ENNReal.ofReal (R * (b - a)) := by
  set γ : ℝ → Plane := fun θ => c + polarPt R θ
  -- Upper bound from R-Lipschitz
  have hupper : (μH[1] : Measure Plane) (γ '' Icc a b) ≤ ENNReal.ofReal (R * (b - a)) := by
    have h := (lipschitzWith_circle_arc c hR.le).hausdorffMeasure_image_le (d := 1) zero_le_one (Icc a b)
    rw [ENNReal.rpow_one, hausdorffMeasure_real, Real.volume_Icc] at h
    rw [ENNReal.ofReal_mul hR.le, ENNReal.ofReal_eq_coe_nnreal hR.le]
    exact h
  -- Lower bound: split [a, b] into N equal pieces of width δ = (b - a) / N (N ≥ 3 so δ/2 < π/2)
  have hlower : ENNReal.ofReal (R * (b - a)) ≤ (μH[1] : Measure Plane) (γ '' Icc a b) := by
    by_cases heq : a = b
    · subst heq; simp
    have hab_lt : a < b := lt_of_le_of_ne hab heq
    have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
    -- For every N ≥ 4, show (sin(δ/2)/(δ/2)) * R * (b - a) ≤ μH[1](γ '' Icc a b)
    have hN : ∀ N : ℕ, 4 ≤ N →
        ENNReal.ofReal ((Real.sin ((b - a) / (2 * N)) / ((b - a) / (2 * N))) * (R * (b - a))) ≤
          (μH[1] : Measure Plane) (γ '' Icc a b) := by
      intro N hN4
      have hNpos : (0 : ℝ) < N := by positivity
      set δ := (b - a) / N
      have hδpos : 0 < δ := div_pos hba_pos hNpos
      have hδ2_pos : 0 < δ / 2 := half_pos hδpos
      have hδ2_le : δ / 2 ≤ Real.pi / 2 := by
        dsimp only [δ]
        have h4 : (4 : ℝ) ≤ N := by exact_mod_cast hN4
        have h1 : (b - a) / N ≤ (2 * Real.pi) / 4 := by
          calc (b - a) / N ≤ (2 * Real.pi) / N := div_le_div_of_nonneg_right hle hNpos.le
            _ ≤ (2 * Real.pi) / 4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) h4
        linarith
      set α := Real.sin (δ / 2) / (δ / 2)
      have hα_pos : 0 < α :=
        div_pos (Real.sin_pos_of_pos_of_lt_pi hδ2_pos (by linarith [Real.pi_pos])) hδ2_pos
      -- On each subinterval I_k = Ioo (a + k*δ) (a + (k+1)*δ), γ is (R*α)-expanding!
      let I : Fin N → Set ℝ := fun k => Ioo (a + (k : ℝ) * δ) (a + ((k : ℝ) + 1) * δ)
      have hdisj : Pairwise (Function.onFun Disjoint fun k : Fin N => γ '' I k) := by
        intro i j hij
        change Disjoint (γ '' I i) (γ '' I j)
        rw [Set.disjoint_iff]
        rintro x ⟨⟨θ₁, hθ₁, rfl⟩, ⟨θ₂, hθ₂, heqγ⟩⟩
        have hdist0 : dist (γ θ₁) (γ θ₂) = 0 := by rw [heqγ, dist_self]
        rw [dist_circle_arc hR.le] at hdist0
        have hsin0 : Real.sin ((θ₁ - θ₂) / 2) = 0 := by
          have : 2 * R ≠ 0 := by linarith
          rcases mul_eq_zero.mp hdist0 with h | h
          · exact absurd h this
          · exact abs_eq_zero.mp h
        -- Both θ₁, θ₂ ∈ Ioo a b, so |θ₁ - θ₂| < b - a ≤ 2π, hence |(θ₁ - θ₂)/2| < π
        have hθ₁_mem : θ₁ ∈ Ioo a b := by
          refine ⟨?_, ?_⟩
          · have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
            nlinarith [hθ₁.1]
          · have hi1 : ((i : ℝ) + 1) ≤ N := by exact_mod_cast Nat.succ_le_of_lt i.2
            have : a + ((i : ℝ) + 1) * δ ≤ a + (N : ℝ) * δ := by nlinarith
            have hNδ : (N : ℝ) * δ = b - a := mul_div_cancel₀ (b - a) hNpos.ne'
            linarith [hθ₁.2]
        have hθ₂_mem : θ₂ ∈ Ioo a b := by
          refine ⟨?_, ?_⟩
          · have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
            nlinarith [hθ₂.1]
          · have hj1 : ((j : ℝ) + 1) ≤ N := by exact_mod_cast Nat.succ_le_of_lt j.2
            have : a + ((j : ℝ) + 1) * δ ≤ a + (N : ℝ) * δ := by nlinarith
            have hNδ : (N : ℝ) * δ = b - a := mul_div_cancel₀ (b - a) hNpos.ne'
            linarith [hθ₂.2]
        have habs_lt : |(θ₁ - θ₂) / 2| < Real.pi := by
          rw [abs_div, abs_of_pos (zero_lt_two (α := ℝ)), div_lt_iff₀ (zero_lt_two (α := ℝ)), abs_lt]
          constructor <;> linarith [hθ₁_mem.1, hθ₁_mem.2, hθ₂_mem.1, hθ₂_mem.2]
        have hθeq : θ₁ = θ₂ := by
          by_contra hne
          have hne' : (θ₁ - θ₂) / 2 ≠ 0 := by intro h; apply hne; linarith
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · have hpos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt) (by
              rw [abs_lt] at habs_lt; linarith)
            rw [Real.sin_neg] at hpos; linarith
          · have hpos := Real.sin_pos_of_pos_of_lt_pi hgt (by
              rw [abs_lt] at habs_lt; linarith)
            linarith
        subst hθeq
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · have : ((i : ℝ) + 1) ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
          nlinarith [hθ₁.2, hθ₂.1]
        · have : ((j : ℝ) + 1) ≤ i := by exact_mod_cast Nat.succ_le_of_lt hgt
          nlinarith [hθ₂.2, hθ₁.1]
      have hmeas_piece : ∀ k : Fin N, MeasurableSet (γ '' I k) := fun k => by
        -- Image of F_σ (countable union of closed intervals) under continuous γ is F_σ hence measurable
        have hI : I k = ⋃ n : ℕ, Icc (a + (k : ℝ) * δ + δ / (n + 3 : ℝ)) (a + ((k : ℝ) + 1) * δ - δ / (n + 3 : ℝ)) := by
          ext t; simp only [I, mem_Ioo, mem_iUnion, mem_Icc]
          constructor
          · rintro ⟨h1, h2⟩
            obtain ⟨n, hn⟩ := exists_nat_gt (δ / min (t - (a + (k : ℝ) * δ)) ((a + ((k : ℝ) + 1) * δ) - t))
            refine ⟨n, ?_, ?_⟩
            · have hm : 0 < min (t - (a + (k : ℝ) * δ)) ((a + ((k : ℝ) + 1) * δ) - t) :=
                lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
              have hn' : δ / min (t - (a + (k : ℝ) * δ)) ((a + ((k : ℝ) + 1) * δ) - t) < (n + 3 : ℝ) := by linarith
              rw [div_lt_iff₀ hm] at hn'
              have hdiv : δ / (n + 3 : ℝ) < min (t - (a + (k : ℝ) * δ)) ((a + ((k : ℝ) + 1) * δ) - t) := by
                rw [div_lt_iff₀ (by positivity)]; linarith
              linarith [min_le_left (t - (a + (k : ℝ) * δ)) ((a + ((k : ℝ) + 1) * δ) - t)]
            · have hm : 0 < min (t - (a + (k : ℝ) * δ)) ((a + ((k : ℝ) + 1) * δ) - t) :=
                lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
              have hn' : δ / min (t - (a + (k : ℝ) * δ)) ((a + ((k : ℝ) + 1) * δ) - t) < (n + 3 : ℝ) := by linarith
              rw [div_lt_iff₀ hm] at hn'
              have hdiv : δ / (n + 3 : ℝ) < min (t - (a + (k : ℝ) * δ)) ((a + ((k : ℝ) + 1) * δ) - t) := by
                rw [div_lt_iff₀ (by positivity)]; linarith
              linarith [min_le_right (t - (a + (k : ℝ) * δ)) ((a + ((k : ℝ) + 1) * δ) - t)]
          · rintro ⟨n, h1, h2⟩
            have hpos : 0 < δ / (n + 3 : ℝ) := div_pos hδpos (by positivity)
            exact ⟨by linarith, by linarith⟩
        rw [hI, Set.image_iUnion]
        exact MeasurableSet.iUnion (fun n =>
          (isCompact_Icc.image (lipschitzWith_circle_arc c hR.le).continuous).measurableSet)
      have hsub_u : (⋃ k : Fin N, γ '' I k) ⊆ γ '' Icc a b := by
        refine Set.iUnion_subset (fun k => Set.image_mono (fun t ht => ?_))
        have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        have hk1 : ((k : ℝ) + 1) ≤ N := by exact_mod_cast Nat.succ_le_of_lt k.2
        have hNδ : (N : ℝ) * δ = b - a := mul_div_cancel₀ (b - a) hNpos.ne'
        exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      have hpiece_ge : ∀ k : Fin N,
          ENNReal.ofReal (R * α * δ) ≤ (μH[1] : Measure Plane) (γ '' I k) := by
        intro k
        -- Antilipschitz of γ restricted to subtype I k with constant K = (R * α)⁻¹
        have hAnti : AntilipschitzWith ⟨(R * α)⁻¹, inv_nonneg.mpr (mul_pos hR hα_pos).le⟩
            (fun x : I k => γ x.val) := by
          refine AntilipschitzWith.of_le_mul_dist (fun x y => ?_)
          change dist x.val y.val ≤ (R * α)⁻¹ * dist (γ x.val) (γ y.val)
          rw [dist_circle_arc hR.le, Real.dist_eq]
          have hxy : |x.val - y.val| / 2 ≤ δ / 2 := by
            rw [div_le_div_iff_of_pos_right zero_lt_two, abs_le]
            constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
          have hsin := sin_ge_secant (div_nonneg (abs_nonneg _) zero_le_two) hxy hδ2_pos hδ2_le
          have habs_sin : |Real.sin ((x.val - y.val) / 2)| = Real.sin (|x.val - y.val| / 2) := by
            have hnn : 0 ≤ Real.sin (|x.val - y.val| / 2) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (abs_nonneg _) zero_le_two)
                (hxy.trans (hδ2_le.trans (by linarith [Real.pi_pos])))
            rcases le_total 0 (x.val - y.val) with hge | hle'
            · rw [abs_of_nonneg hge, abs_of_nonneg (by rwa [abs_of_nonneg hge] at hnn)]
            · rw [abs_of_nonpos hle', show (x.val - y.val) / 2 = -(-(x.val - y.val) / 2) by ring,
                  Real.sin_neg, abs_neg, abs_of_nonneg (by rwa [abs_of_nonpos hle'] at hnn)]
          rw [habs_sin]
          have hRα_pos : 0 < R * α := mul_pos hR hα_pos
          have h1 : R * α * |x.val - y.val| ≤ 2 * R * Real.sin (|x.val - y.val| / 2) := by
            have : α * (|x.val - y.val| / 2) ≤ Real.sin (|x.val - y.val| / 2) := hsin
            nlinarith
          have h2 : |x.val - y.val| ≤ (R * α)⁻¹ * (2 * R * Real.sin (|x.val - y.val| / 2)) := by
            rw [inv_mul_eq_div, le_div_iff₀ hRα_pos]; linarith
          exact h2
        have hsub_iso : Isometry (Subtype.val : I k → ℝ) := isometry_subtype_coe
        have h1 := hAnti.le_hausdorffMeasure_image (d := 1) zero_le_one (univ : Set (I k))
        rw [ENNReal.rpow_one] at h1
        have h2 : (μH[1] : Measure (I k)) univ = ENNReal.ofReal δ := by
          have := hsub_iso.hausdorffMeasure_image (Or.inl zero_le_one) (univ : Set (I k))
          rw [Subtype.coe_image_univ, hausdorffMeasure_real, Real.volume_Ioo] at this
          rw [← this]
          congr 1; ring
        have h3 : (fun x : I k => γ x.val) '' univ = γ '' I k := by
          ext y; simp
        rw [h2, h3] at h1
        have hcoe : (↑(NNReal.mk (R * α)⁻¹ (inv_nonneg.mpr (mul_pos hR hα_pos).le)) : ℝ≥0∞) =
            ENNReal.ofReal (R * α)⁻¹ := (ENNReal.ofReal_eq_coe_nnreal _).symm
        change ENNReal.ofReal δ ≤
          (↑(NNReal.mk (R * α)⁻¹ (inv_nonneg.mpr (mul_pos hR hα_pos).le)) : ℝ≥0∞) *
            (μH[1] : Measure Plane) (γ '' I k) at h1
        rw [hcoe] at h1
        have hmul : ENNReal.ofReal (R * α) * ENNReal.ofReal δ ≤
            ENNReal.ofReal (R * α) * (ENNReal.ofReal (R * α)⁻¹ * (μH[1] : Measure Plane) (γ '' I k)) := by
          gcongr
        rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_pos hR hα_pos).le,
            ← ENNReal.ofReal_mul (mul_pos hR hα_pos).le,
            mul_inv_cancel₀ (mul_pos hR hα_pos).ne', ENNReal.ofReal_one, one_mul] at hmul
        exact hmul
      calc ENNReal.ofReal ((Real.sin ((b - a) / (2 * N)) / ((b - a) / (2 * N))) * (R * (b - a)))
          = ENNReal.ofReal ((N : ℝ) * (R * α * δ)) := by
            congr 1
            have hδ2 : (b - a) / (2 * N) = δ / 2 := by dsimp only [δ]; ring
            have hNδ : (N : ℝ) * δ = b - a := mul_div_cancel₀ (b - a) hNpos.ne'
            dsimp only [α]; rw [hδ2, ← hNδ]; ring
        _ = ∑ _k : Fin N, ENNReal.ofReal (R * α * δ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
        _ ≤ ∑ k : Fin N, (μH[1] : Measure Plane) (γ '' I k) :=
            Finset.sum_le_sum (fun k _ => hpiece_ge k)
        _ = (μH[1] : Measure Plane) (⋃ k : Fin N, γ '' I k) := by
            symm; rw [measure_iUnion hdisj hmeas_piece, tsum_fintype]
        _ ≤ (μH[1] : Measure Plane) (γ '' Icc a b) := measure_mono hsub_u
    -- Let N → ∞: sin((b-a)/(2N)) / ((b-a)/(2N)) → 1!
    have htend : Tendsto (fun N : ℕ =>
        ENNReal.ofReal ((Real.sin ((b - a) / (2 * N)) / ((b - a) / (2 * N))) * (R * (b - a))))
        atTop (𝓝 (ENNReal.ofReal (R * (b - a)))) := by
      have hreal : Tendsto (fun N : ℕ =>
          (Real.sin ((b - a) / (2 * (N : ℝ))) / ((b - a) / (2 * (N : ℝ)))) * (R * (b - a)))
          atTop (𝓝 (1 * (R * (b - a)))) := by
        refine Tendsto.mul ?_ tendsto_const_nhds
        have hzero : Tendsto (fun N : ℕ => (b - a) / (2 * (N : ℝ))) atTop (𝓝[≠] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have h1 : Tendsto (fun N : ℕ => (2 : ℝ) * (N : ℝ)) atTop atTop :=
              Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_atTop_atTop
            exact tendsto_const_nhds.div_atTop h1
          · filter_upwards [eventually_ge_atTop 1] with N hN
            exact (div_pos hba_pos (by positivity)).ne'
        have hsin1 : Tendsto (fun t : ℝ => Real.sin t / t) (𝓝[≠] 0) (𝓝 1) := by
          have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero
          simpa [Real.sin_zero, Real.cos_zero, smul_eq_mul, div_eq_inv_mul] using h
        exact hsin1.comp hzero
      rw [one_mul] at hreal
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    exact le_of_tendsto htend (eventually_atTop.mpr ⟨4, hN⟩)
  exact le_antisymm hupper hlower

/-- Exact measure equality for a circular arc `γ(θ) = c + polarPt R θ` on `[a, b]` (`b - a ≤ 2π`):
`μH[1].restrict (γ '' Icc a b) = ENNReal.ofReal R • Measure.map γ (volume.restrict (Icc a b))`
(using finite measure equality `μ₁ ≤ μ₂ ∧ μ₁ univ = μ₂ univ < ∞ → μ₁ = μ₂`!). -/
lemma hausdorffMeasure_restrict_circle_arc (c : Plane) {R a b : ℝ} (hR : 0 < R) (hab : a ≤ b)
    (hle : b - a ≤ 2 * Real.pi) :
    (μH[1] : Measure Plane).restrict ((fun θ => c + polarPt R θ) '' Icc a b) =
      ENNReal.ofReal R • Measure.map (fun θ => c + polarPt R θ) (volume.restrict (Icc a b)) := by
  set γ : ℝ → Plane := fun θ => c + polarPt R θ
  have hLip := lipschitzWith_circle_arc c hR.le
  have hmeas : Measurable γ := hLip.continuous.measurable
  set μ₁ := (μH[1] : Measure Plane).restrict (γ '' Icc a b)
  set μ₂ := ENNReal.ofReal R • Measure.map γ (volume.restrict (Icc a b))
  have hle_m : μ₁ ≤ μ₂ := by
    have h := hausdorffMeasure_restrict_image_le (hLip.lipschitzOnWith (s := Icc a b)) hmeas
    dsimp only [μ₁, μ₂]
    rw [ENNReal.ofReal_eq_coe_nnreal hR.le]
    exact h
  have huniv : μ₁ univ = μ₂ univ := by
    simp only [μ₁, μ₂, Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.smul_apply,
      smul_eq_mul, Measure.map_apply hmeas MeasurableSet.univ, preimage_univ,
      Real.volume_Icc, ← ENNReal.ofReal_mul hR.le]
    exact hausdorffMeasure_circle_arc_eq c hR hab hle
  have hfin : μ₂ univ ≠ ⊤ := by
    simp only [μ₂, Measure.smul_apply, smul_eq_mul, Measure.map_apply hmeas MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  ext s hs
  have h1 : μ₁ s ≤ μ₂ s := hle_m s
  have h2 : μ₁ sᶜ ≤ μ₂ sᶜ := hle_m sᶜ
  have hsum1 : μ₁ s + μ₁ sᶜ = μ₁ univ := by
    rw [← measure_union disjoint_compl_right hs.compl, union_compl_self]
  have hsum2 : μ₂ s + μ₂ sᶜ = μ₂ univ := by
    rw [← measure_union disjoint_compl_right hs.compl, union_compl_self]
  have hfin_c : μ₂ sᶜ ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
  have hfin_1c : μ₁ sᶜ ≠ ⊤ := ne_top_of_le_ne_top hfin_c h2
  by_contra hne
  have hlt : μ₁ s < μ₂ s := lt_of_le_of_ne h1 hne
  have hlt_sum : μ₁ s + μ₁ sᶜ < μ₂ s + μ₂ sᶜ :=
    ENNReal.add_lt_add_of_lt_of_le hfin_1c hlt h2
  rw [hsum1, hsum2, huniv] at hlt_sum
  exact lt_irrefl _ hlt_sum

/-- Exact Bochner integral over a circular arc `γ '' Icc a b` (`b - a ≤ 2π`). -/
lemma setIntegral_hausdorff_circle_arc (c : Plane) {R a b : ℝ} (hR : 0 < R) (hab : a ≤ b)
    (hle : b - a ≤ 2 * Real.pi) {g : Plane → ℝ} (hg : Continuous g) :
    ∫ x in (fun θ => c + polarPt R θ) '' Icc a b, g x ∂μH[1] =
      R * ∫ θ in a..b, g (c + polarPt R θ) := by
  set γ : ℝ → Plane := fun θ => c + polarPt R θ
  have hmeas : Measurable γ := (lipschitzWith_circle_arc c hR.le).continuous.measurable
  rw [hausdorffMeasure_restrict_circle_arc c hR hab hle, integral_smul_measure,
      ENNReal.toReal_ofReal hR.le, smul_eq_mul,
      integral_map hmeas.aemeasurable hg.aestronglyMeasurable,
      intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]

/-- Frontier of `Metric.ball c R` equals the circle image `(fun θ => c + polarPt R θ) '' Icc (-π) π`. -/
lemma frontier_ball_eq_circle (c : Plane) {R : ℝ} (hR : 0 < R) :
    frontier (Metric.ball c R) = (fun θ => c + polarPt R θ) '' Icc (-Real.pi) Real.pi := by
  have hfr : frontier (Metric.ball c R) = Metric.sphere c R := by
    rw [frontier_eq_closure_inter_closure, closure_ball c hR.ne']
    ext x
    simp only [Metric.mem_sphere, mem_inter_iff, Metric.mem_closedBall, mem_closure_iff_nhds]
    constructor
    · rintro ⟨hx1, hx2⟩
      by_contra hne
      have hlt : dist x c < R := lt_of_le_of_ne hx1 hne
      have := hx2 (Metric.ball c R) (Metric.isOpen_ball.mem_nhds hlt)
      rcases this with ⟨y, hy1, hy2⟩
      exact hy2 hy1
    · intro hEq
      refine ⟨hEq.le, fun s hs => ?_⟩
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
      let y := x + (ε / (2 * R)) • (x - c)
      refine ⟨y, hball ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have : y - x = (ε / (2 * R)) • (x - c) := by dsimp only [y]; abel
        rw [this, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, hEq]
        field_simp [hR.ne']; linarith
      · rw [mem_compl_iff, Metric.mem_ball, not_lt, dist_eq_norm]
        have : y - c = (1 + ε / (2 * R)) • (x - c) := by dsimp only [y]; module
        rw [this, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, hEq]
        field_simp [hR.ne']; linarith
  rw [hfr]
  ext x
  simp only [Metric.mem_sphere, mem_image, mem_Icc]
  constructor
  · intro hx
    let z : ℂ := ⟨(x - c) 0, (x - c) 1⟩
    refine ⟨z.arg, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
    have hznorm : ‖z‖ = R := by
      have h1 : ‖z‖ ^ 2 = ((x - c) 0) ^ 2 + ((x - c) 1) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [z, sq]
      have h2 : ‖x - c‖ ^ 2 = ((x - c) 0) ^ 2 + ((x - c) 1) ^ 2 := norm_plane_sq (x - c)
      have h3 : ‖x - c‖ = R := by rwa [← dist_eq_norm]
      nlinarith [norm_nonneg z]
    have hre : R * Real.cos z.arg = (x - c) 0 := by
      rw [← hznorm]; exact Complex.norm_mul_cos_arg z
    have him : R * Real.sin z.arg = (x - c) 1 := by
      rw [← hznorm]; exact Complex.norm_mul_sin_arg z
    ext i; fin_cases i
    · simp [polarPt, vec2, hre]
    · simp [polarPt, vec2, him]
  · rintro ⟨θ, -, rfl⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_polarPt_of_nonneg hR.le]

/-- Exact perimeter of `Metric.ball c R` is `2 * π * R`. -/
lemma hausdorffMeasure_frontier_ball (c : Plane) {R : ℝ} (hR : 0 < R) :
    (μH[1] : Measure Plane) (frontier (Metric.ball c R)) = ENNReal.ofReal (2 * Real.pi * R) := by
  rw [frontier_ball_eq_circle c hR,
      hausdorffMeasure_circle_arc_eq c hR (by linarith [Real.pi_pos]) (by linarith)]
  congr 1; ring

lemma setIntegral_frontier_ball (c : Plane) {R : ℝ} (hR : 0 < R) {g : Plane → ℝ}
    (hg : Continuous g) :
    ∫ x in frontier (Metric.ball c R), g x ∂μH[1] =
      R * ∫ θ in (-Real.pi)..Real.pi, g (c + polarPt R θ) := by
  rw [frontier_ball_eq_circle c hR]
  exact setIntegral_hausdorff_circle_arc c hR (by linarith [Real.pi_pos]) (by linarith) hg

end RobinDisproof.PolarHausdorff
end

section
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace RobinDisproof.DiskUpper

/-!
# Module 2: Upper bound on `secondLevel (-1000) (Metric.ball 0 R)` for `R ≥ 1 + 1/600`

Self-contained module (depends only on `Mathlib`; will share `Plane`, `vec2`, `polarPt`,
`integral_plane_polar`, `setIntegral_frontier_ball`, `norm_fderiv_sq_polar` from Module 1
when assembled). Here we state those 5 clean helpers or import them directly.
-/

/-- Global derivative bound for `Real.smoothTransition` (via compactness of `[0, 1]`, zero algebra!). -/
lemma exists_bound_deriv_smoothTransition :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M := by
  have hcd : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (hcd.continuous_deriv (by simp))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C 1, le_max_right C 1, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (Real.norm_eq_abs _ ▸ hC x hx).trans (le_max_left C 1)
  · have hzero : deriv Real.smoothTransition x = 0 := by
      simp only [mem_Icc, not_and_or, not_le] at hx
      rcases hx with hlt | hgt
      · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds hlt] with y hy
          exact Real.smoothTransition.zero_of_nonpos hy.le
        rw [hev.deriv_eq, deriv_const]
      · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hgt] with y hy
          exact Real.smoothTransition.one_of_one_le hy.le
        rw [hev.deriv_eq, deriv_const]
    rw [hzero, abs_zero]
    exact zero_le_one.trans (le_max_right C 1)

/-- Elementary exponential decay: for any `c > 0` and `B > 0`, there exists `L : ℝ`, `1 ≤ L`,
such that `(B + L) * Real.exp (-c * L) ≤ ε` for any `ε > 0`. -/
lemma exists_large_cutoff {c B ε : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ L : ℝ, 1 ≤ L ∧ (B + L) * Real.exp (-c * L) ≤ ε := by
  -- Use Real.exp x ≥ 1 + x + x^2 / 2 (from Real.sum_le_exp_of_nonneg) for x = c * L ≥ 0!
  have hexp2 : ∀ x : ℝ, 0 ≤ x → x ^ 2 / 2 ≤ Real.exp x := by
    intro x hx
    have h := Real.sum_le_exp_of_nonneg hx 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 ((2 * (B + 1)) / (c ^ 2 * ε)))
  have hL1 : (1 : ℝ) ≤ N := (le_max_left _ _).trans hN.le
  have hLpos : (0 : ℝ) < N := by linarith
  refine ⟨N, hL1, ?_⟩
  have hx : 0 ≤ c * N := mul_nonneg hc.le hLpos.le
  have hden : (c * N) ^ 2 / 2 ≤ Real.exp (c * N) := hexp2 (c * N) hx
  have hden_pos : 0 < (c * N) ^ 2 / 2 := by positivity
  have hexp_le : Real.exp (-c * N) ≤ 2 / (c * N) ^ 2 := by
    rw [show -c * (N : ℝ) = -(c * N) by ring, Real.exp_neg]
    calc (Real.exp (c * N))⁻¹ ≤ ((c * N) ^ 2 / 2)⁻¹ := inv_anti₀ hden_pos hden
      _ = 2 / (c * N) ^ 2 := by rw [inv_div]
  have hBL : B + (N : ℝ) ≤ (B + 1) * N := by nlinarith
  calc (B + (N : ℝ)) * Real.exp (-c * N)
      ≤ ((B + 1) * N) * (2 / (c * N) ^ 2) :=
        mul_le_mul hBL hexp_le (Real.exp_pos _).le (by positivity)
    _ = 2 * (B + 1) / (c ^ 2 * N) := by field_simp [hc.ne', hLpos.ne']
    _ ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        have hgt : 2 * (B + 1) / (c ^ 2 * ε) < (N : ℝ) := (le_max_right _ _).trans_lt hN
        rw [div_lt_iff₀ (by positivity)] at hgt
        linarith

/-- Exact 1D integrals of `exp (-2 β (r - R))` and `r * exp (-2 β (r - R))` on `[R, R + L]`. -/
lemma integral_exp_shifted {β R L : ℝ} (hβ : 0 < β) :
    ∫ r in R..(R + L), Real.exp (-2 * β * (r - R)) =
      (1 - Real.exp (-2 * β * L)) / (2 * β) := by
  let F : ℝ → ℝ := fun r => -Real.exp (-2 * β * (r - R)) / (2 * β)
  have hd : ∀ r, HasDerivAt F (Real.exp (-2 * β * (r - R))) r := by
    intro r
    have h1 : HasDerivAt (fun x => -2 * β * (x - R)) (-2 * β) r := by
      simpa using ((hasDerivAt_id r).sub_const R).const_mul (-2 * β)
    exact (((Real.hasDerivAt_exp _).comp r h1).neg.div_const (2 * β)).congr_deriv (by field_simp [hβ.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable R (R + L))]
  dsimp only [F]
  have h1 : R + L - R = L := by ring
  have h2 : R - R = 0 := sub_self R
  rw [h1, h2, mul_zero, Real.exp_zero]
  ring

lemma integral_mul_exp_shifted {β R L : ℝ} (hβ : 0 < β) :
    ∫ r in R..(R + L), r * Real.exp (-2 * β * (r - R)) =
      (R / (2 * β) + 1 / (4 * β ^ 2)) -
        ((R + L) / (2 * β) + 1 / (4 * β ^ 2)) * Real.exp (-2 * β * L) := by
  let F : ℝ → ℝ := fun r => -(r / (2 * β) + 1 / (4 * β ^ 2)) * Real.exp (-2 * β * (r - R))
  have hd : ∀ r, HasDerivAt F (r * Real.exp (-2 * β * (r - R))) r := by
    intro r
    have hlin : HasDerivAt (fun x => -(x / (2 * β) + 1 / (4 * β ^ 2))) (-1 / (2 * β)) r :=
      ((((hasDerivAt_id r).div_const (2 * β)).add_const (1 / (4 * β ^ 2))).neg).congr_deriv (by ring)
    have hexp : HasDerivAt (fun x => Real.exp (-2 * β * (x - R)))
        ((-2 * β) * Real.exp (-2 * β * (r - R))) r := by
      have h1 : HasDerivAt (fun x => -2 * β * (x - R)) (-2 * β) r := by
        simpa using ((hasDerivAt_id r).sub_const R).const_mul (-2 * β)
      exact ((Real.hasDerivAt_exp _).comp r h1).congr_deriv (by ring)
    exact (hlin.mul hexp).congr_deriv (by field_simp [hβ.ne']; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
        ((continuous_id.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable R (R + L))]
  dsimp only [F]
  have h1 : R + L - R = L := by ring
  have h2 : R - R = 0 := sub_self R
  rw [h1, h2, mul_zero, Real.exp_zero]
  ring

/-- Core 1D radial Rayleigh quotient upper bound for the disk trial function
`f(r) = Real.smoothTransition (4*r/R - 2) * Real.smoothTransition (R + L + 1 - r) * exp (-β*(r - R))`:
For `β = 1000` and `R ≥ 1 + 1 / 600`, there exists `L ≥ 1` such that
`(∫ r in R..(R+L+1), (f' r ^ 2 + f r ^ 2 / r ^ 2) * r - β * R) / (∫ r in R..(R+L+1), f r ^ 2 * r) ≤ -999001`. -/
lemma disk_radial_quotient_bound {R : ℝ} (hR : 1 + 1 / 600 ≤ R) :
    ∃ L : ℝ, 1 ≤ L ∧
      let f : ℝ → ℝ := fun r =>
        Real.smoothTransition (4 * r / R - 2) *
        Real.smoothTransition (R + L + 1 - r) *
        Real.exp (-1000 * (r - R))
      0 < (∫ r in R..(R + L + 1), f r ^ 2 * r) ∧
      ((∫ r in R..(R + L + 1), (deriv f r ^ 2 + f r ^ 2 / r ^ 2) * r) - 1000 * R) /
        (∫ r in R..(R + L + 1), f r ^ 2 * r) ≤ -999001 := by
  have hRpos : 0 < R := by linarith
  have hR1 : 1 < R := by linarith
  obtain ⟨M, hM1, hM⟩ := exists_bound_deriv_smoothTransition
  -- Choose L ≥ 1 so exponential tail is tiny!
  -- Need:
  --   tail_num ≤ (R + L + 1) * ((M + 1000)^2 + 1) * exp(-2000 * L) ≤ 1/100000
  --   tail_den ≤ (R + L + 1) * exp(-2000 * L) ≤ 1/100000000
  set K : ℝ := (M + 1000) ^ 2 + 1
  have hKpos : 0 < K := by positivity
  obtain ⟨L, hL1, hL_decay⟩ := exists_large_cutoff (c := 2000) (B := R + 1)
    (ε := 1 / (10 ^ 12 * K)) (by norm_num) (by linarith) (by positivity)
  refine ⟨L, hL1, ?_⟩
  intro f
  have hLpos : 0 < L := by linarith
  have hRL1 : R ≤ R + L := by linarith
  have hRL2 : R + L ≤ R + L + 1 := by linarith
  -- Smoothness of f
  have hf_cd : ContDiff ℝ ∞ f := by
    have h1 : ContDiff ℝ ∞ (fun r : ℝ => Real.smoothTransition (4 * r / R - 2)) :=
      Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul contDiff_id).div_const R).sub contDiff_const)
    have h2 : ContDiff ℝ ∞ (fun r : ℝ => Real.smoothTransition (R + L + 1 - r)) :=
      Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
    have h3 : ContDiff ℝ ∞ (fun r : ℝ => Real.exp (-1000 * (r - R))) :=
      Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
    exact (h1.mul h2).mul h3
  have hf_cont : Continuous f := hf_cd.continuous
  have hf'_cont : Continuous (deriv f) := hf_cd.continuous_deriv (by simp)
  -- On [R, R + L], f(r) = exp(-1000*(r - R)) and deriv f r = -1000 * exp(-1000*(r - R))
  have hf_on_main : ∀ r ∈ Icc R (R + L), f r = Real.exp (-1000 * (r - R)) := by
    intro r hr
    dsimp only [f]
    have h1 : 1 ≤ 4 * r / R - 2 := by
      have : 3 ≤ 4 * r / R := by rw [le_div_iff₀ hRpos]; linarith [hr.1]
      linarith
    have h2 : 1 ≤ R + L + 1 - r := by linarith [hr.2]
    rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2,
        one_mul, one_mul]
  have hf'_on_main : ∀ r ∈ Ioo R (R + L), deriv f r = -1000 * Real.exp (-1000 * (r - R)) := by
    intro r hr
    have hev : f =ᶠ[𝓝 r] fun x => Real.exp (-1000 * (x - R)) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
      exact hf_on_main x ⟨hx.1.le, hx.2.le⟩
    rw [hev.deriv_eq]
    have h1 : HasDerivAt (fun x => -1000 * (x - R)) (-1000) r := by
      simpa using ((hasDerivAt_id r).sub_const R).const_mul (-1000)
    have h2 : HasDerivAt (fun x => Real.exp (-1000 * (x - R))) (-1000 * Real.exp (-1000 * (r - R))) r :=
      ((Real.hasDerivAt_exp _).comp r h1).congr_deriv (by ring)
    exact h2.deriv
  -- On [R + L, R + L + 1], 4r/R - 2 ≥ 1, so f(r) = st(R+L+1-r) * exp(-1000*(r-R))
  -- Hence |f(r)| ≤ exp(-1000*(r-R)) ≤ exp(-1000*L) and |f'(r)| ≤ (M + 1000) * exp(-1000*L)
  have hf_on_tail : ∀ r ∈ Icc (R + L) (R + L + 1),
      0 ≤ f r ∧ f r ≤ Real.exp (-1000 * L) ∧ |deriv f r| ≤ (M + 1000) * Real.exp (-1000 * L) := by
    intro r hr
    have hge1 : 1 ≤ 4 * r / R - 2 := by
      have : 3 ≤ 4 * r / R := by rw [le_div_iff₀ hRpos]; linarith [hr.1]
      linarith
    have hst1 : Real.smoothTransition (4 * r / R - 2) = 1 :=
      Real.smoothTransition.one_of_one_le hge1
    have hexp_le : Real.exp (-1000 * (r - R)) ≤ Real.exp (-1000 * L) :=
      Real.exp_le_exp.mpr (by linarith [hr.1])
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [f]; rw [hst1, one_mul]
      exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.exp_pos _).le
    · dsimp only [f]; rw [hst1, one_mul]
      calc Real.smoothTransition (R + L + 1 - r) * Real.exp (-1000 * (r - R))
          ≤ 1 * Real.exp (-1000 * (r - R)) :=
            mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (Real.exp_pos _).le
        _ = Real.exp (-1000 * (r - R)) := one_mul _
        _ ≤ Real.exp (-1000 * L) := hexp_le
    · -- Compute deriv f r using local equality f(x) = st(R+L+1-x) * exp(-1000*(x-R)) near r (since r > 3R/4!)
      have hev : f =ᶠ[𝓝 r] fun x => Real.smoothTransition (R + L + 1 - x) * Real.exp (-1000 * (x - R)) := by
        have hgt : 3 * R / 4 < r := by linarith [hr.1]
        filter_upwards [Ioi_mem_nhds hgt] with x hx
        dsimp only [f]
        have hx1 : 1 ≤ 4 * x / R - 2 := by
          have : 3 ≤ 4 * x / R := by rw [le_div_iff₀ hRpos]; linarith [mem_Ioi.mp hx]
          linarith
        rw [Real.smoothTransition.one_of_one_le hx1, one_mul]
      rw [hev.deriv_eq]
      have hd1 : HasDerivAt (fun x => Real.smoothTransition (R + L + 1 - x))
          (-deriv Real.smoothTransition (R + L + 1 - r)) r := by
        have h0 := (Real.smoothTransition.contDiffAt (x := R + L + 1 - r) (n := 1)).differentiableAt (by simp)
        exact (h0.hasDerivAt.comp r ((hasDerivAt_const r (R + L + 1)).sub (hasDerivAt_id r))).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun x => Real.exp (-1000 * (x - R)))
          ((-1000) * Real.exp (-1000 * (r - R))) r := by
        have h1 : HasDerivAt (fun x => -1000 * (x - R)) (-1000) r := by
          simpa using ((hasDerivAt_id r).sub_const R).const_mul (-1000)
        exact ((Real.hasDerivAt_exp _).comp r h1).congr_deriv (by ring)
      have hmuld : HasDerivAt (fun x => Real.smoothTransition (R + L + 1 - x) * Real.exp (-1000 * (x - R)))
          ((-deriv Real.smoothTransition (R + L + 1 - r)) * Real.exp (-1000 * (r - R)) +
            Real.smoothTransition (R + L + 1 - r) * (-1000 * Real.exp (-1000 * (r - R)))) r :=
        hd1.mul hd2
      rw [hmuld.deriv]
      have hst_bd : |Real.smoothTransition (R + L + 1 - r)| ≤ 1 := by
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      have hd_bd : |deriv Real.smoothTransition (R + L + 1 - r)| ≤ M := hM _
      calc |(-deriv Real.smoothTransition (R + L + 1 - r)) * Real.exp (-1000 * (r - R)) +
              Real.smoothTransition (R + L + 1 - r) * (-1000 * Real.exp (-1000 * (r - R)))|
          ≤ |(-deriv Real.smoothTransition (R + L + 1 - r)) * Real.exp (-1000 * (r - R))| +
            |Real.smoothTransition (R + L + 1 - r) * (-1000 * Real.exp (-1000 * (r - R)))| :=
            abs_add_le _ _
        _ = |deriv Real.smoothTransition (R + L + 1 - r)| * Real.exp (-1000 * (r - R)) +
            |Real.smoothTransition (R + L + 1 - r)| * (1000 * Real.exp (-1000 * (r - R))) := by
            rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
                abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1000),
                abs_of_pos (Real.exp_pos _)]
        _ ≤ M * Real.exp (-1000 * (r - R)) + 1 * (1000 * Real.exp (-1000 * (r - R))) := by
            gcongr
        _ = (M + 1000) * Real.exp (-1000 * (r - R)) := by ring
        _ ≤ (M + 1000) * Real.exp (-1000 * L) := by gcongr
  -- Denominator lower bound:
  -- D = ∫_R^{R+L+1} f^2 r ≥ ∫_R^{R+L} exp(-2000*(r-R)) * r = R/2000 + 1/4000000 - ((R+L)/2000 + 1/4000000)*exp(-2000*L)
  set D := ∫ r in R..(R + L + 1), f r ^ 2 * r
  set D_main := ∫ r in R..(R + L), r * Real.exp (-2 * 1000 * (r - R))
  have hD_ge : D_main ≤ D := by
    have hi1 : IntervalIntegrable (fun r => f r ^ 2 * r) volume R (R + L) :=
      ((hf_cont.pow 2).mul continuous_id).intervalIntegrable R (R + L)
    have hi2 : IntervalIntegrable (fun r => f r ^ 2 * r) volume (R + L) (R + L + 1) :=
      ((hf_cont.pow 2).mul continuous_id).intervalIntegrable (R + L) (R + L + 1)
    have hsplit : D = (∫ r in R..(R + L), f r ^ 2 * r) + ∫ r in (R + L)..(R + L + 1), f r ^ 2 * r :=
      (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    have htail_nn : 0 ≤ ∫ r in (R + L)..(R + L + 1), f r ^ 2 * r :=
      intervalIntegral.integral_nonneg hRL2 (fun r hr => mul_nonneg (sq_nonneg _) (by linarith [hr.1]))
    have hmain_eq : ∫ r in R..(R + L), f r ^ 2 * r = D_main := by
      refine intervalIntegral.integral_congr (fun r hr => ?_)
      rw [uIcc_of_le hRL1] at hr
      rw [hf_on_main r hr, ← Real.exp_nat_mul]
      ring_nf
    linarith
  have hD_main_eq : D_main = (R / 2000 + 1 / 4000000) -
      ((R + L) / 2000 + 1 / 4000000) * Real.exp (-2000 * L) := by
    have h := integral_mul_exp_shifted (β := 1000) (R := R) (L := L) (by norm_num)
    convert h using 2 <;> ring
  have hexp_tiny : (R + 1 + L) * Real.exp (-2000 * L) ≤ 1 / (10 ^ 12 * K) := hL_decay
  have hK_ge : (1 : ℝ) ≤ K := by dsimp only [K]; nlinarith
  have hexp_tiny2 : (R + L + 1) * Real.exp (-2000 * L) ≤ 1 / 10 ^ 12 := by
    have : 1 / (10 ^ 12 * K) ≤ 1 / 10 ^ 12 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    linarith
  have hexp_small : Real.exp (-2000 * L) ≤ 1 / 10 ^ 12 := by
    have h1 : 1 ≤ R + L + 1 := by linarith
    have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-2000 * L)).le
    linarith
  have hD_pos : 0 < D := by
    have h1 : ((R + L) / 2000 + 1 / 4000000) * Real.exp (-2000 * L) ≤ 1 / 10 ^ 12 := by
      have hle : (R + L) / 2000 + 1 / 4000000 ≤ R + L + 1 := by linarith
      exact (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le).trans hexp_tiny2
    linarith
  -- Also upper bound D ≤ D_main + 1 / 10^12
  have hD_le : D ≤ D_main + 1 / 10 ^ 12 := by
    have hi1 : IntervalIntegrable (fun r => f r ^ 2 * r) volume R (R + L) :=
      ((hf_cont.pow 2).mul continuous_id).intervalIntegrable R (R + L)
    have hi2 : IntervalIntegrable (fun r => f r ^ 2 * r) volume (R + L) (R + L + 1) :=
      ((hf_cont.pow 2).mul continuous_id).intervalIntegrable (R + L) (R + L + 1)
    have hsplit : D = (∫ r in R..(R + L), f r ^ 2 * r) + ∫ r in (R + L)..(R + L + 1), f r ^ 2 * r :=
      (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    have hmain_eq : ∫ r in R..(R + L), f r ^ 2 * r = D_main := by
      refine intervalIntegral.integral_congr (fun r hr => ?_)
      rw [uIcc_of_le hRL1] at hr
      rw [hf_on_main r hr, ← Real.exp_nat_mul]; ring_nf
    have htail_bd : ∫ r in (R + L)..(R + L + 1), f r ^ 2 * r ≤ 1 / 10 ^ 12 := by
      have hpt : ∀ r ∈ Icc (R + L) (R + L + 1), f r ^ 2 * r ≤ (1 / 10 ^ 12 : ℝ) := by
        intro r hr
        obtain ⟨hf0, hf1, _⟩ := hf_on_tail r hr
        have hf2 : f r ^ 2 ≤ Real.exp (-2000 * L) := by
          calc f r ^ 2 ≤ Real.exp (-1000 * L) ^ 2 :=
                sq_le_sq' (by linarith [Real.exp_pos (-1000 * L)]) hf1
            _ = Real.exp (-2000 * L) := by rw [← Real.exp_nat_mul]; ring_nf
        have h1 : f r ^ 2 * r ≤ (R + L + 1) * Real.exp (-2000 * L) := by
          nlinarith [hr.1, hr.2, Real.exp_pos (-2000 * L)]
        linarith
      have hle := intervalIntegral.integral_mono_on hRL2 hi2 intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul, show R + L + 1 - (R + L) = 1 by ring, one_mul] at hle
      exact hle
    linarith
  refine ⟨hD_pos, ?_⟩
  -- Numerator upper bound: split [R, R + L + 1] into [R, R + L] and [R + L, R + L + 1]
  have hcont_num : ContinuousOn (fun r => (deriv f r ^ 2 + f r ^ 2 / r ^ 2) * r)
      (Icc R (R + L + 1)) := by
    refine (((hf'_cont.continuousOn.pow 2).add
      ((hf_cont.continuousOn.pow 2).div (continuousOn_id.pow 2)
        (fun r hr => pow_ne_zero 2 (by simp only [id_eq]; linarith [hr.1])))).mul continuousOn_id)
  have hi_n1 : IntervalIntegrable (fun r => (deriv f r ^ 2 + f r ^ 2 / r ^ 2) * r) volume R (R + L) :=
    (hcont_num.mono (Icc_subset_Icc_right hRL2)).intervalIntegrable_of_Icc hRL1
  have hi_n2 : IntervalIntegrable (fun r => (deriv f r ^ 2 + f r ^ 2 / r ^ 2) * r) volume (R + L) (R + L + 1) :=
    (hcont_num.mono (Icc_subset_Icc_left hRL1)).intervalIntegrable_of_Icc hRL2
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_n1 hi_n2]
  have hmain_le : ∫ r in R..(R + L), (deriv f r ^ 2 + f r ^ 2 / r ^ 2) * r ≤
      1000 ^ 2 * D_main + (1 / R) * ((1 - Real.exp (-2000 * L)) / 2000) := by
    have hpt_main : ∀ r ∈ Icc R (R + L),
        (deriv f r ^ 2 + f r ^ 2 / r ^ 2) * r ≤
          1000 ^ 2 * (r * Real.exp (-2 * 1000 * (r - R))) +
            (1 / R) * Real.exp (-2 * 1000 * (r - R)) := by
      -- Wait: deriv f at endpoints R and R + L equals -1000 * exp(-1000*(r - R)) TOO by continuity of deriv f!
      have hf'_closed : ∀ r ∈ Icc R (R + L), deriv f r = -1000 * Real.exp (-1000 * (r - R)) := by
        have hcont_rhs : Continuous (fun x : ℝ => -1000 * Real.exp (-1000 * (x - R))) :=
          continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
        have heq_on : Set.EqOn (deriv f) (fun x => -1000 * Real.exp (-1000 * (x - R))) (Ioo R (R + L)) :=
          fun x hx => hf'_on_main x hx
        have hcl := heq_on.closure hf'_cont hcont_rhs
        rw [closure_Ioo (by linarith : R ≠ R + L)] at hcl
        exact fun r hr => hcl hr
      intro r hr
      rw [hf'_closed r hr, hf_on_main r hr]
      have hrpos : 0 < r := by linarith [hr.1]
      have hexp2 : Real.exp (-1000 * (r - R)) ^ 2 = Real.exp (-2 * 1000 * (r - R)) := by
        rw [← Real.exp_nat_mul]; ring_nf
      have h1 : ((-1000 * Real.exp (-1000 * (r - R))) ^ 2 +
          Real.exp (-1000 * (r - R)) ^ 2 / r ^ 2) * r =
          1000 ^ 2 * (r * Real.exp (-2 * 1000 * (r - R))) +
            (1 / r) * Real.exp (-2 * 1000 * (r - R)) := by
        rw [mul_pow, hexp2]; field_simp [hrpos.ne']
      rw [h1]
      have hinv : 1 / r ≤ 1 / R := one_div_le_one_div_of_le hRpos hr.1
      have hmul_le : (1 / r) * Real.exp (-2 * 1000 * (r - R)) ≤ (1 / R) * Real.exp (-2 * 1000 * (r - R)) :=
        mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
      linarith
    have hi_rhs1 : IntervalIntegrable (fun r => 1000 ^ 2 * (r * Real.exp (-2 * 1000 * (r - R)))) volume R (R + L) :=
      (continuous_const.mul (continuous_id.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))))).intervalIntegrable R (R + L)
    have hi_rhs2 : IntervalIntegrable (fun r => (1 / R) * Real.exp (-2 * 1000 * (r - R))) volume R (R + L) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable R (R + L)
    have hle := intervalIntegral.integral_mono_on hRL1 hi_n1 (hi_rhs1.add hi_rhs2) hpt_main
    rw [intervalIntegral.integral_add hi_rhs1 hi_rhs2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_exp_shifted (β := 1000) (R := R) (L := L) (by norm_num)] at hle
    have hnum : (1 - Real.exp (-2 * 1000 * L)) / (2 * 1000) = (1 - Real.exp (-2000 * L)) / 2000 := by ring_nf
    rw [hnum] at hle
    exact hle
  have htail_le : ∫ r in (R + L)..(R + L + 1), (deriv f r ^ 2 + f r ^ 2 / r ^ 2) * r ≤ 1 / 10 ^ 12 := by
    have hpt : ∀ r ∈ Icc (R + L) (R + L + 1),
        (deriv f r ^ 2 + f r ^ 2 / r ^ 2) * r ≤ (1 / 10 ^ 12 : ℝ) := by
      intro r hr
      obtain ⟨hf0, hf1, hfd⟩ := hf_on_tail r hr
      have hr1 : 1 ≤ r := by linarith [hr.1]
      have hrpos : 0 < r := by linarith
      have hd2 : deriv f r ^ 2 ≤ (M + 1000) ^ 2 * Real.exp (-2000 * L) := by
        have h1 : deriv f r ^ 2 = |deriv f r| ^ 2 := (sq_abs _).symm
        rw [h1]
        calc |deriv f r| ^ 2 ≤ ((M + 1000) * Real.exp (-1000 * L)) ^ 2 :=
              sq_le_sq' (by linarith [abs_nonneg (deriv f r)]) hfd
          _ = (M + 1000) ^ 2 * Real.exp (-2000 * L) := by
              rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      have hf2 : f r ^ 2 / r ^ 2 ≤ Real.exp (-2000 * L) := by
        have h1 : f r ^ 2 ≤ Real.exp (-2000 * L) := by
          calc f r ^ 2 ≤ Real.exp (-1000 * L) ^ 2 :=
                sq_le_sq' (by linarith [Real.exp_pos (-1000 * L)]) hf1
            _ = Real.exp (-2000 * L) := by rw [← Real.exp_nat_mul]; ring_nf
        exact (div_le_self (sq_nonneg _) (by nlinarith)).trans h1
      have hsum : deriv f r ^ 2 + f r ^ 2 / r ^ 2 ≤ K * Real.exp (-2000 * L) := by
        dsimp only [K]; linarith
      calc (deriv f r ^ 2 + f r ^ 2 / r ^ 2) * r
          ≤ (K * Real.exp (-2000 * L)) * (R + L + 1) :=
            mul_le_mul hsum hr.2 hrpos.le (by positivity)
        _ = K * ((R + 1 + L) * Real.exp (-2000 * L)) := by ring
        _ ≤ K * (1 / (10 ^ 12 * K)) := mul_le_mul_of_nonneg_left hexp_tiny hKpos.le
        _ = 1 / 10 ^ 12 := by field_simp [hKpos.ne']
    have hle := intervalIntegral.integral_mono_on hRL2 hi_n2 intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, show R + L + 1 - (R + L) = 1 by ring, one_mul] at hle
    exact hle
  -- Final rational arithmetic: Num ≤ -999001 * D
  rw [div_le_iff₀ hD_pos]
  have hD_main_ub : D_main ≤ R / 2000 + 1 / 4000000 := by
    have hsub_nn : 0 ≤ ((R + L) / 2000 + 1 / 4000000) * Real.exp (-2000 * L) := by positivity
    linarith
  have hinv_le : (1 / R) * ((1 - Real.exp (-2000 * L)) / 2000) ≤ 1 / 2000 := by
    have h1 : 1 / R ≤ 1 := by rw [div_le_one hRpos]; linarith
    have h2 : (1 - Real.exp (-2000 * L)) / 2000 ≤ 1 / 2000 := by
      linarith [Real.exp_pos (-2000 * L)]
    have h3 : 0 ≤ (1 - Real.exp (-2000 * L)) / 2000 := by linarith
    nlinarith
  linarith

end RobinDisproof.DiskUpper
end

section
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace RobinDisproof.OneDim

/-!
# Module 3: Pure 1D & 2D-Rectangle Analytic Inequalities

Zero 2D divergence theorem, zero Sobolev spaces, zero spectral theorem.
Everything is proved by 1D FTC (`intervalIntegral.integral_eq_sub_of_hasDerivAt`),
Cauchy-Schwarz, and elementary algebra.
-/

/-- Cauchy-Schwarz for `intervalIntegral` on `[a, b]` with `a ≤ b`:
`(∫ t in a..b, f t * g t) ^ 2 ≤ (∫ t in a..b, f t ^ 2) * (∫ t in a..b, g t ^ 2)`. -/
lemma intervalIntegral_mul_sq_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ t in a..b, f t * g t) ^ 2 ≤
      (∫ t in a..b, f t ^ 2) * (∫ t in a..b, g t ^ 2) := by
  have hsq : ∀ s : ℝ, 0 ≤ ∫ t in a..b, (f t + s * g t) ^ 2 := fun s =>
    intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)
  have hf2 : IntervalIntegrable (fun t => f t ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hg2 : IntervalIntegrable (fun t => g t ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hfg : IntervalIntegrable (fun t => f t * g t) volume a b :=
    (hf.mul hg).intervalIntegrable_of_Icc hab
  have hexp : ∀ s : ℝ,
      ∫ t in a..b, (f t + s * g t) ^ 2 =
        (∫ t in a..b, f t ^ 2) + 2 * s * (∫ t in a..b, f t * g t) +
          s ^ 2 * (∫ t in a..b, g t ^ 2) := by
    intro s
    have heq : (fun t => (f t + s * g t) ^ 2) =
        (fun t => f t ^ 2 + (2 * s) * (f t * g t) + s ^ 2 * g t ^ 2) := by
      ext t; ring
    rw [heq, intervalIntegral.integral_add (hf2.add (hfg.const_mul _)) (hg2.const_mul _),
        intervalIntegral.integral_add hf2 (hfg.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  set A := ∫ t in a..b, f t ^ 2
  set B := ∫ t in a..b, f t * g t
  set C := ∫ t in a..b, g t ^ 2
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)
  by_cases hC0 : C = 0
  · have hlin : ∀ s : ℝ, 0 ≤ A + 2 * s * B := fun s => by
      have := hsq s; rw [hexp s, hC0, mul_zero, add_zero] at this; exact this
    have hB0 : B = 0 := by
      by_contra hB
      have := hlin (-(A + 1) / (2 * B))
      have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hB
      have hsimp : A + 2 * (-(A + 1) / (2 * B)) * B = -1 := by field_simp [h2B]; ring
      linarith
    rw [hB0, hC0]; norm_num
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have hmin := hsq (-B / C)
    rw [hexp (-B / C)] at hmin
    have hsimp : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = (A * C - B ^ 2) / C := by
      field_simp [hCpos.ne']; ring
    rw [hsimp, div_nonneg_iff] at hmin
    rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

/-- 1D FTC squared bound: `(g b - g a) ^ 2 ≤ (b - a) * ∫ t in a..b, (g' t) ^ 2`. -/
lemma sub_sq_le_mul_integral_deriv_sq {a b : ℝ} (hab : a ≤ b) {g g' : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Icc a b)) :
    (g b - g a) ^ 2 ≤ (b - a) * ∫ t in a..b, g' t ^ 2 := by
  have hftc : ∫ t in a..b, g' t = g b - g a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hd t (by rwa [uIcc_of_le hab] at ht))
      (hg'.intervalIntegrable_of_Icc hab)
  rw [← hftc]
  have hcs := intervalIntegral_mul_sq_le hab continuousOn_const hg' (f := fun _ => (1 : ℝ))
  simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hcs
  exact hcs

/-- Strip push lemma: for `a ≤ w`, `η ∈ (0, 1)`,
`g a ^ 2 ≤ (1 / (1 - η)) * g w ^ 2 + ((w - a) / η) * ∫ t in a..w, g' t ^ 2`. -/
lemma strip_push {a w η : ℝ} (haw : a ≤ w) (hη0 : 0 < η) (hη1 : η < 1) {g g' : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a w, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Icc a w)) :
    g a ^ 2 ≤ (1 / (1 - η)) * g w ^ 2 + ((w - a) / η) * ∫ t in a..w, g' t ^ 2 := by
  have hsub := sub_sq_le_mul_integral_deriv_sq haw hd hg'
  have h1 : 0 < 1 - η := by linarith
  have hquad : g a ^ 2 ≤ (1 / (1 - η)) * g w ^ 2 + (1 / η) * (g w - g a) ^ 2 := by
    have hnn : 0 ≤ (η * g w + (1 - η) * (g w - g a)) ^ 2 / (η * (1 - η)) :=
      div_nonneg (sq_nonneg _) (mul_pos hη0 h1).le
    have hid : (1 / (1 - η)) * g w ^ 2 + (1 / η) * (g w - g a) ^ 2 - g a ^ 2 =
        (η * g w + (1 - η) * (g w - g a)) ^ 2 / (η * (1 - η)) := by
      field_simp [hη0.ne', h1.ne']; ring
    linarith
  have h2 : (1 / η) * (g w - g a) ^ 2 ≤ ((w - a) / η) * ∫ t in a..w, g' t ^ 2 := by
    rw [show (w - a) / η * ∫ t in a..w, g' t ^ 2 = (1 / η) * ((w - a) * ∫ t in a..w, g' t ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left hsub (div_nonneg zero_le_one hη0.le)
  linarith

/-- Endpoint-to-average bound: for `h > 0`,
`g a ^ 2 ≤ (2 / h) * ∫ t in a..(a+h), g t ^ 2 + 2 * h * ∫ t in a..(a+h), g' t ^ 2`. -/
lemma endpoint_sq_le_avg {a h : ℝ} (hh : 0 < h) {g g' : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a (a + h), HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Icc a (a + h))) :
    g a ^ 2 ≤ (2 / h) * (∫ t in a..(a + h), g t ^ 2) +
      2 * h * (∫ t in a..(a + h), g' t ^ 2) := by
  have hg : ContinuousOn g (Icc a (a + h)) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hpt : ∀ t ∈ Icc a (a + h),
      g a ^ 2 ≤ 2 * g t ^ 2 + 2 * h * ∫ s in a..(a + h), g' s ^ 2 := by
    intro t ht
    have hsub := sub_sq_le_mul_integral_deriv_sq ht.1
      (fun s hs => hd s ⟨hs.1, hs.2.trans ht.2⟩)
      (hg'.mono (Icc_subset_Icc_right ht.2))
    have hmono : ∫ s in a..t, g' s ^ 2 ≤ ∫ s in a..(a + h), g' s ^ 2 := by
      have hint1 : IntervalIntegrable (fun s => g' s ^ 2) volume a t :=
        ((hg'.mono (Icc_subset_Icc_right ht.2)).pow 2).intervalIntegrable_of_Icc ht.1
      have hint2 : IntervalIntegrable (fun s => g' s ^ 2) volume t (a + h) :=
        ((hg'.mono (Icc_subset_Icc_left ht.1)).pow 2).intervalIntegrable_of_Icc ht.2
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      linarith [intervalIntegral.integral_nonneg (μ := volume) ht.2 (fun s _ => sq_nonneg (g' s))]
    have hta : t - a ≤ h := by linarith [ht.2]
    have hint_nn : 0 ≤ ∫ s in a..(a + h), g' s ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) (fun s _ => sq_nonneg _)
    have h1 : (g t - g a) ^ 2 ≤ h * ∫ s in a..(a + h), g' s ^ 2 := by
      calc (g t - g a) ^ 2 ≤ (t - a) * ∫ s in a..t, g' s ^ 2 := hsub
        _ ≤ (t - a) * ∫ s in a..(a + h), g' s ^ 2 :=
            mul_le_mul_of_nonneg_left hmono (by linarith [ht.1])
        _ ≤ h * ∫ s in a..(a + h), g' s ^ 2 :=
            mul_le_mul_of_nonneg_right hta hint_nn
    nlinarith [sq_nonneg (2 * g t - g a)]
  have hab : a ≤ a + h := by linarith
  have hi_2g2 : IntervalIntegrable (fun t => 2 * g t ^ 2) volume a (a + h) :=
    ((hg.pow 2).intervalIntegrable_of_Icc hab).const_mul 2
  have hint_rhs : IntervalIntegrable (fun t => 2 * g t ^ 2 + 2 * h * ∫ s in a..(a + h), g' s ^ 2)
      volume a (a + h) :=
    hi_2g2.add intervalIntegrable_const
  have hint_lhs : IntervalIntegrable (fun _ => g a ^ 2) volume a (a + h) :=
    intervalIntegrable_const
  have hint := intervalIntegral.integral_mono_on hab hint_lhs hint_rhs hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, show a + h - a = h by ring,
      intervalIntegral.integral_add hi_2g2 intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      show a + h - a = h by ring] at hint
  have hdiv := div_le_div_of_nonneg_right hint hh.le
  have h1 : h * g a ^ 2 / h = g a ^ 2 := by field_simp [hh.ne']
  have h2 : (2 * (∫ x in a..a + h, g x ^ 2) + h * (2 * h * ∫ s in a..a + h, g' s ^ 2)) / h =
      (2 / h) * (∫ x in a..a + h, g x ^ 2) + 2 * h * ∫ s in a..a + h, g' s ^ 2 := by
    field_simp [hh.ne']
  linarith

/-- Slice-to-adjacent-slice bound (averaging to the RIGHT on `[a + w, a + w + σ]`): -/
lemma slice_sq_le_adjacent {a w σ : ℝ} (hw : 0 < w) (hσ : 0 < σ) {g g' : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a (a + w + σ), HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Icc a (a + w + σ))) :
    (∫ t in a..(a + w), g t ^ 2) ≤
      (2 * w / σ) * (∫ s in (a + w)..(a + w + σ), g s ^ 2) +
        2 * w * (σ + w) * (∫ t in a..(a + w + σ), g' t ^ 2) := by
  have hg : ContinuousOn g (Icc a (a + w + σ)) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hpt : ∀ t ∈ Icc a (a + w),
      g t ^ 2 ≤ (2 / σ) * (∫ s in (a + w)..(a + w + σ), g s ^ 2) +
        2 * (σ + w) * (∫ u in a..(a + w + σ), g' u ^ 2) := by
    intro t ht
    have hinner : ∀ s ∈ Icc (a + w) (a + w + σ),
        g t ^ 2 ≤ 2 * g s ^ 2 + 2 * (σ + w) * ∫ u in a..(a + w + σ), g' u ^ 2 := by
      intro s hs
      have hts : t ≤ s := ht.2.trans hs.1
      have hsub := sub_sq_le_mul_integral_deriv_sq hts
        (fun u hu => hd u ⟨ht.1.trans hu.1, hu.2.trans hs.2⟩)
        (hg'.mono (Icc_subset_Icc ht.1 hs.2))
      have hint1 : IntervalIntegrable (fun u => g' u ^ 2) volume a t :=
        ((hg'.mono (Icc_subset_Icc_right (ht.2.trans (by linarith)))).pow 2).intervalIntegrable_of_Icc ht.1
      have hint2 : IntervalIntegrable (fun u => g' u ^ 2) volume t s :=
        ((hg'.mono (Icc_subset_Icc ht.1 hs.2)).pow 2).intervalIntegrable_of_Icc hts
      have hint3 : IntervalIntegrable (fun u => g' u ^ 2) volume s (a + w + σ) :=
        ((hg'.mono (Icc_subset_Icc_left (ht.1.trans hts))).pow 2).intervalIntegrable_of_Icc hs.2
      have hmono : ∫ u in t..s, g' u ^ 2 ≤ ∫ u in a..(a + w + σ), g' u ^ 2 := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3,
            ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
        linarith [intervalIntegral.integral_nonneg (μ := volume) ht.1 (fun u _ => sq_nonneg (g' u)),
                  intervalIntegral.integral_nonneg (μ := volume) hs.2 (fun u _ => sq_nonneg (g' u))]
      have hst : s - t ≤ σ + w := by linarith [ht.1, hs.2]
      have hint_nn : 0 ≤ ∫ u in a..(a + w + σ), g' u ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) (fun u _ => sq_nonneg _)
      have h1 : (g s - g t) ^ 2 ≤ (σ + w) * ∫ u in a..(a + w + σ), g' u ^ 2 :=
        hsub.trans ((mul_le_mul_of_nonneg_left hmono (by linarith)).trans
          (mul_le_mul_of_nonneg_right hst hint_nn))
      nlinarith [sq_nonneg (2 * g s - g t)]
    have hab : a + w ≤ a + w + σ := by linarith
    have hint_g2 : IntervalIntegrable (fun s => 2 * g s ^ 2) volume (a + w) (a + w + σ) :=
      (((hg.mono (Icc_subset_Icc_left (by linarith))).pow 2).intervalIntegrable_of_Icc hab).const_mul 2
    have hint := intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (hint_g2.add intervalIntegrable_const) hinner
    rw [intervalIntegral.integral_const, smul_eq_mul, show a + w + σ - (a + w) = σ by ring,
        intervalIntegral.integral_add hint_g2 intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
        show a + w + σ - (a + w) = σ by ring] at hint
    have hdiv := div_le_div_of_nonneg_right hint hσ.le
    have h1 : σ * g t ^ 2 / σ = g t ^ 2 := by field_simp [hσ.ne']
    have h2 : (2 * (∫ s in (a + w)..(a + w + σ), g s ^ 2) +
        σ * (2 * (σ + w) * ∫ u in a..(a + w + σ), g' u ^ 2)) / σ =
        (2 / σ) * (∫ s in (a + w)..(a + w + σ), g s ^ 2) +
          2 * (σ + w) * ∫ u in a..(a + w + σ), g' u ^ 2 := by
      field_simp [hσ.ne']
    linarith
  have haw : a ≤ a + w := by linarith
  have hint_lhs : IntervalIntegrable (fun t => g t ^ 2) volume a (a + w) :=
    ((hg.mono (Icc_subset_Icc_right (by linarith))).pow 2).intervalIntegrable_of_Icc haw
  have hint := intervalIntegral.integral_mono_on haw hint_lhs intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, show a + w - a = w by ring] at hint
  have hmul : w * ((2 / σ) * (∫ s in (a + w)..(a + w + σ), g s ^ 2) +
      2 * (σ + w) * (∫ u in a..(a + w + σ), g' u ^ 2)) =
      (2 * w / σ) * (∫ s in (a + w)..(a + w + σ), g s ^ 2) +
      2 * w * (σ + w) * (∫ u in a..(a + w + σ), g' u ^ 2) := by ring
  linarith

/-- Symmetric version of `slice_sq_le_adjacent` (averaging to the LEFT on `[a - σ, a]`): -/
lemma slice_sq_le_adjacent_left {a w σ : ℝ} (hw : 0 < w) (hσ : 0 < σ) {g g' : ℝ → ℝ}
    (hd : ∀ t ∈ Icc (a - σ) (a + w), HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Icc (a - σ) (a + w))) :
    (∫ t in a..(a + w), g t ^ 2) ≤
      (2 * w / σ) * (∫ s in (a - σ)..a, g s ^ 2) +
        2 * w * (σ + w) * (∫ t in (a - σ)..(a + w), g' t ^ 2) := by
  let g1 : ℝ → ℝ := fun u => g (a + w - u)
  let g1' : ℝ → ℝ := fun u => -g' (a + w - u)
  have hd1 : ∀ u ∈ Icc 0 (0 + w + σ), HasDerivAt g1 (g1' u) u := by
    intro u hu
    have hmem : a + w - u ∈ Icc (a - σ) (a + w) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    exact ((hd (a + w - u) hmem).comp u ((hasDerivAt_const u (a + w)).sub (hasDerivAt_id u))).congr_deriv (by dsimp only [g1']; ring)
  have hg1' : ContinuousOn g1' (Icc 0 (0 + w + σ)) := by
    refine ContinuousOn.neg (hg'.comp (continuousOn_const.sub continuousOn_id) ?_)
    intro u hu; exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hmain := slice_sq_le_adjacent hw hσ hd1 hg1'
  have hchg1 : ∫ u in (0 : ℝ)..(0 + w), g1 u ^ 2 = ∫ t in a..(a + w), g t ^ 2 := by
    have := intervalIntegral.integral_comp_sub_left (fun t => g t ^ 2) (a + w) (a := 0) (b := 0 + w)
    simpa [g1] using this
  have hchg2 : ∫ s in (0 + w)..(0 + w + σ), g1 s ^ 2 = ∫ s in (a - σ)..a, g s ^ 2 := by
    have := intervalIntegral.integral_comp_sub_left (fun t => g t ^ 2) (a + w) (a := 0 + w) (b := 0 + w + σ)
    convert this using 2 <;> ring
  have hchg3 : ∫ u in (0 : ℝ)..(0 + w + σ), g1' u ^ 2 = ∫ t in (a - σ)..(a + w), g' t ^ 2 := by
    have heq : (fun u => g1' u ^ 2) = (fun u => g' (a + w - u) ^ 2) := by ext u; simp [g1']
    rw [heq]
    have := intervalIntegral.integral_comp_sub_left (fun t => g' t ^ 2) (a + w) (a := 0) (b := 0 + w + σ)
    convert this using 2 <;> ring
  rw [hchg1, hchg2, hchg3] at hmain
  exact hmain

/-- 1D Radial Exterior Inequality (NO exp, NO r^{-1/2}, pure rational algebra + 1D FTC!):
For `β ≥ 1/2`, `1 ≤ r₀ ≤ R`, `g(R) = 0`,
`∫ r in r₀..R, r * g' r ^ 2 - (if r₀ = 1 then β * g 1 ^ 2 else 0) ≥ (-β^2 + β - 1/2) * ∫ r in r₀..R, r * g r ^ 2`. -/
lemma radial_exterior_1d {β r₀ R : ℝ} (hβ : 1 / 2 ≤ β) (hr0 : 1 ≤ r₀) (hR : r₀ ≤ R)
    {g g' : ℝ → ℝ} (hd : ∀ r ∈ Icc r₀ R, HasDerivAt g (g' r) r)
    (hg' : ContinuousOn g' (Icc r₀ R)) (hgR : g R = 0) :
    (∫ r in r₀..R, r * g' r ^ 2) - (if r₀ = 1 then β * g 1 ^ 2 else 0) ≥
      (-β ^ 2 + β - 1 / 2) * (∫ r in r₀..R, r * g r ^ 2) := by
  have hg : ContinuousOn g (Icc r₀ R) := fun r hr => (hd r hr).continuousAt.continuousWithinAt
  let γ : ℝ := β - 1 / 2
  let F : ℝ → ℝ := fun r => (-γ * r - 1 / 2) * g r ^ 2
  let F' : ℝ → ℝ := fun r => -γ * g r ^ 2 + (-γ * r - 1 / 2) * (2 * g r * g' r)
  have hFd : ∀ r ∈ Icc r₀ R, HasDerivAt F (F' r) r := by
    intro r hr
    have h1 : HasDerivAt (fun x => -γ * x - 1 / 2) (-γ) r := by
      simpa using ((hasDerivAt_id r).const_mul (-γ)).sub_const (1 / 2 : ℝ)
    have h2 : HasDerivAt (fun x => g x ^ 2) (2 * g r * g' r) r :=
      ((hd r hr).pow 2).congr_deriv (by ring)
    exact h1.mul h2
  have hF'c : ContinuousOn F' (Icc r₀ R) :=
    (continuousOn_const.mul (hg.pow 2)).add
      (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).mul
        ((continuousOn_const.mul hg).mul hg'))
  have hftc : ∫ r in r₀..R, F' r = F R - F r₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => hFd r (by rwa [uIcc_of_le hR] at hr))
      (hF'c.intervalIntegrable_of_Icc hR)
  have hFR : F R = 0 := by simp [F, hgR]
  have hpt : ∀ r ∈ Icc r₀ R,
      (-β ^ 2 + β - 1 / 2) * (r * g r ^ 2) + F' r ≤ r * g' r ^ 2 := by
    intro r hr
    have hrpos : 0 < r := by linarith [hr.1]
    have hr1 : 1 ≤ r := hr0.trans hr.1
    have hsq : 0 ≤ r * (g' r + (γ + 1 / (2 * r)) * g r) ^ 2 :=
      mul_nonneg hrpos.le (sq_nonneg _)
    have h1r : 1 / (4 * r) ≤ r / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    have hid : r * g' r ^ 2 - ((-β ^ 2 + β - 1 / 2) * (r * g r ^ 2) + F' r) =
        r * (g' r + (γ + 1 / (2 * r)) * g r) ^ 2 + (r / 4 - 1 / (4 * r)) * g r ^ 2 := by
      dsimp only [F', γ]
      field_simp [hrpos.ne']
      ring
    nlinarith [sq_nonneg (g r)]
  have hint_c : IntervalIntegrable (fun r => (-β ^ 2 + β - 1 / 2) * (r * g r ^ 2)) volume r₀ R :=
    ((continuousOn_id.mul (hg.pow 2)).intervalIntegrable_of_Icc hR).const_mul _
  have hint_lhs : IntervalIntegrable (fun r => (-β ^ 2 + β - 1 / 2) * (r * g r ^ 2) + F' r) volume r₀ R :=
    hint_c.add (hF'c.intervalIntegrable_of_Icc hR)
  have hint_rhs : IntervalIntegrable (fun r => r * g' r ^ 2) volume r₀ R :=
    (continuousOn_id.mul (hg'.pow 2)).intervalIntegrable_of_Icc hR
  have hint := intervalIntegral.integral_mono_on hR hint_lhs hint_rhs hpt
  rw [intervalIntegral.integral_add hint_c (hF'c.intervalIntegrable_of_Icc hR),
      intervalIntegral.integral_const_mul, hftc, hFR, zero_sub] at hint
  have hbd : -F r₀ ≥ if r₀ = 1 then β * g 1 ^ 2 else 0 := by
    split_ifs with h1
    · subst h1; dsimp only [F, γ]; linarith
    · dsimp only [F, γ]
      have hcoeff : 0 ≤ (β - 1 / 2) * r₀ + 1 / 2 := by nlinarith
      nlinarith [sq_nonneg (g r₀)]
  linarith

/-- Continuity and derivative of `Real.tanh`. -/
lemma continuous_tanh : Continuous Real.tanh := by
  have heq : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')

lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hdiv := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have hident : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    have := Real.cosh_sq_sub_sinh_sq x; nlinarith
  have hfun : (fun y => Real.sinh y / Real.cosh y) = Real.tanh :=
    funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
  rw [hident] at hdiv
  exact hfun ▸ hdiv

/-- 1D Cosh Ground-State Reduction on `[a, b]`:
with `ψ(t) = cosh(k * (b - t))`,
`∫_a^b g'^2 - k * tanh(k*(b-a)) * g(a)^2 = ∫_a^b ψ^2 * (g/ψ)'^2 - k^2 * ∫_a^b g^2`. -/
lemma cosh_ground_state_1d {a b k : ℝ} (hab : a ≤ b) (_hk : 0 < k) {g g' : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Icc a b)) :
    let ψ : ℝ → ℝ := fun t => Real.cosh (k * (b - t))
    let w' : ℝ → ℝ := fun t => (g' t * ψ t + k * Real.sinh (k * (b - t)) * g t) / ψ t ^ 2
    (∫ t in a..b, g' t ^ 2) - k * Real.tanh (k * (b - a)) * g a ^ 2 =
      (∫ t in a..b, ψ t ^ 2 * w' t ^ 2) - k ^ 2 * (∫ t in a..b, g t ^ 2) := by
  intro ψ w'
  have hg : ContinuousOn g (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hψpos : ∀ t, 0 < ψ t := fun t => Real.cosh_pos _
  let q : ℝ → ℝ := fun t => -k * Real.tanh (k * (b - t))
  let F : ℝ → ℝ := fun t => q t * g t ^ 2
  let F' : ℝ → ℝ := fun t => (k ^ 2 / ψ t ^ 2) * g t ^ 2 + q t * (2 * g t * g' t)
  have hqd : ∀ t : ℝ, HasDerivAt q (k ^ 2 / ψ t ^ 2) t := by
    intro t
    have hinner : HasDerivAt (fun x => k * (b - x)) (-k) t := by
      simpa using ((hasDerivAt_const t b).sub (hasDerivAt_id t)).const_mul k
    exact (((hasDerivAt_tanh (k * (b - t))).comp t hinner).const_mul (-k)).congr_deriv (by dsimp only [ψ]; ring)
  have hFd : ∀ t ∈ Icc a b, HasDerivAt F (F' t) t := by
    intro t ht
    have h2 : HasDerivAt (fun x => g x ^ 2) (2 * g t * g' t) t :=
      ((hd t ht).pow 2).congr_deriv (by ring)
    exact (hqd t).mul h2
  have hψc : Continuous ψ := Real.continuous_cosh.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hqc : Continuous q := continuous_const.mul (continuous_tanh.comp (continuous_const.mul (continuous_const.sub continuous_id)))
  have hF'c : ContinuousOn F' (Icc a b) :=
    ((continuousOn_const.div (hψc.continuousOn.pow 2) (fun t _ => (pow_pos (hψpos t) 2).ne')).mul (hg.pow 2)).add
      (hqc.continuousOn.mul ((continuousOn_const.mul hg).mul hg'))
  have hftc : ∫ t in a..b, F' t = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hFd t (by rwa [uIcc_of_le hab] at ht))
      (hF'c.intervalIntegrable_of_Icc hab)
  have hFb : F b = 0 := by simp [F, q]
  have hFa : -F a = k * Real.tanh (k * (b - a)) * g a ^ 2 := by simp [F, q]
  have hpt : ∀ t, g' t ^ 2 = ψ t ^ 2 * w' t ^ 2 - k ^ 2 * g t ^ 2 + F' t := by
    intro t
    have hc : ψ t ≠ 0 := (hψpos t).ne'
    have hcs : Real.cosh (k * (b - t)) ^ 2 - Real.sinh (k * (b - t)) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq _
    dsimp only [w', F', q, ψ]
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hc]
    linear_combination k ^ 2 * g t ^ 2 * hcs
  have hw'c : ContinuousOn (fun t => ψ t ^ 2 * w' t ^ 2) (Icc a b) := by
    refine (hψc.continuousOn.pow 2).mul (ContinuousOn.pow ?_ 2)
    refine ((hg'.mul hψc.continuousOn).add
      ((continuousOn_const.mul (Real.continuous_sinh.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mul hg)).div
      (hψc.continuousOn.pow 2) (fun t _ => (pow_pos (hψpos t) 2).ne')
  have hint_w : IntervalIntegrable (fun t => ψ t ^ 2 * w' t ^ 2) volume a b :=
    hw'c.intervalIntegrable_of_Icc hab
  have hint_g : IntervalIntegrable (fun t => k ^ 2 * g t ^ 2) volume a b :=
    ((hg.pow 2).intervalIntegrable_of_Icc hab).const_mul _
  have hint_F : IntervalIntegrable F' volume a b := hF'c.intervalIntegrable_of_Icc hab
  have heq : ∫ t in a..b, g' t ^ 2 =
      ∫ t in a..b, (ψ t ^ 2 * w' t ^ 2 - k ^ 2 * g t ^ 2 + F' t) :=
    intervalIntegral.integral_congr (fun t _ => hpt t)
  rw [heq, intervalIntegral.integral_add (hint_w.sub hint_g) hint_F,
      intervalIntegral.integral_sub hint_w hint_g,
      intervalIntegral.integral_const_mul, hftc, hFb, zero_sub, hFa]
  ring

/-- Helper: Positivity of `w_om(s) = om * sin(om s) + k * tanh(k s) * cos(om s)` on `(0, L]`
and exact Darboux-Pöschl-Teller lower bound for `G` with `G(0) = G(L) = 0`. -/
lemma poschl_teller_dirichlet {L k om : ℝ} (hL : 0 < L) (hk : 0 < k) (hω : 0 < om)
    (hωL : om * L < Real.pi / 2) {G G' : ℝ → ℝ}
    (hd : ∀ s, HasDerivAt G (G' s) s) (hG' : Continuous G')
    (hG0 : G 0 = 0) (hGL : G L = 0) :
    om ^ 2 * (∫ s in (0 : ℝ)..L, G s ^ 2) ≤
      ∫ s in (0 : ℝ)..L, (G' s ^ 2 - (2 * k ^ 2 / Real.cosh (k * s) ^ 2) * G s ^ 2) := by
  have hG : Continuous G := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  let w : ℝ → ℝ := fun s => om * Real.sin (om * s) + k * Real.tanh (k * s) * Real.cos (om * s)
  let w' : ℝ → ℝ := fun s =>
    om ^ 2 * Real.cos (om * s) + (k ^ 2 / Real.cosh (k * s) ^ 2) * Real.cos (om * s) -
      k * om * Real.tanh (k * s) * Real.sin (om * s)
  let w'' : ℝ → ℝ := fun s => (-om ^ 2 - 2 * k ^ 2 / Real.cosh (k * s) ^ 2) * w s
  have hwd : ∀ s, HasDerivAt w (w' s) s := by
    intro s
    have h1 : HasDerivAt (fun x => om * Real.sin (om * x)) (om ^ 2 * Real.cos (om * s)) s :=
      (((Real.hasDerivAt_sin (om * s)).comp s ((hasDerivAt_id s).const_mul om)).const_mul om).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x => k * Real.tanh (k * x)) (k ^ 2 / Real.cosh (k * s) ^ 2) s :=
      (((hasDerivAt_tanh (k * s)).comp s ((hasDerivAt_id s).const_mul k)).const_mul k).congr_deriv (by ring)
    have h3 : HasDerivAt (fun x => Real.cos (om * x)) (-om * Real.sin (om * s)) s :=
      ((Real.hasDerivAt_cos (om * s)).comp s ((hasDerivAt_id s).const_mul om)).congr_deriv (by ring)
    exact (h1.add (h2.mul h3)).congr_deriv (by dsimp only [w']; ring)
  have hw'd : ∀ s, HasDerivAt w' (w'' s) s := by
    intro s
    have hcpos : Real.cosh (k * s) ≠ 0 := (Real.cosh_pos _).ne'
    have h1 : HasDerivAt (fun x => om ^ 2 * Real.cos (om * x)) (-om ^ 3 * Real.sin (om * s)) s :=
      (((Real.hasDerivAt_cos (om * s)).comp s ((hasDerivAt_id s).const_mul om)).const_mul (om ^ 2)).congr_deriv (by ring)
    have hcosh2 : HasDerivAt (fun x => Real.cosh (k * x) ^ 2)
        (2 * k * Real.cosh (k * s) * Real.sinh (k * s)) s :=
      (((Real.hasDerivAt_cosh (k * s)).comp s ((hasDerivAt_id s).const_mul k)).pow 2).congr_deriv (by
        simp only [Function.comp_apply]; ring)
    have hsech2 : HasDerivAt (fun x => k ^ 2 / Real.cosh (k * x) ^ 2)
        (-2 * k ^ 3 * Real.sinh (k * s) / Real.cosh (k * s) ^ 3) s :=
      ((hasDerivAt_const s (k ^ 2)).div hcosh2 (pow_ne_zero 2 hcpos)).congr_deriv (by field_simp [hcpos]; ring)
    have hcos : HasDerivAt (fun x => Real.cos (om * x)) (-om * Real.sin (om * s)) s :=
      ((Real.hasDerivAt_cos (om * s)).comp s ((hasDerivAt_id s).const_mul om)).congr_deriv (by ring)
    have htanh : HasDerivAt (fun x => k * om * Real.tanh (k * x))
        (k ^ 2 * om / Real.cosh (k * s) ^ 2) s :=
      (((hasDerivAt_tanh (k * s)).comp s ((hasDerivAt_id s).const_mul k)).const_mul (k * om)).congr_deriv (by ring)
    have hsin : HasDerivAt (fun x => Real.sin (om * x)) (om * Real.cos (om * s)) s :=
      ((Real.hasDerivAt_sin (om * s)).comp s ((hasDerivAt_id s).const_mul om)).congr_deriv (by ring)
    exact ((h1.add (hsech2.mul hcos)).sub (htanh.mul hsin)).congr_deriv (by
      dsimp only [w'', w]; rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hcpos]; ring)
  have hw_pos : ∀ s ∈ Ioc 0 L, 0 < w s := by
    intro s hs
    have hωs0 : 0 < om * s := mul_pos hω hs.1
    have hωs1 : om * s < Real.pi / 2 := (mul_le_mul_of_nonneg_left hs.2 hω.le).trans_lt hωL
    have hsin : 0 < Real.sin (om * s) := Real.sin_pos_of_pos_of_lt_pi hωs0 (by linarith [Real.pi_pos])
    have hcos : 0 ≤ Real.cos (om * s) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hωs1.le⟩
    have htanh : 0 ≤ Real.tanh (k * s) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr (mul_pos hk hs.1).le) (Real.cosh_pos _).le
    have h1 : 0 < om * Real.sin (om * s) := mul_pos hω hsin
    have h2 : 0 ≤ k * Real.tanh (k * s) * Real.cos (om * s) :=
      mul_nonneg (mul_nonneg hk.le htanh) hcos
    linarith
  have hε_bound : ∀ ε ∈ Ioo 0 L,
      -(w' ε / w ε) * G ε ^ 2 ≤
        ∫ s in ε..L, (G' s ^ 2 - (2 * k ^ 2 / Real.cosh (k * s) ^ 2 + om ^ 2) * G s ^ 2) := by
    intro ε hε
    let F : ℝ → ℝ := fun s => (w' s / w s) * G s ^ 2
    let F' : ℝ → ℝ := fun s =>
      ((w'' s * w s - w' s ^ 2) / w s ^ 2) * G s ^ 2 + (w' s / w s) * (2 * G s * G' s)
    have hFd : ∀ s ∈ Icc ε L, HasDerivAt F (F' s) s := by
      intro s hs
      have hws : w s ≠ 0 := (hw_pos s ⟨hε.1.trans_le hs.1, hs.2⟩).ne'
      have hq : HasDerivAt (fun x => w' x / w x) ((w'' s * w s - w' s ^ 2) / w s ^ 2) s :=
        ((hw'd s).div (hwd s) hws).congr_deriv (by ring)
      have hG2 : HasDerivAt (fun x => G x ^ 2) (2 * G s * G' s) s :=
        ((hd s).pow 2).congr_deriv (by ring)
      exact hq.mul hG2
    have hwc : Continuous w := continuous_iff_continuousAt.mpr fun s => (hwd s).continuousAt
    have hw'c : Continuous w' := continuous_iff_continuousAt.mpr fun s => (hw'd s).continuousAt
    have hw''c : Continuous w'' :=
      (continuous_const.sub (continuous_const.div
        ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2)
        (fun s => (pow_pos (Real.cosh_pos _) 2).ne'))).mul hwc
    have hF'c : ContinuousOn F' (Icc ε L) := by
      have hwnz : ∀ s ∈ Icc ε L, w s ≠ 0 := fun s hs => (hw_pos s ⟨hε.1.trans_le hs.1, hs.2⟩).ne'
      have hwnz2 : ∀ s ∈ Icc ε L, w s ^ 2 ≠ 0 := fun s hs => pow_ne_zero 2 (hwnz s hs)
      refine (((hw''c.continuousOn.mul hwc.continuousOn).sub (hw'c.continuousOn.pow 2)).div
        (hwc.continuousOn.pow 2) hwnz2 |>.mul (hG.continuousOn.pow 2)).add
        ((hw'c.continuousOn.div hwc.continuousOn hwnz).mul
          ((continuousOn_const.mul hG.continuousOn).mul hG'.continuousOn))
    have hftc : ∫ s in ε..L, F' s = F L - F ε :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hFd s (by rwa [uIcc_of_le hε.2.le] at hs))
        (hF'c.intervalIntegrable_of_Icc hε.2.le)
    have hFL : F L = 0 := by simp [F, hGL]
    have hpt : ∀ s ∈ Icc ε L,
        F' s ≤ G' s ^ 2 - (2 * k ^ 2 / Real.cosh (k * s) ^ 2 + om ^ 2) * G s ^ 2 := by
      intro s hs
      have hws : w s ≠ 0 := (hw_pos s ⟨hε.1.trans_le hs.1, hs.2⟩).ne'
      have hsq : 0 ≤ (G' s - (w' s / w s) * G s) ^ 2 := sq_nonneg _
      have hid : (G' s ^ 2 - (2 * k ^ 2 / Real.cosh (k * s) ^ 2 + om ^ 2) * G s ^ 2) - F' s =
          (G' s - (w' s / w s) * G s) ^ 2 := by
        dsimp only [F', w'']
        field_simp [hws]
        ring
      linarith
    have hint_rhs : IntervalIntegrable
        (fun s => G' s ^ 2 - (2 * k ^ 2 / Real.cosh (k * s) ^ 2 + om ^ 2) * G s ^ 2) volume ε L :=
      ((hG'.pow 2).sub (((continuous_const.div
        ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2)
        (fun s => (pow_pos (Real.cosh_pos _) 2).ne')).add continuous_const).mul
        (hG.pow 2))).intervalIntegrable ε L
    have hint := intervalIntegral.integral_mono_on hε.2.le
      (hF'c.intervalIntegrable_of_Icc hε.2.le) hint_rhs hpt
    rw [hftc, hFL, zero_sub] at hint
    simpa [F] using hint
  let integrand : ℝ → ℝ := fun s =>
    G' s ^ 2 - (2 * k ^ 2 / Real.cosh (k * s) ^ 2 + om ^ 2) * G s ^ 2
  have hint_cont : Continuous integrand :=
    (hG'.pow 2).sub (((continuous_const.div
      ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2)
      (fun s => (pow_pos (Real.cosh_pos _) 2).ne')).add continuous_const).mul (hG.pow 2))
  have htend_rhs : Tendsto (fun ε => ∫ s in ε..L, integrand s) (𝓝[>] 0)
      (𝓝 (∫ s in (0 : ℝ)..L, integrand s)) := by
    have hc : Continuous (fun ε => ∫ s in ε..L, integrand s) := by
      have heq : (fun ε => ∫ s in ε..L, integrand s) = (fun ε => -(∫ s in L..ε, integrand s)) := by
        ext ε; exact intervalIntegral.integral_symm L ε
      rw [heq]
      exact (intervalIntegral.continuous_primitive (fun a b => hint_cont.intervalIntegrable a b) L).neg
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htend_lhs : Tendsto (fun ε => -(w' ε / w ε) * G ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hw0 : w 0 = 0 := by simp [w]
    have hw'0 : w' 0 = om ^ 2 + k ^ 2 := by simp [w']
    have hw'0_pos : 0 < w' 0 := by rw [hw'0]; positivity
    have hw_slope : Tendsto (fun ε => w ε / ε) (𝓝[>] 0) (𝓝 (w' 0)) := by
      have h := (hwd 0).tendsto_slope_zero_right
      simpa [hw0, smul_eq_mul, div_eq_inv_mul] using h
    have hG_slope : Tendsto (fun ε => G ε / ε) (𝓝[>] 0) (𝓝 (G' 0)) := by
      have h := (hd 0).tendsto_slope_zero_right
      simpa [hG0, smul_eq_mul, div_eq_inv_mul] using h
    have hw'_t : Tendsto w' (𝓝[>] 0) (𝓝 (w' 0)) :=
      (hw'd 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hG_t : Tendsto G (𝓝[>] 0) (𝓝 0) := by
      simpa [hG0] using (hd 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hcomb : Tendsto (fun ε => -(w' ε / (w ε / ε)) * (G ε / ε) * G ε) (𝓝[>] 0)
        (𝓝 (-(w' 0 / w' 0) * G' 0 * 0)) :=
      ((hw'_t.div hw_slope hw'0_pos.ne').neg.mul hG_slope).mul hG_t
    simp only [mul_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hεne : ε ≠ 0 := hε.ne'
    field_simp [hεne]
  have hge0 : 0 ≤ ∫ s in (0 : ℝ)..L, integrand s := by
    refine le_of_tendsto_of_tendsto htend_lhs htend_rhs ?_
    filter_upwards [Ioo_mem_nhdsGT hL] with ε hε
    exact hε_bound ε hε
  have hint1 : IntervalIntegrable (fun s => G' s ^ 2 - (2 * k ^ 2 / Real.cosh (k * s) ^ 2) * G s ^ 2)
      volume 0 L :=
    ((hG'.pow 2).sub ((continuous_const.div
      ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2)
      (fun s => (pow_pos (Real.cosh_pos _) 2).ne')).mul (hG.pow 2))).intervalIntegrable 0 L
  have hint2 : IntervalIntegrable (fun s => om ^ 2 * G s ^ 2) volume 0 L :=
    (continuous_const.mul (hG.pow 2)).intervalIntegrable 0 L
  have hsplit : ∫ s in (0 : ℝ)..L, integrand s =
      (∫ s in (0 : ℝ)..L, (G' s ^ 2 - (2 * k ^ 2 / Real.cosh (k * s) ^ 2) * G s ^ 2)) -
        om ^ 2 * (∫ s in (0 : ℝ)..L, G s ^ 2) := by
    have heq : integrand = fun s =>
        (G' s ^ 2 - (2 * k ^ 2 / Real.cosh (k * s) ^ 2) * G s ^ 2) - om ^ 2 * G s ^ 2 := by
      ext s; dsimp only [integrand]; ring
    rw [heq, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul]
  linarith

/-- 1D Darboux / Pöschl-Teller Weighted Poincaré Inequality on `[a, b]`:
with `ψ(t) = cosh(k * (b - t))`, `L = b - a > 0`, and `∫_a^b ψ(t)^2 * h(t) = 0`,
`∫_a^b ψ(t)^2 * h'(t)^2 ≥ (k^2 + 9 / (4 * L^2)) * ∫_a^b ψ(t)^2 * h(t)^2`. -/
lemma weighted_poincare_1d {a b k : ℝ} (hab : a < b) (hk : 0 < k) {h h' : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt h (h' t) t) (hh' : Continuous h')
    (hmean : ∫ t in a..b, Real.cosh (k * (b - t)) ^ 2 * h t = 0) :
    let ψ : ℝ → ℝ := fun t => Real.cosh (k * (b - t))
    (k ^ 2 + 9 / (4 * (b - a) ^ 2)) * (∫ t in a..b, ψ t ^ 2 * h t ^ 2) ≤
      ∫ t in a..b, ψ t ^ 2 * h' t ^ 2 := by
  intro ψ
  set L := b - a with hL_def
  have hL : 0 < L := sub_pos.mpr hab
  set om := 3 / (2 * L) with hω_def
  have hω : 0 < om := div_pos (by norm_num) (by linarith)
  have hω2 : om ^ 2 = 9 / (4 * L ^ 2) := by dsimp only [om]; ring
  have hωL : om * L < Real.pi / 2 := by
    have : om * L = 3 / 2 := by dsimp only [om]; field_simp [hL.ne']
    linarith [Real.pi_gt_three]
  have hh : Continuous h := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hψc : Continuous ψ := Real.continuous_cosh.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hψpos : ∀ t, 0 < ψ t := fun t => Real.cosh_pos _
  let H : ℝ → ℝ := fun t => ∫ s in a..t, ψ s ^ 2 * h s
  have hψ2h_c : Continuous (fun s => ψ s ^ 2 * h s) := (hψc.pow 2).mul hh
  have hHd : ∀ t, HasDerivAt H (ψ t ^ 2 * h t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right
      (hψ2h_c.intervalIntegrable a t)
      (hψ2h_c.stronglyMeasurableAtFilter volume (𝓝 t))
      hψ2h_c.continuousAt
  have hHc : Continuous H := continuous_iff_continuousAt.mpr fun t => (hHd t).continuousAt
  have hHa : H a = 0 := intervalIntegral.integral_same
  have hHb : H b = 0 := hmean
  have hibp : ∫ t in a..b, ψ t ^ 2 * h t ^ 2 = -(∫ t in a..b, H t * h' t) := by
    have hprod : ∀ t, HasDerivAt (fun x => H x * h x) (ψ t ^ 2 * h t ^ 2 + H t * h' t) t := fun t =>
      ((hHd t).mul (hd t)).congr_deriv (by ring)
    have hi1 : IntervalIntegrable (fun t => ψ t ^ 2 * h t ^ 2) volume a b :=
      ((hψc.pow 2).mul (hh.pow 2)).intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun t => H t * h' t) volume a b :=
      (hHc.mul hh').intervalIntegrable a b
    have hftc : ∫ t in a..b, (ψ t ^ 2 * h t ^ 2 + H t * h' t) = H b * h b - H a * h a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hprod t) (hi1.add hi2)
    rw [intervalIntegral.integral_add hi1 hi2, hHb, hHa] at hftc
    linarith
  have hcs : (∫ t in a..b, ψ t ^ 2 * h t ^ 2) ^ 2 ≤
      (∫ t in a..b, ψ t ^ 2 * h' t ^ 2) * (∫ t in a..b, H t ^ 2 / ψ t ^ 2) := by
    have h1 := intervalIntegral_mul_sq_le hab.le
      (f := fun t => ψ t * h' t) (g := fun t => H t / ψ t)
      (hψc.mul hh').continuousOn
      (hHc.div hψc (fun t => (hψpos t).ne')).continuousOn
    have hfg : (fun t => (ψ t * h' t) * (H t / ψ t)) = fun t => H t * h' t := by
      ext t; have hc := (hψpos t).ne'; field_simp [hc]
    have hf2 : (fun t => (ψ t * h' t) ^ 2) = fun t => ψ t ^ 2 * h' t ^ 2 := by ext t; ring
    have hg2 : (fun t => (H t / ψ t) ^ 2) = fun t => H t ^ 2 / ψ t ^ 2 := by ext t; ring
    rw [hfg, hf2, hg2] at h1
    rw [hibp, neg_sq]
    exact h1
  let G : ℝ → ℝ := fun s => H (b - s) / Real.cosh (k * s)
  let G' : ℝ → ℝ := fun s =>
    -Real.cosh (k * s) * h (b - s) - k * Real.tanh (k * s) * G s
  have hGd : ∀ s, HasDerivAt G (G' s) s := by
    intro s
    have hc : Real.cosh (k * s) ≠ 0 := (Real.cosh_pos _).ne'
    have hHbs : HasDerivAt (fun x => H (b - x)) (-Real.cosh (k * s) ^ 2 * h (b - s)) s :=
      ((hHd (b - s)).comp s ((hasDerivAt_const s b).sub (hasDerivAt_id s))).congr_deriv (by
        dsimp only [ψ]; ring_nf)
    have hcs : HasDerivAt (fun x => Real.cosh (k * x)) (k * Real.sinh (k * s)) s :=
      ((Real.hasDerivAt_cosh (k * s)).comp s ((hasDerivAt_id s).const_mul k)).congr_deriv (by ring)
    exact (hHbs.div hcs hc).congr_deriv (by
      dsimp only [G', G]; rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hc])
  have hG'c : Continuous G' :=
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).neg.mul
      (hh.comp (continuous_const.sub continuous_id))).sub
      ((continuous_const.mul (continuous_tanh.comp (continuous_const.mul continuous_id))).mul
        ((hHc.comp (continuous_const.sub continuous_id)).div
          (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
          (fun s => (Real.cosh_pos _).ne')))
  have hG0 : G 0 = 0 := by simp [G, hHb]
  have hGL : G L = 0 := by simp [G, L, hHa]
  have hsuper : ∫ t in a..b, ψ t ^ 2 * h t ^ 2 =
      (∫ s in (0 : ℝ)..L, (G' s ^ 2 - (2 * k ^ 2 / Real.cosh (k * s) ^ 2) * G s ^ 2)) +
        k ^ 2 * (∫ s in (0 : ℝ)..L, G s ^ 2) := by
    have hchg : ∫ t in a..b, ψ t ^ 2 * h t ^ 2 =
        ∫ s in (0 : ℝ)..L, Real.cosh (k * s) ^ 2 * h (b - s) ^ 2 := by
      have := intervalIntegral.integral_comp_sub_left (fun t => ψ t ^ 2 * h t ^ 2) b (a := 0) (b := L)
      have hba : b - L = a := by dsimp only [L]; ring
      have hb0 : b - 0 = b := sub_zero b
      rw [hba, hb0] at this
      rw [← this]
      refine intervalIntegral.integral_congr (fun s _ => ?_)
      dsimp only [ψ]; ring_nf
    rw [hchg]
    let Q : ℝ → ℝ := fun s => k * Real.tanh (k * s) * G s ^ 2
    let Q' : ℝ → ℝ := fun s =>
      (k ^ 2 / Real.cosh (k * s) ^ 2) * G s ^ 2 + k * Real.tanh (k * s) * (2 * G s * G' s)
    have hQd : ∀ s, HasDerivAt Q (Q' s) s := by
      intro s
      have h1 : HasDerivAt (fun x => k * Real.tanh (k * x)) (k ^ 2 / Real.cosh (k * s) ^ 2) s :=
        (((hasDerivAt_tanh (k * s)).comp s ((hasDerivAt_id s).const_mul k)).const_mul k).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x => G x ^ 2) (2 * G s * G' s) s :=
        ((hGd s).pow 2).congr_deriv (by ring)
      exact h1.mul h2
    have hGc : Continuous G := continuous_iff_continuousAt.mpr fun s => (hGd s).continuousAt
    have hQ'c : Continuous Q' :=
      ((continuous_const.div ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2)
        (fun s => (pow_pos (Real.cosh_pos _) 2).ne')).mul (hGc.pow 2)).add
        ((continuous_const.mul (continuous_tanh.comp (continuous_const.mul continuous_id))).mul
          ((continuous_const.mul hGc).mul hG'c))
    have hQ0 : ∫ s in (0 : ℝ)..L, Q' s = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hQd s)
            (hQ'c.intervalIntegrable 0 L)]
      simp [Q, hG0, hGL]
    have hpt : ∀ s, Real.cosh (k * s) ^ 2 * h (b - s) ^ 2 =
        (G' s ^ 2 - (2 * k ^ 2 / Real.cosh (k * s) ^ 2) * G s ^ 2) +
          k ^ 2 * G s ^ 2 + Q' s := by
      intro s
      have hc : Real.cosh (k * s) ≠ 0 := (Real.cosh_pos _).ne'
      have hcs : Real.cosh (k * s) ^ 2 - Real.sinh (k * s) ^ 2 = 1 :=
        Real.cosh_sq_sub_sinh_sq _
      have hG'eq : Real.cosh (k * s) * h (b - s) = -(G' s + k * Real.tanh (k * s) * G s) := by
        dsimp only [G']; ring
      have hsq : Real.cosh (k * s) ^ 2 * h (b - s) ^ 2 =
          (G' s + k * Real.tanh (k * s) * G s) ^ 2 := by
        calc Real.cosh (k * s) ^ 2 * h (b - s) ^ 2
            = (Real.cosh (k * s) * h (b - s)) ^ 2 := by ring
          _ = (-(G' s + k * Real.tanh (k * s) * G s)) ^ 2 := by rw [hG'eq]
          _ = (G' s + k * Real.tanh (k * s) * G s) ^ 2 := neg_sq _
      rw [hsq]
      dsimp only [Q', G]
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [hc]
      linear_combination -k ^ 2 * H (b - s) ^ 2 * hcs
    have hi1 : IntervalIntegrable (fun s => G' s ^ 2 - (2 * k ^ 2 / Real.cosh (k * s) ^ 2) * G s ^ 2)
        volume 0 L :=
      ((hG'c.pow 2).sub ((continuous_const.div
        ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2)
        (fun s => (pow_pos (Real.cosh_pos _) 2).ne')).mul (hGc.pow 2))).intervalIntegrable 0 L
    have hi2 : IntervalIntegrable (fun s => k ^ 2 * G s ^ 2) volume 0 L :=
      (continuous_const.mul (hGc.pow 2)).intervalIntegrable 0 L
    have hi3 : IntervalIntegrable Q' volume 0 L := hQ'c.intervalIntegrable 0 L
    rw [intervalIntegral.integral_congr (fun s _ => hpt s),
        intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, hQ0, add_zero]
  have hpt_bd := poschl_teller_dirichlet hL hk hω hωL hGd hG'c hG0 hGL
  have hG2_eq : ∫ s in (0 : ℝ)..L, G s ^ 2 = ∫ t in a..b, H t ^ 2 / ψ t ^ 2 := by
    have := intervalIntegral.integral_comp_sub_left (fun t => H t ^ 2 / ψ t ^ 2) b (a := 0) (b := L)
    have hba : b - L = a := by dsimp only [L]; ring
    have hb0 : b - 0 = b := sub_zero b
    rw [hba, hb0] at this
    rw [← this]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    dsimp only [G, ψ]; ring_nf
  have hbound : (k ^ 2 + om ^ 2) * (∫ t in a..b, H t ^ 2 / ψ t ^ 2) ≤
      ∫ t in a..b, ψ t ^ 2 * h t ^ 2 := by
    rw [← hG2_eq, hsuper]; linarith
  set I := ∫ t in a..b, ψ t ^ 2 * h t ^ 2
  set J := ∫ t in a..b, ψ t ^ 2 * h' t ^ 2
  set K := ∫ t in a..b, H t ^ 2 / ψ t ^ 2
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg hab.le (fun t _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hJ_nn : 0 ≤ J := intervalIntegral.integral_nonneg hab.le (fun t _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hkw_pos : 0 < k ^ 2 + om ^ 2 := by positivity
  rw [← hω2]
  by_cases hI0 : I = 0
  · rw [hI0, mul_zero]; exact hJ_nn
  · have hIpos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hI0)
    have hmul : (k ^ 2 + om ^ 2) * I ^ 2 ≤ J * I := by
      calc (k ^ 2 + om ^ 2) * I ^ 2
          ≤ (k ^ 2 + om ^ 2) * (J * K) := mul_le_mul_of_nonneg_left hcs hkw_pos.le
        _ = J * ((k ^ 2 + om ^ 2) * K) := by ring
        _ ≤ J * I := mul_le_mul_of_nonneg_left hbound hJ_nn
    nlinarith

/-- 2D Product Weighted Poincaré Inequality on `[a, b] × [a, b]` (Pythagoras + Jensen + 1D):
For globally `C^1` function `w : ℝ × ℝ → ℝ` with partial derivatives `wx, wy` and
weighted mean `∫ y in a..b, ∫ x in a..b, ψ x ^ 2 * ψ y ^ 2 * w (x, y) = 0`,
`∫ y in a..b, ∫ x in a..b, ψ x ^ 2 * ψ y ^ 2 * (wx (x, y) ^ 2 + wy (x, y) ^ 2) ≥
  (k^2 + 9/(4*(b-a)^2)) * ∫ y in a..b, ∫ x in a..b, ψ x ^ 2 * ψ y ^ 2 * w (x, y) ^ 2`. -/
lemma weighted_poincare_2d_square {a b k : ℝ} (hab : a < b) (hk : 0 < k)
    {w wx wy : ℝ × ℝ → ℝ}
    (hdx : ∀ x y, HasDerivAt (fun t => w (t, y)) (wx (x, y)) x)
    (hdy : ∀ x y, HasDerivAt (fun t => w (x, t)) (wy (x, y)) y)
    (hwc : Continuous w) (hwxc : Continuous wx) (hwyc : Continuous wy)
    (hmean : ∫ y in a..b, ∫ x in a..b,
      Real.cosh (k * (b - x)) ^ 2 * Real.cosh (k * (b - y)) ^ 2 * w (x, y) = 0) :
    let ψ : ℝ → ℝ := fun t => Real.cosh (k * (b - t))
    (k ^ 2 + 9 / (4 * (b - a) ^ 2)) *
      (∫ y in a..b, ∫ x in a..b, ψ x ^ 2 * ψ y ^ 2 * w (x, y) ^ 2) ≤
      ∫ y in a..b, ∫ x in a..b, ψ x ^ 2 * ψ y ^ 2 * (wx (x, y) ^ 2 + wy (x, y) ^ 2) := by
  intro ψ
  set Λ := k ^ 2 + 9 / (4 * (b - a) ^ 2)
  have hψc : Continuous ψ := Real.continuous_cosh.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hψpos : ∀ t, 0 < ψ t := fun t => Real.cosh_pos _
  -- Normalizing constant Z = ∫_a^b ψ(x)^2 dx > 0
  set Z := ∫ x in a..b, ψ x ^ 2
  have hZpos : 0 < Z :=
    intervalIntegral.integral_pos hab (hψc.pow 2).continuousOn
      (fun x _ => sq_nonneg (ψ x)) ⟨a, left_mem_Icc.mpr hab.le, pow_pos (hψpos a) 2⟩
  -- x-average wbar(y) = (1/Z) ∫_a^b ψ(x)^2 w(x, y) dx
  let wbar : ℝ → ℝ := fun y => (∫ x in a..b, ψ x ^ 2 * w (x, y)) / Z
  let wbar' : ℝ → ℝ := fun y => (∫ x in a..b, ψ x ^ 2 * wy (x, y)) / Z
  -- Differentiate under the integral sign using `hasDerivAt_integral_of_dominated_loc_of_deriv_le`
  have hwbar_d : ∀ y, HasDerivAt wbar (wbar' y) y := by
    intro y₀
    -- On compact [a, b] × [y₀ - 1, y₀ + 1], |ψ(x)^2 * wy(x, y)| is bounded by a constant M!
    have hcomp_set : IsCompact (Icc a b ×ˢ Icc (y₀ - 1) (y₀ + 1)) :=
      isCompact_Icc.prod isCompact_Icc
    have hcont_F' : Continuous (fun p : ℝ × ℝ => ψ p.1 ^ 2 * wy p) :=
      ((hψc.comp continuous_fst).pow 2).mul hwyc
    obtain ⟨M, hM⟩ := hcomp_set.exists_bound_of_continuousOn hcont_F'.continuousOn
    have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume)
      (F := fun y x => ψ x ^ 2 * w (x, y))
      (F' := fun y x => ψ x ^ 2 * wy (x, y))
      (bound := fun _ => max M 0)
      (s := Ioo (y₀ - 1) (y₀ + 1))
      (x₀ := y₀)
      (Ioo_mem_nhds (by linarith) (by linarith))
      (Eventually.of_forall fun y =>
        ((hψc.pow 2).mul (hwc.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
      (((hψc.pow 2).mul (hwc.comp (continuous_id.prodMk continuous_const))).intervalIntegrable a b)
      (((hψc.pow 2).mul (hwyc.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
      (Eventually.of_forall fun x hx => fun y hy => by
        have hx' : x ∈ Icc a b := by
          rw [uIoc_of_le hab.le] at hx; exact ⟨hx.1.le, hx.2⟩
        have hy' : y ∈ Icc (y₀ - 1) (y₀ + 1) := ⟨hy.1.le, hy.2.le⟩
        exact (hM (x, y) ⟨hx', hy'⟩).trans (le_max_left M 0))
      intervalIntegrable_const
      (Eventually.of_forall fun x _ => fun y _ => (hdy x y).const_mul (ψ x ^ 2))
    exact hmain.2.div_const Z
  have hwbar'_c : Continuous wbar' := by
    refine Continuous.div_const ?_ Z
    -- Parametric continuity of ∫ x in a..b, ψ x ^ 2 * wy (x, y)
    have hcont : Continuous (fun p : ℝ × ℝ => ψ p.2 ^ 2 * wy (p.2, p.1)) :=
      ((hψc.comp continuous_snd).pow 2).mul
        (hwyc.comp (continuous_snd.prodMk continuous_fst))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont a b
  -- Step 1: For each fixed y, apply 1D weighted Poincaré to x ↦ w(x, y) - wbar(y)
  have hx_poinc : ∀ y,
      Λ * (∫ x in a..b, ψ x ^ 2 * (w (x, y) - wbar y) ^ 2) ≤
        ∫ x in a..b, ψ x ^ 2 * wx (x, y) ^ 2 := by
    intro y
    have hmean_y : ∫ x in a..b, ψ x ^ 2 * (w (x, y) - wbar y) = 0 := by
      have hi1 : IntervalIntegrable (fun x => ψ x ^ 2 * w (x, y)) volume a b :=
        ((hψc.pow 2).mul (hwc.comp (continuous_id.prodMk continuous_const))).intervalIntegrable a b
      have hi2 : IntervalIntegrable (fun x => wbar y * ψ x ^ 2) volume a b :=
        (continuous_const.mul (hψc.pow 2)).intervalIntegrable a b
      have heq : (fun x => ψ x ^ 2 * (w (x, y) - wbar y)) =
          fun x => ψ x ^ 2 * w (x, y) - wbar y * ψ x ^ 2 := by ext x; ring
      rw [heq, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
      dsimp only [wbar]; field_simp [hZpos.ne']; ring
    have hd_y : ∀ x, HasDerivAt (fun t => w (t, y) - wbar y) (wx (x, y)) x := fun x => by
      simpa using (hdx x y).sub_const (wbar y)
    exact weighted_poincare_1d hab hk hd_y
      (hwxc.comp (continuous_id.prodMk continuous_const)) hmean_y
  -- Step 2: Pythagoras in x for each fixed y:
  -- ∫ ψ(x)^2 w(x, y)^2 = ∫ ψ(x)^2 (w(x, y) - wbar y)^2 + Z * wbar(y)^2
  have hpyth : ∀ y,
      ∫ x in a..b, ψ x ^ 2 * w (x, y) ^ 2 =
        (∫ x in a..b, ψ x ^ 2 * (w (x, y) - wbar y) ^ 2) + Z * wbar y ^ 2 := by
    intro y
    have hi1 : IntervalIntegrable (fun x => ψ x ^ 2 * (w (x, y) - wbar y) ^ 2) volume a b :=
      ((hψc.pow 2).mul (((hwc.comp (continuous_id.prodMk continuous_const)).sub continuous_const).pow 2)).intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun x => (2 * wbar y) * (ψ x ^ 2 * w (x, y))) volume a b :=
      (continuous_const.mul ((hψc.pow 2).mul (hwc.comp (continuous_id.prodMk continuous_const)))).intervalIntegrable a b
    have hi3 : IntervalIntegrable (fun x => wbar y ^ 2 * ψ x ^ 2) volume a b :=
      (continuous_const.mul (hψc.pow 2)).intervalIntegrable a b
    have heq : (fun x => ψ x ^ 2 * w (x, y) ^ 2) =
        fun x => ψ x ^ 2 * (w (x, y) - wbar y) ^ 2 +
          (2 * wbar y) * (ψ x ^ 2 * w (x, y)) - wbar y ^ 2 * ψ x ^ 2 := by
      ext x; ring
    rw [heq, intervalIntegral.integral_sub (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hZw : ∫ x in a..b, ψ x ^ 2 * w (x, y) = Z * wbar y := by
      dsimp only [wbar]; field_simp [hZpos.ne']
    rw [hZw]; ring
  -- Step 3: Jensen in x for each fixed y: Z * wbar'(y)^2 ≤ ∫_a^b ψ(x)^2 wy(x, y)^2
  have hjensen : ∀ y, Z * wbar' y ^ 2 ≤ ∫ x in a..b, ψ x ^ 2 * wy (x, y) ^ 2 := by
    intro y
    have hcs := intervalIntegral_mul_sq_le hab.le
      (f := fun x => ψ x) (g := fun x => ψ x * wy (x, y))
      hψc.continuousOn
      (hψc.mul (hwyc.comp (continuous_id.prodMk continuous_const))).continuousOn
    have hfg : (fun x => ψ x * (ψ x * wy (x, y))) = fun x => ψ x ^ 2 * wy (x, y) := by ext x; ring
    have hg2 : (fun x => (ψ x * wy (x, y)) ^ 2) = fun x => ψ x ^ 2 * wy (x, y) ^ 2 := by ext x; ring
    rw [hfg, hg2] at hcs
    have hZw' : ∫ x in a..b, ψ x ^ 2 * wy (x, y) = Z * wbar' y := by
      dsimp only [wbar']; field_simp [hZpos.ne']
    rw [hZw'] at hcs
    nlinarith
  -- Step 4: 1D weighted Poincaré for wbar(y)
  have hwbar_mean : ∫ y in a..b, ψ y ^ 2 * wbar y = 0 := by
    have h0 : ∫ y in a..b, ψ y ^ 2 * (∫ x in a..b, ψ x ^ 2 * w (x, y)) = 0 := by
      have heq : (fun y => ψ y ^ 2 * (∫ x in a..b, ψ x ^ 2 * w (x, y))) =
          fun y => ∫ x in a..b, ψ x ^ 2 * ψ y ^ 2 * w (x, y) := by
        ext y
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun x _ => by ring)
      rw [heq]; exact hmean
    have heq2 : (fun y => ψ y ^ 2 * wbar y) =
        fun y => (1 / Z) * (ψ y ^ 2 * (∫ x in a..b, ψ x ^ 2 * w (x, y))) := by
      ext y; dsimp only [wbar]; ring
    rw [heq2, intervalIntegral.integral_const_mul, h0, mul_zero]
  have hy_poinc : Λ * (∫ y in a..b, ψ y ^ 2 * wbar y ^ 2) ≤
      ∫ y in a..b, ψ y ^ 2 * wbar' y ^ 2 :=
    weighted_poincare_1d hab hk hwbar_d hwbar'_c hwbar_mean
  -- Step 5: Combine and integrate over y ∈ [a, b]!
  have hwb_c : Continuous wbar := continuous_iff_continuousAt.mpr fun y => (hwbar_d y).continuousAt
  have hcont_x_res : Continuous (fun y => ψ y ^ 2 * (∫ x in a..b, ψ x ^ 2 * (w (x, y) - wbar y) ^ 2)) := by
    refine (hψc.pow 2).mul ?_
    have hc : Continuous (fun p : ℝ × ℝ => ψ p.2 ^ 2 * (w (p.2, p.1) - wbar p.1) ^ 2) :=
      ((hψc.comp continuous_snd).pow 2).mul
        (((hwc.comp (continuous_snd.prodMk continuous_fst)).sub (hwb_c.comp continuous_fst)).pow 2)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc a b
  have hcont_wx : Continuous (fun y => ψ y ^ 2 * (∫ x in a..b, ψ x ^ 2 * wx (x, y) ^ 2)) := by
    refine (hψc.pow 2).mul ?_
    have hc : Continuous (fun p : ℝ × ℝ => ψ p.2 ^ 2 * wx (p.2, p.1) ^ 2) :=
      ((hψc.comp continuous_snd).pow 2).mul ((hwxc.comp (continuous_snd.prodMk continuous_fst)).pow 2)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc a b
  have hcont_wy : Continuous (fun y => ψ y ^ 2 * (∫ x in a..b, ψ x ^ 2 * wy (x, y) ^ 2)) := by
    refine (hψc.pow 2).mul ?_
    have hc : Continuous (fun p : ℝ × ℝ => ψ p.2 ^ 2 * wy (p.2, p.1) ^ 2) :=
      ((hψc.comp continuous_snd).pow 2).mul ((hwyc.comp (continuous_snd.prodMk continuous_fst)).pow 2)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc a b
  have hstep1 : Λ * (∫ y in a..b, ψ y ^ 2 * (∫ x in a..b, ψ x ^ 2 * (w (x, y) - wbar y) ^ 2)) ≤
      ∫ y in a..b, ψ y ^ 2 * (∫ x in a..b, ψ x ^ 2 * wx (x, y) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab.le
      ((continuous_const.mul hcont_x_res).intervalIntegrable a b)
      (hcont_wx.intervalIntegrable a b) (fun y _ => ?_)
    have := mul_le_mul_of_nonneg_left (hx_poinc y) (sq_nonneg (ψ y))
    linarith
  have hstep2 : Λ * (Z * (∫ y in a..b, ψ y ^ 2 * wbar y ^ 2)) ≤
      ∫ y in a..b, ψ y ^ 2 * (∫ x in a..b, ψ x ^ 2 * wy (x, y) ^ 2) := by
    have h1 : Λ * (Z * (∫ y in a..b, ψ y ^ 2 * wbar y ^ 2)) ≤
        Z * (∫ y in a..b, ψ y ^ 2 * wbar' y ^ 2) := by
      have := mul_le_mul_of_nonneg_left hy_poinc hZpos.le
      linarith
    have h2 : Z * (∫ y in a..b, ψ y ^ 2 * wbar' y ^ 2) ≤
        ∫ y in a..b, ψ y ^ 2 * (∫ x in a..b, ψ x ^ 2 * wy (x, y) ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab.le
        ((continuous_const.mul ((hψc.pow 2).mul (hwbar'_c.pow 2))).intervalIntegrable a b)
        (hcont_wy.intervalIntegrable a b) (fun y _ => ?_)
      have := mul_le_mul_of_nonneg_left (hjensen y) (sq_nonneg (ψ y))
      linarith
    exact h1.trans h2
  -- Rewrite LHS and RHS cleanly
  have hlhs : ∫ y in a..b, ∫ x in a..b, ψ x ^ 2 * ψ y ^ 2 * w (x, y) ^ 2 =
      (∫ y in a..b, ψ y ^ 2 * (∫ x in a..b, ψ x ^ 2 * (w (x, y) - wbar y) ^ 2)) +
        Z * (∫ y in a..b, ψ y ^ 2 * wbar y ^ 2) := by
    have heq : (fun y => ∫ x in a..b, ψ x ^ 2 * ψ y ^ 2 * w (x, y) ^ 2) =
        fun y => ψ y ^ 2 * (∫ x in a..b, ψ x ^ 2 * (w (x, y) - wbar y) ^ 2) +
          Z * (ψ y ^ 2 * wbar y ^ 2) := by
      ext y
      have h1 : ∫ x in a..b, ψ x ^ 2 * ψ y ^ 2 * w (x, y) ^ 2 =
          ψ y ^ 2 * (∫ x in a..b, ψ x ^ 2 * w (x, y) ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr (fun x _ => by ring)
      rw [h1, hpyth y]; ring
    have hi_z : IntervalIntegrable (fun y => Z * (ψ y ^ 2 * wbar y ^ 2)) volume a b :=
      (continuous_const.mul ((hψc.pow 2).mul (hwb_c.pow 2))).intervalIntegrable a b
    rw [heq, intervalIntegral.integral_add (hcont_x_res.intervalIntegrable a b) hi_z,
        intervalIntegral.integral_const_mul]
  have hrhs : ∫ y in a..b, ∫ x in a..b, ψ x ^ 2 * ψ y ^ 2 * (wx (x, y) ^ 2 + wy (x, y) ^ 2) =
      (∫ y in a..b, ψ y ^ 2 * (∫ x in a..b, ψ x ^ 2 * wx (x, y) ^ 2)) +
        (∫ y in a..b, ψ y ^ 2 * (∫ x in a..b, ψ x ^ 2 * wy (x, y) ^ 2)) := by
    have heq : (fun y => ∫ x in a..b, ψ x ^ 2 * ψ y ^ 2 * (wx (x, y) ^ 2 + wy (x, y) ^ 2)) =
        fun y => ψ y ^ 2 * (∫ x in a..b, ψ x ^ 2 * wx (x, y) ^ 2) +
          ψ y ^ 2 * (∫ x in a..b, ψ x ^ 2 * wy (x, y) ^ 2) := by
      ext y
      have hi1 : IntervalIntegrable (fun x => ψ x ^ 2 * ψ y ^ 2 * wx (x, y) ^ 2) volume a b :=
        (((hψc.pow 2).mul continuous_const).mul
          ((hwxc.comp (continuous_id.prodMk continuous_const)).pow 2)).intervalIntegrable a b
      have hi2 : IntervalIntegrable (fun x => ψ x ^ 2 * ψ y ^ 2 * wy (x, y) ^ 2) volume a b :=
        (((hψc.pow 2).mul continuous_const).mul
          ((hwyc.comp (continuous_id.prodMk continuous_const)).pow 2)).intervalIntegrable a b
      have hsplit : (fun x => ψ x ^ 2 * ψ y ^ 2 * (wx (x, y) ^ 2 + wy (x, y) ^ 2)) =
          fun x => ψ x ^ 2 * ψ y ^ 2 * wx (x, y) ^ 2 + ψ x ^ 2 * ψ y ^ 2 * wy (x, y) ^ 2 := by
        ext x; ring
      rw [hsplit, intervalIntegral.integral_add hi1 hi2,
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      congr 1 <;> exact intervalIntegral.integral_congr (fun x _ => by ring)
    rw [heq, intervalIntegral.integral_add (hcont_wx.intervalIntegrable a b)
          (hcont_wy.intervalIntegrable a b)]
  rw [hlhs, hrhs]
  linarith

end RobinDisproof.OneDim
end

section
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace RobinDisproof.SmoothDomainMod

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def vec2 (x y : ℝ) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

noncomputable def polarPt (r θ : ℝ) : Plane := vec2 (r * Real.cos θ) (r * Real.sin θ)

@[simp] lemma vec2_zero (x y : ℝ) : vec2 x y 0 = x := rfl
@[simp] lemma vec2_one (x y : ℝ) : vec2 x y 1 = y := rfl

lemma plane_eta (p : Plane) : vec2 (p 0) (p 1) = p := by
  ext i; fin_cases i <;> rfl

lemma norm_vec2_sq (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, vec2]

lemma norm_vec2 (x y : ℝ) : ‖vec2 x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (vec2 x y)), norm_vec2_sq]

lemma norm_plane_sq (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← plane_eta p, norm_vec2_sq]; simp

lemma norm_polarPt_of_nonneg {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polarPt r θ‖ = r := by
  rw [polarPt, norm_vec2]
  have h : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    have := Real.cos_sq_add_sin_sq θ; nlinarith
  rw [h, Real.sqrt_sq hr]

/-- Angle of a vector `v : Plane` via `Complex.arg`. -/
noncomputable def planeArg (v : Plane) : ℝ :=
  Complex.arg ⟨v 0, v 1⟩

lemma planeArg_polarPt {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ∃ k : ℤ, planeArg (polarPt r θ) = θ + k * (2 * Real.pi) := by
  -- Use Complex.exp (θ * I) * r = ⟨r cos θ, r sin θ⟩
  let z : ℂ := ⟨(polarPt r θ) 0, (polarPt r θ) 1⟩
  have hz : z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp [z, polarPt, Complex.exp_mul_I, Complex.cos_ofReal_re]
    · simp [z, polarPt, Complex.exp_mul_I, Complex.sin_ofReal_re]
  have harg : z.arg = (Complex.exp ((θ : ℂ) * Complex.I)).arg := by
    rw [hz, Complex.arg_real_mul _ hr]
  -- Complex.arg_exp_mul_I gives the exact 2π shift
  have h1 : Complex.exp ((z.arg : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [harg]
    have hnorm : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have h := Complex.norm_mul_exp_arg_mul_I (Complex.exp ((θ : ℂ) * Complex.I))
    rw [hnorm, Complex.ofReal_one, one_mul] at h
    exact h
  rw [Complex.exp_eq_exp_iff_exists_int] at h1
  obtain ⟨k, hk⟩ := h1
  refine ⟨k, ?_⟩
  have hre : (z.arg : ℂ) * Complex.I = ((θ + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast; linear_combination hk
  have h2 := mul_right_cancel₀ Complex.I_ne_zero hre
  exact Complex.ofReal_injective h2

lemma planeArg_smul_pos {t : ℝ} (ht : 0 < t) (v : Plane) :
    planeArg (t • v) = planeArg v := by
  dsimp only [planeArg]
  have h : (⟨(t • v) 0, (t • v) 1⟩ : ℂ) = (t : ℂ) * ⟨v 0, v 1⟩ := by
    apply Complex.ext <;> simp
  rw [h, Complex.arg_real_mul _ ht]

lemma polarPt_planeArg (v : Plane) : polarPt ‖v‖ (planeArg v) = v := by
  let z : ℂ := ⟨v 0, v 1⟩
  have hznorm : ‖z‖ = ‖v‖ := by
    have h1 : ‖z‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [z, sq]
    have h2 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := norm_plane_sq v
    nlinarith [norm_nonneg z, norm_nonneg v]
  ext i; fin_cases i
  · simp only [polarPt, planeArg, ← hznorm]
    exact Complex.norm_mul_cos_arg z
  · simp only [polarPt, planeArg, ← hznorm]
    exact Complex.norm_mul_sin_arg z

/-- Star-shaped polar domain `{p | p = c ∨ ‖p - c‖ < ρ (planeArg (p - c))}`. -/
def polarDomain (c : Plane) (ρ : ℝ → ℝ) : Set Plane :=
  {p : Plane | p = c ∨ ‖p - c‖ < ρ (planeArg (p - c))}

/-- Affine isometry `rotChart c θ₀ : Plane ≃ᵃⁱ[ℝ] Plane` sending `c` to `0` and
`c + polarPt r θ` to `(r * sin (θ - θ₀), -r * cos (θ - θ₀))`. -/
noncomputable def rotLinear (θ₀ : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun v := vec2 (-v 0 * Real.sin θ₀ + v 1 * Real.cos θ₀) (-v 0 * Real.cos θ₀ - v 1 * Real.sin θ₀)
  map_add' u v := by ext i; fin_cases i <;> simp [vec2] <;> ring
  map_smul' t v := by ext i; fin_cases i <;> simp [vec2] <;> ring

noncomputable def rotLinearEquiv (θ₀ : ℝ) : Plane ≃ₗᵢ[ℝ] Plane where
  toFun v := vec2 (-v 0 * Real.sin θ₀ + v 1 * Real.cos θ₀) (-v 0 * Real.cos θ₀ - v 1 * Real.sin θ₀)
  map_add' u v := by ext i; fin_cases i <;> simp [vec2] <;> ring
  map_smul' t v := by ext i; fin_cases i <;> simp [vec2] <;> ring
  invFun w := vec2 (-w 0 * Real.sin θ₀ - w 1 * Real.cos θ₀) (w 0 * Real.cos θ₀ - w 1 * Real.sin θ₀)
  left_inv v := by
    ext i; have hcs := Real.cos_sq_add_sin_sq θ₀
    fin_cases i
    · change -((-v 0 * Real.sin θ₀ + v 1 * Real.cos θ₀)) * Real.sin θ₀ -
        (-v 0 * Real.cos θ₀ - v 1 * Real.sin θ₀) * Real.cos θ₀ = v 0
      linear_combination v 0 * hcs
    · change (-v 0 * Real.sin θ₀ + v 1 * Real.cos θ₀) * Real.cos θ₀ -
        (-v 0 * Real.cos θ₀ - v 1 * Real.sin θ₀) * Real.sin θ₀ = v 1
      linear_combination v 1 * hcs
  right_inv v := by
    ext i; have hcs := Real.cos_sq_add_sin_sq θ₀
    fin_cases i
    · change -((-v 0 * Real.sin θ₀ - v 1 * Real.cos θ₀)) * Real.sin θ₀ +
        (v 0 * Real.cos θ₀ - v 1 * Real.sin θ₀) * Real.cos θ₀ = v 0
      linear_combination v 0 * hcs
    · change -((-v 0 * Real.sin θ₀ - v 1 * Real.cos θ₀)) * Real.cos θ₀ -
        (v 0 * Real.cos θ₀ - v 1 * Real.sin θ₀) * Real.sin θ₀ = v 1
      linear_combination v 1 * hcs
  norm_map' v := by
    have hcs := Real.cos_sq_add_sin_sq θ₀
    change ‖vec2 (-v 0 * Real.sin θ₀ + v 1 * Real.cos θ₀) (-v 0 * Real.cos θ₀ - v 1 * Real.sin θ₀)‖ = ‖v‖
    have hsq : ‖vec2 (-v 0 * Real.sin θ₀ + v 1 * Real.cos θ₀) (-v 0 * Real.cos θ₀ - v 1 * Real.sin θ₀)‖ ^ 2 =
        ‖v‖ ^ 2 := by
      rw [norm_vec2_sq, norm_plane_sq]
      linear_combination (v 0 ^ 2 + v 1 ^ 2) * hcs
    nlinarith [norm_nonneg (vec2 (-v 0 * Real.sin θ₀ + v 1 * Real.cos θ₀) (-v 0 * Real.cos θ₀ - v 1 * Real.sin θ₀)),
               norm_nonneg v]

noncomputable def rotChart (c : Plane) (θ₀ : ℝ) : Plane ≃ᵃⁱ[ℝ] Plane :=
  (AffineIsometryEquiv.vaddConst ℝ (-c)).trans (rotLinearEquiv θ₀).toAffineIsometryEquiv

lemma rotChart_apply (c : Plane) (θ₀ : ℝ) (y : Plane) :
    rotChart c θ₀ y =
      vec2 (-(y - c) 0 * Real.sin θ₀ + (y - c) 1 * Real.cos θ₀)
           (-(y - c) 0 * Real.cos θ₀ - (y - c) 1 * Real.sin θ₀) := by
  ext i
  fin_cases i <;> simp [rotChart, rotLinearEquiv, vec2, sub_eq_add_neg] <;> ring

lemma rotChart_polarPt (c : Plane) (θ₀ r θ : ℝ) :
    rotChart c θ₀ (c + polarPt r θ) =
      vec2 (r * Real.sin (θ - θ₀)) (-r * Real.cos (θ - θ₀)) := by
  rw [rotChart_apply]
  have hsub : c + polarPt r θ - c = polarPt r θ := add_sub_cancel_left c _
  rw [hsub, polarPt]
  ext i; fin_cases i
  · change -(r * Real.cos θ) * Real.sin θ₀ + (r * Real.sin θ) * Real.cos θ₀ = r * Real.sin (θ - θ₀)
    rw [Real.sin_sub]; ring
  · change -(r * Real.cos θ) * Real.cos θ₀ - (r * Real.sin θ) * Real.sin θ₀ = -r * Real.cos (θ - θ₀)
    rw [Real.cos_sub]; ring

/-- On the open half-plane `{y | (rotChart c θ₀ y) 1 < 0}`, `planeArg (y - c)` agrees mod `2π`
with `θ₀ + Real.arctan ((rotChart c θ₀ y) 0 / (-(rotChart c θ₀ y) 1))`. -/
lemma planeArg_eq_arctan_mod_two_pi (c : Plane) (θ₀ : ℝ) {y : Plane}
    (hy : (rotChart c θ₀ y) 1 < 0) :
    ∃ k : ℤ, planeArg (y - c) =
      (θ₀ + Real.arctan ((rotChart c θ₀ y) 0 / (-(rotChart c θ₀ y) 1))) + k * (2 * Real.pi) := by
  set u := (rotChart c θ₀ y) 0
  set v := (rotChart c θ₀ y) 1
  have hvpos : 0 < -v := neg_pos.mpr hy
  set t := Real.arctan (u / (-v))
  set r := Real.sqrt (u ^ 2 + v ^ 2)
  have hrpos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  have hvne : v ≠ 0 := hy.ne
  have hcos : Real.cos t = (-v) / r := by
    rw [Real.cos_arctan]
    have h1 : 1 + (u / (-v)) ^ 2 = (u ^ 2 + v ^ 2) / (-v) ^ 2 := by
      field_simp [hvne]; ring
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hvpos.le]
    change 1 / (r / (-v)) = (-v) / r
    field_simp [hvpos.ne', hrpos.ne']
  have hsin : Real.sin t = u / r := by
    rw [Real.sin_arctan]
    have h1 : 1 + (u / (-v)) ^ 2 = (u ^ 2 + v ^ 2) / (-v) ^ 2 := by
      field_simp [hvne]; ring
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hvpos.le]
    change (u / (-v)) / (r / (-v)) = u / r
    field_simp [hvpos.ne', hrpos.ne']
  have heq : y = c + polarPt r (θ₀ + t) := by
    apply (rotChart c θ₀).injective
    rw [rotChart_polarPt, show θ₀ + t - θ₀ = t by ring, hsin, hcos]
    ext i; fin_cases i
    · change u = r * (u / r); field_simp [hrpos.ne']
    · change v = -r * (-v / r); field_simp [hrpos.ne']
  have hsub : y - c = polarPt r (θ₀ + t) := by rw [heq, add_sub_cancel_left]
  rw [hsub]
  exact planeArg_polarPt hrpos (θ₀ + t)

/-- Smooth periodic helper: `ρ (planeArg (y - c)) = ρ (θ₀ + arctan (u / (-v)))` when `v < 0`. -/
lemma periodic_rho_eq_arctan {ρ : ℝ → ℝ} (hper : ∀ θ, ρ (θ + 2 * Real.pi) = ρ θ)
    (c : Plane) (θ₀ : ℝ) {y : Plane} (hy : (rotChart c θ₀ y) 1 < 0) :
    ρ (planeArg (y - c)) =
      ρ (θ₀ + Real.arctan ((rotChart c θ₀ y) 0 / (-(rotChart c θ₀ y) 1))) := by
  obtain ⟨k, hk⟩ := planeArg_eq_arctan_mod_two_pi c θ₀ hy
  rw [hk]
  have hperZ : ∀ (m : ℤ) (x : ℝ), ρ (x + m * (2 * Real.pi)) = ρ x := by
    intro m
    induction m using Int.induction_on with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      have : x + ((n : ℤ) + 1 : ℤ) * (2 * Real.pi) = (x + (n : ℤ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [this, hper, ih]
    | pred n ih =>
      intro x
      have : x + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi) + 2 * Real.pi = x + (-(n : ℤ) : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [← hper, this, ih]
  exact hperZ k _

/-- Helper: Any `ContDiffOn ℝ ∞ g₀ (Metric.ball 0 r)` (`r > 0`) extends to a global
`ContDiff ℝ ∞ g` agreeing with `g₀` on `(-r/4, r/4)`. -/
lemma exists_global_contDiff_eq_near_zero {g₀ : ℝ → ℝ} {r : ℝ} (hrpos : 0 < r)
    (hcdOn : ContDiffOn ℝ ∞ g₀ (Metric.ball 0 r)) :
    ∃ (g : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ g ∧ ∀ u, |u| < δ → g u = g₀ u := by
  let χ : ℝ → ℝ := fun u =>
    Real.smoothTransition (2 + 4 * u / r) * Real.smoothTransition (2 - 4 * u / r)
  have hχ_cd : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.add ((contDiff_const.mul contDiff_id).div_const r))).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const r)))
  let g : ℝ → ℝ := fun u => if |u| < r / 2 then χ u * g₀ u else 0
  refine ⟨g, r / 4, by linarith, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : |u| < 3 * r / 4
    · have hmem : u ∈ Metric.ball (0 : ℝ) r := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith
      have hcd_s : ContDiffAt ℝ ∞ g₀ u := hcdOn.contDiffAt (Metric.isOpen_ball.mem_nhds hmem)
      have hev : g =ᶠ[𝓝 u] fun x => χ x * g₀ x := by
        by_cases hu2 : |u| < r / 2
        · filter_upwards [Metric.isOpen_ball.mem_nhds (show u ∈ Metric.ball (0 : ℝ) (r / 2) by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hu2)] with x hx
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
          simp [g, hx]
        · -- Wait: at |u| = r / 2, χ x = 0 for |x| ≥ r / 2, so χ x * g₀ x = 0 = g x for ALL x!
          filter_upwards with x
          by_cases hx : |x| < r / 2
          · simp [g, hx]
          · simp only [g, hx, ↓reduceIte]
            have hχ0 : χ x = 0 := by
              rw [not_lt, le_abs] at hx
              dsimp only [χ]
              rcases hx with h1 | h2
              · have hle0 : 2 - 4 * x / r ≤ 0 := by
                  have : 2 ≤ 4 * x / r := by rw [le_div_iff₀ hrpos]; linarith
                  linarith
                rw [Real.smoothTransition.zero_of_nonpos hle0, mul_zero]
              · have hle0 : 2 + 4 * x / r ≤ 0 := by
                  have : 4 * x / r ≤ -2 := by rw [div_le_iff₀ hrpos]; linarith
                  linarith
                rw [Real.smoothTransition.zero_of_nonpos hle0, zero_mul]
            rw [hχ0, zero_mul]
      exact (hχ_cd.contDiffAt.mul hcd_s).congr_of_eventuallyEq hev
    · have hgt : r / 2 < |u| := by linarith
      have hev : g =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {x : ℝ | r / 2 < |x|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds hgt] with x hx
        have hnot : ¬ |x| < r / 2 := not_lt.mpr hx.le
        simp [g, hnot]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · intro u hu
    have hlt : |u| < r / 2 := by linarith
    have hχ1 : χ u = 1 := by
      rw [abs_lt] at hu
      dsimp only [χ]
      have h1 : 1 ≤ 2 + 4 * u / r := by
        have : -1 ≤ 4 * u / r := by rw [le_div_iff₀ hrpos]; linarith
        linarith
      have h2 : 1 ≤ 2 - 4 * u / r := by
        have : 4 * u / r ≤ 1 := by rw [div_le_iff₀ hrpos]; linarith
        linarith
      rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, one_mul]
    simp [g, hlt, hχ1]

/-- General theorem: ANY positive `2π`-periodic `C^∞` polar radius function `ρ` defines a smooth
simply connected bounded open domain with exact frontier and exterior! -/
lemma polarDomain_isOpen {c : Plane} {ρ : ℝ → ℝ}
    (hcd : ContDiff ℝ ∞ ρ) (hper : ∀ θ, ρ (θ + 2 * Real.pi) = ρ θ) (hpos : ∀ θ, 0 < ρ θ) :
    IsOpen (polarDomain c ρ) := by
  have hcont : Continuous ρ := hcd.continuous
  -- Positive lower bound r₀ = min_{[-π, π]} ρ > 0
  obtain ⟨θm, -, hθm⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_isMinOn
    (nonempty_Icc.mpr (by linarith [Real.pi_pos])) hcont.continuousOn
  have hr₀_pos : 0 < ρ θm := hpos θm
  rw [Metric.isOpen_iff]
  intro p hp
  by_cases hpc : p = c
  · rw [hpc]
    refine ⟨ρ θm, hr₀_pos, fun q hq => ?_⟩
    by_cases hqc : q = c
    · exact Or.inl hqc
    · right
      rw [Metric.mem_ball, dist_eq_norm] at hq
      have harg_mem : planeArg (q - c) ∈ Icc (-Real.pi) Real.pi :=
        ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
      exact hq.trans_le (hθm harg_mem)
  · rcases hp with rfl | hlt
    · exact absurd rfl hpc
    set θ₀ := planeArg (p - c)
    have hrot_p : (rotChart c θ₀ p) 1 < 0 := by
      have hp_eq : p = c + polarPt ‖p - c‖ θ₀ := by
        rw [polarPt_planeArg]; abel
      conv_lhs => rw [hp_eq]
      rw [rotChart_polarPt, sub_self, Real.cos_zero, vec2_one, mul_one]
      exact neg_lt_zero.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hpc))
    -- On the open set U = {q | (rotChart c θ₀ q) 1 < 0}, q ↦ ‖q - c‖ - ρ(θ₀ + arctan(u/(-v))) is continuous!
    let U : Set Plane := {q | (rotChart c θ₀ q) 1 < 0}
    have hUopen : IsOpen U :=
      isOpen_lt ((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).comp (rotChart c θ₀).continuous)) continuous_const
    let F : Plane → ℝ := fun q =>
      ‖q - c‖ - ρ (θ₀ + Real.arctan ((rotChart c θ₀ q) 0 / (-(rotChart c θ₀ q) 1)))
    have hFcont : ContinuousOn F U := by
      refine (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn.sub ?_
      refine hcont.comp_continuousOn (continuousOn_const.add (Real.continuous_arctan.comp_continuousOn ?_))
      refine ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).comp (rotChart c θ₀).continuous)).continuousOn.div
        (((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).comp (rotChart c θ₀).continuous)).neg.continuousOn) ?_
      intro q hq; exact (neg_pos.mpr hq).ne'
    have hFp : F p < 0 := by
      dsimp only [F]
      rw [← periodic_rho_eq_arctan hper c θ₀ hrot_p]
      linarith
    have hVopen : IsOpen {q ∈ U | F q < 0} :=
      hFcont.isOpen_inter_preimage hUopen isOpen_Iio
    have hpV : p ∈ {q ∈ U | F q < 0} := ⟨hrot_p, hFp⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hVopen p hpV
    refine ⟨r, hr, fun q hq => ?_⟩
    obtain ⟨hqU, hqF⟩ := hball hq
    right
    dsimp only [F] at hqF
    rw [← periodic_rho_eq_arctan hper c θ₀ hqU] at hqF
    linarith

lemma polarDomain_isBounded {c : Plane} {ρ : ℝ → ℝ}
    (hcd : ContDiff ℝ ∞ ρ) : Bornology.IsBounded (polarDomain c ρ) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn
    hcd.continuous.continuousOn
  rw [Metric.isBounded_iff_subset_closedBall c]
  refine ⟨max M 0, fun p hp => ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  rcases hp with rfl | hlt
  · simp [le_max_right]
  · have harg_mem : planeArg (p - c) ∈ Icc (-Real.pi) Real.pi :=
      ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
    have hle : ρ (planeArg (p - c)) ≤ M := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM _ harg_mem)
    exact hlt.le.trans (hle.trans (le_max_left M 0))

lemma polarDomain_simplyConnected {c : Plane} {ρ : ℝ → ℝ}
    (hpos : ∀ θ, 0 < ρ θ) : SimplyConnectedSpace (polarDomain c ρ) := by
  have hc_mem : c ∈ polarDomain c ρ := Or.inl rfl
  have hcontr : ContractibleSpace (polarDomain c ρ) := by
    rw [contractible_iff_id_nullhomotopic]
    refine ⟨⟨c, hc_mem⟩, ⟨{
      toFun := fun tx =>
        ⟨(1 - (tx.1 : ℝ)) • tx.2.1 + (tx.1 : ℝ) • c, by
          by_cases ht1 : (tx.1 : ℝ) = 1
          · simp [ht1, hc_mem]
          · by_cases hxc : tx.2.1 = c
            · left; rw [hxc, ← add_smul, sub_add_cancel, one_smul]
            · rcases tx.2.2 with h | hlt
              · exact absurd h hxc
              · right
                have hsub : (1 - (tx.1 : ℝ)) • tx.2.1 + (tx.1 : ℝ) • c - c =
                    (1 - (tx.1 : ℝ)) • (tx.2.1 - c) := by module
                have ht_pos : 0 < 1 - (tx.1 : ℝ) := sub_pos.mpr (lt_of_le_of_ne tx.1.2.2 ht1)
                have ht_le : 1 - (tx.1 : ℝ) ≤ 1 := by linarith [tx.1.2.1]
                rw [hsub, planeArg_smul_pos ht_pos, norm_smul, Real.norm_of_nonneg ht_pos.le]
                calc (1 - (tx.1 : ℝ)) * ‖tx.2.1 - c‖ ≤ 1 * ‖tx.2.1 - c‖ :=
                      mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
                  _ = ‖tx.2.1 - c‖ := one_mul _
                  _ < ρ (planeArg (tx.2.1 - c)) := hlt⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
      map_zero_left := fun x => by ext; simp
      map_one_left := fun x => by ext; simp
    }⟩⟩
  exact SimplyConnectedSpace.ofContractible (polarDomain c ρ)

lemma polarDomain_closure {c : Plane} {ρ : ℝ → ℝ}
    (hcd : ContDiff ℝ ∞ ρ) (hper : ∀ θ, ρ (θ + 2 * Real.pi) = ρ θ) (hpos : ∀ θ, 0 < ρ θ) :
    closure (polarDomain c ρ) = {p : Plane | p = c ∨ ‖p - c‖ ≤ ρ (planeArg (p - c))} := by
  let S := {p : Plane | p = c ∨ ‖p - c‖ ≤ ρ (planeArg (p - c))}
  have hSclosed : IsClosed S := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro p hp
    simp only [S, mem_compl_iff, mem_setOf_eq, not_or, not_le] at hp
    obtain ⟨hpc, hgt⟩ := hp
    set θ₀ := planeArg (p - c)
    have hrot_p : (rotChart c θ₀ p) 1 < 0 := by
      have hp_eq : p = c + polarPt ‖p - c‖ θ₀ := by rw [polarPt_planeArg]; abel
      conv_lhs => rw [hp_eq]
      rw [rotChart_polarPt, sub_self, Real.cos_zero, vec2_one, mul_one]
      exact neg_lt_zero.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hpc))
    let U : Set Plane := {q | (rotChart c θ₀ q) 1 < 0}
    have hUopen : IsOpen U :=
      isOpen_lt ((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).comp (rotChart c θ₀).continuous)) continuous_const
    let F : Plane → ℝ := fun q =>
      ‖q - c‖ - ρ (θ₀ + Real.arctan ((rotChart c θ₀ q) 0 / (-(rotChart c θ₀ q) 1)))
    have hFcont : ContinuousOn F U := by
      refine (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn.sub ?_
      refine hcd.continuous.comp_continuousOn (continuousOn_const.add (Real.continuous_arctan.comp_continuousOn ?_))
      refine ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).comp (rotChart c θ₀).continuous)).continuousOn.div
        (((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).comp (rotChart c θ₀).continuous)).neg.continuousOn) ?_
      intro q hq; exact (neg_pos.mpr hq).ne'
    have hFp : 0 < F p := by
      dsimp only [F]; rw [← periodic_rho_eq_arctan hper c θ₀ hrot_p]; linarith
    have hVopen : IsOpen {q ∈ U | 0 < F q} := hFcont.isOpen_inter_preimage hUopen isOpen_Ioi
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hVopen p ⟨hrot_p, hFp⟩
    refine ⟨r, hr, fun q hq => ?_⟩
    obtain ⟨hqU, hqF⟩ := hball hq
    simp only [S, mem_compl_iff, mem_setOf_eq, not_or, not_le]
    refine ⟨?_, ?_⟩
    · intro hqc
      have h0 : (rotChart c θ₀ q) 1 = 0 := by rw [hqc]; simp [rotChart_apply]
      have hlt0 : (rotChart c θ₀ q) 1 < 0 := hqU
      linarith
    · dsimp only [F] at hqF; rw [← periodic_rho_eq_arctan hper c θ₀ hqU] at hqF; linarith
  apply subset_antisymm
  · exact closure_minimal (fun p hp => hp.imp_right le_of_lt) hSclosed
  · intro p hp
    rcases hp with rfl | hle
    · exact subset_closure (Or.inl rfl)
    · by_cases hpc : p = c
      · exact subset_closure (Or.inl hpc)
      · rw [Metric.mem_closure_iff]
        intro ε hε
        let t := max (1 / 2) (1 - ε / (2 * ‖p - c‖))
        have hnp : 0 < ‖p - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpc)
        have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
        have ht1 : t < 1 := max_lt (by norm_num) (by linarith [div_pos hε (mul_pos two_pos hnp)])
        refine ⟨c + t • (p - c), ?_, ?_⟩
        · right
          rw [add_sub_cancel_left, planeArg_smul_pos ht0, norm_smul, Real.norm_of_nonneg ht0.le]
          calc t * ‖p - c‖ < 1 * ‖p - c‖ := mul_lt_mul_of_pos_right ht1 hnp
            _ = ‖p - c‖ := one_mul _
            _ ≤ ρ (planeArg (p - c)) := hle
        · rw [dist_eq_norm]
          have hsub : p - (c + t • (p - c)) = (1 - t) • (p - c) := by module
          rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith)]
          have h1t : 1 - t ≤ ε / (2 * ‖p - c‖) := by linarith [le_max_right (1 / 2 : ℝ) (1 - ε / (2 * ‖p - c‖))]
          calc (1 - t) * ‖p - c‖ ≤ (ε / (2 * ‖p - c‖)) * ‖p - c‖ :=
                mul_le_mul_of_nonneg_right h1t hnp.le
            _ = ε / 2 := by field_simp [hnp.ne']
            _ < ε := half_lt_self hε

lemma polarDomain_frontier {c : Plane} {ρ : ℝ → ℝ}
    (hcd : ContDiff ℝ ∞ ρ) (hper : ∀ θ, ρ (θ + 2 * Real.pi) = ρ θ) (hpos : ∀ θ, 0 < ρ θ) :
    frontier (polarDomain c ρ) = (fun θ => c + polarPt (ρ θ) θ) '' Icc (-Real.pi) Real.pi := by
  rw [frontier, (polarDomain_isOpen hcd hper hpos).interior_eq, polarDomain_closure hcd hper hpos]
  ext p
  simp only [mem_diff, mem_setOf_eq, polarDomain, not_or, not_lt, mem_image, mem_Icc]
  constructor
  · rintro ⟨hp1, hpc, hge⟩
    rcases hp1 with rfl | hle
    · exact absurd rfl hpc
    have heq : ‖p - c‖ = ρ (planeArg (p - c)) := le_antisymm hle hge
    refine ⟨planeArg (p - c), ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, ?_⟩
    rw [← heq, polarPt_planeArg]; abel
  · rintro ⟨θ, -, rfl⟩
    have hρpos : 0 < ρ θ := hpos θ
    have hsub : c + polarPt (ρ θ) θ - c = polarPt (ρ θ) θ := add_sub_cancel_left c _
    have hnorm : ‖c + polarPt (ρ θ) θ - c‖ = ρ θ := by
      rw [hsub, norm_polarPt_of_nonneg hρpos.le]
    have hρarg : ρ (planeArg (c + polarPt (ρ θ) θ - c)) = ρ θ := by
      rw [hsub]
      obtain ⟨k, hk⟩ := planeArg_polarPt hρpos θ
      rw [hk]
      have hperZ : ∀ (m : ℤ) (x : ℝ), ρ (x + m * (2 * Real.pi)) = ρ x := by
        intro m
        induction m using Int.induction_on with
        | zero => intro x; simp
        | succ n ih =>
          intro x
          have : x + ((n : ℤ) + 1 : ℤ) * (2 * Real.pi) = (x + (n : ℤ) * (2 * Real.pi)) + 2 * Real.pi := by
            push_cast; ring
          rw [this, hper, ih]
        | pred n ih =>
          intro x
          have : x + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi) + 2 * Real.pi = x + (-(n : ℤ) : ℤ) * (2 * Real.pi) := by
            push_cast; ring
          rw [← hper, this, ih]
      exact hperZ k θ
    refine ⟨Or.inr (by rw [hnorm, hρarg]), ?_, by rw [hnorm, hρarg]⟩
    intro heq
    have : ‖c + polarPt (ρ θ) θ - c‖ = 0 := by rw [heq, sub_self, norm_zero]
    linarith

/-- Local `C^∞` graph chart at every frontier point of `polarDomain c ρ`! -/
lemma polarDomain_smooth_boundary {c : Plane} {ρ : ℝ → ℝ}
    (hcd : ContDiff ℝ ∞ ρ) (hper : ∀ θ, ρ (θ + 2 * Real.pi) = ρ θ) (hpos : ∀ θ, 0 < ρ θ) :
    ∀ x ∈ frontier (polarDomain c ρ),
      ∃ (e : Plane ≃ᵃⁱ[ℝ] Plane) (r : ℝ) (g : ℝ → ℝ),
        0 < r ∧ ContDiff ℝ ∞ g ∧
          ∀ y ∈ Metric.ball x r, y ∈ polarDomain c ρ ↔ g ((e y) 0) < (e y) 1 := by
  intro x hx
  rw [polarDomain_frontier hcd hper hpos] at hx
  obtain ⟨θ₀, -, rfl⟩ := hx
  set R₀ := ρ θ₀
  have hR₀ : 0 < R₀ := hpos θ₀
  -- Define 1D map φ(t) = ρ(θ₀ + t) * sin t; φ(0) = 0, φ'(0) = R₀ > 0!
  let φ : ℝ → ℝ := fun t => ρ (θ₀ + t) * Real.sin t
  have hφ_cd : ContDiff ℝ ∞ φ :=
    (hcd.comp (contDiff_const.add contDiff_id)).mul Real.contDiff_sin
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ'0 : HasDerivAt φ R₀ 0 := by
    have h1 : HasDerivAt (fun t => ρ (θ₀ + t)) (deriv ρ θ₀) 0 := by
      have hd : HasDerivAt ρ (deriv ρ θ₀) (θ₀ + 0) := by
        rw [add_zero]; exact (hcd.differentiable (by simp) θ₀).hasDerivAt
      have hadd : HasDerivAt (fun t : ℝ => θ₀ + t) 1 0 := (hasDerivAt_id 0).const_add θ₀
      exact (hd.comp (0 : ℝ) hadd).congr_deriv (by ring)
    have h2 : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
    exact (h1.mul h2).congr_deriv (by simp [R₀])
  let mkScale : ∀ (c : ℝ), c ≠ 0 → (ℝ ≃L[ℝ] ℝ) := fun c hc =>
    { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ ℝ c hc
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  let L0 : ℝ ≃L[ℝ] ℝ := mkScale R₀ hR₀.ne'
  have hφ_fderiv : HasFDerivAt φ (L0 : ℝ →L[ℝ] ℝ) 0 := by
    rw [hasFDerivAt_iff_hasDerivAt]
    exact hφ'0.congr_deriv (by change R₀ = R₀ * 1; ring)
  have hφ_at : ContDiffAt ℝ ∞ φ 0 := hφ_cd.contDiffAt
  let eφ : OpenPartialHomeomorph ℝ ℝ := hφ_at.toOpenPartialHomeomorph φ hφ_fderiv (by simp)
  let tinv : ℝ → ℝ := eφ.symm
  have htinv0 : tinv 0 = 0 := by
    have := hφ_at.localInverse_apply_image hφ_fderiv (by simp)
    simpa [hφ0, tinv, eφ, ContDiffAt.localInverse, ContDiffAt.toOpenPartialHomeomorph,
      HasStrictFDerivAt.localInverse] using this
  have h0_target : (0 : ℝ) ∈ eφ.target := by
    simpa [hφ0] using hφ_at.image_mem_toOpenPartialHomeomorph_target hφ_fderiv (by simp)
  have htinv_right : ∀ᶠ u in 𝓝 (0 : ℝ), φ (tinv u) = u := by
    filter_upwards [eφ.open_target.mem_nhds h0_target] with u hu
    exact eφ.right_inv hu
  have hφ'_cont : Continuous (deriv φ) := hφ_cd.continuous_deriv (by simp)
  have hφ'_pos_near : ∀ᶠ u in 𝓝 (0 : ℝ), u ∈ eφ.target ∧ deriv φ (tinv u) ≠ 0 := by
    have ht_cont : ContinuousAt tinv 0 := eφ.continuousAt_symm h0_target
    have hcomp_cont : ContinuousAt (fun u => deriv φ (tinv u)) 0 := hφ'_cont.continuousAt.comp ht_cont
    have h0_pos : deriv φ (tinv 0) ≠ 0 := by rw [htinv0, hφ'0.deriv]; exact hR₀.ne'
    exact Filter.Eventually.and (eφ.open_target.mem_nhds h0_target) (hcomp_cont.eventually_ne h0_pos)
  obtain ⟨r_t, hr_t_pos, hr_t⟩ := Metric.eventually_nhds_iff.mp hφ'_pos_near
  have htinv_cdOn : ContDiffOn ℝ ∞ tinv (Metric.ball 0 r_t) := by
    intro u hu
    obtain ⟨hu_tgt, hdu_ne⟩ := hr_t (Metric.mem_ball.mp hu)
    let Lu : ℝ ≃L[ℝ] ℝ := mkScale (deriv φ (tinv u)) hdu_ne
    have hfu : HasFDerivAt eφ (Lu : ℝ →L[ℝ] ℝ) (tinv u) := by
      rw [hasFDerivAt_iff_hasDerivAt]
      exact ((hφ_cd.differentiable (by simp) (tinv u)).hasDerivAt).congr_deriv (by
        change deriv φ (tinv u) = deriv φ (tinv u) * 1; ring)
    exact (eφ.contDiffAt_symm hu_tgt hfu hφ_cd.contDiffAt).contDiffWithinAt
  -- Local graph function g₀(u) = -ρ(θ₀ + tinv u) * cos (tinv u)
  let g₀ : ℝ → ℝ := fun u => -ρ (θ₀ + tinv u) * Real.cos (tinv u)
  have hg₀_cdOn : ContDiffOn ℝ ∞ g₀ (Metric.ball 0 r_t) :=
    ((hcd.contDiffOn.comp (contDiffOn_const.add htinv_cdOn) (fun _ _ => mem_univ _)).neg).mul
      (Real.contDiff_cos.contDiffOn.comp htinv_cdOn (fun _ _ => mem_univ _))
  have hg₀_cd : ContDiffAt ℝ ∞ g₀ 0 := hg₀_cdOn.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_t_pos))
  have htinv_cd : ContDiffAt ℝ ∞ tinv 0 := htinv_cdOn.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_t_pos))
  have hg₀0 : g₀ 0 = -R₀ := by simp [g₀, htinv0, R₀]
  obtain ⟨g, δ₀, hδ₀_pos, hg_cd, hg_eq⟩ := exists_global_contDiff_eq_near_zero hr_t_pos hg₀_cdOn
  -- Define F(u, v) = √(u^2 + v^2) - ρ(θ₀ + arctan(u / (-v))) on {v < 0};
  let F : ℝ → ℝ → ℝ := fun u v => Real.sqrt (u ^ 2 + v ^ 2) - ρ (θ₀ + Real.arctan (u / (-v)))
  let Fv : ℝ → ℝ → ℝ := fun u v =>
    v / Real.sqrt (u ^ 2 + v ^ 2) - deriv ρ (θ₀ + Real.arctan (u / (-v))) * (u / (u ^ 2 + v ^ 2))
  have hFd : ∀ u v, v < 0 → HasDerivAt (F u) (Fv u v) v := by
    intro u v hv
    have hpos_uv : 0 < u ^ 2 + v ^ 2 := by nlinarith
    have h1 : HasDerivAt (fun w => Real.sqrt (u ^ 2 + w ^ 2)) (v / Real.sqrt (u ^ 2 + v ^ 2)) v := by
      have ha : HasDerivAt (fun w => u ^ 2 + w ^ 2) (2 * v) v :=
        ((hasDerivAt_const v (u ^ 2)).add ((hasDerivAt_id v).pow 2)).congr_deriv (by simp only [id_eq]; ring)
      exact ((Real.hasDerivAt_sqrt hpos_uv.ne').comp v ha).congr_deriv (by
        field_simp [(Real.sqrt_pos.mpr hpos_uv).ne'])
    have h2 : HasDerivAt (fun w => u / (-w)) (u / v ^ 2) v := by
      have hn : HasDerivAt (fun w => -w) (-1) v := (hasDerivAt_id v).neg
      exact ((hasDerivAt_const v u).div hn (neg_ne_zero.mpr hv.ne)).congr_deriv (by
        field_simp [hv.ne]; ring)
    have h3 : HasDerivAt (fun w => Real.arctan (u / (-w))) (u / (u ^ 2 + v ^ 2)) v := by
      have ha := (Real.hasDerivAt_arctan (u / (-v))).comp v h2
      refine ha.congr_deriv ?_
      have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv.ne
      field_simp [hv.ne, hv2, hpos_uv.ne']; ring
    have h4 : HasDerivAt (fun w => ρ (θ₀ + Real.arctan (u / (-w))))
        (deriv ρ (θ₀ + Real.arctan (u / (-v))) * (u / (u ^ 2 + v ^ 2))) v := by
      have hr := (hcd.differentiable (by simp) (θ₀ + Real.arctan (u / (-v)))).hasDerivAt
      exact (hr.comp v ((hasDerivAt_const v θ₀).add h3)).congr_deriv (by ring)
    exact h1.sub h4
  have hFv0 : Fv 0 (-R₀) = -1 := by
    dsimp only [Fv]
    simp only [zero_pow two_ne_zero, zero_add, neg_sq, Real.sqrt_sq hR₀.le, zero_div, mul_zero, sub_zero]
    exact neg_div_self hR₀.ne'
  have hFv_cont : ContinuousAt (fun p : ℝ × ℝ => Fv p.1 p.2) (0, -R₀) := by
    have hpos0_gt : 0 < (0 : ℝ) ^ 2 + (-R₀) ^ 2 := by nlinarith
    have hpos0 : (0 : ℝ) ^ 2 + (-R₀) ^ 2 ≠ 0 := hpos0_gt.ne'
    have hneg0 : -(-R₀) ≠ 0 := by linarith
    have hρ'_cont : Continuous (deriv ρ) := hcd.continuous_deriv (by simp)
    have hsq_cont : ContinuousAt (fun p : ℝ × ℝ => Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) (0, -R₀) :=
      Real.continuous_sqrt.continuousAt.comp
        ((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt
    refine (continuousAt_snd.div hsq_cont (Real.sqrt_pos.mpr hpos0_gt).ne').sub ?_
    refine (hρ'_cont.continuousAt.comp (continuousAt_const.add
      (Real.continuous_arctan.continuousAt.comp (continuousAt_fst.div continuousAt_snd.neg hneg0)))).mul ?_
    exact continuousAt_fst.div ((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt hpos0
  have hbox_Fv : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, -R₀), Fv p.1 p.2 < 0 :=
    hFv_cont.eventually (gt_mem_nhds (by linarith [hFv0]))
  rw [Metric.eventually_nhds_iff] at hbox_Fv
  obtain ⟨r₁', hr₁'_pos, hr₁'⟩ := hbox_Fv
  let r₁ := min r₁' R₀
  have hr₁_pos : 0 < r₁ := lt_min hr₁'_pos hR₀
  have hr₁ : ∀ ⦃p : ℝ × ℝ⦄, dist p (0, -R₀) < r₁ → Fv p.1 p.2 < 0 :=
    fun p hp => hr₁' (hp.trans_le (min_le_left _ _))
  have hr₁_R0 : r₁ ≤ R₀ := min_le_right _ _
  have htinv_small : ∀ᶠ u in 𝓝 (0 : ℝ), |tinv u| < Real.pi / 4 ∧ g₀ u ∈ Ioo (-R₀ - r₁ / 2) (-R₀ + r₁ / 2) := by
    have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), |tinv u| < Real.pi / 4 :=
      (continuous_abs.continuousAt.comp htinv_cd.continuousAt).eventually
        (gt_mem_nhds (by simp [htinv0, Real.pi_pos]))
    have h2 : ∀ᶠ u in 𝓝 (0 : ℝ), g₀ u ∈ Ioo (-R₀ - r₁ / 2) (-R₀ + r₁ / 2) :=
      hg₀_cd.continuousAt.eventually (Ioo_mem_nhds (by linarith [hg₀0]) (by linarith [hg₀0]))
    exact h1.and h2
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.mp (htinv_right.and htinv_small)
  let r := min (min (R₀ / 2) δ₀) (min (r₁ / 2) r₂)
  have hr_pos : 0 < r := lt_min (lt_min (half_pos hR₀) hδ₀_pos) (lt_min (half_pos hr₁_pos) hr₂_pos)
  refine ⟨rotChart c θ₀, r, g, hr_pos, hg_cd, fun y hy => ?_⟩
  set u := (rotChart c θ₀ y) 0
  set v := (rotChart c θ₀ y) 1
  have hrot_x : rotChart c θ₀ (c + polarPt R₀ θ₀) = vec2 0 (-R₀) := by
    rw [rotChart_polarPt, sub_self, Real.sin_zero, Real.cos_zero, mul_zero, mul_one]
  have hdist_uv : Real.sqrt (u ^ 2 + (v + R₀) ^ 2) < r := by
    have h1 : dist (rotChart c θ₀ y) (vec2 0 (-R₀)) < r := by
      rw [← hrot_x, (rotChart c θ₀).isometry.dist_eq]; exact hy
    rw [dist_eq_norm] at h1
    have h2 : ‖rotChart c θ₀ y - vec2 0 (-R₀)‖ = Real.sqrt (u ^ 2 + (v + R₀) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_plane_sq]
      congr 1; simp [u, v, sub_neg_eq_add]
    rwa [h2] at h1
  have hu_lt : |u| < r := by
    have h1 : u ^ 2 ≤ u ^ 2 + (v + R₀) ^ 2 := by nlinarith [sq_nonneg (v + R₀)]
    calc |u| = Real.sqrt (u ^ 2) := (Real.sqrt_sq_eq_abs u).symm
      _ ≤ Real.sqrt (u ^ 2 + (v + R₀) ^ 2) := Real.sqrt_le_sqrt h1
      _ < r := hdist_uv
  have hv_lt : |v - (-R₀)| < r := by
    have h1 : (v + R₀) ^ 2 ≤ u ^ 2 + (v + R₀) ^ 2 := by nlinarith [sq_nonneg u]
    calc |v - (-R₀)| = |v + R₀| := by ring_nf
      _ = Real.sqrt ((v + R₀) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (u ^ 2 + (v + R₀) ^ 2) := Real.sqrt_le_sqrt h1
      _ < r := hdist_uv
  have hr_R0 : r ≤ R₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hr_δ0 : r ≤ δ₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hr_r1 : r ≤ r₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_r2 : r ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hv_neg : v < 0 := by rw [abs_lt] at hv_lt; linarith
  have hgu_eq : g u = g₀ u := hg_eq u (hu_lt.trans_le hr_δ0)
  obtain ⟨hφ_inv, ht_small, hg0_mem⟩ := hr₂ (by rw [Real.dist_eq, sub_zero]; exact hu_lt.trans_le hr_r2)
  have hF_zero : F u (g₀ u) = 0 := by
    set t := tinv u
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by rw [abs_lt] at ht_small; linarith [Real.pi_pos],
                               by rw [abs_lt] at ht_small; linarith [Real.pi_pos]⟩
    have hρt_pos : 0 < ρ (θ₀ + t) := hpos _
    have hu_eq : u = ρ (θ₀ + t) * Real.sin t := hφ_inv.symm
    have hng0 : -g₀ u = ρ (θ₀ + t) * Real.cos t := by dsimp only [g₀]; ring
    have hg0_eq : g₀ u = -(ρ (θ₀ + t) * Real.cos t) := by dsimp only [g₀]; ring
    have hsq : u ^ 2 + g₀ u ^ 2 = ρ (θ₀ + t) ^ 2 := by
      have hcs := Real.cos_sq_add_sin_sq t
      rw [hg0_eq, hu_eq]; nlinarith
    have hdiv : u / (-g₀ u) = Real.tan t := by
      rw [hng0, hu_eq, Real.tan_eq_sin_div_cos]
      field_simp [hρt_pos.ne', hcos_pos.ne']
    have harctan : Real.arctan (u / (-g₀ u)) = t := by
      rw [hdiv]
      exact Real.arctan_tan (by rw [abs_lt] at ht_small; linarith [Real.pi_pos])
        (by rw [abs_lt] at ht_small; linarith [Real.pi_pos])
    dsimp only [F]
    rw [hsq, Real.sqrt_sq hρt_pos.le, harctan, sub_self]
  have hF_anti : StrictAntiOn (F u) (Ioo (-R₀ - r₁ / 2) (-R₀ + r₁ / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) ?_ ?_
    · intro w hw
      have hw_neg : w < 0 := by linarith [hw.2, hr₁_R0]
      exact (hFd u w hw_neg).continuousAt.continuousWithinAt
    · intro w hw
      rw [interior_Ioo] at hw
      have hw_neg : w < 0 := by linarith [hw.2, hr₁_R0]
      rw [(hFd u w hw_neg).deriv]
      refine hr₁ (p := (u, w)) ?_
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
      exact ⟨hu_lt.trans_le (hr_r1.trans (half_lt_self hr₁_pos).le),
             abs_lt.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩⟩
  have hv_mem : v ∈ Ioo (-R₀ - r₁ / 2) (-R₀ + r₁ / 2) := by
    rw [abs_lt] at hv_lt; exact ⟨by linarith, by linarith⟩
  have hmem_iff : y ∈ polarDomain c ρ ↔ F u v < 0 := by
    have hyc : y ≠ c := by
      intro h; subst h
      have : v = 0 := by simp [v, rotChart_apply]
      linarith
    have hnorm_y : ‖y - c‖ = Real.sqrt (u ^ 2 + v ^ 2) := by
      have h1 : ‖rotChart c θ₀ y‖ = ‖y - c‖ := by
        have h0 := (rotChart c θ₀).isometry.dist_eq y c
        rw [dist_eq_norm, dist_eq_norm] at h0
        have hc0 : rotChart c θ₀ c = 0 := by ext i; fin_cases i <;> simp [rotChart_apply]
        rw [hc0, sub_zero] at h0
        exact h0
      rw [← h1, ← Real.sqrt_sq (norm_nonneg _), norm_plane_sq]
    simp only [polarDomain, mem_setOf_eq, hyc, false_or]
    rw [periodic_rho_eq_arctan hper c θ₀ hv_neg, hnorm_y]
    dsimp only [F]; exact sub_lt_zero.symm
  rw [hmem_iff, hgu_eq]
  constructor
  · intro hFv
    by_contra hle
    push_neg at hle
    rcases eq_or_lt_of_le hle with hEq | hlt
    · rw [hEq] at hFv; linarith [hF_zero]
    · have := hF_anti hv_mem hg0_mem hlt
      linarith [hF_zero]
  · intro hlt
    have := hF_anti hg0_mem hv_mem hlt
    linarith [hF_zero]

end RobinDisproof.SmoothDomainMod
end

section
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace RobinDisproof.NotchedRadius

noncomputable def ell : ℝ := 1 / 50

noncomputable def d0 : ℝ := (Real.sqrt (2 - ell ^ 2) - ell) / 2

noncomputable def θ₁ : ℝ := Real.arcsin d0

noncomputable def θ₂ : ℝ := Real.pi / 2 - θ₁

lemma d0_sq_eq : (ell + d0) ^ 2 + d0 ^ 2 = 1 := by
  dsimp only [d0, ell]
  have h2 : (0 : ℝ) ≤ 2 - (1 / 50 : ℝ) ^ 2 := by norm_num
  have hsq : Real.sqrt (2 - (1 / 50 : ℝ) ^ 2) ^ 2 = 2 - (1 / 50 : ℝ) ^ 2 := Real.sq_sqrt h2
  nlinarith

lemma d0_bounds : 697 / 1000 < d0 ∧ d0 < 698 / 1000 := by
  dsimp only [d0, ell]
  have h2 : (0 : ℝ) ≤ 2 - (1 / 50 : ℝ) ^ 2 := by norm_num
  have hsq : Real.sqrt (2 - (1 / 50 : ℝ) ^ 2) ^ 2 = 2 - (1 / 50 : ℝ) ^ 2 := Real.sq_sqrt h2
  have hnn : 0 ≤ Real.sqrt (2 - (1 / 50 : ℝ) ^ 2) := Real.sqrt_nonneg _
  constructor <;> nlinarith

lemma sin_θ₁ : Real.sin θ₁ = d0 := by
  dsimp only [θ₁]
  exact Real.sin_arcsin (by linarith [d0_bounds.1]) (by linarith [d0_bounds.2])

lemma cos_θ₁ : Real.cos θ₁ = ell + d0 := by
  have hnn : 0 ≤ Real.cos θ₁ := Real.cos_arcsin_nonneg d0
  have hcs := Real.cos_sq_add_sin_sq θ₁
  rw [sin_θ₁] at hcs
  have hpos : 0 ≤ ell + d0 := by dsimp only [ell]; linarith [d0_bounds.1]
  nlinarith [d0_sq_eq]

lemma sin_θ₂ : Real.sin θ₂ = ell + d0 := by
  dsimp only [θ₂]; rw [Real.sin_pi_div_two_sub, cos_θ₁]

lemma cos_θ₂ : Real.cos θ₂ = d0 := by
  dsimp only [θ₂]; rw [Real.cos_pi_div_two_sub, sin_θ₁]

lemma θ₁_gt : 6 / 10 < θ₁ := by
  have h1 : Real.sin (6 / 10 : ℝ) < Real.sin θ₁ := by
    rw [sin_θ₁]
    have hle : Real.sin (6 / 10 : ℝ) ≤ 6 / 10 := Real.sin_le (by norm_num)
    linarith [d0_bounds.1]
  by_contra hle
  push_neg at hle
  have hmono : Real.sin θ₁ ≤ Real.sin (6 / 10 : ℝ) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [show -(Real.pi / 2) ≤ θ₁ from Real.neg_pi_div_two_le_arcsin d0, Real.pi_gt_three])
      (by linarith [Real.pi_gt_three]) hle
  linarith

lemma θ₁_bounds : 6 / 10 < θ₁ ∧ θ₁ < Real.pi / 4 := by
  refine ⟨θ₁_gt, ?_⟩
  have hlt : d0 < Real.sqrt 2 / 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith [d0_bounds.2]
  have h1 : Real.arcsin d0 < Real.arcsin (Real.sqrt 2 / 2) :=
    Real.arcsin_lt_arcsin (by linarith [d0_bounds.1]) hlt (by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 2])
  have hpi4 : Real.arcsin (Real.sqrt 2 / 2) = Real.pi / 4 := by
    rw [← Real.sin_pi_div_four, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  rwa [hpi4] at h1

lemma θ₂_bounds : Real.pi / 4 < θ₂ ∧ θ₂ < 1 := by
  dsimp only [θ₂]
  constructor
  · linarith [θ₁_bounds.2]
  · linarith [θ₁_gt, Real.pi_lt_d2]

lemma θ_gap_bounds : 2 / 100 < θ₂ - θ₁ ∧ θ₂ - θ₁ < 285 / 10000 := by
  have hsin_diff : Real.sin (θ₂ - θ₁) = ell ^ 2 + 2 * ell * d0 := by
    rw [Real.sin_sub, sin_θ₂, cos_θ₁, cos_θ₂, sin_θ₁]; ring
  have hsin_ub : Real.sin (θ₂ - θ₁) < 2835 / 100000 := by
    rw [hsin_diff]; dsimp only [ell]; linarith [d0_bounds.2]
  have hsin_lb : 282 / 10000 < Real.sin (θ₂ - θ₁) := by
    rw [hsin_diff]; dsimp only [ell]; linarith [d0_bounds.1]
  have hpos : 0 < θ₂ - θ₁ := by linarith [θ₁_bounds.2, θ₂_bounds.1]
  have hlt1 : θ₂ - θ₁ < 1 := by linarith [θ₁_gt, θ₂_bounds.2]
  constructor
  · have hle : Real.sin (θ₂ - θ₁) ≤ θ₂ - θ₁ := Real.sin_le hpos.le
    linarith
  · -- Use Real.sin_gt_sub_cube: for 0 < x, x - x^3 / 6 < sin x
    have hcube0 := Real.sin_gt_sub_cube hpos
    have hcube : (θ₂ - θ₁) - (θ₂ - θ₁) ^ 3 / 4 < Real.sin (θ₂ - θ₁) := by
      have : 0 ≤ (θ₂ - θ₁) ^ 3 := pow_nonneg hpos.le 3
      linarith
    -- First show θ₂ - θ₁ < 1 / 10 (since for x ∈ [1/10, 1], x - x^3/4 ≥ 1/10 - 1/400 = 0.0975 > 0.02835)
    have hlt_tenth : θ₂ - θ₁ < 1 / 10 := by
      by_contra hge
      push_neg at hge
      have h1 : 1 / 10 - (1 / 10 : ℝ) ^ 3 / 4 ≤ (θ₂ - θ₁) - (θ₂ - θ₁) ^ 3 / 4 := by
        -- f(x) = x - x^3/4 is increasing on [0, 1] since f'(x) = 1 - 3x^2/4 > 0
        have hdiff : ((θ₂ - θ₁) - (θ₂ - θ₁) ^ 3 / 4) - (1 / 10 - (1 / 10 : ℝ) ^ 3 / 4) =
            (θ₂ - θ₁ - 1 / 10) * (1 - ((θ₂ - θ₁) ^ 2 + (θ₂ - θ₁) / 10 + 1 / 100) / 4) := by ring
        nlinarith [sq_nonneg (θ₂ - θ₁)]
      linarith
    -- Now with θ₂ - θ₁ < 1/10: (θ₂ - θ₁)^3 / 4 < (1/10)^3 / 4 = 0.00025, wait: (1/10)^2 / 4 * x = x/400
    -- So (399 / 400) * (θ₂ - θ₁) ≤ (θ₂ - θ₁) - (θ₂ - θ₁)^3 / 4 < sin (θ₂ - θ₁) < 2835 / 100000!
    -- Therefore θ₂ - θ₁ < (400 / 399) * 0.02835 = 0.028421 < 0.0285!
    have hbound : (399 / 400 : ℝ) * (θ₂ - θ₁) ≤ (θ₂ - θ₁) - (θ₂ - θ₁) ^ 3 / 4 := by
      nlinarith [sq_nonneg (θ₂ - θ₁)]
    linarith

/-- Smooth bump `st(2 + 2u) * st(2 - 2u)`: equals 1 on `[-1/2, 1/2]`, equals 0 for `|u| ≥ 1`. -/
noncomputable def smoothBump (u : ℝ) : ℝ :=
  Real.smoothTransition (2 + 2 * u) * Real.smoothTransition (2 - 2 * u)

lemma smoothBump_contDiff : ContDiff ℝ ∞ smoothBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

lemma smoothBump_nonneg (u : ℝ) : 0 ≤ smoothBump u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma smoothBump_le_one (u : ℝ) : smoothBump u ≤ 1 := by
  calc smoothBump u ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _)
        (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma smoothBump_eq_one {u : ℝ} (hu : |u| ≤ 1 / 2) : smoothBump u = 1 := by
  rw [abs_le] at hu
  dsimp only [smoothBump]
  rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), one_mul]

lemma smoothBump_eq_zero {u : ℝ} (hu : 1 ≤ |u|) : smoothBump u = 0 := by
  rw [le_abs] at hu
  dsimp only [smoothBump]
  rcases hu with h1 | h2
  · have hz : Real.smoothTransition (2 - 2 * u) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hz, mul_zero]
  · have hz : Real.smoothTransition (2 + 2 * u) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hz, zero_mul]

/-- Smooth inner corner radius `R_cor δ θ` on `(1/2, 1.1)` (containing `[θ₁, θ₂]`). -/
noncomputable def R_cor (δ θ : ℝ) : ℝ :=
  let a := d0 / Real.sin θ
  let b := d0 / Real.cos θ
  let m := (a + b) / 2
  let h := (a - b) / 2
  let bp := smoothBump ((θ - Real.pi / 4) / δ)
  m + (1 - bp) * |h| + bp * Real.sqrt (h ^ 2 + δ ^ 2)

/-- Smooth outer window `ψ_out δ θ`: 0 outside `(θ₁, θ₂)`, 1 on `[θ₁ + δ, θ₂ - δ]`. -/
noncomputable def ψ_out (δ θ : ℝ) : ℝ :=
  Real.smoothTransition ((θ - θ₁) / δ) * Real.smoothTransition ((θ₂ - θ) / δ)

/-- Base radius on `(-π, π]` (identically 1 outside `(θ₁, θ₂)`). -/
noncomputable def R_base (δ θ : ℝ) : ℝ :=
  if θ ∈ Ioo (1 / 2 : ℝ) (11 / 10 : ℝ) then 1 - ψ_out δ θ * (1 - R_cor δ θ) else 1

/-- `2π`-periodic smooth radius function `R_star δ : ℝ → ℝ`. -/
noncomputable def R_star (δ θ : ℝ) : ℝ :=
  R_base δ (θ - 2 * Real.pi * (⌊(θ + Real.pi) / (2 * Real.pi)⌋ : ℝ))

lemma sin_cos_bounds_on_window {θ : ℝ} (hθ : θ ∈ Icc (1 / 2 : ℝ) (11 / 10 : ℝ)) :
    4 / 10 < Real.sin θ ∧ 4 / 10 < Real.cos θ := by
  have hpi2 : (11 / 10 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  constructor
  · have h1 : Real.sin (1 / 2 : ℝ) ≤ Real.sin θ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three]) (by linarith [hθ.2, hpi2]) hθ.1
    have h2 : (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 3 / 6 < Real.sin (1 / 2 : ℝ) :=
      Real.sin_gt_sub_cube (by norm_num)
    linarith
  · have h1 : Real.cos (11 / 10 : ℝ) ≤ Real.cos θ :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [Real.pi_gt_three]) hθ.2
    have h2 : Real.cos (11 / 10 : ℝ) = Real.sin (Real.pi / 2 - 11 / 10) :=
      (Real.sin_pi_div_two_sub _).symm
    have harg0 : 0 < Real.pi / 2 - 11 / 10 := by linarith [Real.pi_gt_three]
    have h3 := Real.sin_gt_sub_cube harg0
    -- π/2 - 1.1 > 1.57 - 1.1 = 0.47, and 0.47 - 0.47^3/6 > 0.45 > 0.4!
    have harg_lb : 47 / 100 < Real.pi / 2 - 11 / 10 := by linarith [Real.pi_gt_d2]
    have harg_ub : Real.pi / 2 - 11 / 10 < 1 / 2 := by linarith [Real.pi_lt_d2]
    nlinarith [sq_nonneg (Real.pi / 2 - 11 / 10)]

lemma R_star_periodic (δ θ : ℝ) : R_star δ (θ + 2 * Real.pi) = R_star δ θ := by
  dsimp only [R_star]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have harg : (θ + 2 * Real.pi + Real.pi) / (2 * Real.pi) =
      (θ + Real.pi) / (2 * Real.pi) + 1 := by field_simp [hpi]; ring
  rw [harg, Int.floor_add_one]
  congr 1; push_cast; ring

lemma R_star_eq_base {δ θ : ℝ} (hθ1 : -Real.pi ≤ θ) (hθ2 : θ < Real.pi) :
    R_star δ θ = R_base δ θ := by
  dsimp only [R_star]
  have h0 : 0 ≤ (θ + Real.pi) / (2 * Real.pi) := div_nonneg (by linarith) (by positivity)
  have h1 : (θ + Real.pi) / (2 * Real.pi) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hfl : ⌊(θ + Real.pi) / (2 * Real.pi)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h0, h1⟩
  rw [hfl]; simp

lemma ψ_out_zero_of_le {δ θ : ℝ} (hδ : 0 < δ) (hθ : θ ≤ θ₁) : ψ_out δ θ = 0 := by
  dsimp only [ψ_out]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), zero_mul]

lemma ψ_out_zero_of_ge {δ θ : ℝ} (hδ : 0 < δ) (hθ : θ₂ ≤ θ) : ψ_out δ θ = 0 := by
  dsimp only [ψ_out]
  have hz : Real.smoothTransition ((θ₂ - θ) / δ) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  rw [hz, mul_zero]

lemma ψ_out_eq_one {δ θ : ℝ} (hδ : 0 < δ) (h1 : θ₁ + δ ≤ θ) (h2 : θ ≤ θ₂ - δ) : ψ_out δ θ = 1 := by
  dsimp only [ψ_out]
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (by linarith)),
      Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (by linarith)), one_mul]

lemma ψ_out_bounds (δ θ : ℝ) : 0 ≤ ψ_out δ θ ∧ ψ_out δ θ ≤ 1 := by
  dsimp only [ψ_out]
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
         by calc _ ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _)
                   (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) zero_le_one
               _ = 1 := one_mul 1⟩

lemma R_base_eq_one_outside {δ θ : ℝ} (hδ : 0 < δ) (hθ : θ ≤ θ₁ ∨ θ₂ ≤ θ) : R_base δ θ = 1 := by
  dsimp only [R_base]
  split_ifs with hmem
  · rcases hθ with h1 | h2
    · rw [ψ_out_zero_of_le hδ h1]; ring
    · rw [ψ_out_zero_of_ge hδ h2]; ring
  · rfl

lemma R_star_eq_one_outside {δ θ : ℝ} (hδ : 0 < δ)
    (hθ : θ ∈ Icc (-Real.pi) θ₁ ∪ Icc θ₂ Real.pi) : R_star δ θ = 1 := by
  rcases hθ with h1 | h2
  · rw [R_star_eq_base h1.1 (h1.2.trans_lt (θ₁_bounds.2.trans (by linarith [Real.pi_pos])))]
    exact R_base_eq_one_outside hδ (Or.inl h1.2)
  · by_cases hpi : θ = Real.pi
    · subst hpi
      have : R_star δ Real.pi = R_star δ (-Real.pi) := by
        have h := R_star_periodic δ (-Real.pi)
        simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using h
      rw [this, R_star_eq_base le_rfl (by linarith [Real.pi_pos])]
      exact R_base_eq_one_outside hδ (Or.inl (by linarith [θ₁_gt, Real.pi_pos]))
    · rw [R_star_eq_base (by linarith [h2.1, θ₂_bounds.1, Real.pi_pos]) (lt_of_le_of_ne h2.2 hpi)]
      exact R_base_eq_one_outside hδ (Or.inr h2.1)

lemma R_star_eq_hor {δ θ : ℝ} (hδ : 0 < δ) (hδs : δ < 1 / 1000)
    (h1 : θ₁ + δ ≤ θ) (h2 : θ ≤ Real.pi / 4 - δ) :
    R_star δ θ = d0 / Real.sin θ := by
  have hmem_pi : -Real.pi ≤ θ ∧ θ < Real.pi :=
    ⟨by linarith [θ₁_gt, Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [R_star_eq_base hmem_pi.1 hmem_pi.2]
  have hmem_win : θ ∈ Ioo (1 / 2 : ℝ) (11 / 10 : ℝ) :=
    ⟨by linarith [θ₁_gt], by linarith [Real.pi_lt_d2]⟩
  dsimp only [R_base]
  rw [if_pos hmem_win, ψ_out_eq_one hδ h1 (by linarith [θ₂_bounds.1, θ_gap_bounds.1])]
  ring_nf
  -- Show R_cor δ θ = d0 / sin θ since θ ≤ π/4 - δ implies bump = 0 and sin θ ≤ cos θ!
  dsimp only [R_cor]
  have hbp : smoothBump ((θ - Real.pi / 4) / δ) = 0 := by
    apply smoothBump_eq_zero
    rw [abs_div, abs_of_pos hδ, one_le_div hδ, abs_of_nonpos (by linarith)]
    linarith
  have hsc : Real.sin θ ≤ Real.cos θ := by
    have hcos : Real.cos θ = Real.sin (Real.pi / 2 - θ) := (Real.sin_pi_div_two_sub θ).symm
    rw [hcos]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hmem_win.1, Real.pi_pos])
      (by linarith [hmem_win.1, Real.pi_pos]) (by linarith)
  obtain ⟨hsin_pos, hcos_pos⟩ := sin_cos_bounds_on_window ⟨hmem_win.1.le, hmem_win.2.le⟩
  have hnonneg : 0 ≤ (d0 / Real.sin θ - d0 / Real.cos θ) / 2 := by
    have hdiv : d0 / Real.cos θ ≤ d0 / Real.sin θ :=
      div_le_div_of_nonneg_left (by linarith [d0_bounds.1]) (by linarith) hsc
    linarith
  rw [hbp, sub_zero, one_mul, zero_mul, add_zero, abs_of_nonneg hnonneg]
  ring

lemma R_star_eq_ver {δ θ : ℝ} (hδ : 0 < δ) (hδs : δ < 1 / 1000)
    (h1 : Real.pi / 4 + δ ≤ θ) (h2 : θ ≤ θ₂ - δ) :
    R_star δ θ = d0 / Real.cos θ := by
  have hmem_pi : -Real.pi ≤ θ ∧ θ < Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [θ₂_bounds.2, Real.pi_gt_three]⟩
  rw [R_star_eq_base hmem_pi.1 hmem_pi.2]
  have hmem_win : θ ∈ Ioo (1 / 2 : ℝ) (11 / 10 : ℝ) :=
    ⟨by linarith [Real.pi_gt_three], by linarith [θ₂_bounds.2]⟩
  dsimp only [R_base]
  rw [if_pos hmem_win, ψ_out_eq_one hδ (by linarith [θ₁_bounds.2]) h2]
  ring_nf
  dsimp only [R_cor]
  have hbp : smoothBump ((θ - Real.pi / 4) / δ) = 0 := by
    apply smoothBump_eq_zero
    rw [abs_div, abs_of_pos hδ, one_le_div hδ, abs_of_nonneg (by linarith)]
    linarith
  have hsc : Real.cos θ ≤ Real.sin θ := by
    have hcos : Real.cos θ = Real.sin (Real.pi / 2 - θ) := (Real.sin_pi_div_two_sub θ).symm
    rw [hcos]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [θ₂_bounds.2, Real.pi_gt_three])
      (by linarith [θ₂_bounds.2, Real.pi_gt_three]) (by linarith)
  obtain ⟨hsin_pos, hcos_pos⟩ := sin_cos_bounds_on_window ⟨hmem_win.1.le, hmem_win.2.le⟩
  have hnonpos : (d0 / Real.sin θ - d0 / Real.cos θ) / 2 ≤ 0 := by
    have hdiv : d0 / Real.sin θ ≤ d0 / Real.cos θ :=
      div_le_div_of_nonneg_left (by linarith [d0_bounds.1]) (by linarith) hsc
    linarith
  rw [hbp, sub_zero, one_mul, zero_mul, add_zero, abs_of_nonpos hnonpos]
  ring

lemma R_star_bounds {δ : ℝ} (hδ : 0 < δ) (hδs : δ < 1 / 1000) (θ : ℝ) :
    9 / 10 ≤ R_star δ θ ∧ R_star δ θ ≤ 1 := by
  -- Reduce to θ' ∈ [-π, π)
  set θ' := θ - 2 * Real.pi * (⌊(θ + Real.pi) / (2 * Real.pi)⌋ : ℝ)
  change 9 / 10 ≤ R_base δ θ' ∧ R_base δ θ' ≤ 1
  by_cases hθ : θ' ∈ Ioo θ₁ θ₂
  · have hmem_win : θ' ∈ Ioo (1 / 2 : ℝ) (11 / 10 : ℝ) :=
      ⟨by linarith [hθ.1, θ₁_gt], by linarith [hθ.2, θ₂_bounds.2]⟩
    dsimp only [R_base]
    rw [if_pos hmem_win]
    obtain ⟨hψ0, hψ1⟩ := ψ_out_bounds δ θ'
    -- Show 9/10 ≤ R_cor δ θ' ≤ 1 on (θ₁, θ₂)!
    have hRcor_bounds : 9 / 10 ≤ R_cor δ θ' ∧ R_cor δ θ' ≤ 1 := by
      obtain ⟨hsin_lb, hcos_lb⟩ := sin_cos_bounds_on_window ⟨hmem_win.1.le, hmem_win.2.le⟩
      have hsin_ge : d0 ≤ Real.sin θ' := by
        rw [← sin_θ₁]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [θ₁_gt, Real.pi_gt_three])
          (by linarith [hθ.2, θ₂_bounds.2, Real.pi_gt_three]) hθ.1.le
      have hcos_ge : d0 ≤ Real.cos θ' := by
        rw [← cos_θ₂]
        exact Real.cos_le_cos_of_nonneg_of_le_pi
          (by linarith [hθ.1, θ₁_gt]) (by linarith [θ₂_bounds.2, Real.pi_gt_three]) hθ.2.le
      have hsin_le : Real.sin θ' ≤ ell + d0 := by
        rw [← sin_θ₂]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [hθ.1, θ₁_gt, Real.pi_gt_three])
          (by linarith [θ₂_bounds.2, Real.pi_gt_three]) hθ.2.le
      have hcos_le : Real.cos θ' ≤ ell + d0 := by
        rw [← cos_θ₁]
        exact Real.cos_le_cos_of_nonneg_of_le_pi
          (by linarith [θ₁_gt]) (by linarith [hθ.2, θ₂_bounds.2, Real.pi_gt_three]) hθ.1.le
      have ha_le1 : d0 / Real.sin θ' ≤ 1 := (div_le_one (by linarith)).mpr hsin_ge
      have hb_le1 : d0 / Real.cos θ' ≤ 1 := (div_le_one (by linarith)).mpr hcos_ge
      have ha_ge : 9 / 10 ≤ d0 / Real.sin θ' := by
        rw [le_div_iff₀ (by linarith)]; dsimp only [ell] at hsin_le; linarith [d0_bounds.1, d0_bounds.2]
      have hb_ge : 9 / 10 ≤ d0 / Real.cos θ' := by
        rw [le_div_iff₀ (by linarith)]; dsimp only [ell] at hcos_le; linarith [d0_bounds.1, d0_bounds.2]
      dsimp only [R_cor]
      set a := d0 / Real.sin θ'
      set b := d0 / Real.cos θ'
      set h := (a - b) / 2
      set bp := smoothBump ((θ' - Real.pi / 4) / δ)
      have hbp0 : 0 ≤ bp := smoothBump_nonneg _
      have hbp1 : bp ≤ 1 := smoothBump_le_one _
      have hsqrt_ge : |h| ≤ Real.sqrt (h ^ 2 + δ ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
      have hsqrt_le : Real.sqrt (h ^ 2 + δ ^ 2) ≤ |h| + δ := by
        have h1 : h ^ 2 + δ ^ 2 ≤ (|h| + δ) ^ 2 := by
          have : |h| ^ 2 = h ^ 2 := sq_abs h
          nlinarith [abs_nonneg h]
        calc Real.sqrt (h ^ 2 + δ ^ 2) ≤ Real.sqrt ((|h| + δ) ^ 2) := Real.sqrt_le_sqrt h1
          _ = |h| + δ := Real.sqrt_sq (by linarith [abs_nonneg h])
      constructor
      · have hmax_ge : max a b = (a + b) / 2 + |h| := by
          dsimp only [h]; rw [max_def]; split_ifs with hle
          · rw [abs_of_nonpos (by linarith)]; ring
          · rw [abs_of_nonneg (by linarith)]; ring
        have : max a b ≤ (a + b) / 2 + (1 - bp) * |h| + bp * Real.sqrt (h ^ 2 + δ ^ 2) := by
          rw [hmax_ge]; nlinarith
        linarith [le_max_left a b]
      · -- Upper bound: if bp = 0, equals max a b ≤ 1; if bp > 0, |θ' - π/4| < δ, so a, b ≤ 0.995 and δ < 0.001!
        by_cases hbp_eq : bp = 0
        · rw [hbp_eq]; simp only [sub_zero, one_mul, zero_mul, add_zero]
          have hmax : (a + b) / 2 + |h| = max a b := by
            dsimp only [h]; rw [max_def]; split_ifs with hle
            · rw [abs_of_nonpos (by linarith)]; ring
            · rw [abs_of_nonneg (by linarith)]; ring
          rw [hmax]; exact max_le ha_le1 hb_le1
        · have hnear : |θ' - Real.pi / 4| < δ := by
            by_contra hge
            push_neg at hge
            apply hbp_eq
            apply smoothBump_eq_zero
            rw [abs_div, abs_of_pos hδ, one_le_div hδ]; exact hge
          -- Near π/4 (within δ < 1/1000): sin θ' ≥ sin(π/4) - δ = √2/2 - δ > 0.705!
          have hsin_near : 705 / 1000 < Real.sin θ' := by
            have hlip : |Real.sin θ' - Real.sin (Real.pi / 4)| ≤ |θ' - Real.pi / 4| := by
              simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul θ' (Real.pi / 4)
            rw [Real.sin_pi_div_four] at hlip
            have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            have hsqrt2_gt : 1414 / 1000 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
            rw [abs_le] at hlip
            linarith
          have hcos_near : 705 / 1000 < Real.cos θ' := by
            have hlip : |Real.cos θ' - Real.cos (Real.pi / 4)| ≤ |θ' - Real.pi / 4| := by
              simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul θ' (Real.pi / 4)
            rw [Real.cos_pi_div_four] at hlip
            have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            have hsqrt2_gt : 1414 / 1000 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
            rw [abs_le] at hlip
            linarith
          have ha_ub : a ≤ 995 / 1000 := by
            dsimp only [a]; rw [div_le_iff₀ (by linarith)]; linarith [d0_bounds.2]
          have hb_ub : b ≤ 995 / 1000 := by
            dsimp only [b]; rw [div_le_iff₀ (by linarith)]; linarith [d0_bounds.2]
          have hmax : (a + b) / 2 + |h| = max a b := by
            dsimp only [h]; rw [max_def]; split_ifs with hle
            · rw [abs_of_nonpos (by linarith)]; ring
            · rw [abs_of_nonneg (by linarith)]; ring
          have hle1 : (a + b) / 2 + (1 - bp) * |h| + bp * Real.sqrt (h ^ 2 + δ ^ 2) ≤
              max a b + δ := by
            nlinarith [hmax, hsqrt_le]
          linarith [max_le ha_ub hb_ub]
    constructor <;> nlinarith
  · have hout : θ' ≤ θ₁ ∨ θ₂ ≤ θ' := by
      simp only [mem_Ioo, not_and_or, not_lt] at hθ; exact hθ
    rw [R_base_eq_one_outside hδ hout]
    norm_num

lemma R_star_contDiff {δ : ℝ} (hδ : 0 < δ) (hδs : δ < 1 / 1000) :
    ContDiff ℝ ∞ (R_star δ) := by
  -- First show R_cor δ is ContDiffOn ℝ ∞ on Ioo (1/2) (11/10)
  have hRcor_cd : ContDiffOn ℝ ∞ (R_cor δ) (Ioo (1 / 2 : ℝ) (11 / 10 : ℝ)) := by
    intro θ hθ
    refine ContDiffAt.contDiffWithinAt ?_
    obtain ⟨hsin_lb, hcos_lb⟩ := sin_cos_bounds_on_window ⟨hθ.1.le, hθ.2.le⟩
    have ha_cd : ContDiffAt ℝ ∞ (fun t => d0 / Real.sin t) θ :=
      contDiffAt_const.div Real.contDiff_sin.contDiffAt (by linarith)
    have hb_cd : ContDiffAt ℝ ∞ (fun t => d0 / Real.cos t) θ :=
      contDiffAt_const.div Real.contDiff_cos.contDiffAt (by linarith)
    have hm_cd : ContDiffAt ℝ ∞ (fun t => (d0 / Real.sin t + d0 / Real.cos t) / 2) θ :=
      (ha_cd.add hb_cd).div_const 2
    have hh_cd : ContDiffAt ℝ ∞ (fun t => (d0 / Real.sin t - d0 / Real.cos t) / 2) θ :=
      (ha_cd.sub hb_cd).div_const 2
    have hbp_cd : ContDiffAt ℝ ∞ (fun t => smoothBump ((t - Real.pi / 4) / δ)) θ :=
      smoothBump_contDiff.contDiffAt.comp θ ((contDiffAt_id.sub contDiffAt_const).div_const δ)
    have hsqrt_cd : ContDiffAt ℝ ∞
        (fun t => Real.sqrt (((d0 / Real.sin t - d0 / Real.cos t) / 2) ^ 2 + δ ^ 2)) θ :=
      (Real.contDiffAt_sqrt (by positivity)).comp θ ((hh_cd.pow 2).add contDiffAt_const)
    by_cases hnear : |θ - Real.pi / 4| < δ / 2
    · have hev : R_cor δ =ᶠ[𝓝 θ]
          fun t => (d0 / Real.sin t + d0 / Real.cos t) / 2 +
            Real.sqrt (((d0 / Real.sin t - d0 / Real.cos t) / 2) ^ 2 + δ ^ 2) := by
        have hopen : IsOpen {t : ℝ | |t - Real.pi / 4| < δ / 2} :=
          isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
        filter_upwards [hopen.mem_nhds hnear] with t ht
        dsimp only [R_cor]
        have hbp1 : smoothBump ((t - Real.pi / 4) / δ) = 1 := by
          apply smoothBump_eq_one
          rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ]; linarith
        rw [hbp1]; ring
      exact (hm_cd.add hsqrt_cd).congr_of_eventuallyEq hev
    · rw [not_lt, le_abs] at hnear
      rcases hnear with hgt | hlt
      · -- θ ≥ π/4 + δ/2 > π/4, so cos θ < sin θ, hence h(t) < 0 near θ!
        have hlt_zero : (d0 / Real.sin θ - d0 / Real.cos θ) / 2 < 0 := by
          have hsc : Real.cos θ < Real.sin θ := by
            rw [← Real.sin_pi_div_two_sub θ]
            exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
              (by linarith [hθ.2, Real.pi_gt_three])
              (by linarith [hθ.2, Real.pi_gt_three]) (by linarith)
          have hdiv : d0 / Real.sin θ < d0 / Real.cos θ :=
            div_lt_div_of_pos_left (by linarith [d0_bounds.1]) (by linarith) hsc
          linarith
        have hev : R_cor δ =ᶠ[𝓝 θ]
            fun t => (d0 / Real.sin t + d0 / Real.cos t) / 2 +
              (1 - smoothBump ((t - Real.pi / 4) / δ)) * (-((d0 / Real.sin t - d0 / Real.cos t) / 2)) +
              smoothBump ((t - Real.pi / 4) / δ) *
                Real.sqrt (((d0 / Real.sin t - d0 / Real.cos t) / 2) ^ 2 + δ ^ 2) := by
          filter_upwards [hh_cd.continuousAt.eventually (gt_mem_nhds hlt_zero)] with t ht
          dsimp only [R_cor]; rw [abs_of_neg ht]
        exact ((hm_cd.add ((contDiffAt_const.sub hbp_cd).mul hh_cd.neg)).add
          (hbp_cd.mul hsqrt_cd)).congr_of_eventuallyEq hev
      · -- θ ≤ π/4 - δ/2 < π/4, so sin θ < cos θ, hence h(t) > 0 near θ!
        have hgt_zero : 0 < (d0 / Real.sin θ - d0 / Real.cos θ) / 2 := by
          have hsc : Real.sin θ < Real.cos θ := by
            rw [← Real.sin_pi_div_two_sub θ]
            exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
              (by linarith [hθ.1, Real.pi_gt_three])
              (by linarith [hθ.1, Real.pi_gt_three]) (by linarith)
          have hdiv : d0 / Real.cos θ < d0 / Real.sin θ :=
            div_lt_div_of_pos_left (by linarith [d0_bounds.1]) (by linarith) hsc
          linarith
        have hev : R_cor δ =ᶠ[𝓝 θ]
            fun t => (d0 / Real.sin t + d0 / Real.cos t) / 2 +
              (1 - smoothBump ((t - Real.pi / 4) / δ)) * ((d0 / Real.sin t - d0 / Real.cos t) / 2) +
              smoothBump ((t - Real.pi / 4) / δ) *
                Real.sqrt (((d0 / Real.sin t - d0 / Real.cos t) / 2) ^ 2 + δ ^ 2) := by
          filter_upwards [hh_cd.continuousAt.eventually (lt_mem_nhds hgt_zero)] with t ht
          dsimp only [R_cor]; rw [abs_of_pos ht]
        exact ((hm_cd.add ((contDiffAt_const.sub hbp_cd).mul hh_cd)).add
          (hbp_cd.mul hsqrt_cd)).congr_of_eventuallyEq hev
  -- Next show R_base δ is ContDiff ℝ ∞ everywhere
  have hRbase_cd : ContDiff ℝ ∞ (R_base δ) := by
    rw [contDiff_iff_contDiffAt]
    intro θ
    by_cases hθ : θ ∈ Ioo (1 / 2 : ℝ) (11 / 10 : ℝ)
    · have hψ_cd : ContDiff ℝ ∞ (ψ_out δ) :=
        (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)).mul
          (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ))
      have hev : R_base δ =ᶠ[𝓝 θ] fun t => 1 - ψ_out δ t * (1 - R_cor δ t) := by
        filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
        dsimp only [R_base]; rw [if_pos ht]
      exact (contDiffAt_const.sub (hψ_cd.contDiffAt.mul (contDiffAt_const.sub (hRcor_cd.contDiffAt (isOpen_Ioo.mem_nhds hθ))))).congr_of_eventuallyEq hev
    · have hout : θ < θ₁ ∨ θ₂ < θ := by
        simp only [mem_Ioo, not_and_or, not_lt] at hθ
        rcases hθ with h1 | h2
        · left; linarith [θ₁_gt]
        · right; linarith [θ₂_bounds.2]
      have hev : R_base δ =ᶠ[𝓝 θ] fun _ => (1 : ℝ) := by
        rcases hout with h1 | h2
        · filter_upwards [Iio_mem_nhds h1] with t ht
          exact R_base_eq_one_outside hδ (Or.inl ht.le)
        · filter_upwards [Ioi_mem_nhds h2] with t ht
          exact R_base_eq_one_outside hδ (Or.inr ht.le)
      exact contDiffAt_const.congr_of_eventuallyEq hev
  -- Finally R_star δ is ContDiff ℝ ∞ everywhere (periodic shifts of R_base δ, which is identically 1 near ±π!)
  rw [contDiff_iff_contDiffAt]
  intro θ
  set k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  set θ' := θ - 2 * Real.pi * (k : ℝ)
  have hθ'_lb : -Real.pi ≤ θ' := by
    have hfl := Int.floor_le ((θ + Real.pi) / (2 * Real.pi))
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [le_div_iff₀ h2pi] at hfl
    dsimp only [θ']; linarith
  have hθ'_ub : θ' < Real.pi := by
    have hfl := Int.lt_floor_add_one ((θ + Real.pi) / (2 * Real.pi))
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [div_lt_iff₀ h2pi] at hfl
    dsimp only [θ']; linarith
  by_cases hnear_cut : θ' < -2 ∨ 2 < θ'
  · -- Near the cut ±π, R_star δ is identically 1!
    have hev : R_star δ =ᶠ[𝓝 θ] fun _ => (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (show θ - 1 / 2 < θ by linarith) (show θ < θ + 1 / 2 by linarith)] with t ht
      have hshift : R_star δ t = R_star δ (t - 2 * Real.pi * (k : ℝ)) := by
        have hperZ : ∀ (m : ℤ) (x : ℝ), R_star δ (x + m * (2 * Real.pi)) = R_star δ x := by
          intro m
          induction m using Int.induction_on with
          | zero => intro x; simp
          | succ n ih =>
            intro x
            have : x + ((n : ℤ) + 1 : ℤ) * (2 * Real.pi) = (x + (n : ℤ) * (2 * Real.pi)) + 2 * Real.pi := by
              push_cast; ring
            rw [this, R_star_periodic, ih]
          | pred n ih =>
            intro x
            have : x + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi) + 2 * Real.pi = x + (-(n : ℤ) : ℤ) * (2 * Real.pi) := by
              push_cast; ring
            rw [← R_star_periodic, this, ih]
        have h1 := hperZ k (t - 2 * Real.pi * (k : ℝ))
        rw [show t - 2 * Real.pi * (k : ℝ) + (k : ℝ) * (2 * Real.pi) = t by ring] at h1
        exact h1
      rw [hshift]
      set s := t - 2 * Real.pi * (k : ℝ)
      have hs_dist : |s - θ'| < 1 / 2 := by
        rw [abs_lt]; dsimp only [s, θ']; constructor <;> linarith [ht.1, ht.2]
      rw [abs_lt] at hs_dist
      rcases hnear_cut with h1 | h2
      · by_cases hs_ge : -Real.pi ≤ s
        · exact R_star_eq_one_outside hδ (Or.inl ⟨hs_ge, by linarith [θ₁_gt]⟩)
        · push_neg at hs_ge
          rw [← R_star_periodic δ s]
          exact R_star_eq_one_outside hδ (Or.inr ⟨by linarith [θ₂_bounds.2, Real.pi_gt_three],
            by linarith [Real.pi_gt_three]⟩)
      · by_cases hs_lt : s ≤ Real.pi
        · exact R_star_eq_one_outside hδ (Or.inr ⟨by linarith [θ₂_bounds.2], hs_lt⟩)
        · push_neg at hs_lt
          have := R_star_periodic δ (s - 2 * Real.pi)
          rw [show s - 2 * Real.pi + 2 * Real.pi = s by ring] at this
          rw [this]
          exact R_star_eq_one_outside hδ (Or.inl ⟨by linarith [Real.pi_gt_three],
            by linarith [θ₁_gt, Real.pi_gt_three]⟩)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push_neg at hnear_cut
    -- Away from ±π (θ' ∈ [-2, 2] ⊂ (-π, π)), R_star δ t = R_base δ (t - 2π k) on a neighborhood of θ!
    have hev : R_star δ =ᶠ[𝓝 θ] fun t => R_base δ (t - 2 * Real.pi * (k : ℝ)) := by
      filter_upwards [Ioo_mem_nhds (show θ - 1 / 2 < θ by linarith) (show θ < θ + 1 / 2 by linarith)] with t ht
      have hperZ : ∀ (m : ℤ) (x : ℝ), R_star δ (x + m * (2 * Real.pi)) = R_star δ x := by
        intro m
        induction m using Int.induction_on with
        | zero => intro x; simp
        | succ n ih =>
          intro x
          have : x + ((n : ℤ) + 1 : ℤ) * (2 * Real.pi) = (x + (n : ℤ) * (2 * Real.pi)) + 2 * Real.pi := by
            push_cast; ring
          rw [this, R_star_periodic, ih]
        | pred n ih =>
          intro x
          have : x + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi) + 2 * Real.pi = x + (-(n : ℤ) : ℤ) * (2 * Real.pi) := by
            push_cast; ring
          rw [← R_star_periodic, this, ih]
      have hshift : R_star δ t = R_star δ (t - 2 * Real.pi * (k : ℝ)) := by
        have h1 := hperZ k (t - 2 * Real.pi * (k : ℝ))
        rw [show t - 2 * Real.pi * (k : ℝ) + (k : ℝ) * (2 * Real.pi) = t by ring] at h1
        exact h1
      rw [hshift]
      exact R_star_eq_base (by dsimp only [θ'] at hnear_cut; linarith [ht.1, Real.pi_gt_three])
        (by dsimp only [θ'] at hnear_cut; linarith [ht.2, Real.pi_gt_three])
    exact (hRbase_cd.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq hev

/-- Helper: bound on `|deriv Real.smoothTransition x|` (copied/shared with DiskUpper). -/
lemma exists_bound_deriv_st :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M := by
  have hcd_st : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hcont : Continuous (deriv Real.smoothTransition) :=
    hcd_st.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C 1, le_max_right C 1, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (Real.norm_eq_abs _ ▸ hC x hx).trans (le_max_left C 1)
  · have hzero : deriv Real.smoothTransition x = 0 := by
      simp only [mem_Icc, not_and_or, not_le] at hx
      rcases hx with hlt | hgt
      · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds hlt] with y hy
          exact Real.smoothTransition.zero_of_nonpos hy.le
        rw [hev.deriv_eq, deriv_const]
      · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hgt] with y hy
          exact Real.smoothTransition.one_of_one_le hy.le
        rw [hev.deriv_eq, deriv_const]
    rw [hzero, abs_zero]
    exact zero_le_one.trans (le_max_right C 1)

private lemma R_cor_deriv_bound {M δ θ' : ℝ} (hM1 : 1 ≤ M)
    (hM : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M)
    (hδ0 : 0 < δ) (hmem_win : θ' ∈ Ioo (1 / 2 : ℝ) (11 / 10 : ℝ))
    (hsin_lb : 4 / 10 < Real.sin θ') (hcos_lb : 4 / 10 < Real.cos θ')
    (ha_d : ∀ t ∈ Ioo (1 / 2 : ℝ) (11 / 10 : ℝ),
      HasDerivAt (fun x => d0 / Real.sin x) (-d0 * Real.cos t / Real.sin t ^ 2) t)
    (hb_d : ∀ t ∈ Ioo (1 / 2 : ℝ) (11 / 10 : ℝ),
      HasDerivAt (fun x => d0 / Real.cos x) (d0 * Real.sin t / Real.cos t ^ 2) t)
    (ha'_bd : ∀ t ∈ Ioo (1 / 2 : ℝ) (11 / 10 : ℝ), |-d0 * Real.cos t / Real.sin t ^ 2| ≤ 7)
    (hb'_bd : ∀ t ∈ Ioo (1 / 2 : ℝ) (11 / 10 : ℝ), |d0 * Real.sin t / Real.cos t ^ 2| ≤ 7) :
    ∃ rc' : ℝ, HasDerivAt (R_cor δ) rc' θ' ∧ |rc'| ≤ 4 * M + 28 := by
  set a' := -d0 * Real.cos θ' / Real.sin θ' ^ 2
  set b' := d0 * Real.sin θ' / Real.cos θ' ^ 2
  have ha'_le : |a'| ≤ 7 := ha'_bd θ' hmem_win
  have hb'_le : |b'| ≤ 7 := hb'_bd θ' hmem_win
  have hm_d : HasDerivAt (fun t => (d0 / Real.sin t + d0 / Real.cos t) / 2) ((a' + b') / 2) θ' :=
    ((ha_d θ' hmem_win).add (hb_d θ' hmem_win)).div_const 2
  have hh_d : HasDerivAt (fun t => (d0 / Real.sin t - d0 / Real.cos t) / 2) ((a' - b') / 2) θ' :=
    ((ha_d θ' hmem_win).sub (hb_d θ' hmem_win)).div_const 2
  set hval := (d0 / Real.sin θ' - d0 / Real.cos θ') / 2
  set h' := (a' - b') / 2
  have hm'_le : |(a' + b') / 2| ≤ 7 := by
    rw [abs_div, abs_of_pos (zero_lt_two (α := ℝ))]; linarith [abs_add_le a' b']
  have hh'_le : |h'| ≤ 7 := by
    dsimp only [h']; rw [abs_div, abs_of_pos (zero_lt_two (α := ℝ))]; linarith [abs_sub a' b']
  have hsqrt_d : HasDerivAt (fun t => Real.sqrt (((d0 / Real.sin t - d0 / Real.cos t) / 2) ^ 2 + δ ^ 2))
      (hval * h' / Real.sqrt (hval ^ 2 + δ ^ 2)) θ' := by
    have h1 : HasDerivAt (fun t => ((d0 / Real.sin t - d0 / Real.cos t) / 2) ^ 2 + δ ^ 2)
        (2 * hval * h') θ' :=
      ((hh_d.pow 2).add_const (δ ^ 2)).congr_deriv (by ring)
    have hpos : hval ^ 2 + δ ^ 2 ≠ 0 := by positivity
    exact ((Real.hasDerivAt_sqrt hpos).comp θ' h1).congr_deriv (by
      field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < hval ^ 2 + δ ^ 2)).ne'])
  have hsqrt'_le : |hval * h' / Real.sqrt (hval ^ 2 + δ ^ 2)| ≤ 7 := by
    have hpos : 0 < Real.sqrt (hval ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [abs_div, abs_mul, abs_of_pos hpos, div_le_iff₀ hpos]
    have hle_sq : |hval| ≤ Real.sqrt (hval ^ 2 + δ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg δ])
    nlinarith [abs_nonneg hval, abs_nonneg h']
  have hbp_d : HasDerivAt (fun t => smoothBump ((t - Real.pi / 4) / δ))
      (deriv smoothBump ((θ' - Real.pi / 4) / δ) / δ) θ' := by
    have h0 := (smoothBump_contDiff.differentiable (by simp) ((θ' - Real.pi / 4) / δ)).hasDerivAt
    have h1 := ((hasDerivAt_id θ').sub_const (Real.pi / 4)).div_const δ
    change HasDerivAt (smoothBump ∘ fun t => (t - Real.pi / 4) / δ) _ θ'
    exact (h0.comp θ' h1).congr_deriv (by ring)
  have hbp'_bd : ∀ u : ℝ, |deriv smoothBump u| ≤ 4 * M := by
    intro u
    have hd1 : HasDerivAt (fun x => Real.smoothTransition (2 + 2 * x))
        (2 * deriv Real.smoothTransition (2 + 2 * u)) u := by
      have h0 := ((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp) (2 + 2 * u)).hasDerivAt
      have h1 : HasDerivAt (fun x => 2 + 2 * x) 2 u :=
        (((hasDerivAt_id u).const_mul (2 : ℝ)).const_add (2 : ℝ)).congr_deriv (by ring)
      change HasDerivAt (Real.smoothTransition ∘ fun x => 2 + 2 * x) _ u
      exact (h0.comp u h1).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x => Real.smoothTransition (2 - 2 * x))
        (-2 * deriv Real.smoothTransition (2 - 2 * u)) u := by
      have h0 := ((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp) (2 - 2 * u)).hasDerivAt
      have h1 : HasDerivAt (fun x => 2 - 2 * x) (-2) u :=
        ((hasDerivAt_const u (2 : ℝ)).sub ((hasDerivAt_id u).const_mul (2 : ℝ))).congr_deriv (by ring)
      change HasDerivAt (Real.smoothTransition ∘ fun x => 2 - 2 * x) _ u
      exact (h0.comp u h1).congr_deriv (by ring)
    have hd_sb : HasDerivAt smoothBump
        (2 * deriv Real.smoothTransition (2 + 2 * u) * Real.smoothTransition (2 - 2 * u) +
          Real.smoothTransition (2 + 2 * u) * (-2 * deriv Real.smoothTransition (2 - 2 * u))) u :=
      hd1.mul hd2
    rw [hd_sb.deriv]
    have hs1 : |Real.smoothTransition (2 + 2 * u)| ≤ 1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
    have hs2 : |Real.smoothTransition (2 - 2 * u)| ≤ 1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
    have h1 : |2 * deriv Real.smoothTransition (2 + 2 * u) * Real.smoothTransition (2 - 2 * u)| ≤ 2 * M := by
      rw [abs_mul, abs_mul, abs_of_pos (zero_lt_two (α := ℝ))]
      calc 2 * |deriv Real.smoothTransition (2 + 2 * u)| * |Real.smoothTransition (2 - 2 * u)|
          ≤ 2 * M * 1 := by gcongr; exact hM _
        _ = 2 * M := mul_one _
    have h2 : |Real.smoothTransition (2 + 2 * u) * (-2 * deriv Real.smoothTransition (2 - 2 * u))| ≤ 2 * M := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (zero_lt_two (α := ℝ))]
      calc |Real.smoothTransition (2 + 2 * u)| * (2 * |deriv Real.smoothTransition (2 - 2 * u)|)
          ≤ 1 * (2 * M) := by gcongr; exact hM _
        _ = 2 * M := one_mul _
    exact (abs_add_le _ _).trans (by linarith)
  -- Obtain HasDerivAt (R_cor δ) rc' θ' with |rc'| ≤ 4 * M + 28
  have hRcor_d : ∃ rc' : ℝ, HasDerivAt (R_cor δ) rc' θ' ∧ |rc'| ≤ 4 * M + 28 := by
    by_cases hnear : |θ' - Real.pi / 4| < δ / 2
    · refine ⟨(a' + b') / 2 + hval * h' / Real.sqrt (hval ^ 2 + δ ^ 2), ?_, ?_⟩
      · have hev : R_cor δ =ᶠ[𝓝 θ'] fun t =>
            (d0 / Real.sin t + d0 / Real.cos t) / 2 +
              Real.sqrt (((d0 / Real.sin t - d0 / Real.cos t) / 2) ^ 2 + δ ^ 2) := by
          have hopen : IsOpen {t : ℝ | |t - Real.pi / 4| < δ / 2} :=
            isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
          filter_upwards [hopen.mem_nhds hnear] with t ht
          dsimp only [R_cor]
          have hbp1 : smoothBump ((t - Real.pi / 4) / δ) = 1 := by
            apply smoothBump_eq_one; rw [abs_div, abs_of_pos hδ0, div_le_iff₀ hδ0]; linarith
          rw [hbp1]; ring
        exact (hm_d.add hsqrt_d).congr_of_eventuallyEq hev
      · exact (abs_add_le _ _).trans (by linarith)
    · -- |θ' - π/4| ≥ δ / 2 > 0, so hval ≠ 0!
      have hne0 : hval ≠ 0 := by
        rw [not_lt, le_abs] at hnear
        rcases hnear with hgt | hlt
        · have hsc : Real.cos θ' < Real.sin θ' := by
            rw [← Real.sin_pi_div_two_sub θ']
            exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
              (by linarith [hmem_win.2, Real.pi_gt_three])
              (by linarith [hmem_win.2, Real.pi_gt_three]) (by linarith)
          have hdiv := div_lt_div_of_pos_left (a := d0) (by linarith [d0_bounds.1]) (by linarith : 0 < Real.cos θ') hsc
          dsimp only [hval]; linarith
        · have hsc : Real.sin θ' < Real.cos θ' := by
            rw [← Real.sin_pi_div_two_sub θ']
            exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
              (by linarith [hmem_win.1, Real.pi_gt_three])
              (by linarith [hmem_win.1, Real.pi_gt_three]) (by linarith)
          have hdiv := div_lt_div_of_pos_left (a := d0) (by linarith [d0_bounds.1]) (by linarith : 0 < Real.sin θ') hsc
          dsimp only [hval]; linarith
      -- HasDerivAt (fun t => |h(t)|) (sgn * h') θ' with |sgn * h'| ≤ 7
      have habs_h_d : ∃ ah' : ℝ,
          HasDerivAt (fun t => |(d0 / Real.sin t - d0 / Real.cos t) / 2|) ah' θ' ∧ |ah'| ≤ 7 := by
        rcases lt_or_gt_of_ne hne0 with hneg | hpos
        · refine ⟨-h', ?_, by rwa [abs_neg]⟩
          have hev : (fun t => |(d0 / Real.sin t - d0 / Real.cos t) / 2|) =ᶠ[𝓝 θ']
              fun t => -((d0 / Real.sin t - d0 / Real.cos t) / 2) := by
            filter_upwards [hh_d.continuousAt.eventually (gt_mem_nhds hneg)] with t ht
            exact abs_of_neg ht
          exact hh_d.neg.congr_of_eventuallyEq hev
        · refine ⟨h', ?_, hh'_le⟩
          have hev : (fun t => |(d0 / Real.sin t - d0 / Real.cos t) / 2|) =ᶠ[𝓝 θ']
              fun t => (d0 / Real.sin t - d0 / Real.cos t) / 2 := by
            filter_upwards [hh_d.continuousAt.eventually (lt_mem_nhds hpos)] with t ht
            exact abs_of_pos ht
          exact hh_d.congr_of_eventuallyEq hev
      obtain ⟨ah', hah'_d, hah'_le⟩ := habs_h_d
      -- Rewrite R_cor δ t = m t + |h t| + bp t * (√(h t ^ 2 + δ^2) - |h t|)
      have hdiff_d := hsqrt_d.sub hah'_d
      have hprod_d := hbp_d.mul hdiff_d
      have htot_d : HasDerivAt (R_cor δ)
          ((a' + b') / 2 + ah' +
            (deriv smoothBump ((θ' - Real.pi / 4) / δ) / δ *
              (Real.sqrt (hval ^ 2 + δ ^ 2) - |hval|) +
            smoothBump ((θ' - Real.pi / 4) / δ) *
              (hval * h' / Real.sqrt (hval ^ 2 + δ ^ 2) - ah'))) θ' := by
        have heq : R_cor δ = fun t =>
            ((d0 / Real.sin t + d0 / Real.cos t) / 2 + |(d0 / Real.sin t - d0 / Real.cos t) / 2|) +
              smoothBump ((t - Real.pi / 4) / δ) *
                (Real.sqrt (((d0 / Real.sin t - d0 / Real.cos t) / 2) ^ 2 + δ ^ 2) -
                  |(d0 / Real.sin t - d0 / Real.cos t) / 2|) := by
          ext t; dsimp only [R_cor]; ring
        rw [heq]
        exact (hm_d.add hah'_d).add hprod_d
      refine ⟨_, htot_d, ?_⟩
      have hdiff_val : abs (Real.sqrt (hval ^ 2 + δ ^ 2) - |hval|) ≤ δ := by
        have hge : |hval| ≤ Real.sqrt (hval ^ 2 + δ ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg δ])
        have hle : Real.sqrt (hval ^ 2 + δ ^ 2) ≤ |hval| + δ := by
          have h1 : hval ^ 2 + δ ^ 2 ≤ (|hval| + δ) ^ 2 := by
            have : |hval| ^ 2 = hval ^ 2 := sq_abs hval
            nlinarith [abs_nonneg hval]
          calc Real.sqrt (hval ^ 2 + δ ^ 2) ≤ Real.sqrt ((|hval| + δ) ^ 2) := Real.sqrt_le_sqrt h1
            _ = |hval| + δ := Real.sqrt_sq (by linarith [abs_nonneg hval])
        rw [abs_of_nonneg (by linarith)]; linarith
      have hbp_val : |smoothBump ((θ' - Real.pi / 4) / δ)| ≤ 1 := by
        rw [abs_of_nonneg (smoothBump_nonneg _)]; exact smoothBump_le_one _
      have hbp'_val : |deriv smoothBump ((θ' - Real.pi / 4) / δ) / δ| ≤ 4 * M / δ := by
        rw [abs_div, abs_of_pos hδ0]; exact div_le_div_of_nonneg_right (hbp'_bd _) hδ0.le
      have ht1 : |deriv smoothBump ((θ' - Real.pi / 4) / δ) / δ * (Real.sqrt (hval ^ 2 + δ ^ 2) - |hval|)| ≤ 4 * M := by
        rw [abs_mul]
        calc _ ≤ (4 * M / δ) * δ := by gcongr
          _ = 4 * M := div_mul_cancel₀ _ hδ0.ne'
      have ht2 : |smoothBump ((θ' - Real.pi / 4) / δ) * (hval * h' / Real.sqrt (hval ^ 2 + δ ^ 2) - ah')| ≤ 14 := by
        rw [abs_mul]
        have hd_bd : |hval * h' / Real.sqrt (hval ^ 2 + δ ^ 2) - ah'| ≤ 14 :=
          (abs_sub _ _).trans (by linarith)
        exact (mul_le_mul hbp_val hd_bd (abs_nonneg _) zero_le_one).trans (by norm_num)
      calc |(a' + b') / 2 + ah' +
            (deriv smoothBump ((θ' - Real.pi / 4) / δ) / δ * (Real.sqrt (hval ^ 2 + δ ^ 2) - |hval|) +
            smoothBump ((θ' - Real.pi / 4) / δ) * (hval * h' / Real.sqrt (hval ^ 2 + δ ^ 2) - ah'))|
          ≤ |(a' + b') / 2 + ah'| +
            |deriv smoothBump ((θ' - Real.pi / 4) / δ) / δ * (Real.sqrt (hval ^ 2 + δ ^ 2) - |hval|) +
            smoothBump ((θ' - Real.pi / 4) / δ) * (hval * h' / Real.sqrt (hval ^ 2 + δ ^ 2) - ah')| :=
              abs_add_le _ _
        _ ≤ (|(a' + b') / 2| + |ah'|) + (4 * M + 14) := by
              linarith [abs_add_le ((a' + b') / 2) ah',
                        abs_add_le (deriv smoothBump ((θ' - Real.pi / 4) / δ) / δ * (Real.sqrt (hval ^ 2 + δ ^ 2) - |hval|))
                          (smoothBump ((θ' - Real.pi / 4) / δ) * (hval * h' / Real.sqrt (hval ^ 2 + δ ^ 2) - ah'))]
        _ ≤ 4 * M + 28 := by linarith
  exact hRcor_d

/-- Uniform derivative bound `|deriv (R_star δ) θ| ≤ M_R` independent of `δ ∈ (0, 1/1000)`! -/
lemma R_star_deriv_bound :
    ∃ M_R : ℝ, 1 ≤ M_R ∧ ∀ δ ∈ Ioo (0 : ℝ) (1 / 1000), ∀ θ : ℝ, |deriv (R_star δ) θ| ≤ M_R := by
  obtain ⟨M, hM1, hM⟩ := exists_bound_deriv_st
  refine ⟨7 * M + 30, by linarith, fun δ hδ θ => ?_⟩
  have hδ0 : 0 < δ := hδ.1
  have hδs : δ < 1 / 1000 := hδ.2
  -- Reduce to θ' ∈ [-π, π) using 2π-periodicity
  set k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  set θ' := θ - 2 * Real.pi * (k : ℝ)
  have hper_deriv : deriv (R_star δ) θ = deriv (R_star δ) θ' := by
    have hperZ : ∀ (m : ℤ) (x : ℝ), R_star δ (x + m * (2 * Real.pi)) = R_star δ x := by
      intro m
      induction m using Int.induction_on with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        have : x + ((n : ℤ) + 1 : ℤ) * (2 * Real.pi) = (x + (n : ℤ) * (2 * Real.pi)) + 2 * Real.pi := by
          push_cast; ring
        rw [this, R_star_periodic, ih]
      | pred n ih =>
        intro x
        have : x + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi) + 2 * Real.pi = x + (-(n : ℤ) : ℤ) * (2 * Real.pi) := by
          push_cast; ring
        rw [← R_star_periodic, this, ih]
    have heq : (fun t => R_star δ (t + 2 * Real.pi * (k : ℝ))) = R_star δ := by
      ext t; have := hperZ k t; convert this using 2; ring
    have hd := ((R_star_contDiff hδ0 hδs).differentiable (by simp) θ).hasDerivAt
    have hadd : HasDerivAt (fun x : ℝ => x + 2 * Real.pi * (k : ℝ)) 1 θ' :=
      (hasDerivAt_id θ').add_const (2 * Real.pi * (k : ℝ))
    have harg : θ' + 2 * Real.pi * (k : ℝ) = θ := by dsimp only [θ']; ring
    have hcomp : HasDerivAt (fun x => R_star δ (x + 2 * Real.pi * (k : ℝ))) (deriv (R_star δ) θ) θ' := by
      have hd' : HasDerivAt (R_star δ) (deriv (R_star δ) θ) (θ' + 2 * Real.pi * (k : ℝ)) := by rw [harg]; exact hd
      exact (hd'.comp θ' hadd).congr_deriv (mul_one _)
    rw [heq] at hcomp
    exact hcomp.deriv.symm
  rw [hper_deriv]
  -- If θ' ∉ Ioo θ₁ θ₂, then R_star δ is locally constant = 1 on an open set, or at endpoints deriv = 0 by continuity!
  by_cases hθ : θ' ∈ Ioo θ₁ θ₂
  · -- Near θ' ∈ (θ₁, θ₂), R_star δ agrees with fun t => 1 - ψ_out δ t * (1 - R_cor δ t)
    have hmem_win : θ' ∈ Ioo (1 / 2 : ℝ) (11 / 10 : ℝ) :=
      ⟨by linarith [hθ.1, θ₁_gt], by linarith [hθ.2, θ₂_bounds.2]⟩
    have hev_base : R_star δ =ᶠ[𝓝 θ'] fun t => 1 - ψ_out δ t * (1 - R_cor δ t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hmem_win] with t ht
      rw [R_star_eq_base (by linarith [ht.1, Real.pi_gt_three]) (by linarith [ht.2, Real.pi_gt_three])]
      dsimp only [R_base]; rw [if_pos ht]
    rw [hev_base.deriv_eq]
    obtain ⟨hsin_lb, hcos_lb⟩ := sin_cos_bounds_on_window ⟨hmem_win.1.le, hmem_win.2.le⟩
    -- Derivative bounds for a(t) = d0/sin t and b(t) = d0/cos t on Ioo (1/2) (11/10)
    have ha_d : ∀ t ∈ Ioo (1 / 2 : ℝ) (11 / 10 : ℝ),
        HasDerivAt (fun x => d0 / Real.sin x) (-d0 * Real.cos t / Real.sin t ^ 2) t := by
      intro t ht
      obtain ⟨hs, _⟩ := sin_cos_bounds_on_window ⟨ht.1.le, ht.2.le⟩
      exact ((hasDerivAt_const t d0).div (Real.hasDerivAt_sin t) (by linarith)).congr_deriv (by ring)
    have hb_d : ∀ t ∈ Ioo (1 / 2 : ℝ) (11 / 10 : ℝ),
        HasDerivAt (fun x => d0 / Real.cos x) (d0 * Real.sin t / Real.cos t ^ 2) t := by
      intro t ht
      obtain ⟨_, hc⟩ := sin_cos_bounds_on_window ⟨ht.1.le, ht.2.le⟩
      exact ((hasDerivAt_const t d0).div (Real.hasDerivAt_cos t) (by linarith)).congr_deriv (by ring)
    have ha'_bd : ∀ t ∈ Ioo (1 / 2 : ℝ) (11 / 10 : ℝ),
        |-d0 * Real.cos t / Real.sin t ^ 2| ≤ 7 := by
      intro t ht
      obtain ⟨hs, _⟩ := sin_cos_bounds_on_window ⟨ht.1.le, ht.2.le⟩
      have hsp : 0 < Real.sin t ^ 2 := pow_pos (by linarith) 2
      rw [abs_div, abs_mul, abs_neg, abs_of_pos (by linarith [d0_bounds.1]),
          abs_of_pos hsp, div_le_iff₀ hsp]
      have h1 : d0 * |Real.cos t| ≤ 1 := by
        calc d0 * |Real.cos t| ≤ 1 * 1 := mul_le_mul (by linarith [d0_bounds.2]) (Real.abs_cos_le_one t)
              (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      nlinarith
    have hb'_bd : ∀ t ∈ Ioo (1 / 2 : ℝ) (11 / 10 : ℝ),
        |d0 * Real.sin t / Real.cos t ^ 2| ≤ 7 := by
      intro t ht
      obtain ⟨_, hc⟩ := sin_cos_bounds_on_window ⟨ht.1.le, ht.2.le⟩
      have hcp : 0 < Real.cos t ^ 2 := pow_pos (by linarith) 2
      rw [abs_div, abs_mul, abs_of_pos (by linarith [d0_bounds.1]),
          abs_of_pos hcp, div_le_iff₀ hcp]
      have h1 : d0 * |Real.sin t| ≤ 1 := by
        calc d0 * |Real.sin t| ≤ 1 * 1 := mul_le_mul (by linarith [d0_bounds.2]) (Real.abs_sin_le_one t)
              (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      nlinarith
    -- Case split: near θ₁, near θ₂, or middle [θ₁ + δ, θ₂ - δ]
    by_cases hleft : θ' < θ₁ + δ
    · -- On (θ₁, θ₁ + δ): ψ_out δ t = st((t - θ₁)/δ) and R_cor δ t = d0 / sin t!
      have hev_l : (fun t => 1 - ψ_out δ t * (1 - R_cor δ t)) =ᶠ[𝓝 θ']
          fun t => 1 - Real.smoothTransition ((t - θ₁) / δ) * (1 - d0 / Real.sin t) := by
        filter_upwards [Ioo_mem_nhds hθ.1 hleft] with t ht
        have hst2 : Real.smoothTransition ((θ₂ - t) / δ) = 1 := by
          apply Real.smoothTransition.one_of_one_le
          rw [one_le_div hδ0]; linarith [ht.2, θ_gap_bounds.1]
        have hbp0 : smoothBump ((t - Real.pi / 4) / δ) = 0 := by
          apply smoothBump_eq_zero
          have hpi4 : Real.pi / 4 - θ₁ = (θ₂ - θ₁) / 2 := by dsimp only [θ₂]; ring
          rw [abs_div, abs_of_pos hδ0, one_le_div hδ0, abs_of_nonpos (by linarith [ht.2, θ_gap_bounds.1])]
          linarith [ht.2, θ_gap_bounds.1]
        have hsc : Real.sin t ≤ Real.cos t := by
          rw [← Real.sin_pi_div_two_sub t]
          have hpi4 : Real.pi / 4 - θ₁ = (θ₂ - θ₁) / 2 := by dsimp only [θ₂]; ring
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1, θ₁_gt, Real.pi_gt_three])
            (by linarith [ht.1, θ₁_gt, Real.pi_gt_three]) (by linarith [ht.2, θ_gap_bounds.1])
        obtain ⟨hs, hc⟩ := sin_cos_bounds_on_window (θ := t)
          ⟨by linarith [ht.1, θ₁_gt], by linarith [ht.2, θ₂_bounds.2, θ_gap_bounds.1]⟩
        have hnn : 0 ≤ (d0 / Real.sin t - d0 / Real.cos t) / 2 := by
          have := div_le_div_of_nonneg_left (a := d0) (by linarith [d0_bounds.1]) (by linarith : 0 < Real.sin t) hsc
          linarith
        dsimp only [ψ_out, R_cor]
        rw [hst2, mul_one, hbp0, sub_zero, one_mul, zero_mul, add_zero, abs_of_nonneg hnn]
        ring
      rw [hev_l.deriv_eq]
      have hd_st : HasDerivAt (fun t => Real.smoothTransition ((t - θ₁) / δ))
          (deriv Real.smoothTransition ((θ' - θ₁) / δ) / δ) θ' := by
        have h0 := ((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp) ((θ' - θ₁) / δ)).hasDerivAt
        have h1 : HasDerivAt (fun t => (t - θ₁) / δ) (1 / δ) θ' :=
          ((hasDerivAt_id θ').sub_const θ₁).div_const δ
        change HasDerivAt (Real.smoothTransition ∘ fun t => (t - θ₁) / δ) _ θ'
        rw [div_eq_mul_one_div]
        exact h0.comp θ' h1
      have hd_1a : HasDerivAt (fun t => 1 - d0 / Real.sin t) (d0 * Real.cos θ' / Real.sin θ' ^ 2) θ' :=
        ((hasDerivAt_const θ' (1 : ℝ)).sub (ha_d θ' hmem_win)).congr_deriv (by ring)
      have hd_all : HasDerivAt (fun t => 1 - Real.smoothTransition ((t - θ₁) / δ) * (1 - d0 / Real.sin t))
          (0 - (deriv Real.smoothTransition ((θ' - θ₁) / δ) / δ * (1 - d0 / Real.sin θ') +
            Real.smoothTransition ((θ' - θ₁) / δ) * (d0 * Real.cos θ' / Real.sin θ' ^ 2))) θ' :=
        (hasDerivAt_const θ' (1 : ℝ)).sub (hd_st.mul hd_1a)
      rw [hd_all.deriv]
      -- Bound |1 - d0 / sin θ'| ≤ 7 * (θ' - θ₁) ≤ 7 * δ via MVT!
      have h1a_bd : |1 - d0 / Real.sin θ'| ≤ 7 * δ := by
        have hmvt : ‖d0 / Real.sin θ' - d0 / Real.sin θ₁‖ ≤ 7 * ‖θ' - θ₁‖ := by
          refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun t ht => (ha_d t ⟨by linarith [ht.1, θ₁_gt], by linarith [ht.2, hθ.2, θ₂_bounds.2]⟩).hasDerivWithinAt)
            (fun t ht => by
              rw [Real.norm_eq_abs]
              exact ha'_bd t ⟨by linarith [ht.1, θ₁_gt], by linarith [ht.2, hθ.2, θ₂_bounds.2]⟩)
            (convex_Icc θ₁ θ') (left_mem_Icc.mpr hθ.1.le) (right_mem_Icc.mpr hθ.1.le)
        rw [sin_θ₁, div_self (by linarith [d0_bounds.1]), Real.norm_eq_abs, Real.norm_eq_abs,
            abs_sub_comm, abs_of_pos (sub_pos.mpr hθ.1)] at hmvt
        linarith
      have hst_bd : |Real.smoothTransition ((θ' - θ₁) / δ)| ≤ 1 := by
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
      have hst'_bd : |deriv Real.smoothTransition ((θ' - θ₁) / δ) / δ| ≤ M / δ := by
        rw [abs_div, abs_of_pos hδ0]; exact div_le_div_of_nonneg_right (hM _) hδ0.le
      have ha'_θ : |d0 * Real.cos θ' / Real.sin θ' ^ 2| ≤ 7 := by
        have := ha'_bd θ' hmem_win
        rwa [show -d0 * Real.cos θ' / Real.sin θ' ^ 2 = -(d0 * Real.cos θ' / Real.sin θ' ^ 2) by ring, abs_neg] at this
      calc |0 - (deriv Real.smoothTransition ((θ' - θ₁) / δ) / δ * (1 - d0 / Real.sin θ') +
            Real.smoothTransition ((θ' - θ₁) / δ) * (d0 * Real.cos θ' / Real.sin θ' ^ 2))|
          = |deriv Real.smoothTransition ((θ' - θ₁) / δ) / δ * (1 - d0 / Real.sin θ') +
            Real.smoothTransition ((θ' - θ₁) / δ) * (d0 * Real.cos θ' / Real.sin θ' ^ 2)| := by
              rw [zero_sub, abs_neg]
        _ ≤ |deriv Real.smoothTransition ((θ' - θ₁) / δ) / δ * (1 - d0 / Real.sin θ')| +
            |Real.smoothTransition ((θ' - θ₁) / δ) * (d0 * Real.cos θ' / Real.sin θ' ^ 2)| :=
              abs_add_le _ _
        _ = |deriv Real.smoothTransition ((θ' - θ₁) / δ) / δ| * |1 - d0 / Real.sin θ'| +
            |Real.smoothTransition ((θ' - θ₁) / δ)| * |d0 * Real.cos θ' / Real.sin θ' ^ 2| := by
              rw [abs_mul, abs_mul]
        _ ≤ (M / δ) * (7 * δ) + 1 * 7 := by gcongr
        _ = 7 * M + 7 := by field_simp [hδ0.ne']
        _ ≤ 7 * M + 30 := by linarith
    · push_neg at hleft
      by_cases hright : θ₂ - δ < θ'
      · -- Symmetric case on (θ₂ - δ, θ₂): ψ_out δ t = st((θ₂ - t)/δ) and R_cor δ t = d0 / cos t!
        have hev_r : (fun t => 1 - ψ_out δ t * (1 - R_cor δ t)) =ᶠ[𝓝 θ']
            fun t => 1 - Real.smoothTransition ((θ₂ - t) / δ) * (1 - d0 / Real.cos t) := by
          filter_upwards [Ioo_mem_nhds hright hθ.2] with t ht
          have hst1 : Real.smoothTransition ((t - θ₁) / δ) = 1 := by
            apply Real.smoothTransition.one_of_one_le
            rw [one_le_div hδ0]; linarith [ht.1, θ_gap_bounds.1]
          have hbp0 : smoothBump ((t - Real.pi / 4) / δ) = 0 := by
            apply smoothBump_eq_zero
            have hpi4 : θ₂ - Real.pi / 4 = (θ₂ - θ₁) / 2 := by dsimp only [θ₂]; ring
            rw [abs_div, abs_of_pos hδ0, one_le_div hδ0, abs_of_nonneg (by linarith [ht.1, θ_gap_bounds.1])]
            linarith [ht.1, θ_gap_bounds.1]
          have hsc : Real.cos t ≤ Real.sin t := by
            rw [← Real.sin_pi_div_two_sub t]
            have hpi4 : θ₂ - Real.pi / 4 = (θ₂ - θ₁) / 2 := by dsimp only [θ₂]; ring
            exact Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith [ht.2, θ₂_bounds.2, Real.pi_gt_three])
              (by linarith [ht.2, θ₂_bounds.2, Real.pi_gt_three]) (by linarith [ht.1, θ_gap_bounds.1])
          obtain ⟨hs, hc⟩ := sin_cos_bounds_on_window (θ := t)
            ⟨by linarith [ht.1, θ₁_gt, θ_gap_bounds.1], by linarith [ht.2, θ₂_bounds.2]⟩
          have hnp : (d0 / Real.sin t - d0 / Real.cos t) / 2 ≤ 0 := by
            have := div_le_div_of_nonneg_left (a := d0) (by linarith [d0_bounds.1]) (by linarith : 0 < Real.cos t) hsc
            linarith
          dsimp only [ψ_out, R_cor]
          rw [hst1, one_mul, hbp0, sub_zero, one_mul, zero_mul, add_zero, abs_of_nonpos hnp]
          ring
        rw [hev_r.deriv_eq]
        have hd_st : HasDerivAt (fun t => Real.smoothTransition ((θ₂ - t) / δ))
            (-deriv Real.smoothTransition ((θ₂ - θ') / δ) / δ) θ' := by
          have h0 := ((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp) ((θ₂ - θ') / δ)).hasDerivAt
          have h1 : HasDerivAt (fun t => (θ₂ - t) / δ) (-1 / δ) θ' :=
            (((hasDerivAt_const θ' θ₂).sub (hasDerivAt_id θ')).div_const δ).congr_deriv (by ring)
          change HasDerivAt (Real.smoothTransition ∘ fun t => (θ₂ - t) / δ) _ θ'
          exact (h0.comp θ' h1).congr_deriv (by ring)
        have hd_1b : HasDerivAt (fun t => 1 - d0 / Real.cos t) (-d0 * Real.sin θ' / Real.cos θ' ^ 2) θ' :=
          ((hasDerivAt_const θ' (1 : ℝ)).sub (hb_d θ' hmem_win)).congr_deriv (by ring)
        have hd_all : HasDerivAt (fun t => 1 - Real.smoothTransition ((θ₂ - t) / δ) * (1 - d0 / Real.cos t))
            (0 - (-deriv Real.smoothTransition ((θ₂ - θ') / δ) / δ * (1 - d0 / Real.cos θ') +
              Real.smoothTransition ((θ₂ - θ') / δ) * (-d0 * Real.sin θ' / Real.cos θ' ^ 2))) θ' :=
          (hasDerivAt_const θ' (1 : ℝ)).sub (hd_st.mul hd_1b)
        rw [hd_all.deriv]
        have h1b_bd : |1 - d0 / Real.cos θ'| ≤ 7 * δ := by
          have hmvt : ‖d0 / Real.cos θ₂ - d0 / Real.cos θ'‖ ≤ 7 * ‖θ₂ - θ'‖ := by
            refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
              (fun t ht => (hb_d t ⟨by linarith [ht.1, hθ.1, θ₁_gt], by linarith [ht.2, θ₂_bounds.2]⟩).hasDerivWithinAt)
              (fun t ht => by
                rw [Real.norm_eq_abs]
                exact hb'_bd t ⟨by linarith [ht.1, hθ.1, θ₁_gt], by linarith [ht.2, θ₂_bounds.2]⟩)
              (convex_Icc θ' θ₂) (left_mem_Icc.mpr hθ.2.le) (right_mem_Icc.mpr hθ.2.le)
          rw [cos_θ₂, div_self (by linarith [d0_bounds.1]), Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (sub_pos.mpr hθ.2)] at hmvt
          linarith
        have hst_bd : |Real.smoothTransition ((θ₂ - θ') / δ)| ≤ 1 := by
          rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
        have hst'_bd : |-deriv Real.smoothTransition ((θ₂ - θ') / δ) / δ| ≤ M / δ := by
          rw [abs_div, abs_neg, abs_of_pos hδ0]; exact div_le_div_of_nonneg_right (hM _) hδ0.le
        have hb'_θ : |-d0 * Real.sin θ' / Real.cos θ' ^ 2| ≤ 7 := by
          have := hb'_bd θ' hmem_win
          rwa [show -d0 * Real.sin θ' / Real.cos θ' ^ 2 = -(d0 * Real.sin θ' / Real.cos θ' ^ 2) by ring, abs_neg]
        calc |0 - (-deriv Real.smoothTransition ((θ₂ - θ') / δ) / δ * (1 - d0 / Real.cos θ') +
              Real.smoothTransition ((θ₂ - θ') / δ) * (-d0 * Real.sin θ' / Real.cos θ' ^ 2))|
            = |-deriv Real.smoothTransition ((θ₂ - θ') / δ) / δ * (1 - d0 / Real.cos θ') +
              Real.smoothTransition ((θ₂ - θ') / δ) * (-d0 * Real.sin θ' / Real.cos θ' ^ 2)| := by
                rw [zero_sub, abs_neg]
          _ ≤ |-deriv Real.smoothTransition ((θ₂ - θ') / δ) / δ * (1 - d0 / Real.cos θ')| +
              |Real.smoothTransition ((θ₂ - θ') / δ) * (-d0 * Real.sin θ' / Real.cos θ' ^ 2)| :=
                abs_add_le _ _
          _ = |-deriv Real.smoothTransition ((θ₂ - θ') / δ) / δ| * |1 - d0 / Real.cos θ'| +
              |Real.smoothTransition ((θ₂ - θ') / δ)| * |-d0 * Real.sin θ' / Real.cos θ' ^ 2| := by
                rw [abs_mul, abs_mul]
          _ ≤ (M / δ) * (7 * δ) + 1 * 7 := by gcongr
          _ = 7 * M + 7 := by field_simp [hδ0.ne']
          _ ≤ 7 * M + 30 := by linarith
      · push_neg at hright
        -- Middle region: θ' ∈ [θ₁ + δ, θ₂ - δ], where ψ_out = 1 and deriv (ψ_out) = 0?
        -- Careful at the exact endpoints θ₁ + δ and θ₂ - δ: ψ_out' is STILL 0 because smoothTransition' = 0 at 1!
        -- Even cleaner: by continuity of deriv (R_star δ), check on open set? No, directly!
        -- Notice ψ_out δ θ' = 1, and deriv (ψ_out δ) θ' = 0!
        have hψ_at : ψ_out δ θ' = 1 := ψ_out_eq_one hδ0 hleft hright
        have hst'_1 : ∀ x : ℝ, 1 ≤ x → deriv Real.smoothTransition x = 0 := by
          intro x hx
          have hcont_d : Continuous (deriv Real.smoothTransition) :=
            (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).continuous_deriv (by simp)
          have hright0 : Tendsto (deriv Real.smoothTransition) (𝓝[>] x) (𝓝 0) := by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
            have hev : Real.smoothTransition =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
              filter_upwards [Ioi_mem_nhds (hx.trans_lt hy)] with z hz
              exact Real.smoothTransition.one_of_one_le hz.le
            rw [hev.deriv_eq, deriv_const]
          exact tendsto_nhds_unique (hcont_d.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hright0
        have hψ'_0 : HasDerivAt (ψ_out δ) 0 θ' := by
          have hd1 : HasDerivAt (fun t => Real.smoothTransition ((t - θ₁) / δ)) 0 θ' := by
            have h0 := ((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp) ((θ' - θ₁) / δ)).hasDerivAt
            have h1 := ((hasDerivAt_id θ').sub_const θ₁).div_const δ
            have hzero := hst'_1 ((θ' - θ₁) / δ) ((one_le_div hδ0).mpr (by linarith))
            change HasDerivAt (Real.smoothTransition ∘ fun t => (t - θ₁) / δ) _ θ'
            exact (h0.comp θ' h1).congr_deriv (by rw [hzero, zero_mul])
          have hd2 : HasDerivAt (fun t => Real.smoothTransition ((θ₂ - t) / δ)) 0 θ' := by
            have h0 := ((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp) ((θ₂ - θ') / δ)).hasDerivAt
            have h1 := ((hasDerivAt_const θ' θ₂).sub (hasDerivAt_id θ')).div_const δ
            have hzero := hst'_1 ((θ₂ - θ') / δ) ((one_le_div hδ0).mpr (by linarith))
            change HasDerivAt (Real.smoothTransition ∘ fun t => (θ₂ - t) / δ) _ θ'
            exact (h0.comp θ' h1).congr_deriv (by rw [hzero, zero_mul])
          exact (hd1.mul hd2).congr_deriv (by ring)
        have hRcor_d := R_cor_deriv_bound hM1 hM hδ0 hmem_win hsin_lb hcos_lb ha_d hb_d ha'_bd hb'_bd
        obtain ⟨rc', hrc'_d, hrc'_le⟩ := hRcor_d
        have htot : HasDerivAt (fun t => 1 - ψ_out δ t * (1 - R_cor δ t))
            (0 - (0 * (1 - R_cor δ θ') + ψ_out δ θ' * (0 - rc'))) θ' :=
          (hasDerivAt_const θ' (1 : ℝ)).sub (hψ'_0.mul ((hasDerivAt_const θ' (1 : ℝ)).sub hrc'_d))
        rw [htot.deriv, hψ_at]
        have hsimp : 0 - (0 * (1 - R_cor δ θ') + 1 * (0 - rc')) = rc' := by ring
        rw [hsimp]
        linarith
  · -- θ' ∉ Ioo θ₁ θ₂: R_star δ is identically 1 on the left of θ₁ and right of θ₂, so deriv = 0!
    have hcont_d : Continuous (deriv (R_star δ)) :=
      (R_star_contDiff hδ0 hδs).continuous_deriv (by simp)
    have hθ'_lb : -Real.pi ≤ θ' := by
      have hfl := Int.floor_le ((θ + Real.pi) / (2 * Real.pi))
      rw [le_div_iff₀ (by positivity)] at hfl; dsimp only [θ']; linarith
    have hθ'_ub : θ' < Real.pi := by
      have hfl := Int.lt_floor_add_one ((θ + Real.pi) / (2 * Real.pi))
      rw [div_lt_iff₀ (by positivity)] at hfl; dsimp only [θ']; linarith
    simp only [mem_Ioo, not_and_or, not_lt] at hθ
    have hzero : deriv (R_star δ) θ' = 0 := by
      rcases hθ with hle | hge
      · -- Approach from the left: for y ∈ (θ' - 1/2, θ'), R_star δ = 1 locally!
        have hleft0 : Tendsto (deriv (R_star δ)) (𝓝[<] θ') (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT (show θ' - 1 / 2 < θ' by linarith)] with y hy
          have hev : R_star δ =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
            filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
            by_cases hz_ge : -Real.pi ≤ z
            · exact R_star_eq_one_outside hδ0 (Or.inl ⟨hz_ge, hz.2.le.trans hle⟩)
            · push_neg at hz_ge
              rw [← R_star_periodic δ z]
              exact R_star_eq_one_outside hδ0 (Or.inr ⟨by linarith [hz.1, θ₂_bounds.2, Real.pi_gt_three],
                by linarith [Real.pi_gt_three]⟩)
          rw [hev.deriv_eq, deriv_const]
        exact tendsto_nhds_unique (hcont_d.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hleft0
      · -- Approach from the right: for y ∈ (θ', θ' + 1/2), R_star δ = 1 locally!
        have hright0 : Tendsto (deriv (R_star δ)) (𝓝[>] θ') (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (show θ' < θ' + 1 / 2 by linarith)] with y hy
          have hev : R_star δ =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
            filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
            by_cases hz_le : z ≤ Real.pi
            · exact R_star_eq_one_outside hδ0 (Or.inr ⟨hge.trans hz.1.le, hz_le⟩)
            · push_neg at hz_le
              have := R_star_periodic δ (z - 2 * Real.pi)
              rw [show z - 2 * Real.pi + 2 * Real.pi = z by ring] at this
              rw [this]
              exact R_star_eq_one_outside hδ0 (Or.inl ⟨by linarith [Real.pi_gt_three],
                by linarith [hz.2, θ₁_gt, Real.pi_gt_three]⟩)
          rw [hev.deriv_eq, deriv_const]
        exact tendsto_nhds_unique (hcont_d.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hright0
    rw [hzero, abs_zero]
    linarith

end RobinDisproof.NotchedRadius
end

section
open MeasureTheory Set Filter Topology Real
open scoped ContDiff ENNReal NNReal

namespace RobinDisproof.DiskSecondLevel

abbrev Plane := OMA.S_arxiv_2610_34320.Plane

def vec2 (x y : ℝ) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

noncomputable def polarPt (r θ : ℝ) : Plane :=
  vec2 (r * Real.cos θ) (r * Real.sin θ)

private lemma continuous_vec2 : Continuous (fun p : ℝ × ℝ => vec2 p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => vec2 p.1 p.2) =
      fun p => p.1 • vec2 1 0 + p.2 • vec2 0 1 := by
    ext p i; fin_cases i <;> simp [vec2]
  rw [heq]
  exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

private lemma continuous_polarPt_prod (c : Plane) :
    Continuous (fun p : ℝ × ℝ => c + polarPt p.1 p.2) :=
  continuous_const.add (continuous_vec2.comp
    ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
     (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))))

private lemma continuous_polarPt_dir : Continuous (fun p : ℝ × ℝ => polarPt 1 p.2) :=
  continuous_vec2.comp
    ((continuous_const.mul (Real.continuous_cos.comp continuous_snd)).prodMk
     (continuous_const.mul (Real.continuous_sin.comp continuous_snd)))

private lemma intervalIntegral_swap_le {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : ℝ → ℝ → ℝ} (hf : IntegrableOn (Function.uncurry f) (Ioc a b ×ˢ Ioc c d) volume) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hf' : Integrable (Function.uncurry f) ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rwa [Measure.prod_restrict]
  exact MeasureTheory.integral_integral_swap hf'

private lemma vec2_zero (x y : ℝ) : vec2 x y 0 = x := by simp [vec2]
private lemma vec2_one (x y : ℝ) : vec2 x y 1 = y := by simp [vec2]

private lemma norm_plane_sq (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma norm_polarPt_of_nonneg {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖polarPt r θ‖ = r := by
  have hsq : ‖polarPt r θ‖ ^ 2 = r ^ 2 := by
    rw [norm_plane_sq]; simp only [polarPt, vec2_zero, vec2_one]
    have hsc := Real.cos_sq_add_sin_sq θ
    linear_combination r ^ 2 * hsc
  nlinarith [norm_nonneg (polarPt r θ)]

/-- Exact 1D radial Robin bound on `[R, R_max]` for ANY `R > 0` and `β ≥ 0` (used for `BddBelow`!). -/
lemma radial_disk_lower_1d {β R R_max : ℝ} (hβ : 0 ≤ β) (hR : 0 < R) (hRm : R ≤ R_max)
    {g g' : ℝ → ℝ} (hd : ∀ r ∈ Icc R R_max, HasDerivAt g (g' r) r)
    (hg' : ContinuousOn g' (Icc R R_max)) (hgRm : g R_max = 0) :
    (∫ r in R..R_max, r * g' r ^ 2) - β * R * g R ^ 2 ≥
      -β ^ 2 * (∫ r in R..R_max, r * g r ^ 2) := by
  have hg : ContinuousOn g (Icc R R_max) := fun r hr => (hd r hr).continuousAt.continuousWithinAt
  let F : ℝ → ℝ := fun r => -β * r * g r ^ 2
  let F' : ℝ → ℝ := fun r => -β * g r ^ 2 - 2 * β * r * g r * g' r
  have hFd : ∀ r ∈ Icc R R_max, HasDerivAt F (F' r) r := by
    intro r hr
    have h1 : HasDerivAt (fun x => -β * x) (-β) r := by
      simpa using (hasDerivAt_id r).const_mul (-β)
    have h2 : HasDerivAt (fun x => g x ^ 2) (2 * g r * g' r) r :=
      ((hd r hr).pow 2).congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by dsimp only [F']; ring)
  have hF'c : ContinuousOn F' (Icc R R_max) :=
    (continuousOn_const.mul (hg.pow 2)).sub
      ((((continuousOn_const.mul continuousOn_id).mul hg)).mul hg')
  have hftc : ∫ r in R..R_max, F' r = F R_max - F R :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => hFd r (by rwa [uIcc_of_le hRm] at hr))
      (hF'c.intervalIntegrable_of_Icc hRm)
  have hFRm : F R_max = 0 := by simp [F, hgRm]
  have hpt : ∀ r ∈ Icc R R_max,
      -β ^ 2 * (r * g r ^ 2) + F' r ≤ r * g' r ^ 2 := by
    intro r hr
    have hrpos : 0 < r := hR.trans_le hr.1
    have h1 : 0 ≤ r * (g' r + β * g r) ^ 2 := mul_nonneg hrpos.le (sq_nonneg _)
    have h2 : 0 ≤ β * g r ^ 2 := mul_nonneg hβ (sq_nonneg _)
    dsimp only [F']
    linarith
  have hi_c : IntervalIntegrable (fun r => -β ^ 2 * (r * g r ^ 2)) volume R R_max :=
    ((continuousOn_id.mul (hg.pow 2)).intervalIntegrable_of_Icc hRm).const_mul _
  have hi_lhs : IntervalIntegrable (fun r => -β ^ 2 * (r * g r ^ 2) + F' r) volume R R_max :=
    hi_c.add (hF'c.intervalIntegrable_of_Icc hRm)
  have hi_rhs : IntervalIntegrable (fun r => r * g' r ^ 2) volume R R_max :=
    (continuousOn_id.mul (hg'.pow 2)).intervalIntegrable_of_Icc hRm
  have hint := intervalIntegral.integral_mono_on hRm hi_lhs hi_rhs hpt
  rw [intervalIntegral.integral_add hi_c (hF'c.intervalIntegrable_of_Icc hRm),
      intervalIntegral.integral_const_mul, hftc, hFRm, zero_sub] at hint
  dsimp only [F] at hint
  linarith

/-- Positive integral of a continuous function that is nonzero at some point of an open set. -/
lemma setIntegral_sq_pos_of_ne_zero {Ω : Set Plane} (hopen : IsOpen Ω)
    {u : Plane → ℝ} (hu_cont : Continuous u) (hu_cs : HasCompactSupport u)
    (hne : ∃ x ∈ Ω, u x ≠ 0) :
    0 < ∫ x in Ω, u x ^ 2 := by
  obtain ⟨x₀, hx₀, hux₀⟩ := hne
  have hpos₀ : 0 < u x₀ ^ 2 := sq_pos_of_ne_zero hux₀
  have hopen_pos : IsOpen {x : Plane | u x₀ ^ 2 / 2 < u x ^ 2} :=
    isOpen_lt continuous_const (hu_cont.pow 2)
  have hmem : x₀ ∈ Ω ∩ {x : Plane | u x₀ ^ 2 / 2 < u x ^ 2} :=
    ⟨hx₀, show u x₀ ^ 2 / 2 < u x₀ ^ 2 by linarith⟩
  obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp (hopen.inter hopen_pos) x₀ hmem
  have hball_sub : Metric.ball x₀ r ⊆ Ω := hrsub.trans inter_subset_left
  have hint : IntegrableOn (fun x => u x ^ 2) Ω volume :=
    ((hu_cont.pow 2).integrable_of_hasCompactSupport
      (hu_cs.comp_left (zero_pow two_ne_zero))).integrableOn
  have hmono : ∫ x in Metric.ball x₀ r, u x ^ 2 ≤ ∫ x in Ω, u x ^ 2 :=
    setIntegral_mono_set hint
      (ae_of_all _ fun x => sq_nonneg (u x))
      (Eventually.of_forall hball_sub)
  have hball_lb : ∫ x in Metric.ball x₀ r, (u x₀ ^ 2 / 2) ≤ ∫ x in Metric.ball x₀ r, u x ^ 2 := by
    refine setIntegral_mono_on (continuousOn_const.integrableOn_compact (isCompact_closedBall x₀ r) |>.mono_set Metric.ball_subset_closedBall)
      (hint.mono_set hball_sub) measurableSet_ball (fun x hx => ?_)
    exact (hrsub hx).2.le
  rw [setIntegral_const, smul_eq_mul] at hball_lb
  have hvol_pos : 0 < volume.real (Metric.ball x₀ r) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨Metric.measure_ball_pos volume x₀ hrpos, measure_ball_lt_top⟩
  have hconst_pos : 0 < volume.real (Metric.ball x₀ r) * (u x₀ ^ 2 / 2) :=
    mul_pos hvol_pos (by linarith)
  linarith

/-- Universal lower bound on `robinQuotient (-1000) (Metric.ball 0 R) u` for any `u ∈ C^∞_c`
nonzero on `exterior (Metric.ball 0 R)` (gives `BddBelow` for `secondLevel` on a disk!). -/
private lemma integrableOn_fderiv_norm_sq {Ω : Set Plane} {f : Plane → ℝ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f) :
    IntegrableOn (fun x => ‖fderiv ℝ f x‖ ^ 2) Ω volume := by
  have hcont : Continuous (fun x => ‖fderiv ℝ f x‖ ^ 2) :=
    ((hf_cd.continuous_fderiv (by simp)).norm).pow 2
  have hcs : HasCompactSupport (fun x => ‖fderiv ℝ f x‖ ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact hf_cs.isCompact ?_
    intro x hx
    by_contra hnot
    have hev : f =ᶠ[𝓝 x] Function.const Plane (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have h0 : fderiv ℝ f x = 0 := by rw [hev.fderiv_eq, fderiv_const]; rfl
    exact hx (by dsimp only; rw [h0, norm_zero, zero_pow two_ne_zero])
  exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn

private lemma hasCompactSupport_sq {f : Plane → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => f x ^ 2) :=
  HasCompactSupport.of_support_subset_isCompact hf.isCompact fun x hx =>
    subset_tsupport f fun h0 => hx (by dsimp only; rw [h0, zero_pow two_ne_zero])

private lemma hasCompactSupport_mul_fn {f g : Plane → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => f x * g x) :=
  HasCompactSupport.of_support_subset_isCompact hf.isCompact fun x hx =>
    subset_tsupport f fun h0 => hx (by dsimp only; rw [h0, zero_mul])

private lemma hasCompactSupport_lincomb {f g : Plane → ℝ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) (a b : ℝ) :
    HasCompactSupport (a • f + b • g) :=
  HasCompactSupport.of_support_subset_isCompact (hf.isCompact.union hg.isCompact) fun x hx => by
    by_contra hnot
    have h1 : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot (Or.inl h))
    have h2 : g x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot (Or.inr h))
    exact hx (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2, mul_zero, add_zero])

lemma disk_robinQuotient_ge {R : ℝ} (hR : 0 < R) {u : Plane → ℝ}
    (hu_cd : ContDiff ℝ ∞ u) (hu_cs : HasCompactSupport u)
    (hne : ∃ x ∈ OMA.S_arxiv_2610_34320.exterior (Metric.ball (0 : Plane) R), u x ≠ 0)
    (hpolar : ∀ (c : Plane) (f : Plane → ℝ), Integrable f volume →
      ∫ x, f x = ∫ r in Ioi (0 : ℝ), ∫ θ in (-Real.pi)..Real.pi, r * f (c + polarPt r θ))
    (hpolar_r : ∀ {u : Plane → ℝ} {c : Plane} {r θ : ℝ},
      DifferentiableAt ℝ u (c + polarPt r θ) →
      HasDerivAt (fun s => u (c + polarPt s θ))
        (fderiv ℝ u (c + polarPt r θ) (polarPt 1 θ)) r)
    (hpolar_grad : ∀ {u : Plane → ℝ} {c : Plane} {r θ : ℝ}, r ≠ 0 →
      DifferentiableAt ℝ u (c + polarPt r θ) →
      ‖fderiv ℝ u (c + polarPt r θ)‖ ^ 2 =
        (fderiv ℝ u (c + polarPt r θ) (polarPt 1 θ)) ^ 2 +
          (fderiv ℝ u (c + polarPt r θ) (polarPt 1 (θ + Real.pi / 2))) ^ 2)
    (hbdry : ∀ {g : Plane → ℝ}, Continuous g →
      ∫ x in frontier (Metric.ball (0 : Plane) R), g x ∂μH[1] =
        ∫ θ in (-Real.pi)..Real.pi, g (0 + polarPt R θ) * R) :
    -1000 ^ 2 ≤ OMA.S_arxiv_2610_34320.robinQuotient (-1000) (Metric.ball (0 : Plane) R) u := by
  set Ω := Metric.ball (0 : Plane) R
  set ext := OMA.S_arxiv_2610_34320.exterior Ω
  have hclos : closure Ω = Metric.closedBall (0 : Plane) R := closure_ball (0 : Plane) hR.ne'
  have hext_eq : ext = {x : Plane | R < ‖x‖} := by
    ext x; simp only [ext, OMA.S_arxiv_2610_34320.exterior, hclos, mem_compl_iff,
      Metric.mem_closedBall, dist_zero_right, not_le, mem_setOf_eq]
  have hext_open : IsOpen ext := isClosed_closure.isOpen_compl
  have hden_pos : 0 < ∫ x in ext, u x ^ 2 :=
    setIntegral_sq_pos_of_ne_zero hext_open hu_cd.continuous hu_cs hne
  -- Choose R_max > R such that u vanishes outside Metric.ball 0 R_max
  obtain ⟨R_max', hR_max'⟩ := hu_cs.isBounded.subset_ball (0 : Plane)
  set R_max := max (R + 1) R_max'
  have hR_lt : R < R_max := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hu_zero_out : ∀ x : Plane, R_max ≤ ‖x‖ → u x = 0 := by
    intro x hx
    by_contra hne0
    have hmem : x ∈ tsupport u := subset_tsupport u (Function.mem_support.mpr hne0)
    have hlt : ‖x‖ < R_max' := by
      have := hR_max' hmem; rwa [Metric.mem_ball, dist_zero_right] at this
    linarith [le_max_right (R + 1) R_max']
  have hdu_zero_out : ∀ x : Plane, R_max < ‖x‖ → fderiv ℝ u x = 0 := by
    intro x hx
    have hev : u =ᶠ[𝓝 x] Function.const Plane (0 : ℝ) := by
      have hopen : IsOpen {y : Plane | R_max < ‖y‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact hu_zero_out y hy.le
    rw [hev.fderiv_eq, fderiv_const]; rfl
  -- Express ∫_{ext} u^2 and ∫_{ext} ‖∇u‖^2 in polar coordinates on (R, R_max) × (-π, π)
  have hu_diff : ∀ x, DifferentiableAt ℝ u x := fun x => hu_cd.differentiable (by simp) x
  have hgrad_cont : Continuous (fun x => ‖fderiv ℝ u x‖ ^ 2) :=
    ((hu_cd.continuous_fderiv (by simp)).norm).pow 2
  have hu2_polar : ∫ x in ext, u x ^ 2 =
      ∫ θ in (-Real.pi)..Real.pi, ∫ r in R..R_max, r * u (0 + polarPt r θ) ^ 2 := by
    have h1 : ∫ x in ext, u x ^ 2 = ∫ x, ext.indicator (fun y => u y ^ 2) x :=
      (integral_indicator hext_open.measurableSet).symm
    rw [h1, hpolar 0 (fun x => ext.indicator (fun y => u y ^ 2) x) (((hu_cd.continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hu_cs)).indicator hext_open.measurableSet)]
    have hrad : ∀ r ∈ Ioi (0 : ℝ),
        (∫ θ in (-Real.pi)..Real.pi, r * ext.indicator (fun y => u y ^ 2) (0 + polarPt r θ)) =
          (Ioc R R_max).indicator
            (fun r => ∫ θ in (-Real.pi)..Real.pi, r * u (0 + polarPt r θ) ^ 2) r := by
      intro r hr
      have hr0 : 0 < r := hr
      have hnorm : ∀ θ, ‖(0 : Plane) + polarPt r θ‖ = r := fun θ => by
        rw [zero_add, norm_polarPt_of_nonneg hr0.le]
      by_cases hmem : r ∈ Ioc R R_max
      · rw [indicator_of_mem hmem]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        have hin : (0 : Plane) + polarPt r θ ∈ ext := by
          rw [hext_eq, mem_setOf_eq, hnorm]; exact hmem.1
        rw [indicator_of_mem hin]
      · rw [indicator_of_notMem hmem]
        have hzero : ∀ θ, r * ext.indicator (fun y => u y ^ 2) (0 + polarPt r θ) = 0 := by
          intro θ
          simp only [mem_Ioc, not_and_or, not_le, not_lt] at hmem
          rcases hmem with hle | hgt
          · have hnot : (0 : Plane) + polarPt r θ ∉ ext := by
              rw [hext_eq, mem_setOf_eq, hnorm, not_lt]; exact hle
            rw [indicator_of_notMem hnot, mul_zero]
          · have hu0 : u (0 + polarPt r θ) = 0 := hu_zero_out _ (by rw [hnorm]; exact hgt.le)
            by_cases hin : (0 : Plane) + polarPt r θ ∈ ext
            · rw [indicator_of_mem hin, hu0, zero_pow two_ne_zero, mul_zero]
            · rw [indicator_of_notMem hin, mul_zero]
        simp_rw [hzero, intervalIntegral.integral_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hrad,
        setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (show Ioc R R_max ⊆ Ioi (0 : ℝ) from fun r hr => hR.trans hr.1),
        ← intervalIntegral.integral_of_le hR_lt.le]
    -- Fubini on continuous integrand over [R, R_max] × [-π, π]
    have hcont : Continuous (fun p : ℝ × ℝ => p.1 * u (0 + polarPt p.1 p.2) ^ 2) := by
      have hpol : Continuous (fun p : ℝ × ℝ => (0 : Plane) + polarPt p.1 p.2) := continuous_polarPt_prod 0
      exact continuous_fst.mul ((hu_cd.continuous.comp hpol).pow 2)
    exact intervalIntegral_swap_le hR_lt.le (by linarith [Real.pi_pos])
      ((hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
  have hgrad_polar : ∫ x in ext, ‖fderiv ℝ u x‖ ^ 2 ≥
      ∫ θ in (-Real.pi)..Real.pi,
        ∫ r in R..R_max, r * (fderiv ℝ u (0 + polarPt r θ) (polarPt 1 θ)) ^ 2 := by
    have h1 : ∫ x in ext, ‖fderiv ℝ u x‖ ^ 2 =
        ∫ x, ext.indicator (fun y => ‖fderiv ℝ u y‖ ^ 2) x :=
      (integral_indicator hext_open.measurableSet).symm
    have hpol_eq : ∫ x in ext, ‖fderiv ℝ u x‖ ^ 2 =
        ∫ θ in (-Real.pi)..Real.pi, ∫ r in R..R_max, r * ‖fderiv ℝ u (0 + polarPt r θ)‖ ^ 2 := by
      rw [h1, hpolar 0 _ ((integrableOn_fderiv_norm_sq (Ω := ext) hu_cd hu_cs).integrable_indicator hext_open.measurableSet)]
      have hrad : ∀ r ∈ Ioi (0 : ℝ),
          (∫ θ in (-Real.pi)..Real.pi,
              r * ext.indicator (fun y => ‖fderiv ℝ u y‖ ^ 2) (0 + polarPt r θ)) =
            (Ioc R R_max).indicator
              (fun r => ∫ θ in (-Real.pi)..Real.pi, r * ‖fderiv ℝ u (0 + polarPt r θ)‖ ^ 2) r := by
        intro r hr
        have hr0 : 0 < r := hr
        have hnorm : ∀ θ, ‖(0 : Plane) + polarPt r θ‖ = r := fun θ => by
          rw [zero_add, norm_polarPt_of_nonneg hr0.le]
        by_cases hmem : r ∈ Ioc R R_max
        · rw [indicator_of_mem hmem]
          refine intervalIntegral.integral_congr fun θ _ => ?_
          have hin : (0 : Plane) + polarPt r θ ∈ ext := by
            rw [hext_eq, mem_setOf_eq, hnorm]; exact hmem.1
          rw [indicator_of_mem hin]
        · rw [indicator_of_notMem hmem]
          have hzero : ∀ θ, r * ext.indicator (fun y => ‖fderiv ℝ u y‖ ^ 2) (0 + polarPt r θ) = 0 := by
            intro θ
            simp only [mem_Ioc, not_and_or, not_le, not_lt] at hmem
            rcases hmem with hle | hgt
            · have hnot : (0 : Plane) + polarPt r θ ∉ ext := by
                rw [hext_eq, mem_setOf_eq, hnorm, not_lt]; exact hle
              rw [indicator_of_notMem hnot, mul_zero]
            · have hdu0 : fderiv ℝ u (0 + polarPt r θ) = 0 := hdu_zero_out _ (by rw [hnorm]; exact hgt)
              by_cases hin : (0 : Plane) + polarPt r θ ∈ ext
              · rw [indicator_of_mem hin, hdu0, norm_zero, zero_pow two_ne_zero, mul_zero]
              · rw [indicator_of_notMem hin, mul_zero]
          simp_rw [hzero, intervalIntegral.integral_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi hrad,
          setIntegral_indicator measurableSet_Ioc,
          inter_eq_right.mpr (show Ioc R R_max ⊆ Ioi (0 : ℝ) from fun r hr => hR.trans hr.1),
          ← intervalIntegral.integral_of_le hR_lt.le]
      have hpol_c : Continuous (fun p : ℝ × ℝ => (0 : Plane) + polarPt p.1 p.2) := continuous_polarPt_prod 0
      have hcont : Continuous (fun p : ℝ × ℝ => p.1 * ‖fderiv ℝ u (0 + polarPt p.1 p.2)‖ ^ 2) :=
        continuous_fst.mul (hgrad_cont.comp hpol_c)
      exact intervalIntegral_swap_le hR_lt.le (by linarith [Real.pi_pos])
        ((hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
    rw [hpol_eq]
    have hpol_c : Continuous (fun p : ℝ × ℝ => (0 : Plane) + polarPt p.1 p.2) := continuous_polarPt_prod 0
    have hdir_c : Continuous (fun p : ℝ × ℝ => polarPt 1 p.2) := continuous_polarPt_dir
    have hur_c : Continuous (fun p : ℝ × ℝ => p.1 * (fderiv ℝ u (0 + polarPt p.1 p.2) (polarPt 1 p.2)) ^ 2) :=
      continuous_fst.mul
        ((isBoundedBilinearMap_apply.continuous.comp
          (((hu_cd.continuous_fderiv (by simp)).comp hpol_c).prodMk hdir_c)).pow 2)
    have hgr_c : Continuous (fun p : ℝ × ℝ => p.1 * ‖fderiv ℝ u (0 + polarPt p.1 p.2)‖ ^ 2) :=
      continuous_fst.mul (hgrad_cont.comp hpol_c)
    have hc_ur : Continuous (Function.uncurry fun θ r => r * (fderiv ℝ u (0 + polarPt r θ) (polarPt 1 θ)) ^ 2) :=
      hur_c.comp (continuous_snd.prodMk continuous_fst)
    have hc_gr : Continuous (Function.uncurry fun θ r => r * ‖fderiv ℝ u (0 + polarPt r θ)‖ ^ 2) :=
      hgr_c.comp (continuous_snd.prodMk continuous_fst)
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_ur R R_max).intervalIntegrable _ _)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_gr R R_max).intervalIntegrable _ _)
      (fun θ _ => ?_)
    refine intervalIntegral.integral_mono_on hR_lt.le
      ((hur_c.comp (continuous_id.prodMk continuous_const)).intervalIntegrable R R_max)
      ((hgr_c.comp (continuous_id.prodMk continuous_const)).intervalIntegrable R R_max)
      (fun r hr => ?_)
    have hrpos : 0 < r := hR.trans_le hr.1
    have hg := hpolar_grad hrpos.ne' (hu_diff (0 + polarPt r θ))
    rw [hg]
    nlinarith [sq_nonneg (fderiv ℝ u (0 + polarPt r θ) (polarPt 1 (θ + Real.pi / 2)))]
  -- Apply radial_disk_lower_1d for every θ and integrate over (-π, π)!
  have hbdry_eq : ∫ x in frontier Ω, u x ^ 2 ∂μH[1] =
      ∫ θ in (-Real.pi)..Real.pi, u (0 + polarPt R θ) ^ 2 * R :=
    hbdry (hu_cd.continuous.pow 2)
  have h1d_int : ∀ θ ∈ Icc (-Real.pi) Real.pi,
      -1000 ^ 2 * (∫ r in R..R_max, r * u (0 + polarPt r θ) ^ 2) ≤
        (∫ r in R..R_max, r * (fderiv ℝ u (0 + polarPt r θ) (polarPt 1 θ)) ^ 2) -
          1000 * (u (0 + polarPt R θ) ^ 2 * R) := by
    intro θ _
    have hpol_c : Continuous (fun r : ℝ => (0 : Plane) + polarPt r θ) := (continuous_polarPt_prod 0).comp (continuous_id.prodMk continuous_const)
    have hcont_r : Continuous (fun r : ℝ => fderiv ℝ u (0 + polarPt r θ) (polarPt 1 θ)) :=
      isBoundedBilinearMap_apply.continuous.comp
        (((hu_cd.continuous_fderiv (by simp)).comp hpol_c).prodMk continuous_const)
    have hRm0 : u (0 + polarPt R_max θ) = 0 :=
      hu_zero_out _ (by rw [zero_add, norm_polarPt_of_nonneg (hR.trans hR_lt).le])
    have h := radial_disk_lower_1d (β := 1000) (by norm_num) hR hR_lt.le
      (fun r _ => hpolar_r (hu_diff (0 + polarPt r θ))) hcont_r.continuousOn hRm0
    linarith
  have hpol_c : Continuous (fun p : ℝ × ℝ => (0 : Plane) + polarPt p.1 p.2) := continuous_polarPt_prod 0
  have hdir_c : Continuous (fun p : ℝ × ℝ => polarPt 1 p.2) := continuous_polarPt_dir
  have hi_u2 : IntervalIntegrable
      (fun θ => ∫ r in R..R_max, r * u (0 + polarPt r θ) ^ 2) volume (-Real.pi) Real.pi :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((continuous_snd.mul ((hu_cd.continuous.comp (hpol_c.comp (continuous_snd.prodMk continuous_fst))).pow 2)))
      R R_max).intervalIntegrable _ _
  have hi_ur2 : IntervalIntegrable
      (fun θ => ∫ r in R..R_max, r * (fderiv ℝ u (0 + polarPt r θ) (polarPt 1 θ)) ^ 2)
      volume (-Real.pi) Real.pi :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_snd.mul
        ((isBoundedBilinearMap_apply.continuous.comp
          (((hu_cd.continuous_fderiv (by simp)).comp (hpol_c.comp (continuous_snd.prodMk continuous_fst))).prodMk
            (hdir_c.comp (continuous_snd.prodMk continuous_fst)))).pow 2))
      R R_max).intervalIntegrable _ _
  have hi_bd : IntervalIntegrable (fun θ => u (0 + polarPt R θ) ^ 2 * R) volume (-Real.pi) Real.pi :=
    (((hu_cd.continuous.comp (hpol_c.comp (continuous_const.prodMk continuous_id))).pow 2).mul
      continuous_const).intervalIntegrable _ _
  have hint := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    (hi_u2.const_mul (-1000 ^ 2)) (hi_ur2.sub (hi_bd.const_mul 1000)) h1d_int
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hi_ur2 (hi_bd.const_mul 1000),
      intervalIntegral.integral_const_mul] at hint
  have hnum_ge : -1000 ^ 2 * (∫ x in ext, u x ^ 2) ≤
      (∫ x in ext, ‖fderiv ℝ u x‖ ^ 2) + (-1000) * (∫ x in frontier Ω, u x ^ 2 ∂μH[1]) := by
    rw [hu2_polar, hbdry_eq]; linarith
  dsimp only [OMA.S_arxiv_2610_34320.robinQuotient]
  rw [le_div_iff₀ hden_pos]
  exact hnum_ge

/-- Elementary trig integrals on `[-π, π]`: `∫ (a cos θ + b sin θ)^2 = π (a^2 + b^2)`. -/
lemma integral_lincomb_trig_sq (a b : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, (a * Real.cos θ + b * Real.sin θ) ^ 2 =
      Real.pi * (a ^ 2 + b ^ 2) := by
  let F : ℝ → ℝ := fun θ =>
    ((a ^ 2 + b ^ 2) / 2) * θ + ((a ^ 2 - b ^ 2) / 4) * Real.sin (2 * θ) -
      (a * b / 2) * Real.cos (2 * θ)
  have hd : ∀ θ : ℝ, HasDerivAt F ((a * Real.cos θ + b * Real.sin θ) ^ 2) θ := by
    intro θ
    have h1 : HasDerivAt (fun t => ((a ^ 2 + b ^ 2) / 2) * t) ((a ^ 2 + b ^ 2) / 2) θ := by
      simpa using (hasDerivAt_id θ).const_mul ((a ^ 2 + b ^ 2) / 2)
    have h2 : HasDerivAt (fun t => ((a ^ 2 - b ^ 2) / 4) * Real.sin (2 * t))
        (((a ^ 2 - b ^ 2) / 2) * Real.cos (2 * θ)) θ := by
      have h2t : HasDerivAt (fun t => 2 * t) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
      exact (((Real.hasDerivAt_sin (2 * θ)).comp θ h2t).const_mul ((a ^ 2 - b ^ 2) / 4)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t => (a * b / 2) * Real.cos (2 * t))
        (-(a * b) * Real.sin (2 * θ)) θ := by
      have h2t : HasDerivAt (fun t => 2 * t) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
      exact (((Real.hasDerivAt_cos (2 * θ)).comp θ h2t).const_mul (a * b / 2)).congr_deriv (by ring)
    refine ((h1.add h2).sub h3).congr_deriv ?_
    rw [Real.cos_two_mul, Real.sin_two_mul]
    have hsc := Real.cos_sq_add_sin_sq θ
    linear_combination -b ^ 2 * hsc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
        ((((continuous_const.mul Real.continuous_cos).add
          (continuous_const.mul Real.continuous_sin)).pow 2).intervalIntegrable (-Real.pi) Real.pi)]
  dsimp only [F]
  have hs1 : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
  have hs2 : Real.sin (2 * -Real.pi) = 0 := by rw [mul_neg, Real.sin_neg, Real.sin_two_pi, neg_zero]
  have hc1 : Real.cos (2 * Real.pi) = 1 := Real.cos_two_pi
  have hc2 : Real.cos (2 * -Real.pi) = 1 := by rw [mul_neg, Real.cos_neg, Real.cos_two_pi]
  rw [hs1, hs2, hc1, hc2]; ring

/-- For any domain  and 2D subspace  of  functions injecting into ,
the set of Robin quotients  is bounded above. -/
private lemma robinQuotient_bddAbove_pair (Ω : Set Plane)
    {e₁ e₂ : Plane → ℝ}
    (he₁_cd : ContDiff ℝ ∞ e₁) (he₁_cs : HasCompactSupport e₁)
    (he₂_cd : ContDiff ℝ ∞ e₂) (he₂_cs : HasCompactSupport e₂)
    (hlin : ∀ c₁ c₂ : ℝ, (∀ x ∈ OMA.S_arxiv_2610_34320.exterior Ω, (c₁ • e₁ + c₂ • e₂) x = 0) →
      c₁ = 0 ∧ c₂ = 0) :
    ∃ M : ℝ, ∀ c₁ c₂ : ℝ, c₁ ^ 2 + c₂ ^ 2 ≠ 0 →
      OMA.S_arxiv_2610_34320.robinQuotient (-1000) Ω (c₁ • e₁ + c₂ • e₂) ≤ M := by
  set ext := OMA.S_arxiv_2610_34320.exterior Ω
  have hext_open : IsOpen ext := isClosed_closure.isOpen_compl
  have hne_comb : ∀ c₁ c₂ : ℝ, c₁ ^ 2 + c₂ ^ 2 ≠ 0 → ∃ x ∈ ext, (c₁ • e₁ + c₂ • e₂) x ≠ 0 := by
    intro c₁ c₂ hne
    by_contra h
    push Not at h
    obtain ⟨rfl, rfl⟩ := hlin c₁ c₂ h
    exact hne (by norm_num)
  have hA_pos : 0 < ∫ x in ext, e₁ x ^ 2 := by
    have ⟨x, hx, hne⟩ := hne_comb 1 0 (by norm_num)
    exact setIntegral_sq_pos_of_ne_zero hext_open he₁_cd.continuous he₁_cs
      ⟨x, hx, by simpa using hne⟩
  have hC_pos : 0 < ∫ x in ext, e₂ x ^ 2 := by
    have ⟨x, hx, hne⟩ := hne_comb 0 1 (by norm_num)
    exact setIntegral_sq_pos_of_ne_zero hext_open he₂_cd.continuous he₂_cs
      ⟨x, hx, by simpa using hne⟩
  set A := ∫ x in ext, e₁ x ^ 2
  set C := ∫ x in ext, e₂ x ^ 2
  set D := ∫ x in ext, e₁ x * e₂ x
  have hi1 : IntegrableOn (fun x => e₁ x ^ 2) ext volume :=
    ((he₁_cd.continuous.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_sq he₁_cs)).integrableOn
  have hi2 : IntegrableOn (fun x => e₂ x ^ 2) ext volume :=
    ((he₂_cd.continuous.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_sq he₂_cs)).integrableOn
  have hi12 : IntegrableOn (fun x => e₁ x * e₂ x) ext volume :=
    ((he₁_cd.continuous.mul he₂_cd.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_mul_fn he₁_cs)).integrableOn
  have hdet_pos : 0 < A * C - D ^ 2 := by
    have hpos_v0 : 0 < ∫ x in ext, ((-D) • e₁ + A • e₂) x ^ 2 :=
      setIntegral_sq_pos_of_ne_zero hext_open
        ((he₁_cd.continuous.const_smul (-D)).add (he₂_cd.continuous.const_smul A))
        (hasCompactSupport_lincomb he₁_cs he₂_cs (-D) A)
        (hne_comb (-D) A (by nlinarith only [hA_pos, sq_nonneg D]))
    have hv0_eq : ∫ x in ext, ((-D) • e₁ + A • e₂) x ^ 2 = A * (A * C - D ^ 2) := by
      have hfn : (fun x => ((-D) • e₁ + A • e₂) x ^ 2) =
          fun x => A ^ 2 * e₂ x ^ 2 + D ^ 2 * e₁ x ^ 2 - (2 * A * D) * (e₁ x * e₂ x) := by
        ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hi_sum : IntegrableOn (fun x => A ^ 2 * e₂ x ^ 2 + D ^ 2 * e₁ x ^ 2) ext volume :=
        (hi2.const_mul (A ^ 2)).add (hi1.const_mul (D ^ 2))
      rw [hfn, integral_sub hi_sum (hi12.const_mul (2 * A * D)),
          integral_add (hi2.const_mul (A ^ 2)) (hi1.const_mul (D ^ 2)),
          integral_const_mul, integral_const_mul, integral_const_mul]
      ring
    rw [hv0_eq] at hpos_v0
    nlinarith only [hpos_v0, hA_pos]
  set m := (A * C - D ^ 2) / (A + C)
  have hm_pos : 0 < m := div_pos hdet_pos (by linarith only [hA_pos, hC_pos])
  set G1 := ∫ x in ext, ‖fderiv ℝ e₁ x‖ ^ 2
  set G2 := ∫ x in ext, ‖fderiv ℝ e₂ x‖ ^ 2
  have hG1_nn : 0 ≤ G1 := setIntegral_nonneg hext_open.measurableSet (fun _ _ => sq_nonneg _)
  have hG2_nn : 0 ≤ G2 := setIntegral_nonneg hext_open.measurableSet (fun _ _ => sq_nonneg _)
  have hiG1 : IntegrableOn (fun x => ‖fderiv ℝ e₁ x‖ ^ 2) ext volume :=
    integrableOn_fderiv_norm_sq he₁_cd he₁_cs
  have hiG2 : IntegrableOn (fun x => ‖fderiv ℝ e₂ x‖ ^ 2) ext volume :=
    integrableOn_fderiv_norm_sq he₂_cd he₂_cs
  refine ⟨2 * (G1 + G2) / m, fun c₁ c₂ hne => ?_⟩
  have hc_pos : 0 < c₁ ^ 2 + c₂ ^ 2 :=
    lt_of_le_of_ne (by positivity) hne.symm
  have hden_eq : ∫ x in ext, (c₁ • e₁ + c₂ • e₂) x ^ 2 = A * c₁ ^ 2 + 2 * D * c₁ * c₂ + C * c₂ ^ 2 := by
    have hfn : (fun x => (c₁ • e₁ + c₂ • e₂) x ^ 2) =
        fun x => c₁ ^ 2 * e₁ x ^ 2 + (2 * c₁ * c₂) * (e₁ x * e₂ x) + c₂ ^ 2 * e₂ x ^ 2 := by
      ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hi_sum : IntegrableOn (fun x => c₁ ^ 2 * e₁ x ^ 2 + (2 * c₁ * c₂) * (e₁ x * e₂ x)) ext volume :=
      (hi1.const_mul (c₁ ^ 2)).add (hi12.const_mul (2 * c₁ * c₂))
    rw [hfn, integral_add hi_sum (hi2.const_mul (c₂ ^ 2)),
        integral_add (hi1.const_mul (c₁ ^ 2)) (hi12.const_mul (2 * c₁ * c₂)),
        integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  have hden_lb : m * (c₁ ^ 2 + c₂ ^ 2) ≤ ∫ x in ext, (c₁ • e₁ + c₂ • e₂) x ^ 2 := by
    rw [hden_eq]
    have hid : (A + C) * (A * c₁ ^ 2 + 2 * D * c₁ * c₂ + C * c₂ ^ 2) -
        (A * C - D ^ 2) * (c₁ ^ 2 + c₂ ^ 2) =
        (A * c₁ + D * c₂) ^ 2 + (D * c₁ + C * c₂) ^ 2 := by ring
    have hge0 : (A * C - D ^ 2) * (c₁ ^ 2 + c₂ ^ 2) ≤
        (A + C) * (A * c₁ ^ 2 + 2 * D * c₁ * c₂ + C * c₂ ^ 2) := by
      nlinarith only [hid, sq_nonneg (A * c₁ + D * c₂), sq_nonneg (D * c₁ + C * c₂)]
    have hdiv := div_le_div_of_nonneg_right hge0 (by linarith only [hA_pos, hC_pos] : 0 ≤ A + C)
    have hsimp : (A + C) * (A * c₁ ^ 2 + 2 * D * c₁ * c₂ + C * c₂ ^ 2) / (A + C) =
        A * c₁ ^ 2 + 2 * D * c₁ * c₂ + C * c₂ ^ 2 := by
      field_simp [(by linarith only [hA_pos, hC_pos] : A + C ≠ 0)]
    rw [hsimp] at hdiv
    have hmul_div : (A * C - D ^ 2) * (c₁ ^ 2 + c₂ ^ 2) / (A + C) = m * (c₁ ^ 2 + c₂ ^ 2) := by
      dsimp only [m]; ring
    linarith only [hdiv, hmul_div]
  have hden_pos : 0 < ∫ x in ext, (c₁ • e₁ + c₂ • e₂) x ^ 2 :=
    lt_of_lt_of_le (mul_pos hm_pos hc_pos) hden_lb
  have hgrad_ub : ∫ x in ext, ‖fderiv ℝ (c₁ • e₁ + c₂ • e₂) x‖ ^ 2 ≤
      2 * (G1 + G2) * (c₁ ^ 2 + c₂ ^ 2) := by
    have hpt : ∀ x, ‖fderiv ℝ (c₁ • e₁ + c₂ • e₂) x‖ ^ 2 ≤
        2 * c₁ ^ 2 * ‖fderiv ℝ e₁ x‖ ^ 2 + 2 * c₂ ^ 2 * ‖fderiv ℝ e₂ x‖ ^ 2 := by
      intro x
      have hfv : fderiv ℝ (c₁ • e₁ + c₂ • e₂) x = c₁ • fderiv ℝ e₁ x + c₂ • fderiv ℝ e₂ x := by
        rw [fderiv_add ((he₁_cd.differentiable (by simp) x).const_smul c₁)
              ((he₂_cd.differentiable (by simp) x).const_smul c₂),
            fderiv_const_smul (he₁_cd.differentiable (by simp) x),
            fderiv_const_smul (he₂_cd.differentiable (by simp) x)]
      rw [hfv]
      have htri : ‖c₁ • fderiv ℝ e₁ x + c₂ • fderiv ℝ e₂ x‖ ≤
          |c₁| * ‖fderiv ℝ e₁ x‖ + |c₂| * ‖fderiv ℝ e₂ x‖ := by
        calc ‖c₁ • fderiv ℝ e₁ x + c₂ • fderiv ℝ e₂ x‖
            ≤ ‖c₁ • fderiv ℝ e₁ x‖ + ‖c₂ • fderiv ℝ e₂ x‖ := norm_add_le _ _
          _ = |c₁| * ‖fderiv ℝ e₁ x‖ + |c₂| * ‖fderiv ℝ e₂ x‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hsq0 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hsq1 : (|c₁| * ‖fderiv ℝ e₁ x‖ + |c₂| * ‖fderiv ℝ e₂ x‖) ^ 2 ≤
          2 * (|c₁| * ‖fderiv ℝ e₁ x‖) ^ 2 + 2 * (|c₂| * ‖fderiv ℝ e₂ x‖) ^ 2 := by
        nlinarith only [sq_nonneg (|c₁| * ‖fderiv ℝ e₁ x‖ - |c₂| * ‖fderiv ℝ e₂ x‖)]
      have ha1 : (|c₁| * ‖fderiv ℝ e₁ x‖) ^ 2 = c₁ ^ 2 * ‖fderiv ℝ e₁ x‖ ^ 2 := by
        rw [mul_pow, sq_abs]
      have ha2 : (|c₂| * ‖fderiv ℝ e₂ x‖) ^ 2 = c₂ ^ 2 * ‖fderiv ℝ e₂ x‖ ^ 2 := by
        rw [mul_pow, sq_abs]
      linarith only [hsq0, hsq1, ha1, ha2]
    have hiv : IntegrableOn (fun x => ‖fderiv ℝ (c₁ • e₁ + c₂ • e₂) x‖ ^ 2) ext volume :=
      integrableOn_fderiv_norm_sq
        ((he₁_cd.const_smul c₁).add (he₂_cd.const_smul c₂))
        (hasCompactSupport_lincomb he₁_cs he₂_cs c₁ c₂)
    have hi_rhs : IntegrableOn (fun x => 2 * c₁ ^ 2 * ‖fderiv ℝ e₁ x‖ ^ 2 + 2 * c₂ ^ 2 * ‖fderiv ℝ e₂ x‖ ^ 2) ext volume :=
      (hiG1.const_mul (2 * c₁ ^ 2)).add (hiG2.const_mul (2 * c₂ ^ 2))
    have hint := setIntegral_mono_on hiv hi_rhs hext_open.measurableSet (fun x _ => hpt x)
    rw [integral_add (hiG1.const_mul (2 * c₁ ^ 2)) (hiG2.const_mul (2 * c₂ ^ 2)),
        integral_const_mul, integral_const_mul] at hint
    nlinarith only [hint, hG1_nn, hG2_nn, sq_nonneg c₁, sq_nonneg c₂]
  have hbdry_nn : 0 ≤ ∫ x in frontier Ω, (c₁ • e₁ + c₂ • e₂) x ^ 2 ∂μH[1] :=
    setIntegral_nonneg isClosed_frontier.measurableSet (fun _ _ => sq_nonneg _)
  dsimp only [OMA.S_arxiv_2610_34320.robinQuotient]
  rw [div_le_iff₀ hden_pos]
  have h1 : (∫ x in ext, ‖fderiv ℝ (c₁ • e₁ + c₂ • e₂) x‖ ^ 2) +
      (-1000) * (∫ x in frontier Ω, (c₁ • e₁ + c₂ • e₂) x ^ 2 ∂μH[1]) ≤
      2 * (G1 + G2) * (c₁ ^ 2 + c₂ ^ 2) := by linarith only [hgrad_ub, hbdry_nn]
  have h2 : 2 * (G1 + G2) * (c₁ ^ 2 + c₂ ^ 2) ≤
      (2 * (G1 + G2) / m) * (∫ x in ext, (c₁ • e₁ + c₂ • e₂) x ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hden_lb (show 0 ≤ 2 * (G1 + G2) / m by positivity)
    have hsimp : (2 * (G1 + G2) / m) * (m * (c₁ ^ 2 + c₂ ^ 2)) =
        2 * (G1 + G2) * (c₁ ^ 2 + c₂ ^ 2) := by field_simp [hm_pos.ne']
    linarith only [hmul, hsimp]
  linarith only [h1, h2]

/-- For any domain and 2D subspace of smooth compactly supported functions injecting into its exterior,
the set of Robin quotients is bounded above. -/
lemma robinQuotient_bddAbove_of_finrank_two (Ω : Set Plane)
    (W' : Submodule ℝ (Plane → ℝ)) (hW'fin : Module.Finite ℝ W') (hW'dim : Module.finrank ℝ W' = 2)
    (hW'reg : ∀ u ∈ W', ContDiff ℝ ∞ u ∧ HasCompactSupport u)
    (hW'inj : Function.Injective (fun u : W' => (OMA.S_arxiv_2610_34320.exterior Ω).domRestrict u.val)) :
    BddAbove {b | ∃ u : W', u ≠ 0 ∧
      b = OMA.S_arxiv_2610_34320.robinQuotient (-1000) Ω u.val} := by
  have := hW'fin
  let B := Module.finBasisOfFinrankEq ℝ W' hW'dim
  have hlin : ∀ c₁ c₂ : ℝ,
      (∀ x ∈ OMA.S_arxiv_2610_34320.exterior Ω, (c₁ • (B 0).val + c₂ • (B 1).val) x = 0) →
      c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hzero
    let v : W' := c₁ • B 0 + c₂ • B 1
    have hv0 : v = 0 := hW'inj (by ext ⟨x, hx⟩; exact hzero x hx)
    have h0 : B.repr v 0 = c₁ := by
      dsimp only [v]
      rw [map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
          B.repr_self, B.repr_self, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)]
      ring
    have h1 : B.repr v 1 = c₂ := by
      dsimp only [v]
      rw [map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
          B.repr_self, B.repr_self, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)]
      ring
    rw [hv0, LinearEquiv.map_zero] at h0 h1
    exact ⟨by simpa using h0.symm, by simpa using h1.symm⟩
  obtain ⟨M, hM⟩ := robinQuotient_bddAbove_pair Ω
    (hW'reg _ (B 0).prop).1 (hW'reg _ (B 0).prop).2
    (hW'reg _ (B 1).prop).1 (hW'reg _ (B 1).prop).2 hlin
  refine ⟨M, ?_⟩
  rintro _ ⟨v, hvne, rfl⟩
  set c₁ := B.repr v 0
  set c₂ := B.repr v 1
  have hv_decomp : v = c₁ • B 0 + c₂ • B 1 := by
    have hsum := (B.sum_repr v).symm
    rw [Fin.sum_univ_two] at hsum
    exact hsum
  have hval : v.val = c₁ • (B 0).val + c₂ • (B 1).val := by rw [hv_decomp]; rfl
  have hne : c₁ ^ 2 + c₂ ^ 2 ≠ 0 := by
    intro h0
    have hc1 : c₁ = 0 := by nlinarith only [h0, sq_nonneg c₁, sq_nonneg c₂]
    have hc2 : c₂ = 0 := by nlinarith only [h0, sq_nonneg c₁, sq_nonneg c₂]
    exact hvne (by rw [hv_decomp, hc1, hc2]; simp)
  rw [hval]
  exact hM c₁ c₂ hne

/-- Disk second Robin variational level upper bound:
for `R ≥ 1 + 1 / 600`, `secondLevel (-1000) (Metric.ball 0 R) ≤ -999001`. -/
theorem disk_secondLevel_le {R : ℝ} (hR : 1 + 1 / 600 ≤ R)
    (h1d : ∃ L : ℝ, 1 ≤ L ∧
      let f : ℝ → ℝ := fun r =>
        Real.smoothTransition (4 * r / R - 2) *
        Real.smoothTransition (R + L + 1 - r) *
        Real.exp (-1000 * (r - R))
      0 < (∫ r in R..(R + L + 1), f r ^ 2 * r) ∧
      ((∫ r in R..(R + L + 1), (deriv f r ^ 2 + f r ^ 2 / r ^ 2) * r) - 1000 * R) /
        (∫ r in R..(R + L + 1), f r ^ 2 * r) ≤ -999001)
    (hpolar : ∀ (c : Plane) (f : Plane → ℝ), Integrable f volume →
      ∫ x, f x = ∫ r in Ioi (0 : ℝ), ∫ θ in (-Real.pi)..Real.pi, r * f (c + polarPt r θ))
    (hpolar_r : ∀ {u : Plane → ℝ} {c : Plane} {r θ : ℝ},
      DifferentiableAt ℝ u (c + polarPt r θ) →
      HasDerivAt (fun s => u (c + polarPt s θ))
        (fderiv ℝ u (c + polarPt r θ) (polarPt 1 θ)) r)
    (hpolar_θ : ∀ {u : Plane → ℝ} {c : Plane} {r θ : ℝ},
      DifferentiableAt ℝ u (c + polarPt r θ) →
      HasDerivAt (fun t => u (c + polarPt r t))
        (r * fderiv ℝ u (c + polarPt r θ) (polarPt 1 (θ + Real.pi / 2))) θ)
    (hpolar_grad : ∀ {u : Plane → ℝ} {c : Plane} {r θ : ℝ}, r ≠ 0 →
      DifferentiableAt ℝ u (c + polarPt r θ) →
      ‖fderiv ℝ u (c + polarPt r θ)‖ ^ 2 =
        (fderiv ℝ u (c + polarPt r θ) (polarPt 1 θ)) ^ 2 +
          (fderiv ℝ u (c + polarPt r θ) (polarPt 1 (θ + Real.pi / 2))) ^ 2)
    (hbdry : ∀ {g : Plane → ℝ}, Continuous g →
      ∫ x in frontier (Metric.ball (0 : Plane) R), g x ∂μH[1] =
        ∫ θ in (-Real.pi)..Real.pi, g (0 + polarPt R θ) * R) :
    OMA.S_arxiv_2610_34320.secondLevel (-1000) (Metric.ball (0 : Plane) R) ≤ -999001 := by
  have hRpos : 0 < R := by linarith
  set Ω := Metric.ball (0 : Plane) R
  set ext := OMA.S_arxiv_2610_34320.exterior Ω
  have hclos : closure Ω = Metric.closedBall (0 : Plane) R := closure_ball (0 : Plane) hRpos.ne'
  have hext_eq : ext = {x : Plane | R < ‖x‖} := by
    ext x; simp only [ext, OMA.S_arxiv_2610_34320.exterior, hclos, mem_compl_iff,
      Metric.mem_closedBall, dist_zero_right, not_le, mem_setOf_eq]
  have hext_open : IsOpen ext := isClosed_closure.isOpen_compl
  obtain ⟨L, hL1, hden_1d_pos, hquot_1d⟩ := h1d
  let f : ℝ → ℝ := fun r =>
    Real.smoothTransition (4 * r / R - 2) *
    Real.smoothTransition (R + L + 1 - r) *
    Real.exp (-1000 * (r - R))
  have hf_cd : ContDiff ℝ ∞ f :=
    ((Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul contDiff_id).div_const R).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).mul
      (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hf_zero_in : ∀ r : ℝ, r ≤ R / 2 → f r = 0 := by
    intro r hr; dsimp only [f]
    have h1 : 4 * r / R - 2 ≤ 0 := by
      have : 4 * r / R ≤ 2 := (div_le_iff₀ hRpos).mpr (by linarith)
      linarith
    rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul, zero_mul]
  have hf_zero_out : ∀ r : ℝ, R + L + 1 ≤ r → f r = 0 := by
    intro r hr; dsimp only [f]
    have hz : Real.smoothTransition (R + L + 1 - r) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hz, mul_zero, zero_mul]
  have hf_R : f R = 1 := by
    dsimp only [f]
    have h1 : 4 * R / R - 2 = 2 := by field_simp [hRpos.ne']; ring
    rw [h1, Real.smoothTransition.one_of_one_le (by norm_num),
        Real.smoothTransition.one_of_one_le (by linarith),
        sub_self, mul_zero, Real.exp_zero, mul_one, mul_one]
  -- Define radial smooth weight g(r) = f(r)/r (0 near 0) and trial functions u₁, u₂
  let g : ℝ → ℝ := fun r => if r ≤ R / 4 then 0 else f r / r
  let u₁ : Plane → ℝ := fun p => g ‖p‖ * p 0
  let u₂ : Plane → ℝ := fun p => g ‖p‖ * p 1
  have hu_cd_aux : ∀ i : Fin 2, ContDiff ℝ ∞ (fun p : Plane => g ‖p‖ * p i) := by
    intro i
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : ‖p‖ < R / 2
    · have hev : (fun q : Plane => g ‖q‖ * q i) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {q : Plane | ‖q‖ < R / 2} := isOpen_lt continuous_norm continuous_const
        filter_upwards [hopen.mem_nhds hp] with q hq
        dsimp only [g]
        split_ifs
        · ring
        · rw [hf_zero_in ‖q‖ hq.le, zero_div, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · push_neg at hp
      have hpos : 0 < p 0 ^ 2 + p 1 ^ 2 := by
        rw [← norm_plane_sq]; exact sq_pos_of_pos (by linarith)
      have hnorm_cd : ContDiffAt ℝ ∞ (fun q : Plane => ‖q‖) p := by
        have heq : (fun q : Plane => ‖q‖) = fun q : Plane => Real.sqrt (q 0 ^ 2 + q 1 ^ 2) := by
          ext q; rw [← norm_plane_sq, Real.sqrt_sq (norm_nonneg q)]
        rw [heq]
        have h0 : ContDiffAt ℝ ∞ (fun q : Plane => q 0) p :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.contDiffAt
        have h1 : ContDiffAt ℝ ∞ (fun q : Plane => q 1) p :=
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.contDiffAt
        exact ((h0.pow 2).add (h1.pow 2)).sqrt hpos.ne'
      have hev : (fun q : Plane => g ‖q‖ * q i) =ᶠ[𝓝 p] fun q : Plane => (f ‖q‖ / ‖q‖) * q i := by
        have hopen : IsOpen {q : Plane | R / 4 < ‖q‖} := isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds (by linarith : R / 4 < ‖p‖)] with q hq
        dsimp only [g]; rw [if_neg (not_le.mpr hq)]
      have hi : ContDiffAt ℝ ∞ (fun q : Plane => q i) p :=
        (EuclideanSpace.proj (𝕜 := ℝ) i : Plane →L[ℝ] ℝ).contDiff.contDiffAt
      exact (((hf_cd.contDiffAt.comp p hnorm_cd).div hnorm_cd (by linarith)).mul hi).congr_of_eventuallyEq hev
  have hu₁_cd : ContDiff ℝ ∞ u₁ := hu_cd_aux 0
  have hu₂_cd : ContDiff ℝ ∞ u₂ := hu_cd_aux 1
  have hu_cs_aux : ∀ i : Fin 2, HasCompactSupport (fun p : Plane => g ‖p‖ * p i) := by
    intro i
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) (R + L + 1)) ?_
    intro p hp
    simp only [Function.mem_support, ne_eq] at hp
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push_neg at hgt
    apply hp
    dsimp only [g]
    split_ifs
    · ring
    · rw [hf_zero_out ‖p‖ hgt.le, zero_div, zero_mul]
  have hu₁_cs : HasCompactSupport u₁ := hu_cs_aux 0
  have hu₂_cs : HasCompactSupport u₂ := hu_cs_aux 1
  -- Polar evaluation of v = a • u₁ + b • u₂
  have hv_polar : ∀ (a b r θ : ℝ), R / 2 ≤ r →
      (a • u₁ + b • u₂) (0 + polarPt r θ) = f r * (a * Real.cos θ + b * Real.sin θ) := by
    intro a b r θ hr
    have hrpos : 0 < r := by linarith
    have hnorm : ‖(0 : Plane) + polarPt r θ‖ = r := by
      rw [zero_add, norm_polarPt_of_nonneg hrpos.le]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u₁, u₂, hnorm, g,
      if_neg (show ¬r ≤ R / 4 by linarith)]
    rw [zero_add, polarPt, vec2_zero, vec2_one]
    field_simp [hrpos.ne']
  -- Check linear independence AND injectivity of domRestrict simultaneously!
  have hlin_ext : ∀ a b : ℝ, (∀ x ∈ ext, (a • u₁ + b • u₂) x = 0) → a = 0 ∧ b = 0 := by
    intro a b hzero
    have hr_mem : R < R + L / 2 := by linarith
    have hf_mid_pos : 0 < f (R + L / 2) := by
      dsimp only [f]
      have h1 : 1 ≤ 4 * (R + L / 2) / R - 2 := by
        have : 3 ≤ 4 * (R + L / 2) / R := (le_div_iff₀ hRpos).mpr (by linarith)
        linarith
      rw [Real.smoothTransition.one_of_one_le h1,
          Real.smoothTransition.one_of_one_le (by linarith), one_mul, one_mul]
      exact Real.exp_pos _
    have hp1 : (0 : Plane) + polarPt (R + L / 2) 0 ∈ ext := by
      rw [hext_eq, mem_setOf_eq, zero_add, norm_polarPt_of_nonneg (by linarith)]; exact hr_mem
    have hp2 : (0 : Plane) + polarPt (R + L / 2) (Real.pi / 2) ∈ ext := by
      rw [hext_eq, mem_setOf_eq, zero_add, norm_polarPt_of_nonneg (by linarith)]; exact hr_mem
    have h1 := hzero _ hp1
    rw [hv_polar a b (R + L / 2) 0 (by linarith), Real.cos_zero, Real.sin_zero] at h1
    have h2 := hzero _ hp2
    rw [hv_polar a b (R + L / 2) (Real.pi / 2) (by linarith), Real.cos_pi_div_two, Real.sin_pi_div_two] at h2
    have ha : a = 0 := by
      have : f (R + L / 2) * a = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hf_mid_pos.ne'
    have hb : b = 0 := by
      have : f (R + L / 2) * b = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hf_mid_pos.ne'
    exact ⟨ha, hb⟩
  -- Define the 2D subspace W = span {u₁, u₂}
  let W : Submodule ℝ (Plane → ℝ) := Submodule.span ℝ ({u₁, u₂} : Set (Plane → ℝ))
  have hu₁_mem : u₁ ∈ W := Submodule.subset_span (by simp)
  have hu₂_mem : u₂ ∈ W := Submodule.subset_span (by simp)
  have hW_mem : ∀ v ∈ W, ∃ a b : ℝ, v = a • u₁ + b • u₂ := by
    intro v hv
    rcases Submodule.mem_span_pair.mp hv with ⟨a, b, hab⟩
    exact ⟨a, b, hab.symm⟩
  have hW_fin : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.toFinite _)
  have hli : LinearIndependent ℝ ![u₁, u₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hc
    have ⟨h0, h1⟩ := hlin_ext (c 0) (c 1) (fun x _ => by rw [hc]; rfl)
    fin_cases i <;> assumption
  have hW_dim : Module.finrank ℝ W = 2 := by
    have hspan : W = Submodule.span ℝ (Set.range ![u₁, u₂]) := by
      dsimp only [W]; congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
    rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
  have hW_reg : ∀ u ∈ W, ContDiff ℝ ∞ u ∧ HasCompactSupport u := by
    intro u hu
    obtain ⟨a, b, rfl⟩ := hW_mem u hu
    exact ⟨(hu₁_cd.const_smul a).add (hu₂_cd.const_smul b),
           (hu₁_cs.smul_left).add (hu₂_cs.smul_left)⟩
  have hW_inj : Function.Injective (fun u : W => ext.domRestrict u.val) := by
    intro u v huv
    apply Subtype.ext
    have hsub : u.val - v.val ∈ W := W.sub_mem u.prop v.prop
    obtain ⟨a, b, hab⟩ := hW_mem (u.val - v.val) hsub
    have hzero : ∀ x ∈ ext, (a • u₁ + b • u₂) x = 0 := by
      intro x hx
      rw [← hab]
      have h1 : (ext.domRestrict u.val) ⟨x, hx⟩ = (ext.domRestrict v.val) ⟨x, hx⟩ :=
        congrArg (fun fn => fn ⟨x, hx⟩) huv
      change u.val x - v.val x = 0
      exact sub_eq_zero.mpr h1
    obtain ⟨rfl, rfl⟩ := hlin_ext a b hzero
    simp only [zero_smul, add_zero] at hab
    exact sub_eq_zero.mp hab
  -- Compute robinQuotient (-1000) Ω v ≤ -999001 for EVERY v ∈ W \ {0}!
  have hW_quot : ∀ v : W, v ≠ 0 →
      OMA.S_arxiv_2610_34320.robinQuotient (-1000) Ω v.val ≤ -999001 := by
    intro v hvne
    obtain ⟨a, b, hv_eq⟩ := hW_mem v.val v.prop
    have hab_pos : 0 < a ^ 2 + b ^ 2 := by
      by_contra hle
      push_neg at hle
      have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      apply hvne; apply Subtype.ext; rw [hv_eq, ha0, hb0]; simp
    have hpi_ab_pos : 0 < Real.pi * (a ^ 2 + b ^ 2) := mul_pos Real.pi_pos hab_pos
    have hv_cd : ContDiff ℝ ∞ v.val := (hW_reg v.val v.prop).1
    have hv_diff : ∀ x, DifferentiableAt ℝ v.val x := fun x => hv_cd.differentiable (by simp) x
    -- 1. Compute ∫_{ext} v^2
    have hden_eq : ∫ x in ext, v.val x ^ 2 =
        Real.pi * (a ^ 2 + b ^ 2) * (∫ r in R..(R + L + 1), f r ^ 2 * r) := by
      rw [← integral_indicator hext_open.measurableSet, hpolar 0 (fun x => ext.indicator (fun y => v.val y ^ 2) x) (((hv_cd.continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq (hW_reg v.val v.prop).2)).indicator hext_open.measurableSet)]
      have hrad : ∀ r ∈ Ioi (0 : ℝ),
          (∫ θ in (-Real.pi)..Real.pi, r * ext.indicator (fun y => v.val y ^ 2) (0 + polarPt r θ)) =
            (Ioc R (R + L + 1)).indicator
              (fun r => Real.pi * (a ^ 2 + b ^ 2) * (f r ^ 2 * r)) r := by
        intro r hr
        have hr0 : 0 < r := hr
        have hnorm : ∀ θ, ‖(0 : Plane) + polarPt r θ‖ = r := fun θ => by
          rw [zero_add, norm_polarPt_of_nonneg hr0.le]
        by_cases hmem : r ∈ Ioc R (R + L + 1)
        · rw [indicator_of_mem hmem]
          have hcongr : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
              r * ext.indicator (fun y => v.val y ^ 2) (0 + polarPt r θ) =
                (f r ^ 2 * r) * (a * Real.cos θ + b * Real.sin θ) ^ 2 := by
            intro θ _
            have hin : (0 : Plane) + polarPt r θ ∈ ext := by
              rw [hext_eq, mem_setOf_eq, hnorm]; exact hmem.1
            rw [indicator_of_mem hin, hv_eq, hv_polar a b r θ (by linarith [hmem.1])]; ring
          rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
              integral_lincomb_trig_sq a b]; ring
        · rw [indicator_of_notMem hmem]
          have hzero : ∀ θ, r * ext.indicator (fun y => v.val y ^ 2) (0 + polarPt r θ) = 0 := by
            intro θ
            simp only [mem_Ioc, not_and_or, not_le, not_lt] at hmem
            rcases hmem with hle | hgt
            · rw [indicator_of_notMem (by rw [hext_eq, mem_setOf_eq, hnorm, not_lt]; exact hle), mul_zero]
            · by_cases hin : (0 : Plane) + polarPt r θ ∈ ext
              · rw [indicator_of_mem hin, hv_eq, hv_polar a b r θ (by linarith),
                    hf_zero_out r hgt.le, zero_mul, zero_pow two_ne_zero, mul_zero]
              · rw [indicator_of_notMem hin, mul_zero]
          simp_rw [hzero, intervalIntegral.integral_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi hrad,
          setIntegral_indicator measurableSet_Ioc,
          inter_eq_right.mpr (show Ioc R (R + L + 1) ⊆ Ioi (0 : ℝ) from fun r hr => hRpos.trans hr.1),
          ← intervalIntegral.integral_of_le (by linarith : R ≤ R + L + 1),
          intervalIntegral.integral_const_mul]
    -- 2. Compute ∫_{frontier Ω} v^2 dμH[1]
    have hbdry_eq : ∫ x in frontier Ω, v.val x ^ 2 ∂μH[1] =
        Real.pi * (a ^ 2 + b ^ 2) * R := by
      dsimp only [Ω]; rw [hbdry (g := fun x => v.val x ^ 2) (hv_cd.continuous.pow 2)]
      have hcongr : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
          v.val (0 + polarPt R θ) ^ 2 * R = R * (a * Real.cos θ + b * Real.sin θ) ^ 2 := by
        intro θ _
        rw [hv_eq, hv_polar a b R θ (by linarith), hf_R, one_mul]; ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
          integral_lincomb_trig_sq a b]; ring
    -- 3. Compute ∫_{ext} ‖∇v‖^2
    have hgrad_eq : ∫ x in ext, ‖fderiv ℝ v.val x‖ ^ 2 =
        Real.pi * (a ^ 2 + b ^ 2) *
          (∫ r in R..(R + L + 1), (deriv f r ^ 2 + f r ^ 2 / r ^ 2) * r) := by
      rw [← integral_indicator hext_open.measurableSet, hpolar 0 (ext.indicator (fun y => ‖fderiv ℝ v.val y‖ ^ 2)) ((integrableOn_fderiv_norm_sq (Ω := ext) hv_cd (hW_reg v.val v.prop).2).integrable_indicator hext_open.measurableSet)]
      have hrad : ∀ r ∈ Ioi (0 : ℝ),
          (∫ θ in (-Real.pi)..Real.pi,
              r * ext.indicator (fun y => ‖fderiv ℝ v.val y‖ ^ 2) (0 + polarPt r θ)) =
            (Ioc R (R + L + 1)).indicator
              (fun r => Real.pi * (a ^ 2 + b ^ 2) * ((deriv f r ^ 2 + f r ^ 2 / r ^ 2) * r)) r := by
        intro r hr
        have hr0 : 0 < r := hr
        have hnorm : ∀ θ, ‖(0 : Plane) + polarPt r θ‖ = r := fun θ => by
          rw [zero_add, norm_polarPt_of_nonneg hr0.le]
        by_cases hmem : r ∈ Ioc R (R + L + 1)
        · rw [indicator_of_mem hmem]
          have hcongr : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
              r * ext.indicator (fun y => ‖fderiv ℝ v.val y‖ ^ 2) (0 + polarPt r θ) =
                (deriv f r ^ 2 * r) * (a * Real.cos θ + b * Real.sin θ) ^ 2 +
                  (f r ^ 2 / r ^ 2 * r) * (b * Real.cos θ + (-a) * Real.sin θ) ^ 2 := by
            intro θ _
            have hin : (0 : Plane) + polarPt r θ ∈ ext := by
              rw [hext_eq, mem_setOf_eq, hnorm]; exact hmem.1
            rw [indicator_of_mem hin, hpolar_grad hr0.ne' (hv_diff _)]
            -- Compute radial derivative via HasDerivAt uniqueness!
            have hr_eq : fderiv ℝ v.val (0 + polarPt r θ) (polarPt 1 θ) =
                deriv f r * (a * Real.cos θ + b * Real.sin θ) := by
              have h1 := hpolar_r (hv_diff (0 + polarPt r θ))
              have hev : (fun s => v.val (0 + polarPt s θ)) =ᶠ[𝓝 r]
                  fun s => f s * (a * Real.cos θ + b * Real.sin θ) := by
                filter_upwards [Ioi_mem_nhds (by linarith [hmem.1] : R / 2 < r)] with s hs
                rw [hv_eq, hv_polar a b s θ hs.le]
              have h2 : HasDerivAt (fun s => f s * (a * Real.cos θ + b * Real.sin θ))
                  (deriv f r * (a * Real.cos θ + b * Real.sin θ)) r :=
                ((hf_cd.differentiable (by simp) r).hasDerivAt).mul_const _
              exact h1.unique (h2.congr_of_eventuallyEq hev)
            -- Compute angular derivative via HasDerivAt uniqueness!
            have hθ_eq : fderiv ℝ v.val (0 + polarPt r θ) (polarPt 1 (θ + Real.pi / 2)) =
                (f r / r) * (b * Real.cos θ + (-a) * Real.sin θ) := by
              have h1 := hpolar_θ (hv_diff (0 + polarPt r θ))
              have heq_fn : (fun t => v.val (0 + polarPt r t)) =
                  fun t => f r * (a * Real.cos t + b * Real.sin t) := by
                ext t; rw [hv_eq, hv_polar a b r t (by linarith [hmem.1])]
              have h2 : HasDerivAt (fun t => f r * (a * Real.cos t + b * Real.sin t))
                  (f r * (b * Real.cos θ + (-a) * Real.sin θ)) θ := by
                have hc := (Real.hasDerivAt_cos θ).const_mul a
                have hs := (Real.hasDerivAt_sin θ).const_mul b
                exact ((hc.add hs).const_mul (f r)).congr_deriv (by ring)
              rw [heq_fn] at h1
              have huniq := h1.unique h2
              field_simp [hr0.ne'] at huniq ⊢
              linarith
            rw [hr_eq, hθ_eq]; field_simp [hr0.ne']
          rw [intervalIntegral.integral_congr hcongr]
          have hi1 : IntervalIntegrable
              (fun θ => deriv f r ^ 2 * r * (a * Real.cos θ + b * Real.sin θ) ^ 2)
              volume (-Real.pi) Real.pi :=
            (continuous_const.mul
              (((continuous_const.mul Real.continuous_cos).add
                (continuous_const.mul Real.continuous_sin)).pow 2)).intervalIntegrable _ _
          have hi2 : IntervalIntegrable
              (fun θ => f r ^ 2 / r ^ 2 * r * (b * Real.cos θ + -a * Real.sin θ) ^ 2)
              volume (-Real.pi) Real.pi :=
            (continuous_const.mul
              (((continuous_const.mul Real.continuous_cos).add
                (continuous_const.mul Real.continuous_sin)).pow 2)).intervalIntegrable _ _
          rw [intervalIntegral.integral_add hi1 hi2,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
              integral_lincomb_trig_sq a b, integral_lincomb_trig_sq b (-a)]
          ring
        · rw [indicator_of_notMem hmem]
          have hzero : ∀ θ, r * ext.indicator (fun y => ‖fderiv ℝ v.val y‖ ^ 2) (0 + polarPt r θ) = 0 := by
            intro θ
            simp only [mem_Ioc, not_and_or, not_le, not_lt] at hmem
            rcases hmem with hle | hgt
            · rw [indicator_of_notMem (by rw [hext_eq, mem_setOf_eq, hnorm, not_lt]; exact hle), mul_zero]
            · have hdv0 : fderiv ℝ v.val (0 + polarPt r θ) = 0 := by
                have hev : v.val =ᶠ[𝓝 (0 + polarPt r θ)] Function.const Plane (0 : ℝ) := by
                  have hopen : IsOpen {q : Plane | R + L + 1 < ‖q‖} :=
                    isOpen_lt continuous_const continuous_norm
                  filter_upwards [hopen.mem_nhds (show (0 : Plane) + polarPt r θ ∈ {q : Plane | R + L + 1 < ‖q‖} by change R + L + 1 < ‖(0 : Plane) + polarPt r θ‖; rw [hnorm]; exact hgt)] with q hq
                  rw [hv_eq]
                  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u₁, u₂, g,
                    if_neg (show ¬‖q‖ ≤ R / 4 by linarith), hf_zero_out ‖q‖ hq.le,
                    zero_div, zero_mul, mul_zero, add_zero, Function.const_apply]
                rw [hev.fderiv_eq, fderiv_const]; rfl
              by_cases hin : (0 : Plane) + polarPt r θ ∈ ext
              · rw [indicator_of_mem hin, hdv0, norm_zero, zero_pow two_ne_zero, mul_zero]
              · rw [indicator_of_notMem hin, mul_zero]
          simp_rw [hzero, intervalIntegral.integral_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi hrad,
          setIntegral_indicator measurableSet_Ioc,
          inter_eq_right.mpr (show Ioc R (R + L + 1) ⊆ Ioi (0 : ℝ) from fun r hr => hRpos.trans hr.1),
          ← intervalIntegral.integral_of_le (by linarith : R ≤ R + L + 1),
          intervalIntegral.integral_const_mul]
    -- Combine into robinQuotient!
    dsimp only [OMA.S_arxiv_2610_34320.robinQuotient]
    rw [hgrad_eq, hbdry_eq, hden_eq]
    have heq : (Real.pi * (a ^ 2 + b ^ 2) *
          (∫ r in R..R + L + 1, (deriv f r ^ 2 + f r ^ 2 / r ^ 2) * r) +
          -1000 * (Real.pi * (a ^ 2 + b ^ 2) * R)) /
        (Real.pi * (a ^ 2 + b ^ 2) * (∫ r in R..R + L + 1, f r ^ 2 * r)) =
        ((∫ r in R..R + L + 1, (deriv f r ^ 2 + f r ^ 2 / r ^ 2) * r) - 1000 * R) /
          (∫ r in R..R + L + 1, f r ^ 2 * r) := by
      field_simp [hpi_ab_pos.ne', hden_1d_pos.ne']; ring
    rw [heq]
    exact hquot_1d
  -- Conclude secondLevel (-1000) Ω ≤ -999001 via csInf_le + BddBelow!
  dsimp only [OMA.S_arxiv_2610_34320.secondLevel]
  have hBddBelow : BddBelow {a | ∃ W' : Submodule ℝ (Plane → ℝ),
      Module.Finite ℝ W' ∧ Module.finrank ℝ W' = 2 ∧
      (∀ u ∈ W', ContDiff ℝ ∞ u ∧ HasCompactSupport u) ∧
      Function.Injective (fun u : W' => ext.domRestrict u.val) ∧
      a = sSup {b | ∃ u : W', u ≠ 0 ∧ b = OMA.S_arxiv_2610_34320.robinQuotient (-1000) Ω u.val}} := by
    refine ⟨-1000 ^ 2, ?_⟩
    rintro a ⟨W', hW'fin, hW'dim, hW'reg, hW'inj, rfl⟩
    -- Pick a nonzero u ∈ W' (exists since finrank = 2)
    have hnt : Nontrivial W' := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ W')
    obtain ⟨u, hune⟩ := exists_ne (0 : W')
    have hne_ext : ∃ x ∈ ext, u.val x ≠ 0 := by
      by_contra h
      push_neg at h
      have hdom : ext.domRestrict u.val = ext.domRestrict (0 : W').val := by
        ext ⟨x, hx⟩; exact h x hx
      exact hune (hW'inj hdom)
    have hge := disk_robinQuotient_ge hRpos (hW'reg u.val u.prop).1 (hW'reg u.val u.prop).2
      hne_ext hpolar hpolar_r hpolar_grad hbdry
    have hBddAbove := robinQuotient_bddAbove_of_finrank_two Ω W' hW'fin hW'dim hW'reg hW'inj
    exact hge.trans (le_csSup hBddAbove ⟨u, hune, rfl⟩)
  refine (csInf_le hBddBelow ⟨W, hW_fin, hW_dim, hW_reg, hW_inj, rfl⟩).trans ?_
  have hne_W : {b | ∃ u : W, u ≠ 0 ∧ b = OMA.S_arxiv_2610_34320.robinQuotient (-1000) Ω u.val}.Nonempty := by
    have hnt : Nontrivial W := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
    obtain ⟨u, hune⟩ := exists_ne (0 : W)
    exact ⟨_, u, hune, rfl⟩
  refine csSup_le hne_W ?_
  rintro _ ⟨v, hvne, rfl⟩
  exact hW_quot v hvne

end RobinDisproof.DiskSecondLevel
end

section
open MeasureTheory Set Filter Topology Real
open scoped ContDiff ENNReal NNReal

namespace RobinDisproof.CornerTrace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def vec2 (x y : ℝ) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

noncomputable def polarPt (r θ : ℝ) : Plane :=
  vec2 (r * Real.cos θ) (r * Real.sin θ)

private lemma continuous_vec2 : Continuous (fun p : ℝ × ℝ => vec2 p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => vec2 p.1 p.2) =
      fun p => p.1 • vec2 1 0 + p.2 • vec2 0 1 := by
    ext p i; fin_cases i <;> simp [vec2]
  rw [heq]
  exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

private lemma continuous_polarPt_prod (c : Plane) :
    Continuous (fun p : ℝ × ℝ => c + polarPt p.1 p.2) :=
  continuous_const.add (continuous_vec2.comp
    ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
     (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))))

private lemma continuous_polarPt_r (c : Plane) (θ : ℝ) :
    Continuous (fun r : ℝ => c + polarPt r θ) :=
  (continuous_polarPt_prod c).comp (continuous_id.prodMk continuous_const)

private lemma continuous_polarPt_θ (c : Plane) (r : ℝ) :
    Continuous (fun θ : ℝ => c + polarPt r θ) :=
  (continuous_polarPt_prod c).comp (continuous_const.prodMk continuous_id)

private lemma intervalIntegral_swap_le {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : ℝ → ℝ → ℝ} (hf : IntegrableOn (Function.uncurry f) (Ioc a b ×ˢ Ioc c d) volume) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hf' : Integrable (Function.uncurry f) ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rwa [Measure.prod_restrict]
  exact MeasureTheory.integral_integral_swap hf'

/-- Polar-box monotonicity: for nonnegative continuous compactly supported `F : Plane → ℝ`
and measurable `ext`, the integral of `r * ext.indicator F (c + polarPt r θ)` over any
polar rectangle `[r_a, r_b] × [θ_1, θ_2] ⊆ (0, ∞) × [-π, π]` is `≤ ∫ x in ext, F x`. -/
lemma polar_box_indicator_le {c : Plane} {ext : Set Plane} (hext : MeasurableSet ext)
    {F : Plane → ℝ} (hF_cont : Continuous F) (hF_cs : HasCompactSupport F) (hF_nn : ∀ x, 0 ≤ F x)
    {r_a r_b θ_1 θ_2 : ℝ} (hra : 0 < r_a) (hrab : r_a ≤ r_b)
    (hθ1 : -Real.pi ≤ θ_1) (hθ12 : θ_1 ≤ θ_2) (hθ2 : θ_2 ≤ Real.pi)
    (hpolar : ∀ (c : Plane) (f : Plane → ℝ), Integrable f volume →
      ∫ x, f x = ∫ r in Ioi (0 : ℝ), ∫ θ in (-Real.pi)..Real.pi, r * f (c + polarPt r θ)) :
    ∫ r in r_a..r_b, ∫ θ in θ_1..θ_2, r * ext.indicator F (c + polarPt r θ) ≤
      ∫ x in ext, F x := by
  have h1 : ∫ x in ext, F x =
      ∫ r in Ioi (0 : ℝ), ∫ θ in (-Real.pi)..Real.pi, r * ext.indicator F (c + polarPt r θ) := by
    rw [← integral_indicator hext, hpolar c _ ((hF_cont.integrable_of_hasCompactSupport hF_cs).indicator hext)]
  rw [h1]
  have hG_meas : Measurable (fun p : ℝ × ℝ => p.1 * ext.indicator F (c + polarPt p.1 p.2)) :=
    measurable_fst.mul ((hF_cont.measurable.indicator hext).comp (continuous_polarPt_prod c).measurable)
  have hG_nn : ∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ p.1 * ext.indicator F (c + polarPt p.1 p.2) := by
    intro p hp; exact mul_nonneg hp (indicator_nonneg (fun x _ => hF_nn x) _)
  -- Step 1: For each r ∈ Ioc r_a r_b, ∫_{θ_1}^{θ_2} ≤ ∫_{-π}^{π}
  have hinner_le : ∀ r ∈ Ioc r_a r_b,
      (∫ θ in θ_1..θ_2, r * ext.indicator F (c + polarPt r θ)) ≤
        ∫ θ in (-Real.pi)..Real.pi, r * ext.indicator F (c + polarPt r θ) := by
    intro r hr
    have hrpos : 0 < r := hra.trans hr.1
    rw [intervalIntegral.integral_of_le hθ12, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    refine setIntegral_mono_set ?_ (ae_of_all _ fun θ => hG_nn (r, θ) hrpos.le)
      (Eventually.of_forall (Ioc_subset_Ioc hθ1 hθ2))
    have hdom : IntegrableOn (fun θ => r * F (c + polarPt r θ)) (Ioc (-Real.pi) Real.pi) volume :=
      ((continuous_const.mul (hF_cont.comp (continuous_polarPt_θ c r))).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    refine hdom.mono' ((hG_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (ae_of_all _ fun θ => ?_)
    rw [Real.norm_of_nonneg (hG_nn (r, θ) hrpos.le)]
    exact mul_le_mul_of_nonneg_left (indicator_le_self' (fun x _ => hF_nn x) _) hrpos.le
  -- Step 2: Integrate over r ∈ Ioc r_a r_b and extend to Ioi 0!
  rw [intervalIntegral.integral_of_le hrab]
  have hdom_all : IntegrableOn (fun r => ∫ θ in (-Real.pi)..Real.pi, r * F (c + polarPt r θ))
      (Ioi (0 : ℝ)) volume := by
    obtain ⟨R₀, hR₀⟩ := hF_cs.isBounded.subset_ball c
    set R := max (1 : ℝ) R₀
    have hzero : ∀ r ∈ Ioi (0 : ℝ), R < r →
        (∫ θ in (-Real.pi)..Real.pi, r * F (c + polarPt r θ)) = 0 := by
      intro r _ hr
      have hz : ∀ θ, r * F (c + polarPt r θ) = 0 := by
        intro θ
        have hF0 : F (c + polarPt r θ) = 0 := by
          by_contra hne
          have hmem := hR₀ (subset_tsupport F (Function.mem_support.mpr hne))
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] at hmem
          have hnorm : ‖polarPt r θ‖ = r := by
            have hsq : ‖polarPt r θ‖ ^ 2 = r ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              simp only [Fin.sum_univ_two, polarPt, vec2, WithLp.equiv_symm_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
              linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
            nlinarith [norm_nonneg (polarPt r θ), le_max_left (1 : ℝ) R₀]
          linarith [le_max_right (1 : ℝ) R₀]
        rw [hF0, mul_zero]
      simp_rw [hz, intervalIntegral.integral_zero]
    have hcont_r : Continuous (fun r => ∫ θ in (-Real.pi)..Real.pi, r * F (c + polarPt r θ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun r θ => r * F (c + polarPt r θ))
        (continuous_fst.mul (hF_cont.comp (continuous_polarPt_prod c))) (-Real.pi) Real.pi
    have hi_Ioc : IntegrableOn (fun r => ∫ θ in (-Real.pi)..Real.pi, r * F (c + polarPt r θ))
        (Ioc 0 R) volume := hcont_r.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have heq_ind : EqOn (fun r => ∫ θ in (-Real.pi)..Real.pi, r * F (c + polarPt r θ))
        ((Ioc 0 R).indicator (fun r => ∫ θ in (-Real.pi)..Real.pi, r * F (c + polarPt r θ)))
        (Ioi (0 : ℝ)) := by
      intro r hr
      dsimp only
      by_cases hle : r ≤ R
      · rw [indicator_of_mem (show r ∈ Ioc 0 R from ⟨hr, hle⟩)]
      · rw [indicator_of_notMem (fun h => hle h.2), hzero r hr (lt_of_not_ge hle)]
    exact ((hi_Ioc.integrable_indicator measurableSet_Ioc).integrableOn).congr_fun
      (fun r hr => (heq_ind hr).symm) measurableSet_Ioi
  have hmeas_full : StronglyMeasurable
      (fun r => ∫ θ in (-Real.pi)..Real.pi, r * ext.indicator F (c + polarPt r θ)) := by
    have heq : (fun r => ∫ θ in (-Real.pi)..Real.pi, r * ext.indicator F (c + polarPt r θ)) =
        fun r => ∫ θ in Ioc (-Real.pi) Real.pi, r * ext.indicator F (c + polarPt r θ) := by
      ext r; exact intervalIntegral.integral_of_le (by linarith [Real.pi_pos])
    rw [heq]
    exact StronglyMeasurable.integral_prod_right hG_meas.stronglyMeasurable
  have hmeas_sub : StronglyMeasurable
      (fun r => ∫ θ in θ_1..θ_2, r * ext.indicator F (c + polarPt r θ)) := by
    have heq : (fun r => ∫ θ in θ_1..θ_2, r * ext.indicator F (c + polarPt r θ)) =
        fun r => ∫ θ in Ioc θ_1 θ_2, r * ext.indicator F (c + polarPt r θ) := by
      ext r; exact intervalIntegral.integral_of_le hθ12
    rw [heq]
    exact StronglyMeasurable.integral_prod_right hG_meas.stronglyMeasurable
  have hi_full : IntegrableOn
      (fun r => ∫ θ in (-Real.pi)..Real.pi, r * ext.indicator F (c + polarPt r θ))
      (Ioi (0 : ℝ)) volume := by
    refine hdom_all.mono' hmeas_full.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have hnn : 0 ≤ ∫ θ in (-Real.pi)..Real.pi, r * ext.indicator F (c + polarPt r θ) :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun θ _ => hG_nn (r, θ) hr.le)
    rw [Real.norm_of_nonneg hnn]
    have hdom_θ : IntervalIntegrable (fun θ => r * F (c + polarPt r θ)) volume (-Real.pi) Real.pi :=
      (continuous_const.mul (hF_cont.comp (continuous_polarPt_θ c r))).intervalIntegrable _ _
    have hi_θ : IntervalIntegrable (fun θ => r * ext.indicator F (c + polarPt r θ)) volume (-Real.pi) Real.pi := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
      refine (hdom_θ.1).mono' ((hG_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        (ae_of_all _ fun θ => ?_)
      rw [Real.norm_of_nonneg (hG_nn (r, θ) hr.le)]
      exact mul_le_mul_of_nonneg_left (indicator_le_self' (fun x _ => hF_nn x) _) hr.le
    exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hi_θ hdom_θ
      (fun θ _ => mul_le_mul_of_nonneg_left (indicator_le_self' (fun x _ => hF_nn x) _) hr.le)
  have hi_sub : IntegrableOn
      (fun r => ∫ θ in θ_1..θ_2, r * ext.indicator F (c + polarPt r θ))
      (Ioc r_a r_b) volume := by
    refine (hi_full.mono_set (fun r hr => hra.trans hr.1)).mono' hmeas_sub.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hrpos : 0 < r := hra.trans hr.1
    rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg hθ12 (fun θ _ => hG_nn (r, θ) hrpos.le))]
    exact hinner_le r hr
  calc ∫ r in Ioc r_a r_b, ∫ θ in θ_1..θ_2, r * ext.indicator F (c + polarPt r θ)
      ≤ ∫ r in Ioc r_a r_b, ∫ θ in (-Real.pi)..Real.pi, r * ext.indicator F (c + polarPt r θ) :=
        setIntegral_mono_on hi_sub (hi_full.mono_set (fun r hr => hra.trans hr.1)) measurableSet_Ioc hinner_le
    _ ≤ ∫ r in Ioi (0 : ℝ), ∫ θ in (-Real.pi)..Real.pi, r * ext.indicator F (c + polarPt r θ) :=
        setIntegral_mono_set hi_full
          (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr =>
            intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun θ _ => hG_nn (r, θ) hr.le))
          (Eventually.of_forall (fun r hr => hra.trans hr.1))

/-- Polar box integral bound when the open box `(r_a, r_b) × (θ_1, θ_2)` lies inside `ext`. -/
lemma polar_box_le {c : Plane} {ext : Set Plane} (hext : MeasurableSet ext)
    {F : Plane → ℝ} (hF_cont : Continuous F) (hF_cs : HasCompactSupport F) (hF_nn : ∀ x, 0 ≤ F x)
    {r_a r_b θ_1 θ_2 : ℝ} (hra : 0 < r_a) (hrab : r_a ≤ r_b)
    (hθ1 : -Real.pi ≤ θ_1) (hθ12 : θ_1 ≤ θ_2) (hθ2 : θ_2 ≤ Real.pi)
    (hsub : ∀ r ∈ Ioo r_a r_b, ∀ θ ∈ Ioo θ_1 θ_2, c + polarPt r θ ∈ ext)
    (hpolar : ∀ (c : Plane) (f : Plane → ℝ), Integrable f volume →
      ∫ x, f x = ∫ r in Ioi (0 : ℝ), ∫ θ in (-Real.pi)..Real.pi, r * f (c + polarPt r θ)) :
    ∫ r in r_a..r_b, ∫ θ in θ_1..θ_2, r * F (c + polarPt r θ) ≤ ∫ x in ext, F x := by
  have heq : (∫ r in r_a..r_b, ∫ θ in θ_1..θ_2, r * F (c + polarPt r θ)) =
      ∫ r in r_a..r_b, ∫ θ in θ_1..θ_2, r * ext.indicator F (c + polarPt r θ) := by
    rw [intervalIntegral.integral_of_le hrab, intervalIntegral.integral_of_le hrab,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    rw [intervalIntegral.integral_of_le hθ12, intervalIntegral.integral_of_le hθ12,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    rw [indicator_of_mem (hsub r hr θ hθ)]
  rw [heq]
  exact polar_box_indicator_le hext hF_cont hF_cs hF_nn hra hrab hθ1 hθ12 hθ2 hpolar

private lemma polar_corner_B1_le {c : Plane} {ext : Set Plane} (hext : MeasurableSet ext)
    {θ_a θ_b θ_l θ_r : ℝ} (hθab : θ_a < θ_b)
    (hθ_sub : Icc θ_a θ_b ⊆ Icc θ_l θ_r)
    (hθ_pi_l : -Real.pi ≤ θ_l) (hθ_pi_r : θ_r ≤ Real.pi)
    {r_min r_base h : ℝ} (hr_min : 9 / 10 ≤ r_min) (hr_le : r_min ≤ r_base)
    (hh : 0 < h) (hr_ub : r_base + h ≤ 11 / 10)
    (hsub_box : ∀ r ∈ Ioo r_base (r_base + h), ∀ θ ∈ Ioo θ_l θ_r, c + polarPt r θ ∈ ext)
    {u : Plane → ℝ} (hu_cd : ContDiff ℝ ∞ u) (hu_cs : HasCompactSupport u)
    {c_adj c_ang : ℝ} (hc_adj : 0 ≤ c_adj) (hc_ang : 0 ≤ c_ang)
    (hslice : ∀ r ∈ Icc r_base (r_base + h),
      (∫ θ in θ_a..θ_b, u (c + polarPt r θ) ^ 2) ≤
        c_adj * (∫ θ in θ_l..θ_r, u (c + polarPt r θ) ^ 2) +
        c_ang * (∫ θ in θ_l..θ_r,
          (r * fderiv ℝ u (c + polarPt r θ) (polarPt 1 (θ + Real.pi / 2))) ^ 2))
    (hpolar : ∀ (c : Plane) (f : Plane → ℝ), Integrable f volume →
      ∫ x, f x = ∫ r in Ioi (0 : ℝ), ∫ θ in (-Real.pi)..Real.pi, r * f (c + polarPt r θ))
    (hpolar_grad : ∀ {u : Plane → ℝ} {c : Plane} {r θ : ℝ}, r ≠ 0 →
      DifferentiableAt ℝ u (c + polarPt r θ) →
      ‖fderiv ℝ u (c + polarPt r θ)‖ ^ 2 =
        (fderiv ℝ u (c + polarPt r θ) (polarPt 1 θ)) ^ 2 +
          (fderiv ℝ u (c + polarPt r θ) (polarPt 1 (θ + Real.pi / 2))) ^ 2) :
    ∫ r in r_base..(r_base + h), ∫ θ in θ_a..θ_b, u (c + polarPt r θ) ^ 2 ≤
      2 * c_adj * (∫ x in ext, u x ^ 2) + 2 * c_ang * (∫ x in ext, ‖fderiv ℝ u x‖ ^ 2) := by
  have hu_diff : ∀ x, DifferentiableAt ℝ u x := fun x => hu_cd.differentiable (by simp) x
  have hF_grad_cont : Continuous (fun x => ‖fderiv ℝ u x‖ ^ 2) :=
    ((hu_cd.continuous_fderiv (by simp)).norm).pow 2
  have hF_grad_cs : HasCompactSupport (fun x => ‖fderiv ℝ u x‖ ^ 2) :=
    (hu_cs.fderiv ℝ).comp_left (g := fun L : Plane →L[ℝ] ℝ => ‖L‖ ^ 2) (by rw [norm_zero, zero_pow two_ne_zero])
  have hF_u2_cont : Continuous (fun x => u x ^ 2) := hu_cd.continuous.pow 2
  have hF_u2_cs : HasCompactSupport (fun x => u x ^ 2) := hu_cs.comp_left (zero_pow two_ne_zero)
  have hθlr : θ_l ≤ θ_r := (hθ_sub (left_mem_Icc.mpr hθab.le)).1.trans (hθab.le.trans (hθ_sub (right_mem_Icc.mpr hθab.le)).2)
  have hpt_r : ∀ r ∈ Icc r_base (r_base + h),
      (∫ θ in θ_a..θ_b, u (c + polarPt r θ) ^ 2) ≤
        2 * c_adj * (∫ θ in θ_l..θ_r, r * u (c + polarPt r θ) ^ 2) +
        2 * c_ang * (∫ θ in θ_l..θ_r, r * ‖fderiv ℝ u (c + polarPt r θ)‖ ^ 2) := by
    intro r hr
    have hrpos : 0 < r := by linarith [hr.1]
    have h1 := hslice r hr
    have h2 : ∫ θ in θ_l..θ_r, u (c + polarPt r θ) ^ 2 ≤
        2 * ∫ θ in θ_l..θ_r, r * u (c + polarPt r θ) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hθlr
        (((hu_cd.continuous.comp (continuous_polarPt_θ c r)).pow 2).intervalIntegrable _ _)
        ((continuous_const.mul (continuous_const.mul
          ((hu_cd.continuous.comp (continuous_polarPt_θ c r)).pow 2))).intervalIntegrable _ _)
        (fun θ _ => by nlinarith only [hr.1, hr_min, hr_le, sq_nonneg (u (c + polarPt r θ))])
    have h3 : ∫ θ in θ_l..θ_r, (r * fderiv ℝ u (c + polarPt r θ) (polarPt 1 (θ + Real.pi / 2))) ^ 2 ≤
        2 * ∫ θ in θ_l..θ_r, r * ‖fderiv ℝ u (c + polarPt r θ)‖ ^ 2 := by
      have hdir_ang : Continuous (fun θ : ℝ => polarPt 1 (θ + Real.pi / 2)) :=
        continuous_vec2.comp
          ((continuous_const.mul (Real.continuous_cos.comp (continuous_id.add continuous_const))).prodMk
           (continuous_const.mul (Real.continuous_sin.comp (continuous_id.add continuous_const))))
      have hang_c : Continuous (fun θ : ℝ =>
          (r * fderiv ℝ u (c + polarPt r θ) (polarPt 1 (θ + Real.pi / 2))) ^ 2) :=
        (continuous_const.mul (isBoundedBilinearMap_apply.continuous.comp
          (((hu_cd.continuous_fderiv (by simp)).comp (continuous_polarPt_θ c r)).prodMk hdir_ang))).pow 2
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hθlr
        (hang_c.intervalIntegrable _ _)
        ((continuous_const.mul (continuous_const.mul
          (hF_grad_cont.comp (continuous_polarPt_θ c r)))).intervalIntegrable _ _)
        (fun θ _ => ?_)
      rw [hpolar_grad hrpos.ne' (hu_diff (c + polarPt r θ))]
      have hsq : (r * fderiv ℝ u (c + polarPt r θ) (polarPt 1 (θ + Real.pi / 2))) ^ 2 =
          r ^ 2 * (fderiv ℝ u (c + polarPt r θ) (polarPt 1 (θ + Real.pi / 2))) ^ 2 := by ring
      rw [hsq]
      have hr2 : r ^ 2 ≤ 2 * r := by nlinarith only [hr.1, hr.2, hr_min, hr_le, hr_ub]
      nlinarith only [hr2, hrpos, sq_nonneg (fderiv ℝ u (c + polarPt r θ) (polarPt 1 θ)),
                 sq_nonneg (fderiv ℝ u (c + polarPt r θ) (polarPt 1 (θ + Real.pi / 2)))]
    have hm1 := mul_le_mul_of_nonneg_left h2 hc_adj
    have hm2 := mul_le_mul_of_nonneg_left h3 hc_ang
    linarith only [h1, hm1, hm2]
  have hc_L : Continuous (Function.uncurry fun r θ => u (c + polarPt r θ) ^ 2) :=
    (hu_cd.continuous.comp (continuous_polarPt_prod c)).pow 2
  have hc_R1 : Continuous (Function.uncurry fun r θ => r * u (c + polarPt r θ) ^ 2) :=
    continuous_fst.mul ((hu_cd.continuous.comp (continuous_polarPt_prod c)).pow 2)
  have hc_R2 : Continuous (Function.uncurry fun r θ => r * ‖fderiv ℝ u (c + polarPt r θ)‖ ^ 2) :=
    continuous_fst.mul (hF_grad_cont.comp (continuous_polarPt_prod c))
  have hi_L : IntervalIntegrable (fun r => ∫ θ in θ_a..θ_b, u (c + polarPt r θ) ^ 2) volume r_base (r_base + h) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_L θ_a θ_b).intervalIntegrable _ _
  have hi_R1 : IntervalIntegrable (fun r => ∫ θ in θ_l..θ_r, r * u (c + polarPt r θ) ^ 2) volume r_base (r_base + h) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_R1 θ_l θ_r).intervalIntegrable _ _
  have hi_R2 : IntervalIntegrable (fun r => ∫ θ in θ_l..θ_r, r * ‖fderiv ℝ u (c + polarPt r θ)‖ ^ 2) volume r_base (r_base + h) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_R2 θ_l θ_r).intervalIntegrable _ _
  have hint_r := intervalIntegral.integral_mono_on (by linarith) hi_L
    ((hi_R1.const_mul (2 * c_adj)).add (hi_R2.const_mul (2 * c_ang))) hpt_r
  rw [intervalIntegral.integral_add (hi_R1.const_mul (2 * c_adj)) (hi_R2.const_mul (2 * c_ang)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_r
  have hbox_u2 : ∫ r in r_base..(r_base + h), ∫ θ in θ_l..θ_r, r * u (c + polarPt r θ) ^ 2 ≤
      ∫ x in ext, u x ^ 2 :=
    polar_box_le hext hF_u2_cont hF_u2_cs (fun _ => sq_nonneg _)
      (by linarith) (by linarith) hθ_pi_l hθlr hθ_pi_r hsub_box hpolar
  have hbox_gr : ∫ r in r_base..(r_base + h), ∫ θ in θ_l..θ_r, r * ‖fderiv ℝ u (c + polarPt r θ)‖ ^ 2 ≤
      ∫ x in ext, ‖fderiv ℝ u x‖ ^ 2 :=
    polar_box_le hext hF_grad_cont hF_grad_cs (fun _ => sq_nonneg _)
      (by linarith) (by linarith) hθ_pi_l hθlr hθ_pi_r hsub_box hpolar
  have hm1 := mul_le_mul_of_nonneg_left hbox_u2 (show 0 ≤ 2 * c_adj by linarith only [hc_adj])
  have hm2 := mul_le_mul_of_nonneg_left hbox_gr (show 0 ≤ 2 * c_ang by linarith only [hc_ang])
  linarith only [hint_r, hm1, hm2]

/-- Polar Corner Trace Lemma (both RIGHT-adjacent and LEFT-adjacent unified via a boolean/disjunction!).
Even cleaner: state the common radial push (`Step A + Step B`) + angular averaging (`Step C` via
either right or left `slice_sq_le_adjacent`). -/
lemma polar_corner_trace_core {c : Plane} {ext : Set Plane} (hext : MeasurableSet ext)
    {ρ : ℝ → ℝ} (hρ_cont : Continuous ρ)
    {θ_a θ_b θ_l θ_r : ℝ} (hθab : θ_a < θ_b)
    (hθ_sub : Icc θ_a θ_b ⊆ Icc θ_l θ_r)
    (hθ_pi_l : -Real.pi ≤ θ_l) (hθ_pi_r : θ_r ≤ Real.pi)
    {r_min r_base h : ℝ} (hr_min : 9 / 10 ≤ r_min) (hr_le : r_min ≤ r_base)
    (hh : 0 < h) (hr_ub : r_base + h ≤ 11 / 10)
    (hρ_bd : ∀ θ ∈ Icc θ_a θ_b, r_min ≤ ρ θ ∧ ρ θ ≤ r_base)
    (hsub_rad : ∀ θ ∈ Icc θ_a θ_b, ∀ r ∈ Ioo (ρ θ) (r_base + h), c + polarPt r θ ∈ ext)
    (hsub_box : ∀ r ∈ Ioo r_base (r_base + h), ∀ θ ∈ Ioo θ_l θ_r, c + polarPt r θ ∈ ext)
    {K : ℝ≥0} (hK : LipschitzOnWith K (fun θ => c + polarPt (ρ θ) θ) (Icc θ_a θ_b))
    {u : Plane → ℝ} (hu_cd : ContDiff ℝ ∞ u) (hu_cs : HasCompactSupport u)
    {c_adj c_ang : ℝ} (hc_adj : 0 ≤ c_adj) (hc_ang : 0 ≤ c_ang)
    (hslice : ∀ r ∈ Icc r_base (r_base + h),
      (∫ θ in θ_a..θ_b, u (c + polarPt r θ) ^ 2) ≤
        c_adj * (∫ θ in θ_l..θ_r, u (c + polarPt r θ) ^ 2) +
        c_ang * (∫ θ in θ_l..θ_r,
          (r * fderiv ℝ u (c + polarPt r θ) (polarPt 1 (θ + Real.pi / 2))) ^ 2))
    (hsub_sq : ∀ {a b : ℝ}, a ≤ b → ∀ {g g' : ℝ → ℝ},
      (∀ t ∈ Icc a b, HasDerivAt g (g' t) t) → ContinuousOn g' (Icc a b) →
      (g b - g a) ^ 2 ≤ (b - a) * ∫ t in a..b, g' t ^ 2)
    (hend : ∀ {a hh' : ℝ}, 0 < hh' → ∀ {g g' : ℝ → ℝ},
      (∀ t ∈ Icc a (a + hh'), HasDerivAt g (g' t) t) → ContinuousOn g' (Icc a (a + hh')) →
      g a ^ 2 ≤ (2 / hh') * (∫ t in a..(a + hh'), g t ^ 2) +
        2 * hh' * (∫ t in a..(a + hh'), g' t ^ 2))
    (hlip_int : ∫ x in (fun θ => c + polarPt (ρ θ) θ) '' Icc θ_a θ_b, u x ^ 2 ∂μH[1] ≤
      (K : ℝ) * ∫ θ in θ_a..θ_b, u (c + polarPt (ρ θ) θ) ^ 2)
    (hpolar : ∀ (c : Plane) (f : Plane → ℝ), Integrable f volume →
      ∫ x, f x = ∫ r in Ioi (0 : ℝ), ∫ θ in (-Real.pi)..Real.pi, r * f (c + polarPt r θ))
    (hpolar_r : ∀ {u : Plane → ℝ} {c : Plane} {r θ : ℝ},
      DifferentiableAt ℝ u (c + polarPt r θ) →
      HasDerivAt (fun s => u (c + polarPt s θ))
        (fderiv ℝ u (c + polarPt r θ) (polarPt 1 θ)) r)
    (hpolar_grad : ∀ {u : Plane → ℝ} {c : Plane} {r θ : ℝ}, r ≠ 0 →
      DifferentiableAt ℝ u (c + polarPt r θ) →
      ‖fderiv ℝ u (c + polarPt r θ)‖ ^ 2 =
        (fderiv ℝ u (c + polarPt r θ) (polarPt 1 θ)) ^ 2 +
          (fderiv ℝ u (c + polarPt r θ) (polarPt 1 (θ + Real.pi / 2))) ^ 2) :
    ∫ x in (fun θ => c + polarPt (ρ θ) θ) '' Icc θ_a θ_b, u x ^ 2 ∂μH[1] ≤
      (K : ℝ) * (
        (4 * (r_base - r_min) + 8 * h + 8 * c_ang / h) * (∫ x in ext, ‖fderiv ℝ u x‖ ^ 2) +
        (8 * c_adj / h) * (∫ x in ext, u x ^ 2)
      ) := by
  have hu_diff : ∀ x, DifferentiableAt ℝ u x := fun x => hu_cd.differentiable (by simp) x
  have hF_grad_cont : Continuous (fun x => ‖fderiv ℝ u x‖ ^ 2) :=
    ((hu_cd.continuous_fderiv (by simp)).norm).pow 2
  have hF_grad_cs : HasCompactSupport (fun x => ‖fderiv ℝ u x‖ ^ 2) :=
    (hu_cs.fderiv ℝ).comp_left (g := fun L : Plane →L[ℝ] ℝ => ‖L‖ ^ 2) (by rw [norm_zero, zero_pow two_ne_zero])
  have hF_u2_cont : Continuous (fun x => u x ^ 2) := hu_cd.continuous.pow 2
  have hF_u2_cs : HasCompactSupport (fun x => u x ^ 2) := hu_cs.comp_left (zero_pow two_ne_zero)
  have hθlr : θ_l ≤ θ_r := (hθ_sub (left_mem_Icc.mpr hθab.le)).1.trans (hθab.le.trans (hθ_sub (right_mem_Icc.mpr hθab.le)).2)
  have hθ_a_pi : -Real.pi ≤ θ_a := hθ_pi_l.trans (hθ_sub (left_mem_Icc.mpr hθab.le)).1
  have hθ_b_pi : θ_b ≤ Real.pi := (hθ_sub (right_mem_Icc.mpr hθab.le)).2.trans hθ_pi_r
  -- Continuous radial derivative integrand
  have hdir_c : Continuous (fun p : ℝ × ℝ => polarPt 1 p.2) :=
    continuous_vec2.comp
      ((continuous_const.mul (Real.continuous_cos.comp continuous_snd)).prodMk
       (continuous_const.mul (Real.continuous_sin.comp continuous_snd)))
  have hur_c : Continuous (fun p : ℝ × ℝ => fderiv ℝ u (c + polarPt p.1 p.2) (polarPt 1 p.2)) :=
    isBoundedBilinearMap_apply.continuous.comp
      (((hu_cd.continuous_fderiv (by simp)).comp (continuous_polarPt_prod c)).prodMk hdir_c)
  -- Pointwise radial bound for each θ ∈ Icc θ_a θ_b:
  -- u(ρ θ, θ)^2 ≤ (4/h) ∫_{r_base}^{r_base+h} u^2 dr
  --   + 2*(r_base - r_min) * ∫_{r_min}^{r_base} 2 * r * ext.indicator |∇u|^2 dr
  --   + 4*h * ∫_{r_base}^{r_base+h} 2 * r * ext.indicator |∇u|^2 dr
  have hpt : ∀ θ ∈ Icc θ_a θ_b,
      u (c + polarPt (ρ θ) θ) ^ 2 ≤
        (4 / h) * (∫ r in r_base..(r_base + h), u (c + polarPt r θ) ^ 2) +
        4 * (r_base - r_min) * (∫ r in r_min..r_base,
          r * ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt r θ)) +
        8 * h * (∫ r in r_base..(r_base + h),
          r * ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt r θ)) := by
    intro θ hθ
    obtain ⟨hρ_lo, hρ_hi⟩ := hρ_bd θ hθ
    have hur_θ : Continuous (fun r => fderiv ℝ u (c + polarPt r θ) (polarPt 1 θ)) :=
      hur_c.comp (continuous_id.prodMk continuous_const)
    -- Step A: u(ρ θ, θ)^2 ≤ 2 u(r_base, θ)^2 + 2*(r_base - r_min) * ∫_{ρ θ}^{r_base} u_r^2
    have hA1 := hsub_sq hρ_hi
      (fun r _ => hpolar_r (hu_diff (c + polarPt r θ))) hur_θ.continuousOn
    have hA_int_le : ∫ r in (ρ θ)..r_base, (fderiv ℝ u (c + polarPt r θ) (polarPt 1 θ)) ^ 2 ≤
        2 * ∫ r in r_min..r_base, r * ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt r θ) := by
      have hG_meas : Measurable (fun r => r * ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt r θ)) :=
        measurable_id.mul ((hF_grad_cont.measurable.indicator hext).comp (continuous_polarPt_r c θ).measurable)
      have hdom : IntegrableOn (fun r => r * ‖fderiv ℝ u (c + polarPt r θ)‖ ^ 2) (Ioc r_min r_base) volume :=
        (continuous_id.mul (hF_grad_cont.comp (continuous_polarPt_r c θ))).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      have hi_ind : IntegrableOn
          (fun r => r * ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt r θ))
          (Ioc r_min r_base) volume := by
        refine hdom.mono' hG_meas.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hr0 : 0 < r := by linarith [hr.1]
        rw [Real.norm_of_nonneg (mul_nonneg hr0.le (indicator_nonneg (fun _ _ => sq_nonneg _) _))]
        exact mul_le_mul_of_nonneg_left (indicator_le_self' (fun _ _ => sq_nonneg _) _) hr0.le
      rw [intervalIntegral.integral_of_le hρ_hi, intervalIntegral.integral_of_le hr_le,
          ← integral_const_mul, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      have hmono1 : ∫ r in Ioo (ρ θ) r_base, (fderiv ℝ u (c + polarPt r θ) (polarPt 1 θ)) ^ 2 ≤
          ∫ r in Ioo (ρ θ) r_base, 2 * (r * ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt r θ)) := by
        refine setIntegral_mono_on
          ((hur_θ.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          ((hi_ind.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_left hρ_lo))).const_mul 2)
          measurableSet_Ioo (fun r hr => ?_)
        have hrpos : 0 < r := by linarith [hr.1]
        have hr_half : 1 / 2 ≤ r := by linarith [hr.1]
        have hin : c + polarPt r θ ∈ ext := hsub_rad θ hθ r ⟨hr.1, hr.2.trans (by linarith)⟩
        rw [indicator_of_mem hin, hpolar_grad hrpos.ne' (hu_diff (c + polarPt r θ))]
        nlinarith only [hr_half, sq_nonneg (fderiv ℝ u (c + polarPt r θ) (polarPt 1 θ)),
                   sq_nonneg (fderiv ℝ u (c + polarPt r θ) (polarPt 1 (θ + Real.pi / 2)))]
      have hmono2 : ∫ r in Ioo (ρ θ) r_base, 2 * (r * ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt r θ)) ≤
          ∫ r in Ioc r_min r_base, 2 * (r * ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt r θ)) :=
        setIntegral_mono_set (hi_ind.const_mul 2)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr =>
            mul_nonneg (by norm_num) (mul_nonneg (by linarith [hr.1])
              (indicator_nonneg (fun _ _ => sq_nonneg _) _)))
          (Eventually.of_forall (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_left hρ_lo)))
      exact hmono1.trans hmono2
    -- Step B: 2 u(r_base, θ)^2 ≤ (4/h) ∫_{r_base}^{r_base+h} u^2 + 4*h ∫_{r_base}^{r_base+h} u_r^2
    have hB := hend (a := r_base) hh (fun r _ => hpolar_r (hu_diff (c + polarPt r θ))) hur_θ.continuousOn
    have hB_int_le : ∫ r in r_base..(r_base + h), (fderiv ℝ u (c + polarPt r θ) (polarPt 1 θ)) ^ 2 ≤
        2 * ∫ r in r_base..(r_base + h),
          r * ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt r θ) := by
      have hG_meas : Measurable (fun r => r * ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt r θ)) :=
        measurable_id.mul ((hF_grad_cont.measurable.indicator hext).comp (continuous_polarPt_r c θ).measurable)
      have hdom : IntegrableOn (fun r => r * ‖fderiv ℝ u (c + polarPt r θ)‖ ^ 2) (Ioo r_base (r_base + h)) volume :=
        (continuous_id.mul (hF_grad_cont.comp (continuous_polarPt_r c θ))).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have hi_ind : IntegrableOn
          (fun r => r * ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt r θ))
          (Ioo r_base (r_base + h)) volume := by
        refine hdom.mono' hG_meas.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have hr0 : 0 < r := by linarith [hr.1]
        rw [Real.norm_of_nonneg (mul_nonneg hr0.le (indicator_nonneg (fun _ _ => sq_nonneg _) _))]
        exact mul_le_mul_of_nonneg_left (indicator_le_self' (fun _ _ => sq_nonneg _) _) hr0.le
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
          ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← integral_const_mul]
      refine setIntegral_mono_on
        ((hur_θ.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (hi_ind.const_mul 2) measurableSet_Ioo (fun r hr => ?_)
      have hrpos : 0 < r := by linarith [hr.1]
      have hin : c + polarPt r θ ∈ ext := hsub_rad θ hθ r ⟨hρ_hi.trans_lt hr.1, hr.2⟩
      rw [indicator_of_mem hin, hpolar_grad hrpos.ne' (hu_diff (c + polarPt r θ))]
      nlinarith only [hr.1, hr_min, hr_le, sq_nonneg (fderiv ℝ u (c + polarPt r θ) (polarPt 1 θ)),
                 sq_nonneg (fderiv ℝ u (c + polarPt r θ) (polarPt 1 (θ + Real.pi / 2)))]
    have hnn_intA : 0 ≤ ∫ r in (ρ θ)..r_base, (fderiv ℝ u (c + polarPt r θ) (polarPt 1 θ)) ^ 2 :=
      intervalIntegral.integral_nonneg hρ_hi (fun _ _ => sq_nonneg _)
    have hA_comb : u (c + polarPt (ρ θ) θ) ^ 2 ≤
        2 * u (c + polarPt r_base θ) ^ 2 +
          4 * (r_base - r_min) * (∫ r in r_min..r_base,
            r * ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt r θ)) := by
      have h1 : u (c + polarPt (ρ θ) θ) ^ 2 ≤
          2 * u (c + polarPt r_base θ) ^ 2 + 2 * (u (c + polarPt r_base θ) - u (c + polarPt (ρ θ) θ)) ^ 2 := by
        nlinarith [sq_nonneg (2 * u (c + polarPt r_base θ) - u (c + polarPt (ρ θ) θ))]
      have h2 : (u (c + polarPt r_base θ) - u (c + polarPt (ρ θ) θ)) ^ 2 ≤
          (r_base - r_min) * (2 * ∫ r in r_min..r_base,
            r * ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt r θ)) :=
        hA1.trans (mul_le_mul (by linarith) hA_int_le hnn_intA (by linarith))
      linarith
    have hB2 : 2 * u (c + polarPt r_base θ) ^ 2 ≤
        (4 / h) * (∫ r in r_base..(r_base + h), u (c + polarPt r θ) ^ 2) +
          8 * h * (∫ r in r_base..(r_base + h),
            r * ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt r θ)) := by
      have hm := mul_le_mul_of_nonneg_left hB_int_le (show 0 ≤ 4 * h by linarith only [hh])
      have h4 : 2 * (2 / h * ∫ r in r_base..(r_base + h), u (c + polarPt r θ) ^ 2) =
          4 / h * ∫ r in r_base..(r_base + h), u (c + polarPt r θ) ^ 2 := by ring
      linarith only [hB, hm, h4]
    linarith only [hA_comb, hB2]
  -- Integrate hpt over θ ∈ [θ_a, θ_b]!
  have hG_meas_prod : Measurable (fun p : ℝ × ℝ => p.1 * ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt p.1 p.2)) :=
    measurable_fst.mul ((hF_grad_cont.measurable.indicator hext).comp (continuous_polarPt_prod c).measurable)
  have hdom_prod : ∀ r1 r2 : ℝ, r1 ≤ r2 →
      IntegrableOn (fun p : ℝ × ℝ => p.1 * ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt p.1 p.2))
        (Ioc r1 r2 ×ˢ Ioc θ_a θ_b) (volume.prod volume) := by
    intro r1 r2 hr12
    have hdom_c : IntegrableOn (fun p : ℝ × ℝ => |p.1| * ‖fderiv ℝ u (c + polarPt p.1 p.2)‖ ^ 2)
        (Ioc r1 r2 ×ˢ Ioc θ_a θ_b) (volume.prod volume) :=
      ((continuous_abs.comp continuous_fst).mul
        (hF_grad_cont.comp (continuous_polarPt_prod c))).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc) |>.mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    refine hdom_c.mono' hG_meas_prod.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt p.1 p.2) from indicator_nonneg (fun _ _ => sq_nonneg _) _)]
    exact mul_le_mul_of_nonneg_left (indicator_le_self' (fun _ _ => sq_nonneg _) _) (abs_nonneg p.1)
  have hswap_ind : ∀ r1 r2 : ℝ, 0 < r1 → r1 ≤ r2 →
      (∫ θ in θ_a..θ_b, ∫ r in r1..r2, r * ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt r θ)) =
      ∫ r in r1..r2, ∫ θ in θ_a..θ_b, r * ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt r θ) := by
    intro r1 r2 _ hr12
    symm
    exact intervalIntegral_swap_le hr12 hθab.le (hdom_prod r1 r2 hr12)
  have hi_lhs : IntervalIntegrable (fun θ => u (c + polarPt (ρ θ) θ) ^ 2) volume θ_a θ_b := by
    have hγc : Continuous (fun θ => c + polarPt (ρ θ) θ) :=
      (continuous_polarPt_prod c).comp (hρ_cont.prodMk continuous_id)
    exact ((hu_cd.continuous.comp hγc).pow 2).intervalIntegrable _ _
  have hc_B1 : Continuous (Function.uncurry fun θ r => u (c + polarPt r θ) ^ 2) :=
    (hu_cd.continuous.comp ((continuous_polarPt_prod c).comp (continuous_snd.prodMk continuous_fst))).pow 2
  have hi_B1 : IntervalIntegrable
      (fun θ => ∫ r in r_base..(r_base + h), u (c + polarPt r θ) ^ 2) volume θ_a θ_b :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_B1
      r_base (r_base + h)).intervalIntegrable _ _
  have hi_ind_fn : ∀ r1 r2 : ℝ, r1 ≤ r2 →
      IntervalIntegrable
        (fun θ => ∫ r in r1..r2, r * ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt r θ))
        volume θ_a θ_b := by
    intro r1 r2 hr12
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hθab.le]
    have hprod : Integrable
        (fun p : ℝ × ℝ => p.1 * ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt p.1 p.2))
        ((volume.restrict (Ioc r1 r2)).prod (volume.restrict (Ioc θ_a θ_b))) := by
      rw [Measure.prod_restrict]; exact hdom_prod r1 r2 hr12
    have hint := hprod.integral_prod_right
    have heq : (fun θ => ∫ r in r1..r2, r * ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt r θ)) =
        fun θ => ∫ r in Ioc r1 r2, r * ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt r θ) := by
      ext θ; exact intervalIntegral.integral_of_le hr12
    rw [heq]
    exact hint
  have hi_A := hi_ind_fn r_min r_base hr_le
  have hi_B2 := hi_ind_fn r_base (r_base + h) (by linarith)
  have hint_θ := intervalIntegral.integral_mono_on hθab.le hi_lhs
    (((hi_B1.const_mul (4 / h)).add (hi_A.const_mul (4 * (r_base - r_min)))).add (hi_B2.const_mul (8 * h)))
    hpt
  rw [intervalIntegral.integral_add ((hi_B1.const_mul (4 / h)).add (hi_A.const_mul (4 * (r_base - r_min))))
        (hi_B2.const_mul (8 * h)),
      intervalIntegral.integral_add (hi_B1.const_mul (4 / h)) (hi_A.const_mul (4 * (r_base - r_min))),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      hswap_ind r_min r_base (by linarith) hr_le,
      hswap_ind r_base (r_base + h) (by linarith) (by linarith)] at hint_θ
  -- Bound the two radial gradient box integrals via polar_box_indicator_le!
  have hbox_A : ∫ r in r_min..r_base, ∫ θ in θ_a..θ_b,
      r * ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt r θ) ≤
      ∫ x in ext, ‖fderiv ℝ u x‖ ^ 2 :=
    polar_box_indicator_le hext hF_grad_cont hF_grad_cs (fun _ => sq_nonneg _)
      (by linarith) hr_le hθ_a_pi hθab.le hθ_b_pi hpolar
  have hbox_B2 : ∫ r in r_base..(r_base + h), ∫ θ in θ_a..θ_b,
      r * ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt r θ) ≤
      ∫ x in ext, ‖fderiv ℝ u x‖ ^ 2 :=
    polar_box_indicator_le hext hF_grad_cont hF_grad_cs (fun _ => sq_nonneg _)
      (by linarith) (by linarith) hθ_a_pi hθab.le hθ_b_pi hpolar
  -- Swap and bound the B1 term using hslice + polar_box_le!
  have hswap_B1 : (∫ θ in θ_a..θ_b, ∫ r in r_base..(r_base + h), u (c + polarPt r θ) ^ 2) =
      ∫ r in r_base..(r_base + h), ∫ θ in θ_a..θ_b, u (c + polarPt r θ) ^ 2 := by
    symm
    exact intervalIntegral_swap_le (by linarith) hθab.le
      (((hu_cd.continuous.comp (continuous_polarPt_prod c)).pow 2).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc) |>.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
  have hB1_le := polar_corner_B1_le hext hθab hθ_sub hθ_pi_l hθ_pi_r hr_min hr_le hh hr_ub hsub_box hu_cd hu_cs hc_adj hc_ang hslice hpolar hpolar_grad
  -- Combine everything and multiply by K ≥ 0!
  have hmain : ∫ θ in θ_a..θ_b, u (c + polarPt (ρ θ) θ) ^ 2 ≤
      (4 * (r_base - r_min) + 8 * h + 8 * c_ang / h) * (∫ x in ext, ‖fderiv ℝ u x‖ ^ 2) +
      (8 * c_adj / h) * (∫ x in ext, u x ^ 2) := by
    rw [hswap_B1] at hint_θ
    have h4h : 0 < 4 / h := div_pos (by norm_num) hh
    have hmul_B1 : (4 / h) * (∫ r in r_base..(r_base + h), ∫ θ in θ_a..θ_b, u (c + polarPt r θ) ^ 2) ≤
        (8 * c_adj / h) * (∫ x in ext, u x ^ 2) + (8 * c_ang / h) * (∫ x in ext, ‖fderiv ℝ u x‖ ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hB1_le h4h.le
      have h2 : (4 / h) * (2 * c_adj * (∫ x in ext, u x ^ 2) + 2 * c_ang * (∫ x in ext, ‖fderiv ℝ u x‖ ^ 2)) =
          (8 * c_adj / h) * (∫ x in ext, u x ^ 2) + (8 * c_ang / h) * (∫ x in ext, ‖fderiv ℝ u x‖ ^ 2) := by
        ring
      linarith only [h1, h2]
    have hmul_A : 4 * (r_base - r_min) * (∫ r in r_min..r_base, ∫ θ in θ_a..θ_b,
        r * ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt r θ)) ≤
        4 * (r_base - r_min) * (∫ x in ext, ‖fderiv ℝ u x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hbox_A (by linarith)
    have hmul_B2 : 8 * h * (∫ r in r_base..(r_base + h), ∫ θ in θ_a..θ_b,
        r * ext.indicator (fun x => ‖fderiv ℝ u x‖ ^ 2) (c + polarPt r θ)) ≤
        8 * h * (∫ x in ext, ‖fderiv ℝ u x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hbox_B2 (by linarith)
    linarith only [hint_θ, hmul_B1, hmul_A, hmul_B2]
  exact hlip_int.trans (mul_le_mul_of_nonneg_left hmain (NNReal.coe_nonneg K))

end RobinDisproof.CornerTrace
end

section
open MeasureTheory Set Filter Topology Real
open scoped ContDiff ENNReal NNReal

namespace RobinDisproof.NotchGeom

open RobinDisproof.NotchedRadius

abbrev Plane := OMA.S_arxiv_2610_34320.Plane

/-! ### Part 1: Polar coordinate & derivative bridges from M1 -/

lemma integral_plane_polar_iter (c : Plane) (f : Plane → ℝ) (hf : Integrable f volume) :
    ∫ x : Plane, f x =
      ∫ r in Ioi (0 : ℝ), ∫ θ in (-Real.pi)..Real.pi,
        r * f (c + RobinDisproof.PolarHausdorff.polarPt r θ) := by
  have h1 := RobinDisproof.PolarHausdorff.integral_plane_polar c f
  have hshift_int : Integrable (fun x : Plane => f (c + x)) volume := hf.comp_add_left c
  have hg_int : Integrable (fun q : ℝ × ℝ => f (c + RobinDisproof.PolarHausdorff.vec2 q.1 q.2)) volume :=
    (RobinDisproof.PolarHausdorff.volume_preserving_planeToProd_symm.integrable_comp_emb
      RobinDisproof.PolarHausdorff.planeToProd.symm.measurableEmbedding).mpr hshift_int
  have hqmp : Measure.QuasiMeasurePreserving polarCoord.symm
      (volume.restrict polarCoord.target) volume := by
    refine ⟨continuous_polarCoord_symm.measurable,
      Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
    rw [Measure.map_apply continuous_polarCoord_symm.measurable hs]
    have hlint := lintegral_comp_polarCoord_symm (s.indicator (fun _ => (1 : ℝ≥0∞)))
    rw [lintegral_indicator hs, lintegral_one, Measure.restrict_apply_univ, h0] at hlint
    have hmeas : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal p.1 • s.indicator (fun _ => (1 : ℝ≥0∞)) (polarCoord.symm p)) :=
      (ENNReal.measurable_ofReal.comp measurable_fst).mul
        ((measurable_const.indicator hs).comp continuous_polarCoord_symm.measurable)
    have hae := (lintegral_eq_zero_iff hmeas).mp hlint
    have hae2 : ∀ᵐ p ∂(volume.restrict polarCoord.target), p ∉ polarCoord.symm ⁻¹' s := by
      filter_upwards [hae, ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp hmem
      intro hps
      have hpos : ENNReal.ofReal p.1 ≠ 0 := (ENNReal.ofReal_pos.mpr hmem.1).ne'
      have hps' : polarCoord.symm p ∈ s := hps
      simp only [Pi.zero_apply, smul_eq_mul, indicator_of_mem hps', mul_one] at hp
      exact hpos hp
    exact measure_mono_null (fun p hp => by simpa using hp) hae2
  have haesm : AEStronglyMeasurable
      (fun p : ℝ × ℝ => p.1 * f (c + RobinDisproof.PolarHausdorff.polarPt p.1 p.2))
      (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)) := by
    have hcomp := hg_int.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
    exact measurable_fst.aestronglyMeasurable.mul hcomp
  have hfin : HasFiniteIntegral
      (fun p : ℝ × ℝ => p.1 * f (c + RobinDisproof.PolarHausdorff.polarPt p.1 p.2))
      (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)) := by
    rw [HasFiniteIntegral]
    have hlint_eq : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ‖p.1 * f (c + RobinDisproof.PolarHausdorff.polarPt p.1 p.2)‖ₑ =
        ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 •
            (fun q : ℝ × ℝ => ‖f (c + RobinDisproof.PolarHausdorff.vec2 q.1 q.2)‖ₑ)
              (polarCoord.symm p) := by
      refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
      rw [enorm_mul, smul_eq_mul, Real.enorm_eq_ofReal hp.1.le]
      rfl
    have hlin := lintegral_comp_polarCoord_symm
      (fun q : ℝ × ℝ => ‖f (c + RobinDisproof.PolarHausdorff.vec2 q.1 q.2)‖ₑ)
    rw [hlint_eq, hlin]
    exact hg_int.2
  have hint : IntegrableOn
      (fun p : ℝ × ℝ => p.1 * f (c + RobinDisproof.PolarHausdorff.polarPt p.1 p.2))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := ⟨haesm, hfin⟩
  rw [h1, Measure.volume_eq_prod, setIntegral_prod _ hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

lemma hasDerivAt_polar_theta_vec {u : Plane → ℝ} {c : Plane} {r θ : ℝ}
    (hu : DifferentiableAt ℝ u (c + RobinDisproof.PolarHausdorff.polarPt r θ)) :
    HasDerivAt (fun φ => u (c + RobinDisproof.PolarHausdorff.polarPt r φ))
      (r * fderiv ℝ u (c + RobinDisproof.PolarHausdorff.polarPt r θ)
        (RobinDisproof.PolarHausdorff.polarPt 1 (θ + Real.pi / 2))) θ := by
  have h1 := RobinDisproof.PolarHausdorff.hasDerivAt_polar_theta hu
  have hv : RobinDisproof.PolarHausdorff.vec2 (-r * Real.sin θ) (r * Real.cos θ) =
      r • RobinDisproof.PolarHausdorff.polarPt 1 (θ + Real.pi / 2) := by
    ext i
    fin_cases i
    · change (RobinDisproof.PolarHausdorff.vec2 (-r * Real.sin θ) (r * Real.cos θ)) 0 =
        r * (RobinDisproof.PolarHausdorff.polarPt 1 (θ + Real.pi / 2)) 0
      simp only [RobinDisproof.PolarHausdorff.polarPt, RobinDisproof.PolarHausdorff.vec2_zero,
        Real.cos_add_pi_div_two]
      ring
    · change (RobinDisproof.PolarHausdorff.vec2 (-r * Real.sin θ) (r * Real.cos θ)) 1 =
        r * (RobinDisproof.PolarHausdorff.polarPt 1 (θ + Real.pi / 2)) 1
      simp only [RobinDisproof.PolarHausdorff.polarPt, RobinDisproof.PolarHausdorff.vec2_one,
        Real.sin_add_pi_div_two]
      ring
  rw [hv, map_smul, smul_eq_mul] at h1
  exact h1

lemma norm_fderiv_sq_polar_vec {u : Plane → ℝ} {c : Plane} {r θ : ℝ} (hr : r ≠ 0)
    (hu : DifferentiableAt ℝ u (c + RobinDisproof.PolarHausdorff.polarPt r θ)) :
    ‖fderiv ℝ u (c + RobinDisproof.PolarHausdorff.polarPt r θ)‖ ^ 2 =
      (fderiv ℝ u (c + RobinDisproof.PolarHausdorff.polarPt r θ)
        (RobinDisproof.PolarHausdorff.polarPt 1 θ)) ^ 2 +
      (fderiv ℝ u (c + RobinDisproof.PolarHausdorff.polarPt r θ)
        (RobinDisproof.PolarHausdorff.polarPt 1 (θ + Real.pi / 2))) ^ 2 := by
  have h1 := RobinDisproof.PolarHausdorff.norm_fderiv_sq_polar hr hu
  have hr_d := (RobinDisproof.PolarHausdorff.hasDerivAt_polar_r hu).deriv
  have hθ_d := (hasDerivAt_polar_theta_vec hu).deriv
  rw [h1, hr_d, hθ_d]
  field_simp [hr]

lemma setIntegral_frontier_ball_mul {R : ℝ} (hR : 0 < R) {g : Plane → ℝ} (hg : Continuous g) :
    ∫ x in frontier (Metric.ball (0 : Plane) R), g x ∂μH[1] =
      ∫ θ in (-Real.pi)..Real.pi, g (0 + RobinDisproof.PolarHausdorff.polarPt R θ) * R := by
  rw [RobinDisproof.PolarHausdorff.setIntegral_frontier_ball 0 hR hg,
      ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun θ _ => mul_comm R _

lemma hasDerivAt_polar_curve (c : Plane) {ρ : ℝ → ℝ} {θ : ℝ}
    (hρd : DifferentiableAt ℝ ρ θ) :
    HasDerivAt (fun t => c + RobinDisproof.PolarHausdorff.polarPt (ρ t) t)
      (RobinDisproof.PolarHausdorff.vec2
        (deriv ρ θ * Real.cos θ - ρ θ * Real.sin θ)
        (deriv ρ θ * Real.sin θ + ρ θ * Real.cos θ)) θ := by
  have hx : HasDerivAt (fun t => ρ t * Real.cos t)
      (deriv ρ θ * Real.cos θ + ρ θ * (-Real.sin θ)) θ :=
    hρd.hasDerivAt.mul (Real.hasDerivAt_cos θ)
  have hy : HasDerivAt (fun t => ρ t * Real.sin t)
      (deriv ρ θ * Real.sin θ + ρ θ * Real.cos θ) θ :=
    hρd.hasDerivAt.mul (Real.hasDerivAt_sin θ)
  have heq : (fun t => c + RobinDisproof.PolarHausdorff.polarPt (ρ t) t) =
      fun t => c + ((ρ t * Real.cos t) • RobinDisproof.PolarHausdorff.vec2 1 0 +
        (ρ t * Real.sin t) • RobinDisproof.PolarHausdorff.vec2 0 1) := by
    ext t i; fin_cases i
    · change (c + RobinDisproof.PolarHausdorff.polarPt (ρ t) t) 0 =
        c 0 + ((ρ t * Real.cos t) * (RobinDisproof.PolarHausdorff.vec2 1 0) 0 +
               (ρ t * Real.sin t) * (RobinDisproof.PolarHausdorff.vec2 0 1) 0)
      simp [RobinDisproof.PolarHausdorff.polarPt, RobinDisproof.PolarHausdorff.vec2_zero]
    · change (c + RobinDisproof.PolarHausdorff.polarPt (ρ t) t) 1 =
        c 1 + ((ρ t * Real.cos t) * (RobinDisproof.PolarHausdorff.vec2 1 0) 1 +
               (ρ t * Real.sin t) * (RobinDisproof.PolarHausdorff.vec2 0 1) 1)
      simp [RobinDisproof.PolarHausdorff.polarPt, RobinDisproof.PolarHausdorff.vec2_one]
  rw [heq]
  have hsum := ((hx.smul_const (RobinDisproof.PolarHausdorff.vec2 1 0)).add
    (hy.smul_const (RobinDisproof.PolarHausdorff.vec2 0 1))).const_add c
  refine hsum.congr_deriv ?_
  ext i; fin_cases i
  · change ((deriv ρ θ * Real.cos θ + ρ θ * -Real.sin θ) * (RobinDisproof.PolarHausdorff.vec2 1 0) 0 +
      (deriv ρ θ * Real.sin θ + ρ θ * Real.cos θ) * (RobinDisproof.PolarHausdorff.vec2 0 1) 0) =
      (RobinDisproof.PolarHausdorff.vec2 (deriv ρ θ * Real.cos θ - ρ θ * Real.sin θ)
        (deriv ρ θ * Real.sin θ + ρ θ * Real.cos θ)) 0
    simp only [RobinDisproof.PolarHausdorff.vec2_zero]; ring
  · change ((deriv ρ θ * Real.cos θ + ρ θ * -Real.sin θ) * (RobinDisproof.PolarHausdorff.vec2 1 0) 1 +
      (deriv ρ θ * Real.sin θ + ρ θ * Real.cos θ) * (RobinDisproof.PolarHausdorff.vec2 0 1) 1) =
      (RobinDisproof.PolarHausdorff.vec2 (deriv ρ θ * Real.cos θ - ρ θ * Real.sin θ)
        (deriv ρ θ * Real.sin θ + ρ θ * Real.cos θ)) 1
    simp only [RobinDisproof.PolarHausdorff.vec2_one]; ring

lemma polar_curve_lipschitz (c : Plane) {ρ : ℝ → ℝ} {M_R : ℝ}
    (hcd : ContDiff ℝ ∞ ρ) (hM_nn : 0 ≤ M_R)
    (hρ_le : ∀ θ, |ρ θ| ≤ 1) (hρ'_le : ∀ θ, |deriv ρ θ| ≤ M_R) :
    LipschitzWith ⟨M_R + 1, by linarith⟩
      (fun θ => c + RobinDisproof.PolarHausdorff.polarPt (ρ θ) θ) := by
  refine lipschitzWith_of_nnnorm_deriv_le
    (fun θ => (hasDerivAt_polar_curve c (hcd.differentiable (by simp) θ)).differentiableAt)
    (fun θ => ?_)
  have hpol := hasDerivAt_polar_curve c (hcd.differentiable (by simp) θ)
  rw [hpol.deriv]
  change ‖RobinDisproof.PolarHausdorff.vec2 (deriv ρ θ * Real.cos θ - ρ θ * Real.sin θ) (deriv ρ θ * Real.sin θ + ρ θ * Real.cos θ)‖ ≤ M_R + 1
  have hsq : ‖RobinDisproof.PolarHausdorff.vec2
      (deriv ρ θ * Real.cos θ - ρ θ * Real.sin θ)
      (deriv ρ θ * Real.sin θ + ρ θ * Real.cos θ)‖ ^ 2 =
      deriv ρ θ ^ 2 + ρ θ ^ 2 := by
    rw [RobinDisproof.PolarHausdorff.norm_vec2_sq]
    linear_combination (deriv ρ θ ^ 2 + ρ θ ^ 2) * Real.cos_sq_add_sin_sq θ
  have h1 : deriv ρ θ ^ 2 ≤ M_R ^ 2 := by
    rw [← sq_abs (deriv ρ θ)]; exact pow_le_pow_left₀ (abs_nonneg _) (hρ'_le θ) 2
  have h2 : ρ θ ^ 2 ≤ 1 := by
    rw [← sq_abs (ρ θ)]; exact (pow_le_pow_left₀ (abs_nonneg _) (hρ_le θ) 2).trans (by norm_num)
  have hle_sq : ‖RobinDisproof.PolarHausdorff.vec2
      (deriv ρ θ * Real.cos θ - ρ θ * Real.sin θ)
      (deriv ρ θ * Real.sin θ + ρ θ * Real.cos θ)‖ ^ 2 ≤ (M_R + 1) ^ 2 := by
    nlinarith only [hsq, h1, h2, hM_nn]
  nlinarith only [hle_sq, norm_nonneg (RobinDisproof.PolarHausdorff.vec2
      (deriv ρ θ * Real.cos θ - ρ θ * Real.sin θ)
      (deriv ρ θ * Real.sin θ + ρ θ * Real.cos θ)), hM_nn]

/-! ### Part 2: Notched Domain Angles, Boundary Decomposition & Perimeter Lower Bound -/

noncomputable def notchCenter : Plane := RobinDisproof.PolarHausdorff.vec2 (-d0) (-d0)

noncomputable def θ_hor_a (w0 : ℝ) : ℝ := Real.arctan (d0 / (d0 + ell - w0))
noncomputable def θ_hor_b (w0 : ℝ) : ℝ := Real.arctan (d0 / (d0 + w0))
noncomputable def θ_ver_a (w0 : ℝ) : ℝ := Real.pi / 2 - θ_hor_b w0
noncomputable def θ_ver_b (w0 : ℝ) : ℝ := Real.pi / 2 - θ_hor_a w0

lemma arctan_sub_bounds {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    (y - x) / 2 ≤ Real.arctan y - Real.arctan x ∧ Real.arctan y - Real.arctan x ≤ y - x := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun t => 1 / (1 + t ^ 2)) hlt
      Real.continuous_arctan.continuousOn (fun t _ => Real.hasDerivAt_arctan t)
    have hc0 : 0 ≤ c := hx.trans hc.1.le
    have hc1 : c ≤ 1 := hc.2.le.trans hy
    have hden_ge : 1 ≤ 1 + c ^ 2 := by nlinarith only [sq_nonneg c]
    have hden_le : 1 + c ^ 2 ≤ 2 := by nlinarith only [hc0, hc1]
    have hinv_le : 1 / (1 + c ^ 2) ≤ 1 := (div_le_one (by linarith)).mpr hden_ge
    have hinv_ge : (1 / 2 : ℝ) ≤ 1 / (1 + c ^ 2) :=
      div_le_div_of_nonneg_left zero_le_one (by linarith) hden_le
    have hdiff : Real.arctan y - Real.arctan x = (1 / (1 + c ^ 2)) * (y - x) := by
      have hne : y - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
      field_simp [hne] at hmv ⊢; linarith
    rw [hdiff]
    constructor <;> nlinarith only [hinv_le, hinv_ge, hlt]

lemma θ₁_eq_arctan : θ₁ = Real.arctan (d0 / (d0 + ell)) := by
  have hd_lo : 697 / 1000 < d0 := d0_bounds.1
  have hell : ell = 1 / 50 := rfl
  have hcos : 0 < Real.cos θ₁ := by rw [cos_θ₁]; linarith
  have htan : Real.tan θ₁ = d0 / (d0 + ell) := by
    rw [Real.tan_eq_sin_div_cos, sin_θ₁, cos_θ₁]; ring
  rw [← htan, Real.arctan_tan]
  · linarith [θ₁_gt, Real.pi_gt_three]
  · linarith [θ₁_bounds.2, Real.pi_gt_three]

lemma θ_notch_bounds {w0 : ℝ} (hw0 : 0 < w0) (hw_ub : w0 < 1 / 10000) :
    θ₁ + w0 / 100 < θ_hor_a w0 ∧
    θ_hor_a w0 < θ_hor_b w0 ∧
    θ_hor_b w0 < Real.pi / 4 - w0 / 100 ∧
    Real.pi / 4 + w0 / 100 < θ_ver_a w0 ∧
    θ_ver_a w0 < θ_ver_b w0 ∧
    θ_ver_b w0 < θ₂ - w0 / 100 ∧
    θ_hor_a w0 - θ₁ ≤ 2 * w0 ∧
    Real.pi / 4 - θ_hor_b w0 ≤ 2 * w0 ∧
    θ_ver_a w0 - θ_hor_b w0 ≤ 4 * w0 ∧
    θ₂ - θ_ver_b w0 ≤ 2 * w0 := by
  have hd_lo : 697 / 1000 < d0 := d0_bounds.1
  have hd_hi : d0 < 698 / 1000 := d0_bounds.2
  have hell : ell = 1 / 50 := rfl
  set x1 := d0 / (d0 + ell)
  set x_ha := d0 / (d0 + ell - w0)
  set x_hb := d0 / (d0 + w0)
  have hx1_pos : 0 ≤ x1 := div_nonneg (by linarith) (by linarith)
  have hx1_ha : x1 < x_ha := div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)
  have hx_ha_hb : x_ha < x_hb := div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)
  have hx_hb_one : x_hb < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1 := arctan_sub_bounds hx1_pos hx1_ha.le (hx_ha_hb.trans hx_hb_one).le
  have h2 := arctan_sub_bounds (hx1_pos.trans (hx1_ha.trans hx_ha_hb).le) hx_hb_one.le le_rfl
  rw [← θ₁_eq_arctan] at h1
  rw [Real.arctan_one] at h2
  change (x_ha - x1) / 2 ≤ θ_hor_a w0 - θ₁ ∧ θ_hor_a w0 - θ₁ ≤ x_ha - x1 at h1
  change (1 - x_hb) / 2 ≤ Real.pi / 4 - θ_hor_b w0 ∧ Real.pi / 4 - θ_hor_b w0 ≤ 1 - x_hb at h2
  have hden1_pos : 0 < (d0 + ell - w0) * (d0 + ell) := mul_pos (by linarith) (by linarith)
  have hdiff1_eq : x_ha - x1 = d0 * w0 / ((d0 + ell - w0) * (d0 + ell)) := by
    dsimp only [x_ha, x1]
    field_simp [(by linarith : d0 + ell - w0 ≠ 0), (by linarith : d0 + ell ≠ 0)]
    ring
  have hprod_hi : (d0 + ell - w0) * (d0 + ell) < 60 / 100 := by
    nlinarith only [hd_lo, hd_hi, hell, hw0, hw_ub]
  have hprod_lo : 45 / 100 < (d0 + ell - w0) * (d0 + ell) := by
    nlinarith only [hd_lo, hd_hi, hell, hw0, hw_ub]
  have hdiff1_lo : w0 ≤ x_ha - x1 := by
    rw [hdiff1_eq, le_div_iff₀ hden1_pos]; nlinarith only [hprod_hi, hd_lo, hw0]
  have hdiff1_hi : x_ha - x1 ≤ 2 * w0 := by
    rw [hdiff1_eq, div_le_iff₀ hden1_pos]; nlinarith only [hprod_lo, hd_hi, hw0]
  have hdiff2_eq : 1 - x_hb = w0 / (d0 + w0) := by
    dsimp only [x_hb]; field_simp [(by linarith : d0 + w0 ≠ 0)]; ring
  have hdiff2_lo : w0 ≤ 1 - x_hb := by
    rw [hdiff2_eq, le_div_iff₀ (by linarith)]; nlinarith only [hd_hi, hw0, hw_ub]
  have hdiff2_hi : 1 - x_hb ≤ 2 * w0 := by
    rw [hdiff2_eq, div_le_iff₀ (by linarith)]; nlinarith only [hd_lo, hw0]
  have h_ha_lt_hb : θ_hor_a w0 < θ_hor_b w0 := Real.arctan_strictMono hx_ha_hb
  have hθ2_eq : θ₂ = Real.pi / 2 - θ₁ := rfl
  dsimp only [θ_ver_a, θ_ver_b]
  refine ⟨by linarith, h_ha_lt_hb, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

lemma frontier_hor_image {w0 : ℝ} (hw0 : 0 < w0) (hw_ub : w0 < 1 / 10000) :
    (fun θ => notchCenter + RobinDisproof.PolarHausdorff.polarPt (R_star (w0 / 100) θ) θ) ''
        Icc (θ_hor_a w0) (θ_hor_b w0) =
      (fun x => RobinDisproof.PolarHausdorff.vec2 x 0) '' Icc w0 (ell - w0) := by
  set δ := w0 / 100
  have hδ_def : δ = w0 / 100 := rfl
  have hδ0 : 0 < δ := by positivity
  have hδs : δ < 1 / 1000 := by linarith
  have hord := θ_notch_bounds hw0 hw_ub
  have hd_lo : 697 / 1000 < d0 := d0_bounds.1
  have hell : ell = 1 / 50 := rfl
  ext p
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    dsimp only
    have hR : R_star δ θ = d0 / Real.sin θ :=
      R_star_eq_hor hδ0 hδs (by linarith [hord.1, hθ.1, hδ_def]) (by linarith [hord.2.2.1, hθ.2, hδ_def])
    have hwin : θ ∈ Icc (1 / 2 : ℝ) (11 / 10 : ℝ) :=
      ⟨by linarith [hθ.1, hord.1, θ₁_gt], by linarith [hθ.2, hord.2.2.1, Real.pi_lt_four]⟩
    have hsin_pos : 0 < Real.sin θ := by linarith [(sin_cos_bounds_on_window hwin).1]
    have hcos_pos : 0 < Real.cos θ := by linarith [(sin_cos_bounds_on_window hwin).2]
    have hpt : notchCenter + RobinDisproof.PolarHausdorff.polarPt (R_star δ θ) θ =
        RobinDisproof.PolarHausdorff.vec2 (d0 * Real.cos θ / Real.sin θ - d0) 0 := by
      rw [hR]; ext i; fin_cases i
      · change notchCenter 0 + (RobinDisproof.PolarHausdorff.polarPt (d0 / Real.sin θ) θ) 0 =
            (RobinDisproof.PolarHausdorff.vec2 (d0 * Real.cos θ / Real.sin θ - d0) 0) 0
        simp only [notchCenter, RobinDisproof.PolarHausdorff.polarPt,
          RobinDisproof.PolarHausdorff.vec2_zero]
        field_simp [hsin_pos.ne']; ring
      · change notchCenter 1 + (RobinDisproof.PolarHausdorff.polarPt (d0 / Real.sin θ) θ) 1 =
            (RobinDisproof.PolarHausdorff.vec2 (d0 * Real.cos θ / Real.sin θ - d0) 0) 1
        simp only [notchCenter, RobinDisproof.PolarHausdorff.polarPt,
          RobinDisproof.PolarHausdorff.vec2_one]
        field_simp [hsin_pos.ne']; ring
    rw [hpt]
    refine ⟨d0 * Real.cos θ / Real.sin θ - d0, ?_, rfl⟩
    have htan_lo : d0 / (d0 + ell - w0) ≤ Real.tan θ := by
      rw [← Real.tan_arctan (d0 / (d0 + ell - w0))]
      exact Real.strictMonoOn_tan.monotoneOn
        ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
        ⟨by linarith [hθ.1, hord.1, θ₁_gt, Real.pi_gt_three],
         by linarith [hθ.2, hord.2.2.1, Real.pi_gt_three]⟩ hθ.1
    have htan_hi : Real.tan θ ≤ d0 / (d0 + w0) := by
      rw [← Real.tan_arctan (d0 / (d0 + w0))]
      exact Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [hθ.1, hord.1, θ₁_gt, Real.pi_gt_three],
         by linarith [hθ.2, hord.2.2.1, Real.pi_gt_three]⟩
        ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩ hθ.2
    rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ (by linarith) hcos_pos] at htan_lo
    rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ hcos_pos (by linarith)] at htan_hi
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hsin_pos]; nlinarith only [htan_hi]
    · rw [sub_le_iff_le_add, div_le_iff₀ hsin_pos]; nlinarith only [htan_lo]
  · rintro ⟨x, hx, rfl⟩
    set θ := Real.arctan (d0 / (d0 + x))
    have hθ_mem : θ ∈ Icc (θ_hor_a w0) (θ_hor_b w0) :=
      ⟨Real.arctan_mono (div_le_div_of_nonneg_left (by linarith) (by linarith [hx.1]) (by linarith [hx.2])),
       Real.arctan_mono (div_le_div_of_nonneg_left (by linarith) (by linarith [hx.1]) (by linarith [hx.1]))⟩
    refine ⟨θ, hθ_mem, ?_⟩
    dsimp only
    have hR : R_star δ θ = d0 / Real.sin θ :=
      R_star_eq_hor hδ0 hδs (by linarith [hord.1, hθ_mem.1, hδ_def]) (by linarith [hord.2.2.1, hθ_mem.2, hδ_def])
    have hwin : θ ∈ Icc (1 / 2 : ℝ) (11 / 10 : ℝ) :=
      ⟨by linarith [hθ_mem.1, hord.1, θ₁_gt], by linarith [hθ_mem.2, hord.2.2.1, Real.pi_lt_four]⟩
    have hsin_pos : 0 < Real.sin θ := by linarith [(sin_cos_bounds_on_window hwin).1]
    have hcos_pos : 0 < Real.cos θ := by linarith [(sin_cos_bounds_on_window hwin).2]
    have htan : Real.sin θ / Real.cos θ = d0 / (d0 + x) := by
      rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
    rw [hR]; ext i; fin_cases i
    · change notchCenter 0 + (RobinDisproof.PolarHausdorff.polarPt (d0 / Real.sin θ) θ) 0 =
          (RobinDisproof.PolarHausdorff.vec2 x 0) 0
      simp only [notchCenter, RobinDisproof.PolarHausdorff.polarPt,
        RobinDisproof.PolarHausdorff.vec2_zero]
      have hmul : Real.sin θ * (d0 + x) = d0 * Real.cos θ := by
        rw [div_eq_div_iff hcos_pos.ne' (by linarith [hx.1])] at htan; linarith
      field_simp [hsin_pos.ne']; linarith
    · change notchCenter 1 + (RobinDisproof.PolarHausdorff.polarPt (d0 / Real.sin θ) θ) 1 =
          (RobinDisproof.PolarHausdorff.vec2 x 0) 1
      simp only [notchCenter, RobinDisproof.PolarHausdorff.polarPt,
        RobinDisproof.PolarHausdorff.vec2_one]
      field_simp [hsin_pos.ne']; ring

lemma frontier_ver_image {w0 : ℝ} (hw0 : 0 < w0) (hw_ub : w0 < 1 / 10000) :
    (fun θ => notchCenter + RobinDisproof.PolarHausdorff.polarPt (R_star (w0 / 100) θ) θ) ''
        Icc (θ_ver_a w0) (θ_ver_b w0) =
      (fun y => RobinDisproof.PolarHausdorff.vec2 0 y) '' Icc w0 (ell - w0) := by
  set δ := w0 / 100
  have hδ_def : δ = w0 / 100 := rfl
  have hδ0 : 0 < δ := by positivity
  have hδs : δ < 1 / 1000 := by linarith
  have hord := θ_notch_bounds hw0 hw_ub
  have hd_lo : 697 / 1000 < d0 := d0_bounds.1
  have hell : ell = 1 / 50 := rfl
  ext p
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    dsimp only
    have hR : R_star δ θ = d0 / Real.cos θ :=
      R_star_eq_ver hδ0 hδs (by linarith [hord.2.2.2.1, hθ.1, hδ_def]) (by linarith [hord.2.2.2.2.2.1, hθ.2, hδ_def])
    have hwin : θ ∈ Icc (1 / 2 : ℝ) (11 / 10 : ℝ) :=
      ⟨by linarith [hθ.1, hord.2.2.2.1, Real.pi_gt_three],
       by linarith [hθ.2, hord.2.2.2.2.2.1, θ₂_bounds.2]⟩
    have hcos_pos : 0 < Real.cos θ := by linarith [(sin_cos_bounds_on_window hwin).2]
    have hpt : notchCenter + RobinDisproof.PolarHausdorff.polarPt (R_star δ θ) θ =
        RobinDisproof.PolarHausdorff.vec2 0 (d0 * Real.sin θ / Real.cos θ - d0) := by
      rw [hR]; ext i; fin_cases i
      · change notchCenter 0 + (RobinDisproof.PolarHausdorff.polarPt (d0 / Real.cos θ) θ) 0 =
            (RobinDisproof.PolarHausdorff.vec2 0 (d0 * Real.sin θ / Real.cos θ - d0)) 0
        simp only [notchCenter, RobinDisproof.PolarHausdorff.polarPt,
          RobinDisproof.PolarHausdorff.vec2_zero]
        field_simp [hcos_pos.ne']; ring
      · change notchCenter 1 + (RobinDisproof.PolarHausdorff.polarPt (d0 / Real.cos θ) θ) 1 =
            (RobinDisproof.PolarHausdorff.vec2 0 (d0 * Real.sin θ / Real.cos θ - d0)) 1
        simp only [notchCenter, RobinDisproof.PolarHausdorff.polarPt,
          RobinDisproof.PolarHausdorff.vec2_one]
        field_simp [hcos_pos.ne']; ring
    rw [hpt]
    refine ⟨d0 * Real.sin θ / Real.cos θ - d0, ?_, rfl⟩
    set φ := Real.pi / 2 - θ
    have hφ_mem : φ ∈ Icc (θ_hor_a w0) (θ_hor_b w0) :=
      ⟨by dsimp only [φ, θ_ver_b] at hθ ⊢; linarith [hθ.2],
       by dsimp only [φ, θ_ver_a] at hθ ⊢; linarith [hθ.1]⟩
    have hsinφ : Real.sin φ = Real.cos θ := Real.sin_pi_div_two_sub θ
    have hcosφ : Real.cos φ = Real.sin θ := Real.cos_pi_div_two_sub θ
    have hwinφ : φ ∈ Icc (1 / 2 : ℝ) (11 / 10 : ℝ) :=
      ⟨by linarith [hφ_mem.1, hord.1, θ₁_gt], by linarith [hφ_mem.2, hord.2.2.1, Real.pi_lt_four]⟩
    have hcosφ_pos : 0 < Real.cos φ := by linarith [(sin_cos_bounds_on_window hwinφ).2]
    have htan_lo : d0 / (d0 + ell - w0) ≤ Real.tan φ := by
      rw [← Real.tan_arctan (d0 / (d0 + ell - w0))]
      exact Real.strictMonoOn_tan.monotoneOn
        ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
        ⟨by linarith [hφ_mem.1, hord.1, θ₁_gt, Real.pi_gt_three],
         by linarith [hφ_mem.2, hord.2.2.1, Real.pi_gt_three]⟩ hφ_mem.1
    have htan_hi : Real.tan φ ≤ d0 / (d0 + w0) := by
      rw [← Real.tan_arctan (d0 / (d0 + w0))]
      exact Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [hφ_mem.1, hord.1, θ₁_gt, Real.pi_gt_three],
         by linarith [hφ_mem.2, hord.2.2.1, Real.pi_gt_three]⟩
        ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩ hφ_mem.2
    rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ (by linarith) hcosφ_pos, hsinφ, hcosφ] at htan_lo
    rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ hcosφ_pos (by linarith), hsinφ, hcosφ] at htan_hi
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hcos_pos]; nlinarith only [htan_hi]
    · rw [sub_le_iff_le_add, div_le_iff₀ hcos_pos]; nlinarith only [htan_lo]
  · rintro ⟨y, hy, rfl⟩
    set φ := Real.arctan (d0 / (d0 + y))
    set θ := Real.pi / 2 - φ
    have hφ_mem : φ ∈ Icc (θ_hor_a w0) (θ_hor_b w0) :=
      ⟨Real.arctan_mono (div_le_div_of_nonneg_left (by linarith) (by linarith [hy.1]) (by linarith [hy.2])),
       Real.arctan_mono (div_le_div_of_nonneg_left (by linarith) (by linarith [hy.1]) (by linarith [hy.1]))⟩
    have hθ_mem : θ ∈ Icc (θ_ver_a w0) (θ_ver_b w0) :=
      ⟨by dsimp only [θ, θ_ver_a]; linarith [hφ_mem.2],
       by dsimp only [θ, θ_ver_b]; linarith [hφ_mem.1]⟩
    refine ⟨θ, hθ_mem, ?_⟩
    dsimp only
    have hR : R_star δ θ = d0 / Real.cos θ :=
      R_star_eq_ver hδ0 hδs (by linarith [hord.2.2.2.1, hθ_mem.1, hδ_def]) (by linarith [hord.2.2.2.2.2.1, hθ_mem.2, hδ_def])
    have hcos_eq : Real.cos θ = Real.sin φ := Real.cos_pi_div_two_sub φ
    have hsin_eq : Real.sin θ = Real.cos φ := Real.sin_pi_div_two_sub φ
    have hwinφ : φ ∈ Icc (1 / 2 : ℝ) (11 / 10 : ℝ) :=
      ⟨by linarith [hφ_mem.1, hord.1, θ₁_gt], by linarith [hφ_mem.2, hord.2.2.1, Real.pi_lt_four]⟩
    have hcos_pos : 0 < Real.cos θ := by rw [hcos_eq]; linarith [(sin_cos_bounds_on_window hwinφ).1]
    have hsin_pos : 0 < Real.sin θ := by rw [hsin_eq]; linarith [(sin_cos_bounds_on_window hwinφ).2]
    have htan : Real.sin φ / Real.cos φ = d0 / (d0 + y) := by
      rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
    rw [hR]; ext i; fin_cases i
    · change notchCenter 0 + (RobinDisproof.PolarHausdorff.polarPt (d0 / Real.cos θ) θ) 0 =
          (RobinDisproof.PolarHausdorff.vec2 0 y) 0
      simp only [notchCenter, RobinDisproof.PolarHausdorff.polarPt,
        RobinDisproof.PolarHausdorff.vec2_zero]
      field_simp [hcos_pos.ne']; ring
    · change notchCenter 1 + (RobinDisproof.PolarHausdorff.polarPt (d0 / Real.cos θ) θ) 1 =
          (RobinDisproof.PolarHausdorff.vec2 0 y) 1
      simp only [notchCenter, RobinDisproof.PolarHausdorff.polarPt,
        RobinDisproof.PolarHausdorff.vec2_one]
      have hmul : Real.cos θ * (d0 + y) = d0 * Real.sin θ := by
        rw [← hcos_eq, ← hsin_eq, div_eq_div_iff hsin_pos.ne' (by linarith [hy.1])] at htan; linarith
      field_simp [hcos_pos.ne']; linarith

lemma notchedDomain_smooth {δ : ℝ} (hδ0 : 0 < δ) (hδs : δ < 1 / 1000) :
    OMA.S_arxiv_2610_34320.SmoothDomain (RobinDisproof.SmoothDomainMod.polarDomain notchCenter (R_star δ)) := by
  have hcd := R_star_contDiff hδ0 hδs
  have hper := R_star_periodic δ
  have hpos : ∀ θ, 0 < R_star δ θ := fun θ => by linarith [(R_star_bounds hδ0 hδs θ).1]
  refine ⟨RobinDisproof.SmoothDomainMod.polarDomain_isOpen hcd hper hpos,
    ⟨notchCenter, Or.inl rfl⟩,
    RobinDisproof.SmoothDomainMod.polarDomain_isBounded hcd,
    RobinDisproof.SmoothDomainMod.polarDomain_simplyConnected hpos,
    RobinDisproof.SmoothDomainMod.polarDomain_smooth_boundary hcd hper hpos⟩

lemma hausdorffMeasure_singleton_zero (p : Plane) :
    (μH[1] : Measure Plane) ({p} : Set Plane) = 0 := by
  have heq : ({p} : Set Plane) = (fun t => RobinDisproof.PolarHausdorff.vec2 t (p 1)) '' Icc (p 0) (p 0) := by
    ext q; simp only [mem_singleton_iff, mem_image, mem_Icc]
    constructor
    · intro h; rw [h]; exact ⟨p 0, ⟨le_rfl, le_rfl⟩, RobinDisproof.PolarHausdorff.plane_eta p⟩
    · rintro ⟨x, hx, rfl⟩
      have hx0 : x = p 0 := le_antisymm hx.2 hx.1
      rw [hx0, RobinDisproof.PolarHausdorff.plane_eta]
  rw [heq, RobinDisproof.PolarHausdorff.hausdorffMeasure_horiz_segment le_rfl (p 1)]
  simp

lemma perimeter_notched_ge {w0 : ℝ} (hw0 : 0 < w0) (hw_ub : w0 < 1 / 10000) :
    2 * Real.pi * (1 + 1 / 600) ≤
      OMA.S_arxiv_2610_34320.perimeter (RobinDisproof.SmoothDomainMod.polarDomain notchCenter (R_star (w0 / 100))) := by
  set δ := w0 / 100
  have hδ0 : 0 < δ := by positivity
  have hδs : δ < 1 / 1000 := by dsimp only [δ]; linarith
  have hcd := R_star_contDiff hδ0 hδs
  have hper := R_star_periodic δ
  have hpos : ∀ θ, 0 < R_star δ θ := fun θ => by linarith [(R_star_bounds hδ0 hδs θ).1]
  have hfr : frontier (RobinDisproof.SmoothDomainMod.polarDomain notchCenter (R_star δ)) =
      (fun θ => notchCenter + RobinDisproof.PolarHausdorff.polarPt (R_star δ θ) θ) '' Icc (-Real.pi) Real.pi :=
    RobinDisproof.SmoothDomainMod.polarDomain_frontier (c := notchCenter) hcd hper hpos
  have hord := θ_notch_bounds hw0 hw_ub
  set γ : ℝ → Plane := fun θ => notchCenter + RobinDisproof.PolarHausdorff.polarPt (R_star δ θ) θ
  set S1 := (fun θ => notchCenter + RobinDisproof.PolarHausdorff.polarPt 1 θ) '' Icc (-Real.pi) θ₁
  set S2 := (fun θ => notchCenter + RobinDisproof.PolarHausdorff.polarPt 1 θ) '' Icc θ₂ Real.pi
  set S3 := (fun x => RobinDisproof.PolarHausdorff.vec2 x 0) '' Icc w0 (ell - w0)
  set S4 := (fun y => RobinDisproof.PolarHausdorff.vec2 0 y) '' Icc w0 (ell - w0)
  have hS1_sub : S1 ⊆ frontier (RobinDisproof.SmoothDomainMod.polarDomain notchCenter (R_star δ)) := by
    rw [hfr]; rintro _ ⟨θ, hθ, rfl⟩
    refine ⟨θ, ⟨hθ.1, hθ.2.trans (by linarith [θ₁_bounds.2, Real.pi_gt_three])⟩, ?_⟩
    dsimp only [γ]; rw [R_star_eq_one_outside hδ0 (Or.inl hθ)]
  have hS2_sub : S2 ⊆ frontier (RobinDisproof.SmoothDomainMod.polarDomain notchCenter (R_star δ)) := by
    rw [hfr]; rintro _ ⟨θ, hθ, rfl⟩
    refine ⟨θ, ⟨(by linarith [hθ.1, θ₂_bounds.1, Real.pi_gt_three] : -Real.pi ≤ θ), hθ.2⟩, ?_⟩
    dsimp only [γ]; rw [R_star_eq_one_outside hδ0 (Or.inr hθ)]
  have hS3_sub : S3 ⊆ frontier (RobinDisproof.SmoothDomainMod.polarDomain notchCenter (R_star δ)) := by
    rw [hfr]; dsimp only [S3]; rw [← frontier_hor_image hw0 hw_ub]
    exact image_mono fun θ hθ =>
      ⟨by linarith [hθ.1, hord.1, θ₁_gt, Real.pi_gt_three],
       by linarith [hθ.2, hord.2.2.1, Real.pi_gt_three]⟩
  have hS4_sub : S4 ⊆ frontier (RobinDisproof.SmoothDomainMod.polarDomain notchCenter (R_star δ)) := by
    rw [hfr]; dsimp only [S4]; rw [← frontier_ver_image hw0 hw_ub]
    exact image_mono fun θ hθ =>
      ⟨by linarith [hθ.1, hord.2.2.2.1, Real.pi_gt_three],
       by linarith [hθ.2, hord.2.2.2.2.2.1, θ₂_bounds.2, Real.pi_gt_three]⟩
  obtain ⟨M_R, hM1, hM⟩ := R_star_deriv_bound
  have hLip := polar_curve_lipschitz notchCenter hcd (by linarith)
    (fun θ => by
      have hb := R_star_bounds hδ0 hδs θ
      rw [abs_of_nonneg (by linarith [hb.1])]; exact hb.2)
    (fun θ => hM δ ⟨hδ0, hδs⟩ θ)
  have hfr_fin : (μH[1] : Measure Plane)
      (frontier (RobinDisproof.SmoothDomainMod.polarDomain notchCenter (R_star δ))) ≠ ⊤ := by
    rw [hfr]
    have hle := RobinDisproof.PolarHausdorff.hausdorffMeasure_restrict_image_le
      (hLip.lipschitzOnWith (s := Icc (-Real.pi) Real.pi)) hLip.continuous.measurable
    set K : ℝ≥0 := ⟨M_R + 1, by linarith⟩
    have h1 : (μH[1] : Measure Plane) (γ '' Icc (-Real.pi) Real.pi) ≤
        (K : ℝ≥0∞) * volume (Icc (-Real.pi) Real.pi) := by
      have h2 := hle (γ '' Icc (-Real.pi) Real.pi)
      rw [Measure.restrict_apply_self, Measure.smul_apply, smul_eq_mul] at h2
      have h3 : Measure.map γ (volume.restrict (Icc (-Real.pi) Real.pi)) (γ '' Icc (-Real.pi) Real.pi) ≤
          volume (Icc (-Real.pi) Real.pi) := by
        rw [Measure.map_apply hLip.continuous.measurable (isCompact_Icc.image hLip.continuous).measurableSet,
            Measure.restrict_apply (hLip.continuous.measurable (isCompact_Icc.image hLip.continuous).measurableSet)]
        exact measure_mono inter_subset_right
      exact h2.trans (mul_le_mul' le_rfl h3)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp)) h1
  have hd_lo : 697 / 1000 < d0 := d0_bounds.1
  have hell : ell = 1 / 50 := rfl
  have hnorm_S3 : ∀ p ∈ S3, ‖p - notchCenter‖ < 1 := by
    rintro _ ⟨x, hx, rfl⟩
    have hsq : ‖RobinDisproof.PolarHausdorff.vec2 x 0 - notchCenter‖ ^ 2 < 1 ^ 2 := by
      have heq : RobinDisproof.PolarHausdorff.vec2 x 0 - notchCenter =
          RobinDisproof.PolarHausdorff.vec2 (x + d0) d0 := by
        ext i; fin_cases i
        · change (RobinDisproof.PolarHausdorff.vec2 x 0) 0 - notchCenter 0 =
              (RobinDisproof.PolarHausdorff.vec2 (x + d0) d0) 0
          simp only [notchCenter, RobinDisproof.PolarHausdorff.vec2_zero]; ring
        · change (RobinDisproof.PolarHausdorff.vec2 x 0) 1 - notchCenter 1 =
              (RobinDisproof.PolarHausdorff.vec2 (x + d0) d0) 1
          simp only [notchCenter, RobinDisproof.PolarHausdorff.vec2_one]; ring
      rw [heq, RobinDisproof.PolarHausdorff.norm_vec2_sq]
      nlinarith only [d0_sq_eq, hx.1, hx.2, hd_lo, hell, hw0]
    nlinarith only [hsq, norm_nonneg (RobinDisproof.PolarHausdorff.vec2 x 0 - notchCenter)]
  have hnorm_S4 : ∀ p ∈ S4, ‖p - notchCenter‖ < 1 := by
    rintro _ ⟨y, hy, rfl⟩
    have hsq : ‖RobinDisproof.PolarHausdorff.vec2 0 y - notchCenter‖ ^ 2 < 1 ^ 2 := by
      have heq : RobinDisproof.PolarHausdorff.vec2 0 y - notchCenter =
          RobinDisproof.PolarHausdorff.vec2 d0 (y + d0) := by
        ext i; fin_cases i
        · change (RobinDisproof.PolarHausdorff.vec2 0 y) 0 - notchCenter 0 =
              (RobinDisproof.PolarHausdorff.vec2 d0 (y + d0)) 0
          simp only [notchCenter, RobinDisproof.PolarHausdorff.vec2_zero]; ring
        · change (RobinDisproof.PolarHausdorff.vec2 0 y) 1 - notchCenter 1 =
              (RobinDisproof.PolarHausdorff.vec2 d0 (y + d0)) 1
          simp only [notchCenter, RobinDisproof.PolarHausdorff.vec2_one]; ring
      rw [heq, RobinDisproof.PolarHausdorff.norm_vec2_sq]
      nlinarith only [d0_sq_eq, hy.1, hy.2, hd_lo, hell, hw0]
    nlinarith only [hsq, norm_nonneg (RobinDisproof.PolarHausdorff.vec2 0 y - notchCenter)]
  have hnorm_S12 : ∀ p ∈ S1 ∪ S2, ‖p - notchCenter‖ = 1 := by
    rintro p (⟨θ, _, rfl⟩ | ⟨θ, _, rfl⟩) <;>
      simp [RobinDisproof.PolarHausdorff.norm_polarPt_of_nonneg]
  have hdisj_12_34 : Disjoint (S1 ∪ S2) (S3 ∪ S4) := by
    rw [Set.disjoint_left]
    intro p hp12 hp34
    have h1 := hnorm_S12 p hp12
    rcases hp34 with hp3 | hp4
    · exact absurd h1 (hnorm_S3 p hp3).ne
    · exact absurd h1 (hnorm_S4 p hp4).ne
  have hdisj_3_4 : Disjoint S3 S4 := by
    rw [Set.disjoint_left]
    rintro p ⟨x, hx, rfl⟩ ⟨y, _, hxy⟩
    have h0 : x = 0 := by
      have := congrArg (fun q : Plane => q 0) hxy
      simpa [RobinDisproof.PolarHausdorff.vec2_zero] using this.symm
    linarith [hx.1]
  have hcont_c1 : Continuous (fun θ => notchCenter + RobinDisproof.PolarHausdorff.polarPt 1 θ) :=
    continuous_const.add (RobinDisproof.PolarHausdorff.continuous_vec2.comp
      ((continuous_const.mul Real.continuous_cos).prodMk (continuous_const.mul Real.continuous_sin)))
  have hS1_meas : MeasurableSet S1 := (isCompact_Icc.image hcont_c1).measurableSet
  have hS2_meas : MeasurableSet S2 := (isCompact_Icc.image hcont_c1).measurableSet
  have hS3_meas : MeasurableSet S3 :=
    (isCompact_Icc.image (RobinDisproof.PolarHausdorff.isometry_horiz 0).continuous).measurableSet
  have hS4_meas : MeasurableSet S4 :=
    (isCompact_Icc.image (RobinDisproof.PolarHausdorff.isometry_vert 0).continuous).measurableSet
  have hS1_inter_S2 : (μH[1] : Measure Plane) (S1 ∩ S2) = 0 := by
    have hsub : S1 ∩ S2 ⊆ {notchCenter + RobinDisproof.PolarHausdorff.polarPt 1 Real.pi} := by
      rintro p ⟨⟨t1, ht1, rfl⟩, ⟨t2, ht2, heq⟩⟩
      simp only [mem_singleton_iff]
      have heq' : RobinDisproof.PolarHausdorff.polarPt 1 t2 =
          RobinDisproof.PolarHausdorff.polarPt 1 t1 := add_left_cancel heq
      have hcos : Real.cos t2 = Real.cos t1 := by
        have := congrArg (fun q : Plane => q 0) heq'
        simpa [RobinDisproof.PolarHausdorff.polarPt, RobinDisproof.PolarHausdorff.vec2_zero] using this
      have hsin : Real.sin t2 = Real.sin t1 := by
        have := congrArg (fun q : Plane => q 1) heq'
        simpa [RobinDisproof.PolarHausdorff.polarPt, RobinDisproof.PolarHausdorff.vec2_one] using this
      have ht1_neg : t1 = -Real.pi := by
        have hdif : Real.cos (t2 - t1) = 1 := by
          rw [Real.cos_sub, hcos, hsin]; linear_combination Real.cos_sq_add_sin_sq t1
        have hrange : 0 < t2 - t1 ∧ t2 - t1 ≤ 2 * Real.pi :=
          ⟨by linarith [ht1.2, ht2.1, θ_gap_bounds.1], by linarith [ht1.1, ht2.2]⟩
        by_contra hne
        have hlt2pi : t2 - t1 < 2 * Real.pi := by
          have : -Real.pi < t1 := lt_of_le_of_ne ht1.1 (Ne.symm hne)
          linarith [ht2.2]
        have hlt1 : Real.cos (t2 - t1) < 1 := by
          rcases le_or_gt (t2 - t1) Real.pi with hle | hgt
          · rw [← Real.cos_zero]
            exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hrange.1.le, hle⟩ hrange.1
          · have h2 : Real.cos (2 * Real.pi - (t2 - t1)) = Real.cos (t2 - t1) :=
              Real.cos_two_pi_sub _
            rw [← h2, ← Real.cos_zero]
            exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
              ⟨by linarith, by linarith⟩ (by linarith : 0 < 2 * Real.pi - (t2 - t1))
        linarith
      rw [ht1_neg]
      ext i; fin_cases i
      · change notchCenter 0 + (RobinDisproof.PolarHausdorff.polarPt 1 (-Real.pi)) 0 =
          notchCenter 0 + (RobinDisproof.PolarHausdorff.polarPt 1 Real.pi) 0
        simp [RobinDisproof.PolarHausdorff.polarPt, RobinDisproof.PolarHausdorff.vec2_zero]
      · change notchCenter 1 + (RobinDisproof.PolarHausdorff.polarPt 1 (-Real.pi)) 1 =
          notchCenter 1 + (RobinDisproof.PolarHausdorff.polarPt 1 Real.pi) 1
        simp [RobinDisproof.PolarHausdorff.polarPt, RobinDisproof.PolarHausdorff.vec2_one]
    exact measure_mono_null hsub (hausdorffMeasure_singleton_zero _)
  have hm_S1 : (μH[1] : Measure Plane) S1 = ENNReal.ofReal (θ₁ - (-Real.pi)) := by
    have := RobinDisproof.PolarHausdorff.hausdorffMeasure_circle_arc_eq notchCenter
      (R := 1) (a := -Real.pi) (b := θ₁) zero_lt_one
      (by linarith [θ₁_gt, Real.pi_gt_three])
      (by linarith [θ₁_bounds.2, Real.pi_gt_three])
    simpa [S1, one_mul] using this
  have hm_S2 : (μH[1] : Measure Plane) S2 = ENNReal.ofReal (Real.pi - θ₂) := by
    have := RobinDisproof.PolarHausdorff.hausdorffMeasure_circle_arc_eq notchCenter
      (R := 1) (a := θ₂) (b := Real.pi) zero_lt_one
      (by linarith [θ₂_bounds.2, Real.pi_gt_three])
      (by linarith [θ₂_bounds.1, Real.pi_gt_three])
    simpa [S2, one_mul] using this
  have hm_S3 : (μH[1] : Measure Plane) S3 = ENNReal.ofReal (ell - 2 * w0) := by
    have := RobinDisproof.PolarHausdorff.hausdorffMeasure_horiz_segment (a := w0) (b := ell - w0)
      (by linarith) 0
    convert this using 2; ring
  have hm_S4 : (μH[1] : Measure Plane) S4 = ENNReal.ofReal (ell - 2 * w0) := by
    have := RobinDisproof.PolarHausdorff.hausdorffMeasure_vert_segment (a := w0) (b := ell - w0)
      (by linarith) 0
    convert this using 2; ring
  have hm_12 : (μH[1] : Measure Plane) (S1 ∪ S2) = ENNReal.ofReal (2 * Real.pi - (θ₂ - θ₁)) := by
    have hadd := measure_union_add_inter (μ := (μH[1] : Measure Plane)) S1 hS2_meas
    rw [hS1_inter_S2, add_zero, hm_S1, hm_S2, ← ENNReal.ofReal_add
      (by linarith [θ₁_gt, Real.pi_gt_three])
      (by linarith [θ₂_bounds.2, Real.pi_gt_three])] at hadd
    rw [hadd]; congr 1; ring
  have hm_all : ENNReal.ofReal ((2 * Real.pi - (θ₂ - θ₁)) + 2 * (ell - 2 * w0)) ≤
      (μH[1] : Measure Plane)
        (frontier (RobinDisproof.SmoothDomainMod.polarDomain notchCenter (R_star δ))) := by
    have hsub : (S1 ∪ S2) ∪ (S3 ∪ S4) ⊆
        frontier (RobinDisproof.SmoothDomainMod.polarDomain notchCenter (R_star δ)) :=
      union_subset (union_subset hS1_sub hS2_sub) (union_subset hS3_sub hS4_sub)
    calc ENNReal.ofReal ((2 * Real.pi - (θ₂ - θ₁)) + 2 * (ell - 2 * w0))
        = (μH[1] : Measure Plane) (S1 ∪ S2) + ((μH[1] : Measure Plane) S3 + (μH[1] : Measure Plane) S4) := by
          rw [hm_12, hm_S3, hm_S4, ← ENNReal.ofReal_add (by linarith) (by linarith),
              ← ENNReal.ofReal_add (by linarith [θ_gap_bounds.2, Real.pi_gt_three])
                (by linarith)]
          congr 1; ring
      _ = (μH[1] : Measure Plane) ((S1 ∪ S2) ∪ (S3 ∪ S4)) := by
          rw [measure_union hdisj_12_34 (hS3_meas.union hS4_meas), measure_union hdisj_3_4 hS4_meas]
      _ ≤ (μH[1] : Measure Plane)
            (frontier (RobinDisproof.SmoothDomainMod.polarDomain notchCenter (R_star δ))) :=
          measure_mono hsub
  dsimp only [OMA.S_arxiv_2610_34320.perimeter]
  have hreal : (2 * Real.pi - (θ₂ - θ₁)) + 2 * (ell - 2 * w0) ≤
      ((μH[1] : Measure Plane)
        (frontier (RobinDisproof.SmoothDomainMod.polarDomain notchCenter (R_star δ)))).toReal := by
    have h1 := ENNReal.toReal_mono hfr_fin hm_all
    rwa [ENNReal.toReal_ofReal (by linarith [θ_gap_bounds.2, Real.pi_gt_three])] at h1
  have hgap := θ_gap_bounds.2
  have hpi_ub : Real.pi < 3.15 := Real.pi_lt_d2
  linarith

/-! ### Part 3: Four Pairwise Disjoint Measurable Subsets of `exterior Ω_star` -/

def sectorExt : Set Plane :=
  {p : Plane | 1 < ‖p - notchCenter‖ ∧
    (RobinDisproof.SmoothDomainMod.planeArg (p - notchCenter) < θ₁ ∨
     θ₂ < RobinDisproof.SmoothDomainMod.planeArg (p - notchCenter))}

def stripHor (w0 : ℝ) : Set Plane :=
  {p : Plane | p 0 ∈ Ioo w0 (ell - w0) ∧ p 1 ∈ Ioo 0 w0}

def stripVer (w0 : ℝ) : Set Plane :=
  {p : Plane | p 0 ∈ Ioo 0 w0 ∧ p 1 ∈ Ioo w0 (ell - w0)}

def squareIn (w0 : ℝ) : Set Plane :=
  {p : Plane | p 0 ∈ Ioo w0 (ell - w0) ∧ p 1 ∈ Ioo w0 (ell - w0)}

lemma planeArg_eq_arctan_of_pos {v : Plane} (hx : 0 < v 0) :
    RobinDisproof.SmoothDomainMod.planeArg v = Real.arctan (v 1 / v 0) := by
  set θ := Real.arctan (v 1 / v 0)
  set r := ‖v‖
  have hrpos : 0 < r := by
    have hsq : 0 < ‖v‖ ^ 2 := by
      rw [RobinDisproof.PolarHausdorff.norm_plane_sq]; nlinarith only [hx, sq_nonneg (v 1)]
    nlinarith only [hsq, norm_nonneg v]
  have hv_eq : v = RobinDisproof.SmoothDomainMod.polarPt r θ := by
    have hcos : Real.cos θ = 1 / Real.sqrt (1 + (v 1 / v 0) ^ 2) := Real.cos_arctan (v 1 / v 0)
    have hsin : Real.sin θ = (v 1 / v 0) / Real.sqrt (1 + (v 1 / v 0) ^ 2) := Real.sin_arctan (v 1 / v 0)
    have hsqrt_eq : r = v 0 * Real.sqrt (1 + (v 1 / v 0) ^ 2) := by
      have hsq : r ^ 2 = (v 0 * Real.sqrt (1 + (v 1 / v 0) ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), RobinDisproof.PolarHausdorff.norm_plane_sq]
        field_simp [hx.ne']
      have hrhs_nn : 0 ≤ v 0 * Real.sqrt (1 + (v 1 / v 0) ^ 2) := mul_nonneg hx.le (Real.sqrt_nonneg _)
      nlinarith only [hsq, hrpos, hrhs_nn]
    have hsq_pos : 0 < Real.sqrt (1 + (v 1 / v 0) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    ext i; fin_cases i
    · change v 0 = r * Real.cos θ
      rw [hsqrt_eq, hcos]; field_simp [hsq_pos.ne']
    · change v 1 = r * Real.sin θ
      rw [hsqrt_eq, hsin]; field_simp [hx.ne', hsq_pos.ne']
  obtain ⟨k, hk⟩ := RobinDisproof.SmoothDomainMod.planeArg_polarPt hrpos θ
  rw [← hv_eq] at hk
  have harg_lo : -Real.pi < RobinDisproof.SmoothDomainMod.planeArg v := Complex.neg_pi_lt_arg _
  have harg_hi : RobinDisproof.SmoothDomainMod.planeArg v ≤ Real.pi := Complex.arg_le_pi _
  have hθ_lo : -(Real.pi / 2) < θ := Real.neg_pi_div_two_lt_arctan _
  have hθ_hi : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith only [hk, harg_lo, hθ_hi, hk_le, Real.pi_pos]
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
      nlinarith only [hk, harg_hi, hθ_lo, hk_ge, Real.pi_pos]
  rw [hk, hk0]; simp

lemma planeArg_mem_Ioo_of_box {p : Plane} (hx0 : 0 < p 0) (hx1 : p 0 < ell)
    (hy0 : 0 < p 1) (hy1 : p 1 < ell) :
    RobinDisproof.SmoothDomainMod.planeArg (p - notchCenter) ∈ Ioo θ₁ θ₂ ∧
      RobinDisproof.SmoothDomainMod.planeArg (p - notchCenter) =
        Real.arctan ((p 1 + d0) / (p 0 + d0)) := by
  have hd_lo : 697 / 1000 < d0 := d0_bounds.1
  have hell : ell = 1 / 50 := rfl
  have hdx : (p - notchCenter) 0 = p 0 + d0 := by
    change p 0 - notchCenter 0 = _; simp only [notchCenter, RobinDisproof.PolarHausdorff.vec2_zero]; ring
  have hdy : (p - notchCenter) 1 = p 1 + d0 := by
    change p 1 - notchCenter 1 = _; simp only [notchCenter, RobinDisproof.PolarHausdorff.vec2_one]; ring
  have harg : RobinDisproof.SmoothDomainMod.planeArg (p - notchCenter) =
      Real.arctan ((p 1 + d0) / (p 0 + d0)) := by
    rw [planeArg_eq_arctan_of_pos (by rw [hdx]; linarith), hdx, hdy]
  refine ⟨?_, harg⟩
  rw [harg]
  have hlo : d0 / (d0 + ell) < (p 1 + d0) / (p 0 + d0) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith only [hx1, hy0, hd_lo, hell]
  have hhi : (p 1 + d0) / (p 0 + d0) < (d0 + ell) / d0 := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith only [hx0, hy1, hd_lo, hell]
  have hθ2_eq : θ₂ = Real.arctan ((d0 + ell) / d0) := by
    have h := Real.arctan_inv_of_pos (div_pos (by linarith : 0 < d0) (by linarith : 0 < d0 + ell))
    rw [inv_div] at h
    rw [show θ₂ = Real.pi / 2 - θ₁ from rfl, θ₁_eq_arctan]
    linarith
  rw [θ₁_eq_arctan, hθ2_eq]
  exact ⟨Real.arctan_strictMono hlo, Real.arctan_strictMono hhi⟩

lemma sectorExt_subset_ext {δ : ℝ} (hδ0 : 0 < δ) (hδs : δ < 1 / 1000) :
    sectorExt ⊆ OMA.S_arxiv_2610_34320.exterior (RobinDisproof.SmoothDomainMod.polarDomain notchCenter (R_star δ)) := by
  have hcd := R_star_contDiff hδ0 hδs
  have hper := R_star_periodic δ
  have hpos : ∀ θ, 0 < R_star δ θ := fun θ => by linarith [(R_star_bounds hδ0 hδs θ).1]
  have hcl := RobinDisproof.SmoothDomainMod.polarDomain_closure (c := notchCenter) hcd hper hpos
  intro p hp
  rw [OMA.S_arxiv_2610_34320.exterior, mem_compl_iff, hcl, mem_ofPred_eq]
  push Not
  have hle1 := (R_star_bounds hδ0 hδs (RobinDisproof.SmoothDomainMod.planeArg (p - notchCenter))).2
  refine ⟨?_, hle1.trans_lt hp.1⟩
  intro heq
  have hp1 : 1 < ‖p - notchCenter‖ := hp.1
  rw [heq, sub_self, norm_zero] at hp1
  linarith

lemma notchBox_pt_mem_ext {w0 : ℝ} (hw0 : 0 < w0) (hw_ub : w0 < 1 / 10000)
    {p : Plane} (hx0 : 0 < p 0) (hx1 : p 0 < ell - w0) (hy0 : 0 < p 1) (hy1 : p 1 < ell - w0)
    (hmax : w0 < p 0 ∨ w0 < p 1) :
    p ∈ OMA.S_arxiv_2610_34320.exterior (RobinDisproof.SmoothDomainMod.polarDomain notchCenter (R_star (w0 / 100))) := by
  set δ := w0 / 100
  have hδ_def : δ = w0 / 100 := rfl
  have hδ0 : 0 < δ := by positivity
  have hδs : δ < 1 / 1000 := by linarith
  have hcd := R_star_contDiff hδ0 hδs
  have hper := R_star_periodic δ
  have hpos : ∀ θ, 0 < R_star δ θ := fun θ => by linarith [(R_star_bounds hδ0 hδs θ).1]
  have hcl := RobinDisproof.SmoothDomainMod.polarDomain_closure (c := notchCenter) hcd hper hpos
  rw [OMA.S_arxiv_2610_34320.exterior, mem_compl_iff, hcl, mem_ofPred_eq]
  push Not
  have hd_lo : 697 / 1000 < d0 := d0_bounds.1
  have hd_hi : d0 < 698 / 1000 := d0_bounds.2
  have hell : ell = 1 / 50 := rfl
  have hord := θ_notch_bounds hw0 hw_ub
  set v := p - notchCenter
  set r := ‖v‖
  set θ := RobinDisproof.SmoothDomainMod.planeArg v
  have hv0 : v 0 = p 0 + d0 := by
    change p 0 - notchCenter 0 = _; simp only [notchCenter, RobinDisproof.PolarHausdorff.vec2_zero]; ring
  have hv1 : v 1 = p 1 + d0 := by
    change p 1 - notchCenter 1 = _; simp only [notchCenter, RobinDisproof.PolarHausdorff.vec2_one]; ring
  have hne_c : p ≠ notchCenter := by
    intro h; have := congrArg (fun q : Plane => q 0) h
    simp only [notchCenter, RobinDisproof.PolarHausdorff.vec2_zero] at this; linarith
  refine ⟨hne_c, ?_⟩
  have hbox := planeArg_mem_Ioo_of_box hx0 (by linarith) hy0 (by linarith)
  have hθ_eq : θ = Real.arctan ((p 1 + d0) / (p 0 + d0)) := hbox.2
  have hrcos : r * Real.cos θ = p 0 + d0 := by
    have := congrArg (fun q : Plane => q 0) (RobinDisproof.SmoothDomainMod.polarPt_planeArg v)
    change r * Real.cos θ = v 0 at this; linarith
  have hrsin : r * Real.sin θ = p 1 + d0 := by
    have := congrArg (fun q : Plane => q 1) (RobinDisproof.SmoothDomainMod.polarPt_planeArg v)
    change r * Real.sin θ = v 1 at this; linarith
  have hθ_lo : θ₁ + δ < θ := by
    have hlt : d0 / (d0 + ell - w0) < (p 1 + d0) / (p 0 + d0) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith only [hx1, hy0, hd_lo, hell, hw0, hw_ub]
    have hlt2 : θ_hor_a w0 < θ := by rw [hθ_eq]; exact Real.arctan_strictMono hlt
    linarith [hord.1, hδ_def]
  have hθ_hi : θ < θ₂ - δ := by
    have hlt : (p 1 + d0) / (p 0 + d0) < (d0 + ell - w0) / d0 := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith only [hx0, hy1, hd_lo, hell, hw0, hw_ub]
    have hvb : θ_ver_b w0 = Real.arctan ((d0 + ell - w0) / d0) := by
      have h := Real.arctan_inv_of_pos (div_pos (by linarith : 0 < d0) (by linarith : 0 < d0 + ell - w0))
      rw [inv_div] at h; dsimp only [θ_ver_b, θ_hor_a]; linarith
    have hlt2 : θ < θ_ver_b w0 := by rw [hθ_eq, hvb]; exact Real.arctan_strictMono hlt
    linarith [hord.2.2.2.2.2.1, hδ_def]
  have hwin : θ ∈ Icc (1 / 2 : ℝ) (11 / 10 : ℝ) :=
    ⟨by linarith [hθ_lo, θ₁_gt], by linarith [hθ_hi, θ₂_bounds.2]⟩
  have hsin_pos : 0 < Real.sin θ := by linarith [(sin_cos_bounds_on_window hwin).1]
  have hcos_pos : 0 < Real.cos θ := by linarith [(sin_cos_bounds_on_window hwin).2]
  by_cases hθ_l : θ ≤ Real.pi / 4 - δ
  · rw [R_star_eq_hor hδ0 hδs hθ_lo.le hθ_l, div_lt_iff₀ hsin_pos]
    linarith [hrsin]
  · by_cases hθ_r : Real.pi / 4 + δ ≤ θ
    · rw [R_star_eq_ver hδ0 hδs hθ_r hθ_hi.le, div_lt_iff₀ hcos_pos]
      linarith [hrcos]
    · push Not at hθ_l hθ_r
      have hboth : w0 / 2 < p 0 ∧ w0 / 2 < p 1 := by
        rcases hmax with hx_big | hy_big
        · refine ⟨by linarith, ?_⟩
          by_contra hyle
          push Not at hyle
          have htan_le : (p 1 + d0) / (p 0 + d0) ≤ (d0 + w0 / 2) / (d0 + w0) := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]
            nlinarith only [hx_big, hyle, hd_lo, hw0]
          have hsub := arctan_sub_bounds (x := (d0 + w0 / 2) / (d0 + w0)) (y := 1)
            (div_nonneg (by linarith) (by linarith)) ((div_le_one (by linarith)).mpr (by linarith)) le_rfl
          rw [Real.arctan_one] at hsub
          have hdiff : 1 - (d0 + w0 / 2) / (d0 + w0) = (w0 / 2) / (d0 + w0) := by
            field_simp [(by linarith : d0 + w0 ≠ 0)]; ring
          have hdiff_ge : w0 / 2 ≤ (w0 / 2) / (d0 + w0) := by
            rw [le_div_iff₀ (by linarith)]; nlinarith only [hd_hi, hw0, hw_ub]
          have hθ_le : θ ≤ Real.arctan ((d0 + w0 / 2) / (d0 + w0)) := by
            rw [hθ_eq]; exact Real.arctan_mono htan_le
          linarith [hsub.1, hδ_def]
        · refine ⟨?_, by linarith⟩
          by_contra hxle
          push Not at hxle
          have htan_ge : (d0 + w0) / (d0 + w0 / 2) ≤ (p 1 + d0) / (p 0 + d0) := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]
            nlinarith only [hy_big, hxle, hd_lo, hw0]
          have hsub := arctan_sub_bounds (x := (d0 + w0 / 2) / (d0 + w0)) (y := 1)
            (div_nonneg (by linarith) (by linarith)) ((div_le_one (by linarith)).mpr (by linarith)) le_rfl
          rw [Real.arctan_one] at hsub
          have hinv := Real.arctan_inv_of_pos (div_pos (by linarith : 0 < d0 + w0 / 2) (by linarith : 0 < d0 + w0))
          rw [inv_div] at hinv
          have hdiff : 1 - (d0 + w0 / 2) / (d0 + w0) = (w0 / 2) / (d0 + w0) := by
            field_simp [(by linarith : d0 + w0 ≠ 0)]; ring
          have hdiff_ge : w0 / 2 ≤ (w0 / 2) / (d0 + w0) := by
            rw [le_div_iff₀ (by linarith)]; nlinarith only [hd_hi, hw0, hw_ub]
          have hθ_ge : Real.arctan ((d0 + w0) / (d0 + w0 / 2)) ≤ θ := by
            rw [hθ_eq]; exact Real.arctan_mono htan_ge
          linarith [hsub.1, hinv, hδ_def]
      have hR_eq : R_star δ θ = R_cor δ θ := by
        rw [R_star_eq_base
          (by linarith [hθ_lo, θ₁_gt, Real.pi_gt_three])
          (by linarith [hθ_hi, θ₂_bounds.2, Real.pi_gt_three])]
        dsimp only [R_base]
        rw [if_pos ⟨by linarith [hθ_lo, θ₁_gt], by linarith [hθ_hi, θ₂_bounds.2]⟩,
            ψ_out_eq_one hδ0 hθ_lo.le hθ_hi.le]
        ring
      rw [hR_eq]
      dsimp only [R_cor]
      set a := d0 / Real.sin θ
      set b := d0 / Real.cos θ
      set hh := (a - b) / 2
      have hsqrt_le : Real.sqrt (hh ^ 2 + δ ^ 2) ≤ |hh| + δ := by
        have hsq : hh ^ 2 + δ ^ 2 ≤ (|hh| + δ) ^ 2 := by
          rw [add_sq, sq_abs]; nlinarith only [abs_nonneg hh, hδ0]
        calc Real.sqrt (hh ^ 2 + δ ^ 2) ≤ Real.sqrt ((|hh| + δ) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = |hh| + δ := Real.sqrt_sq (by positivity)
      have hbp_le : smoothBump ((θ - Real.pi / 4) / δ) ≤ 1 := smoothBump_le_one _
      have hbp_nn : 0 ≤ smoothBump ((θ - Real.pi / 4) / δ) := smoothBump_nonneg _
      have hcor_le : (a + b) / 2 + (1 - smoothBump ((θ - Real.pi / 4) / δ)) * |hh| +
          smoothBump ((θ - Real.pi / 4) / δ) * Real.sqrt (hh ^ 2 + δ ^ 2) ≤
          max a b + δ := by
        have hmax_eq : (a + b) / 2 + |hh| = max a b := by
          dsimp only [hh]; rw [max_def]; split_ifs with h
          · rw [abs_of_nonpos (by linarith)]; ring
          · rw [abs_of_nonneg (by linarith)]; ring
        have h1 := mul_le_mul_of_nonneg_left hsqrt_le hbp_nn
        nlinarith only [h1, hbp_le, hmax_eq, hδ0]
      have ha_lt : a + δ < r := by
        dsimp only [a]; rw [div_add' _ _ _ hsin_pos.ne', div_lt_iff₀ hsin_pos]
        have hsin1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
        nlinarith only [hrsin, hboth.2, hsin1, hδ0, hδ_def]
      have hb_lt : b + δ < r := by
        dsimp only [b]; rw [div_add' _ _ _ hcos_pos.ne', div_lt_iff₀ hcos_pos]
        have hcos1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
        nlinarith only [hrcos, hboth.1, hcos1, hδ0, hδ_def]
      have hmax_lt : max a b + δ < r := by
        rcases max_choice a b with h | h <;> rw [h] <;> assumption
      exact hcor_le.trans_lt hmax_lt

lemma exterior_notched_regions {w0 : ℝ} (hw0 : 0 < w0) (hw_ub : w0 < 1 / 10000) :
    let ext := OMA.S_arxiv_2610_34320.exterior (RobinDisproof.SmoothDomainMod.polarDomain notchCenter (R_star (w0 / 100)))
    (sectorExt ⊆ ext ∧ stripHor w0 ⊆ ext ∧ stripVer w0 ⊆ ext ∧ squareIn w0 ⊆ ext) ∧
    (Disjoint sectorExt (stripHor w0 ∪ stripVer w0 ∪ squareIn w0) ∧
     Disjoint (stripHor w0) (stripVer w0) ∧
     Disjoint (stripHor w0) (squareIn w0) ∧
     Disjoint (stripVer w0) (squareIn w0)) := by
  intro ext
  have hδ0 : 0 < w0 / 100 := by positivity
  have hδs : w0 / 100 < 1 / 1000 := by linarith
  have hell : ell = 1 / 50 := rfl
  refine ⟨⟨sectorExt_subset_ext hδ0 hδs, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact notchBox_pt_mem_ext hw0 hw_ub (hw0.trans hp.1.1) hp.1.2 hp.2.1 (by linarith [hp.2.2]) (Or.inl hp.1.1)
  · intro p hp
    exact notchBox_pt_mem_ext hw0 hw_ub hp.1.1 (by linarith [hp.1.2]) (hw0.trans hp.2.1) hp.2.2 (Or.inr hp.2.1)
  · intro p hp
    exact notchBox_pt_mem_ext hw0 hw_ub (hw0.trans hp.1.1) hp.1.2 (hw0.trans hp.2.1) hp.2.2 (Or.inl hp.1.1)
  · rw [Set.disjoint_left]
    intro p hpE hpB
    have hbox : 0 < p 0 ∧ p 0 < ell ∧ 0 < p 1 ∧ p 1 < ell := by
      rcases hpB with (hp | hp) | hp
      · exact ⟨hw0.trans hp.1.1, by linarith [hp.1.2], hp.2.1, by linarith [hp.2.2]⟩
      · exact ⟨hp.1.1, by linarith [hp.1.2], hw0.trans hp.2.1, by linarith [hp.2.2]⟩
      · exact ⟨hw0.trans hp.1.1, by linarith [hp.1.2], hw0.trans hp.2.1, by linarith [hp.2.2]⟩
    have harg := (planeArg_mem_Ioo_of_box hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2).1
    rcases hpE.2 with hlt | hgt
    · linarith [harg.1]
    · linarith [harg.2]
  · rw [Set.disjoint_left]; intro p h1 h2; linarith [h1.1.1, h2.1.2]
  · rw [Set.disjoint_left]; intro p h1 h2; linarith [h1.2.2, h2.2.1]
  · rw [Set.disjoint_left]; intro p h1 h2; linarith [h1.1.2, h2.1.1]

end RobinDisproof.NotchGeom
end

section
open MeasureTheory Set Filter Topology Real
open scoped ContDiff ENNReal NNReal

namespace RobinDisproof.NotchEnergy

open RobinDisproof.NotchedRadius
open RobinDisproof.NotchGeom

abbrev Plane := OMA.S_arxiv_2610_34320.Plane

/-! ### Helper 1: Subadditivity of nonnegative set integrals & basic polar exterior membership -/

lemma setIntegral_union_le_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_int : IntegrableOn f (A ∪ B) μ) :
    ∫ x in A ∪ B, f x ∂μ ≤ (∫ x in A, f x ∂μ) + ∫ x in B, f x ∂μ := by
  have h1 : A ∪ B = A ∪ (B \ A) := (union_sdiff_self).symm
  rw [h1, setIntegral_union disjoint_sdiff_self_right (hB.diff hA)
    (hf_int.mono_set subset_union_left)
    (hf_int.mono_set (sdiff_subset.trans subset_union_right))]
  have h2 : ∫ x in B \ A, f x ∂μ ≤ ∫ x in B, f x ∂μ :=
    setIntegral_mono_set (hf_int.mono_set subset_union_right)
      (ae_of_all _ hf_nn) (Eventually.of_forall sdiff_subset)
  linarith only [h2]

lemma polarPt_mem_ext_of_gt {δ r θ : ℝ} (hδ0 : 0 < δ) (hδs : δ < 1 / 1000)
    (hr : R_star δ θ < r) :
    notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ ∈
      OMA.S_arxiv_2610_34320.exterior (RobinDisproof.SmoothDomainMod.polarDomain notchCenter (R_star δ)) := by
  have hcd := R_star_contDiff hδ0 hδs
  have hper := R_star_periodic δ
  have hpos : ∀ t, 0 < R_star δ t := fun t => by linarith [(R_star_bounds hδ0 hδs t).1]
  have hrpos : 0 < r := (hpos θ).trans hr
  have hcl := RobinDisproof.SmoothDomainMod.polarDomain_closure (c := notchCenter) hcd hper hpos
  rw [OMA.S_arxiv_2610_34320.exterior, mem_compl_iff, hcl, mem_ofPred_eq]
  push Not
  have hsub : notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ - notchCenter =
      RobinDisproof.PolarHausdorff.polarPt r θ := add_sub_cancel_left _ _
  have hnorm : ‖RobinDisproof.PolarHausdorff.polarPt r θ‖ = r :=
    RobinDisproof.PolarHausdorff.norm_polarPt_of_nonneg hrpos.le θ
  have hne : notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ ≠ notchCenter := by
    intro h; rw [h, sub_self] at hsub
    have h0 : r = 0 := by rw [← hnorm, ← hsub, norm_zero]
    linarith
  refine ⟨hne, ?_⟩
  rw [hsub, hnorm]
  obtain ⟨k, hk⟩ := RobinDisproof.SmoothDomainMod.planeArg_polarPt hrpos θ
  have hperZ : ∀ (m : ℤ) (x : ℝ), R_star δ (x + m * (2 * Real.pi)) = R_star δ x := by
    intro m
    induction m using Int.induction_on with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      have : x + ((n : ℤ) + 1 : ℤ) * (2 * Real.pi) = (x + (n : ℤ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [this, R_star_periodic, ih]
    | pred n ih =>
      intro x
      have : x + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi) + 2 * Real.pi = x + (-(n : ℤ) : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [← R_star_periodic, this, ih]
  change R_star δ (RobinDisproof.SmoothDomainMod.planeArg (RobinDisproof.SmoothDomainMod.polarPt r θ)) < r
  rw [hk, hperZ k θ]
  exact hr

lemma R_star_mvt_bound {δ M_R θ θ₀ : ℝ} (hδ0 : 0 < δ) (hδs : δ < 1 / 1000)
    (hM : ∀ t : ℝ, |deriv (R_star δ) t| ≤ M_R) :
    |R_star δ θ - R_star δ θ₀| ≤ M_R * |θ - θ₀| := by
  have hcd := R_star_contDiff hδ0 hδs
  have hMnn : 0 ≤ M_R := (abs_nonneg _).trans (hM 0)
  have hLip : LipschitzWith ⟨M_R, hMnn⟩ (R_star δ) :=
    lipschitzWith_of_nnnorm_deriv_le (fun t => hcd.differentiable (by simp) t) (fun t => by
      change ‖deriv (R_star δ) t‖ ≤ M_R; rw [Real.norm_eq_abs]; exact hM t)
  have hdist := hLip.dist_le_mul θ θ₀
  rw [Real.dist_eq, Real.dist_eq] at hdist
  exact hdist

lemma R_star_pi_div_four_ge {δ : ℝ} (hδ0 : 0 < δ) (hδs : δ < 1 / 1000) :
    95 / 100 ≤ R_star δ (Real.pi / 4) := by
  have h1 : θ₁ + δ ≤ Real.pi / 4 := by
    have hgap := θ_gap_bounds.1
    have hθ2 : θ₂ = Real.pi / 2 - θ₁ := rfl
    linarith
  have h2 : Real.pi / 4 ≤ θ₂ - δ := by
    have hgap := θ_gap_bounds.1
    have hθ2 : θ₂ = Real.pi / 2 - θ₁ := rfl
    linarith
  have hbase : R_star δ (Real.pi / 4) = R_cor δ (Real.pi / 4) := by
    rw [R_star_eq_base (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    dsimp only [R_base]
    rw [if_pos ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_lt_four]⟩,
        ψ_out_eq_one hδ0 h1 h2]
    ring
  rw [hbase]
  dsimp only [R_cor]
  rw [Real.sin_pi_div_four, Real.cos_pi_div_four, sub_self, zero_div, sub_self, zero_div, abs_zero, mul_zero, add_zero]
  have hbp : 0 ≤ smoothBump 0 := smoothBump_nonneg _
  have hsq : 0 ≤ Real.sqrt (0 ^ 2 + δ ^ 2) := Real.sqrt_nonneg _
  have h14 : (14 / 10 : ℝ) ≤ Real.sqrt 2 := by
    have : (14 / 10 : ℝ) ^ 2 ≤ 2 := by norm_num
    calc (14 / 10 : ℝ) = Real.sqrt ((14 / 10 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt this
  have hdiv : d0 / (Real.sqrt 2 / 2) = d0 * Real.sqrt 2 := by
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    field_simp [hs2]; rw [sq, hsq2]
  have hd_lo : 697 / 1000 < d0 := d0_bounds.1
  have havg : (d0 / (Real.sqrt 2 / 2) + d0 / (Real.sqrt 2 / 2)) / 2 = d0 * Real.sqrt 2 := by
    rw [hdiv]; ring
  rw [havg]
  have hmul : (95 / 100 : ℝ) ≤ d0 * Real.sqrt 2 :=
    calc (95 / 100 : ℝ) ≤ (697 / 1000) * (14 / 10) := by norm_num
      _ ≤ d0 * Real.sqrt 2 := mul_le_mul hd_lo.le h14 (by norm_num) (by linarith only [hd_lo])
  exact le_add_of_le_of_nonneg hmul (mul_nonneg (smoothBump_nonneg _) (Real.sqrt_nonneg _))

/-! ### Helper 2: Boundary trace decomposition with 3 polar corners -/

private lemma corner_trace_one {M_R : ℝ} (hM1 : 1 ≤ M_R)
    (hM : ∀ δ ∈ Ioo (0 : ℝ) (1 / 1000), ∀ θ : ℝ, |deriv (R_star δ) θ| ≤ M_R)
    {w0 σ h : ℝ} (hw0 : w0 = 1 / (10 ^ 34 * (M_R + 1) ^ 4))
    (hσ : σ = 1 / (10 ^ 13 * (M_R + 1) ^ 2)) (hh : h = 1 / (10 ^ 13 * (M_R + 1)))
    {θ_a θ_b θ_l θ_r r_min r_base : ℝ}
    (hθab : θ_a < θ_b) (hwθ : θ_b - θ_a ≤ 4 * w0)
    (hθ_sub : Icc θ_a θ_b ⊆ Icc θ_l θ_r)
    (hθ_pi_l : -Real.pi ≤ θ_l) (hθ_pi_r : θ_r ≤ Real.pi)
    (hr_min : 9 / 10 ≤ r_min) (hr_le : r_min ≤ r_base) (hr_ub : r_base + h ≤ 11 / 10)
    (hdr : r_base - r_min ≤ 2 * (M_R + 1) * σ)
    (hρ_bd : ∀ θ ∈ Icc θ_a θ_b, r_min ≤ R_star (w0 / 100) θ ∧ R_star (w0 / 100) θ ≤ r_base)
    (hρ_box : ∀ θ ∈ Ioo θ_l θ_r, R_star (w0 / 100) θ ≤ r_base)
    (hadj : (θ_l = θ_a ∧ θ_r = θ_b + σ) ∨ (θ_l = θ_a - σ ∧ θ_r = θ_b))
    {u : Plane → ℝ} (hu_cd : ContDiff ℝ ∞ u) (hu_cs : HasCompactSupport u) :
    let δ := w0 / 100
    let Ω := RobinDisproof.SmoothDomainMod.polarDomain notchCenter (R_star δ)
    let ext := OMA.S_arxiv_2610_34320.exterior Ω
    1000 * (∫ x in (fun θ => notchCenter + RobinDisproof.PolarHausdorff.polarPt (R_star δ θ) θ) '' Icc θ_a θ_b,
        u x ^ 2 ∂μH[1]) ≤
      (1 / 30000000) * (∫ x in ext, ‖fderiv ℝ u x‖ ^ 2) +
      (1 / 300) * (∫ x in ext, u x ^ 2) := by
  intro δ Ω ext
  set M := M_R + 1
  have hM2 : 2 ≤ M := by dsimp only [M]; linarith
  have hMpos : 0 < M := by linarith
  have hw0_pos : 0 < w0 := by rw [hw0]; positivity
  have hσ_pos : 0 < σ := by rw [hσ]; positivity
  have hh_pos : 0 < h := by rw [hh]; positivity
  have hw0_ub : w0 < 1 / 10000 := by
    rw [hw0]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hM2s : 4 ≤ M ^ 2 := by nlinarith only [hM2]
    have : 16 ≤ M ^ 4 := by nlinarith only [hM2s, show M ^ 4 = (M ^ 2) ^ 2 by ring]
    nlinarith only [this]
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδs : δ < 1 / 1000 := by dsimp only [δ]; linarith
  have hcd := R_star_contDiff hδ0 hδs
  have hext_meas : MeasurableSet ext := isClosed_closure.isOpen_compl.measurableSet
  have hLip := polar_curve_lipschitz notchCenter hcd (by linarith)
    (fun θ => by
      have hb := R_star_bounds hδ0 hδs θ
      rw [abs_of_nonneg (by linarith [hb.1])]; exact hb.2)
    (fun θ => hM δ ⟨hδ0, hδs⟩ θ)
  set K : ℝ≥0 := ⟨M, hMpos.le⟩
  have hK : LipschitzOnWith K (fun θ => notchCenter + RobinDisproof.PolarHausdorff.polarPt (R_star δ θ) θ) (Icc θ_a θ_b) :=
    hLip.lipschitzOnWith (s := Icc θ_a θ_b)
  have hlip_int : ∫ x in (fun θ => notchCenter + RobinDisproof.PolarHausdorff.polarPt (R_star δ θ) θ) '' Icc θ_a θ_b,
      u x ^ 2 ∂μH[1] ≤
      (K : ℝ) * ∫ θ in θ_a..θ_b, u (notchCenter + RobinDisproof.PolarHausdorff.polarPt (R_star δ θ) θ) ^ 2 :=
    RobinDisproof.PolarHausdorff.setIntegral_hausdorff_le_lipschitz hθab.le hK hLip.continuous.measurable
      (hu_cd.continuous.pow 2) (fun _ => sq_nonneg _)
  set w_θ := θ_b - θ_a
  have hwθ_pos : 0 < w_θ := sub_pos.mpr hθab
  set c_adj := 2 * w_θ / σ
  set c_ang := 2 * w_θ * (σ + w_θ)
  have hc_adj_nn : 0 ≤ c_adj := by positivity
  have hc_ang_nn : 0 ≤ c_ang := by positivity
  have hslice : ∀ r ∈ Icc r_base (r_base + h),
      (∫ θ in θ_a..θ_b, u (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ) ^ 2) ≤
        c_adj * (∫ θ in θ_l..θ_r, u (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ) ^ 2) +
        c_ang * (∫ θ in θ_l..θ_r,
          (r * fderiv ℝ u (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ)
            (RobinDisproof.PolarHausdorff.polarPt 1 (θ + Real.pi / 2))) ^ 2) := by
    intro r _
    have hcont_g' : Continuous (fun θ : ℝ =>
        r * fderiv ℝ u (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ)
          (RobinDisproof.PolarHausdorff.polarPt 1 (θ + Real.pi / 2))) := by
      have hpol_θ : Continuous (fun θ : ℝ => notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ) :=
        continuous_const.add (RobinDisproof.PolarHausdorff.continuous_vec2.comp
          ((continuous_const.mul Real.continuous_cos).prodMk (continuous_const.mul Real.continuous_sin)))
      have hdir : Continuous (fun θ : ℝ => RobinDisproof.PolarHausdorff.polarPt 1 (θ + Real.pi / 2)) :=
        RobinDisproof.PolarHausdorff.continuous_vec2.comp
          ((continuous_const.mul (Real.continuous_cos.comp (continuous_id.add continuous_const))).prodMk
           (continuous_const.mul (Real.continuous_sin.comp (continuous_id.add continuous_const))))
      exact continuous_const.mul (isBoundedBilinearMap_apply.continuous.comp
        (((hu_cd.continuous_fderiv (by simp)).comp hpol_θ).prodMk hdir))
    have hcont_u2 : Continuous (fun θ : ℝ => u (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ) ^ 2) :=
      (hu_cd.continuous.comp (continuous_const.add (RobinDisproof.PolarHausdorff.continuous_vec2.comp
        ((continuous_const.mul Real.continuous_cos).prodMk (continuous_const.mul Real.continuous_sin))))).pow 2
    rcases hadj with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [hl, hr]
      have hs := RobinDisproof.OneDim.slice_sq_le_adjacent (a := θ_a) (w := w_θ) (σ := σ)
        hwθ_pos hσ_pos
        (fun θ _ => hasDerivAt_polar_theta_vec (hu_cd.differentiable (by simp) _))
        hcont_g'.continuousOn
      have hadd1 : θ_a + w_θ = θ_b := by dsimp only [w_θ]; ring
      rw [hadd1] at hs
      have hmono : ∫ s in θ_b..(θ_b + σ), u (notchCenter + RobinDisproof.PolarHausdorff.polarPt r s) ^ 2 ≤
          ∫ s in θ_a..(θ_b + σ), u (notchCenter + RobinDisproof.PolarHausdorff.polarPt r s) ^ 2 := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
        exact setIntegral_mono_set (hcont_u2.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (ae_of_all _ fun _ => sq_nonneg _)
          (Eventually.of_forall (Ioc_subset_Ioc hθab.le le_rfl))
      have hm := mul_le_mul_of_nonneg_left hmono hc_adj_nn
      exact hs.trans (by linarith only [hm])
    · rw [hl, hr]
      have hs := RobinDisproof.OneDim.slice_sq_le_adjacent_left (a := θ_a) (w := w_θ) (σ := σ)
        hwθ_pos hσ_pos
        (fun θ _ => hasDerivAt_polar_theta_vec (hu_cd.differentiable (by simp) _))
        hcont_g'.continuousOn
      have hadd1 : θ_a + w_θ = θ_b := by dsimp only [w_θ]; ring
      rw [hadd1] at hs
      have hmono : ∫ s in (θ_a - σ)..θ_a, u (notchCenter + RobinDisproof.PolarHausdorff.polarPt r s) ^ 2 ≤
          ∫ s in (θ_a - σ)..θ_b, u (notchCenter + RobinDisproof.PolarHausdorff.polarPt r s) ^ 2 := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
        exact setIntegral_mono_set (hcont_u2.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (ae_of_all _ fun _ => sq_nonneg _)
          (Eventually.of_forall (Ioc_subset_Ioc le_rfl hθab.le))
      have hm := mul_le_mul_of_nonneg_left hmono hc_adj_nn
      exact hs.trans (by linarith only [hm])
  have hcore := RobinDisproof.CornerTrace.polar_corner_trace_core (c := notchCenter) (ext := ext)
    hext_meas hcd.continuous hθab hθ_sub hθ_pi_l hθ_pi_r hr_min hr_le hh_pos hr_ub
    hρ_bd
    (fun θ _ r hr => polarPt_mem_ext_of_gt hδ0 hδs hr.1)
    (fun r hr θ hθ => polarPt_mem_ext_of_gt hδ0 hδs ((hρ_box θ hθ).trans_lt hr.1))
    hK hu_cd hu_cs hc_adj_nn hc_ang_nn hslice
    (fun hab _ _ hd hg' => RobinDisproof.OneDim.sub_sq_le_mul_integral_deriv_sq hab hd hg')
    (fun hh' _ _ hd hg' => RobinDisproof.OneDim.endpoint_sq_le_avg hh' hd hg')
    hlip_int
    (fun c f hf => integral_plane_polar_iter c f hf)
    (fun hu => RobinDisproof.PolarHausdorff.hasDerivAt_polar_r hu)
    (fun hr hu => norm_fderiv_sq_polar_vec hr hu)
  -- Now bound the two coefficients explicitly!
  have hG_nn : 0 ≤ ∫ x in ext, ‖fderiv ℝ u x‖ ^ 2 :=
    setIntegral_nonneg hext_meas (fun _ _ => sq_nonneg _)
  have hU_nn : 0 ≤ ∫ x in ext, u x ^ 2 :=
    setIntegral_nonneg hext_meas (fun _ _ => sq_nonneg _)
  have hK_eq : (K : ℝ) = M := rfl
  have hc_grad_le : 1000 * (K : ℝ) * (4 * (r_base - r_min) + 8 * h + 8 * c_ang / h) ≤ 1 / 30000000 := by
    rw [hK_eq]
    have h1 : 4 * M * (r_base - r_min) ≤ 8 / (10 ^ 13 : ℝ) := by
      have h1a : 4 * M * (r_base - r_min) ≤ 8 * M ^ 2 * σ := by
        have := mul_le_mul_of_nonneg_left hdr (show 0 ≤ 4 * M by positivity); linarith only [this]
      have h1b : 8 * M ^ 2 * σ = 8 / (10 ^ 13 : ℝ) := by rw [hσ]; field_simp [hMpos.ne']
      linarith only [h1a, h1b]
    have h2 : 8 * M * h = 8 / (10 ^ 13 : ℝ) := by rw [hh]; field_simp [hMpos.ne']
    have h3 : 8 * M * c_ang / h ≤ 1 / (10 ^ 13 : ℝ) := by
      have hw_le_σ : w_θ ≤ σ := by
        have h1 : 4 * w0 ≤ σ := by
          rw [hw0, hσ, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hM2_ge : 4 ≤ M ^ 2 := by nlinarith only [hM2]
          have hM4_ge : 16 ≤ M ^ 4 := by nlinarith only [hM2_ge, show M ^ 4 = (M ^ 2) ^ 2 by ring]
          have hM2_eq : 10 ^ 34 * M ^ 4 = (10 ^ 34 * M ^ 2) * M ^ 2 := by ring
          nlinarith only [hM2_ge, hM2_eq, sq_nonneg M]
        linarith only [hwθ, h1]
      have hcang_le : c_ang ≤ 16 * w0 * σ := by
        dsimp only [c_ang]; nlinarith only [hwθ, hwθ_pos, hw_le_σ, hw0_pos, hσ_pos]
      have h3a : 8 * M * c_ang / h ≤ 8 * M * (16 * w0 * σ) / h := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcang_le (by positivity)) hh_pos.le
      have h3b : 8 * M * (16 * w0 * σ) / h = 128 / (10 ^ 34 * M ^ 4) := by
        rw [hw0, hσ, hh]; field_simp [hMpos.ne']; ring
      have h3c : 128 / (10 ^ 34 * M ^ 4) ≤ 1 / (10 ^ 13 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hM4 : 1 ≤ M ^ 4 := one_le_pow₀ (by linarith : 1 ≤ M)
        linarith only [hM4]
      linarith only [h3a, h3b, h3c]
    have hsum : M * (4 * (r_base - r_min) + 8 * h + 8 * c_ang / h) =
        4 * M * (r_base - r_min) + 8 * M * h + 8 * M * c_ang / h := by ring
    have htot : M * (4 * (r_base - r_min) + 8 * h + 8 * c_ang / h) ≤ 17 / (10 ^ 13 : ℝ) := by
      linarith only [hsum, h1, h2, h3]
    linarith only [htot]
  have hc_u2_le : 1000 * (K : ℝ) * (8 * c_adj / h) ≤ 1 / 300 := by
    rw [hK_eq]
    have hcadj_le : c_adj ≤ 8 * w0 / σ := by
      dsimp only [c_adj]; exact div_le_div_of_nonneg_right (by linarith only [hwθ]) hσ_pos.le
    have ha : 1000 * M * (8 * c_adj / h) ≤ 1000 * M * (8 * (8 * w0 / σ) / h) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcadj_le (by norm_num)) hh_pos.le)
        (by positivity)
    have hb : 1000 * M * (8 * (8 * w0 / σ) / h) = 64000 / (10 ^ 8 : ℝ) := by
      rw [hw0, hσ, hh]; field_simp [hMpos.ne']; ring
    linarith only [ha, hb]
  have hmul1000 := mul_le_mul_of_nonneg_left hcore (show (0 : ℝ) ≤ 1000 by norm_num)
  have h1 := mul_le_mul_of_nonneg_right hc_grad_le hG_nn
  have h2 := mul_le_mul_of_nonneg_right hc_u2_le hU_nn
  have hring : 1000 * ((K : ℝ) * ((4 * (r_base - r_min) + 8 * h + 8 * c_ang / h) *
      (∫ x in ext, ‖fderiv ℝ u x‖ ^ 2) + (8 * c_adj / h) * (∫ x in ext, u x ^ 2))) =
      (1000 * (K : ℝ) * (4 * (r_base - r_min) + 8 * h + 8 * c_ang / h)) * (∫ x in ext, ‖fderiv ℝ u x‖ ^ 2) +
      (1000 * (K : ℝ) * (8 * c_adj / h)) * (∫ x in ext, u x ^ 2) := by ring
  have h1000_eq : 1000 * (∫ x in (fun θ => notchCenter + RobinDisproof.PolarHausdorff.polarPt (R_star δ θ) θ) '' Icc θ_a θ_b, u x ^ 2 ∂μH[1]) ≤ 1000 * ((K : ℝ) * ((4 * (r_base - r_min) + 8 * h + 8 * c_ang / h) * (∫ x in ext, ‖fderiv ℝ u x‖ ^ 2) + (8 * c_adj / h) * (∫ x in ext, u x ^ 2))) := hmul1000
  linarith only [h1000_eq, hring, h1, h2]

lemma frontier_notched_trace_decomp {M_R : ℝ} (hM1 : 1 ≤ M_R)
    (hM : ∀ δ ∈ Ioo (0 : ℝ) (1 / 1000), ∀ θ : ℝ, |deriv (R_star δ) θ| ≤ M_R)
    {w0 : ℝ} (hw0 : w0 = 1 / (10 ^ 34 * (M_R + 1) ^ 4))
    {u : Plane → ℝ} (hu_cd : ContDiff ℝ ∞ u) (hu_cs : HasCompactSupport u) :
    let δ := w0 / 100
    let Ω := RobinDisproof.SmoothDomainMod.polarDomain notchCenter (R_star δ)
    let ext := OMA.S_arxiv_2610_34320.exterior Ω
    1000 * (∫ x in frontier Ω, u x ^ 2 ∂μH[1]) ≤
      1000 * (∫ θ in (-Real.pi)..θ₁, u (notchCenter + RobinDisproof.PolarHausdorff.polarPt 1 θ) ^ 2) +
      1000 * (∫ θ in θ₂..Real.pi, u (notchCenter + RobinDisproof.PolarHausdorff.polarPt 1 θ) ^ 2) +
      1000 * (∫ x in w0..(ell - w0), u (RobinDisproof.PolarHausdorff.vec2 x 0) ^ 2) +
      1000 * (∫ y in w0..(ell - w0), u (RobinDisproof.PolarHausdorff.vec2 0 y) ^ 2) +
      (1 / 10000000) * (∫ x in ext, ‖fderiv ℝ u x‖ ^ 2) +
      (1 / 100) * (∫ x in ext, u x ^ 2) := by
  intro δ Ω ext
  set M := M_R + 1
  set σ := 1 / (10 ^ 13 * M ^ 2)
  set h := 1 / (10 ^ 13 * M)
  have hM2 : 2 ≤ M := by dsimp only [M]; linarith
  have hMpos : 0 < M := by linarith
  have hw0_pos : 0 < w0 := by rw [hw0]; positivity
  have hσ_pos : 0 < σ := by dsimp only [σ]; positivity
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hw0_ub : w0 < 1 / 10000 := by
    rw [hw0, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hM2s : 4 ≤ M ^ 2 := by nlinarith only [hM2]
    have : 16 ≤ M ^ 4 := by nlinarith only [hM2s, show M ^ 4 = (M ^ 2) ^ 2 by ring]
    nlinarith only [this]
  have hσ_ub : σ < 1 / 10000 := by
    dsimp only [σ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : 4 ≤ M ^ 2 := by nlinarith only [hM2]
    nlinarith only [this]
  have hh_ub : h < 1 / 10000 := by
    dsimp only [h]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hM2]
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδs : δ < 1 / 1000 := by dsimp only [δ]; linarith
  have hcd := R_star_contDiff hδ0 hδs
  have hper := R_star_periodic δ
  have hpos : ∀ t, 0 < R_star δ t := fun t => by linarith [(R_star_bounds hδ0 hδs t).1]
  have hord := θ_notch_bounds hw0_pos hw0_ub
  set γ : ℝ → Plane := fun θ => notchCenter + RobinDisproof.PolarHausdorff.polarPt (R_star δ θ) θ
  have hfr : frontier Ω = γ '' Icc (-Real.pi) Real.pi :=
    RobinDisproof.SmoothDomainMod.polarDomain_frontier (c := notchCenter) hcd hper hpos
  have hLip := polar_curve_lipschitz notchCenter hcd (by linarith)
    (fun θ => by
      have hb := R_star_bounds hδ0 hδs θ
      rw [abs_of_nonneg (by linarith [hb.1])]; exact hb.2)
    (fun θ => hM δ ⟨hδ0, hδs⟩ θ)
  -- Integrability of u^2 on frontier Ω w.r.t. μH[1]
  have hfr_fin : (μH[1] : Measure Plane) (frontier Ω) < ⊤ := by
    rw [hfr]
    set K : ℝ≥0 := ⟨M, hMpos.le⟩
    have hle := RobinDisproof.PolarHausdorff.hausdorffMeasure_restrict_image_le
      (hLip.lipschitzOnWith (s := Icc (-Real.pi) Real.pi)) hLip.continuous.measurable
    have h2 := hle (γ '' Icc (-Real.pi) Real.pi)
    rw [Measure.restrict_apply_self, Measure.smul_apply, smul_eq_mul] at h2
    have h3 : Measure.map γ (volume.restrict (Icc (-Real.pi) Real.pi)) (γ '' Icc (-Real.pi) Real.pi) ≤
        volume (Icc (-Real.pi) Real.pi) := by
      rw [Measure.map_apply hLip.continuous.measurable (isCompact_Icc.image hLip.continuous).measurableSet,
          Measure.restrict_apply (hLip.continuous.measurable (isCompact_Icc.image hLip.continuous).measurableSet)]
      exact measure_mono inter_subset_right
    have h4 : (μH[1] : Measure Plane) (γ '' Icc (-Real.pi) Real.pi) ≤ (K : ℝ≥0∞) * volume (Icc (-Real.pi) Real.pi) := h2.trans (mul_le_mul' le_rfl h3)
    exact lt_of_le_of_lt h4 (ENNReal.mul_lt_top ENNReal.coe_lt_top (by simp))
  have hint_fr : IntegrableOn (fun x => u x ^ 2) (frontier Ω) μH[1] := by
    have hbd : ∃ C : ℝ, ∀ x ∈ frontier Ω, ‖u x ^ 2‖ ≤ C := by
      obtain ⟨C, hC⟩ := (isCompact_Icc.image hLip.continuous).exists_bound_of_continuousOn
        (hu_cd.continuous.pow 2).continuousOn
      exact ⟨C, fun x hx => hC x (hfr ▸ hx)⟩
    obtain ⟨C, hC⟩ := hbd
    exact IntegrableOn.of_bound hfr_fin (hu_cd.continuous.pow 2).aestronglyMeasurable C
      (ae_restrict_of_forall_mem isClosed_frontier.measurableSet hC)
  -- Partition [-π, π] into 7 closed subintervals
  set A1 := γ '' Icc (-Real.pi) θ₁
  set C1 := γ '' Icc θ₁ (θ_hor_a w0)
  set H1 := γ '' Icc (θ_hor_a w0) (θ_hor_b w0)
  set C0 := γ '' Icc (θ_hor_b w0) (θ_ver_a w0)
  set V1 := γ '' Icc (θ_ver_a w0) (θ_ver_b w0)
  set C2 := γ '' Icc (θ_ver_b w0) θ₂
  set A2 := γ '' Icc θ₂ Real.pi
  have hmeas_img : ∀ a b : ℝ, MeasurableSet (γ '' Icc a b) := fun a b =>
    (isCompact_Icc.image hLip.continuous).measurableSet
  have hcov : frontier Ω = A1 ∪ C1 ∪ H1 ∪ C0 ∪ V1 ∪ C2 ∪ A2 := by
    rw [hfr]
    have hI : Icc (-Real.pi) Real.pi =
        Icc (-Real.pi) θ₁ ∪ Icc θ₁ (θ_hor_a w0) ∪ Icc (θ_hor_a w0) (θ_hor_b w0) ∪
        Icc (θ_hor_b w0) (θ_ver_a w0) ∪ Icc (θ_ver_a w0) (θ_ver_b w0) ∪
        Icc (θ_ver_b w0) θ₂ ∪ Icc θ₂ Real.pi := by
      rw [Icc_union_Icc_eq_Icc (by linarith [θ₁_gt, Real.pi_gt_three]) (by linarith [hord.1, hw0_pos]),
          Icc_union_Icc_eq_Icc (by linarith [θ₁_gt, Real.pi_gt_three]) hord.2.1.le,
          Icc_union_Icc_eq_Icc (by linarith [θ₁_gt, Real.pi_gt_three]) (by linarith [hord.2.2.1, hord.2.2.2.1, hw0_pos]),
          Icc_union_Icc_eq_Icc (by linarith [θ₁_gt, Real.pi_gt_three]) hord.2.2.2.2.1.le,
          Icc_union_Icc_eq_Icc (by linarith [θ₁_gt, Real.pi_gt_three]) (by linarith [hord.2.2.2.2.2.1, hw0_pos]),
          Icc_union_Icc_eq_Icc (by linarith [θ₁_gt, Real.pi_gt_three]) (by linarith [θ₂_bounds.2, Real.pi_gt_three])]
    rw [hI]
    simp only [image_union]; rfl
  have hsplit : ∫ x in frontier Ω, u x ^ 2 ∂μH[1] ≤
      (∫ x in A1, u x ^ 2 ∂μH[1]) + (∫ x in C1, u x ^ 2 ∂μH[1]) +
      (∫ x in H1, u x ^ 2 ∂μH[1]) + (∫ x in C0, u x ^ 2 ∂μH[1]) +
      (∫ x in V1, u x ^ 2 ∂μH[1]) + (∫ x in C2, u x ^ 2 ∂μH[1]) +
      (∫ x in A2, u x ^ 2 ∂μH[1]) := by
    have hi : IntegrableOn (fun x => u x ^ 2) (A1 ∪ C1 ∪ H1 ∪ C0 ∪ V1 ∪ C2 ∪ A2) μH[1] := by
      rwa [← hcov]
    rw [hcov]
    have h6 := setIntegral_union_le_of_nonneg
      ((((((hmeas_img _ _).union (hmeas_img _ _)).union (hmeas_img _ _)).union (hmeas_img _ _)).union (hmeas_img _ _)).union (hmeas_img _ _))
      (hmeas_img _ _) (fun _ => sq_nonneg _) hi
    have h5 := setIntegral_union_le_of_nonneg
      (((((hmeas_img _ _).union (hmeas_img _ _)).union (hmeas_img _ _)).union (hmeas_img _ _)).union (hmeas_img _ _))
      (hmeas_img _ _) (fun _ => sq_nonneg _) (hi.mono_set subset_union_left)
    have h4 := setIntegral_union_le_of_nonneg
      ((((hmeas_img _ _).union (hmeas_img _ _)).union (hmeas_img _ _)).union (hmeas_img _ _))
      (hmeas_img _ _) (fun _ => sq_nonneg _) (hi.mono_set (subset_union_left.trans subset_union_left))
    have h3 := setIntegral_union_le_of_nonneg
      (((hmeas_img _ _).union (hmeas_img _ _)).union (hmeas_img _ _))
      (hmeas_img _ _) (fun _ => sq_nonneg _)
      (hi.mono_set (subset_union_left.trans (subset_union_left.trans subset_union_left)))
    have h2 := setIntegral_union_le_of_nonneg
      ((hmeas_img _ _).union (hmeas_img _ _)) (hmeas_img _ _) (fun _ => sq_nonneg _)
      (hi.mono_set (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
    have h1 := setIntegral_union_le_of_nonneg
      (hmeas_img _ _) (hmeas_img _ _) (fun _ => sq_nonneg _)
      (hi.mono_set (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
    linarith only [h1, h2, h3, h4, h5, h6]
  -- Evaluate A1, A2, H1, V1 exactly!
  have hA1_eq : ∫ x in A1, u x ^ 2 ∂μH[1] =
      ∫ θ in (-Real.pi)..θ₁, u (notchCenter + RobinDisproof.PolarHausdorff.polarPt 1 θ) ^ 2 := by
    have hset : A1 = (fun θ => notchCenter + RobinDisproof.PolarHausdorff.polarPt 1 θ) '' Icc (-Real.pi) θ₁ := by
      ext p; constructor
      · rintro ⟨θ, hθ, rfl⟩; exact ⟨θ, hθ, by dsimp only [γ]; rw [R_star_eq_one_outside hδ0 (Or.inl hθ)]⟩
      · rintro ⟨θ, hθ, rfl⟩; exact ⟨θ, hθ, by dsimp only [γ]; rw [R_star_eq_one_outside hδ0 (Or.inl hθ)]⟩
    rw [hset, RobinDisproof.PolarHausdorff.setIntegral_hausdorff_circle_arc notchCenter
      (R := 1) (a := -Real.pi) (b := θ₁) (g := fun x => u x ^ 2) zero_lt_one
      (by linarith [θ₁_gt, Real.pi_gt_three]) (by linarith [θ₁_bounds.2, Real.pi_gt_three])
      (hu_cd.continuous.pow 2), one_mul]
  have hA2_eq : ∫ x in A2, u x ^ 2 ∂μH[1] =
      ∫ θ in θ₂..Real.pi, u (notchCenter + RobinDisproof.PolarHausdorff.polarPt 1 θ) ^ 2 := by
    have hset : A2 = (fun θ => notchCenter + RobinDisproof.PolarHausdorff.polarPt 1 θ) '' Icc θ₂ Real.pi := by
      ext p; constructor
      · rintro ⟨θ, hθ, rfl⟩; exact ⟨θ, hθ, by dsimp only [γ]; rw [R_star_eq_one_outside hδ0 (Or.inr hθ)]⟩
      · rintro ⟨θ, hθ, rfl⟩; exact ⟨θ, hθ, by dsimp only [γ]; rw [R_star_eq_one_outside hδ0 (Or.inr hθ)]⟩
    rw [hset, RobinDisproof.PolarHausdorff.setIntegral_hausdorff_circle_arc notchCenter
      (R := 1) (a := θ₂) (b := Real.pi) (g := fun x => u x ^ 2) zero_lt_one
      (by linarith [θ₂_bounds.2, Real.pi_gt_three]) (by linarith [θ₂_bounds.1, Real.pi_gt_three])
      (hu_cd.continuous.pow 2), one_mul]
  have hell : ell = 1 / 50 := rfl
  have hH1_eq : ∫ x in H1, u x ^ 2 ∂μH[1] =
      ∫ x in w0..(ell - w0), u (RobinDisproof.PolarHausdorff.vec2 x 0) ^ 2 := by
    have hset : H1 = (fun x => RobinDisproof.PolarHausdorff.vec2 x 0) '' Icc w0 (ell - w0) :=
      frontier_hor_image hw0_pos hw0_ub
    rw [hset, RobinDisproof.PolarHausdorff.setIntegral_hausdorff_horiz (g := fun x => u x ^ 2) (by linarith) 0 (hu_cd.continuous.pow 2)]
  have hV1_eq : ∫ x in V1, u x ^ 2 ∂μH[1] =
      ∫ y in w0..(ell - w0), u (RobinDisproof.PolarHausdorff.vec2 0 y) ^ 2 := by
    have hset : V1 = (fun y => RobinDisproof.PolarHausdorff.vec2 0 y) '' Icc w0 (ell - w0) :=
      frontier_ver_image hw0_pos hw0_ub
    rw [hset, RobinDisproof.PolarHausdorff.setIntegral_hausdorff_vert (g := fun x => u x ^ 2) (by linarith) 0 (hu_cd.continuous.pow 2)]
  -- Bound the 3 corners C1, C2, C0 via corner_trace_one!
  have hC1 : 1000 * (∫ x in C1, u x ^ 2 ∂μH[1]) ≤
      (1 / 30000000) * (∫ x in ext, ‖fderiv ℝ u x‖ ^ 2) + (1 / 300) * (∫ x in ext, u x ^ 2) := by
    have hR1 : R_star δ θ₁ = 1 := R_star_eq_one_outside hδ0 (Or.inl ⟨by linarith [θ₁_gt, Real.pi_gt_three], le_rfl⟩)
    have hσ_def : σ = 1 / (10 ^ 13 * (M_R + 1) ^ 2) := rfl
    have hh_def : h = 1 / (10 ^ 13 * (M_R + 1)) := rfl
    refine corner_trace_one hM1 hM hw0 hσ_def hh_def
      (θ_a := θ₁) (θ_b := θ_hor_a w0) (θ_l := θ₁ - σ) (θ_r := θ_hor_a w0)
      (r_min := 1 - M * (θ_hor_a w0 - θ₁)) (r_base := 1)
      (by linarith [hord.1, hw0_pos]) (by linarith [hord.2.2.2.2.2.2.1, hw0_pos])
      (Icc_subset_Icc (by linarith) le_rfl)
      (by linarith [θ₁_gt, hσ_ub, Real.pi_gt_three])
      (by linarith [hord.2.1, hord.2.2.1, Real.pi_gt_three])
      (by
        have hmw : M * (θ_hor_a w0 - θ₁) ≤ 2 * M * w0 :=
          (mul_le_mul_of_nonneg_left hord.2.2.2.2.2.2.1 hMpos.le).trans_eq (by ring)
        have h2mw : 2 * M * w0 ≤ 1 / 10 := by
          rw [hw0]; have : 2 * M * (1 / (10 ^ 34 * M ^ 4)) = 2 / (10 ^ 34 * M ^ 3) := by
            field_simp [hMpos.ne']
          rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
          have : 1 ≤ M ^ 3 := one_le_pow₀ (by linarith : 1 ≤ M)
          nlinarith only [this]
        linarith only [hmw, h2mw])
      (by have : 0 ≤ M * (θ_hor_a w0 - θ₁) := mul_nonneg hMpos.le (by linarith [hord.1, hw0_pos]); linarith only [this])
      (by linarith [hh_ub])
      (by
        have hmw : M * (θ_hor_a w0 - θ₁) ≤ 2 * M * w0 :=
          (mul_le_mul_of_nonneg_left hord.2.2.2.2.2.2.1 hMpos.le).trans_eq (by ring)
        have hw_le_σ : w0 ≤ σ := by
          rw [hw0]; dsimp only [σ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hM2_ge : 1 ≤ M ^ 2 := one_le_pow₀ (by linarith : 1 ≤ M)
          have hM2_eq : 10 ^ 34 * M ^ 4 = (10 ^ 34 * M ^ 2) * M ^ 2 := by ring
          nlinarith only [hM2_ge, hM2_eq, sq_nonneg M]
        have : 2 * M * w0 ≤ 2 * M * σ := mul_le_mul_of_nonneg_left hw_le_σ (by positivity)
        linarith only [hmw, this])
      (fun θ hθ => by
        refine ⟨?_, (R_star_bounds hδ0 hδs θ).2⟩
        have hmvt := R_star_mvt_bound (θ := θ) (θ₀ := θ₁) hδ0 hδs (hM δ ⟨hδ0, hδs⟩)
        rw [hR1, abs_of_nonneg (sub_nonneg.mpr hθ.1)] at hmvt
        have hle := (abs_le.mp hmvt).1
        have h1 : M_R * (θ - θ₁) ≤ M * (θ_hor_a w0 - θ₁) := by
          have : M_R * (θ - θ₁) ≤ M * (θ - θ₁) := mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hθ.1)
          exact this.trans (mul_le_mul_of_nonneg_left (by linarith [hθ.2]) hMpos.le)
        linarith only [hle, h1])
      (fun θ _ => (R_star_bounds hδ0 hδs θ).2)
      (Or.inr ⟨rfl, rfl⟩) hu_cd hu_cs
  have hC2 : 1000 * (∫ x in C2, u x ^ 2 ∂μH[1]) ≤
      (1 / 30000000) * (∫ x in ext, ‖fderiv ℝ u x‖ ^ 2) + (1 / 300) * (∫ x in ext, u x ^ 2) := by
    have hR2 : R_star δ θ₂ = 1 := R_star_eq_one_outside hδ0 (Or.inr ⟨le_rfl, by linarith [θ₂_bounds.2, Real.pi_gt_three]⟩)
    have hσ_def : σ = 1 / (10 ^ 13 * (M_R + 1) ^ 2) := rfl
    have hh_def : h = 1 / (10 ^ 13 * (M_R + 1)) := rfl
    refine corner_trace_one hM1 hM hw0 hσ_def hh_def
      (θ_a := θ_ver_b w0) (θ_b := θ₂) (θ_l := θ_ver_b w0) (θ_r := θ₂ + σ)
      (r_min := 1 - M * (θ₂ - θ_ver_b w0)) (r_base := 1)
      (by linarith [hord.2.2.2.2.2.1, hw0_pos]) (by linarith [hord.2.2.2.2.2.2.2.2.2, hw0_pos])
      (Icc_subset_Icc le_rfl (by linarith))
      (by linarith [hord.2.2.2.1, hord.2.2.2.2.1, Real.pi_gt_three])
      (by linarith [θ₂_bounds.2, hσ_ub, Real.pi_gt_three])
      (by
        have hmw : M * (θ₂ - θ_ver_b w0) ≤ 2 * M * w0 :=
          (mul_le_mul_of_nonneg_left hord.2.2.2.2.2.2.2.2.2 hMpos.le).trans_eq (by ring)
        have h2mw : 2 * M * w0 ≤ 1 / 10 := by
          rw [hw0]; have : 2 * M * (1 / (10 ^ 34 * M ^ 4)) = 2 / (10 ^ 34 * M ^ 3) := by
            field_simp [hMpos.ne']
          rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
          have : 1 ≤ M ^ 3 := one_le_pow₀ (by linarith : 1 ≤ M)
          nlinarith only [this]
        linarith only [hmw, h2mw])
      (by have : 0 ≤ M * (θ₂ - θ_ver_b w0) := mul_nonneg hMpos.le (by linarith [hord.2.2.2.2.2.1, hw0_pos]); linarith only [this])
      (by linarith [hh_ub])
      (by
        have hmw : M * (θ₂ - θ_ver_b w0) ≤ 2 * M * w0 :=
          (mul_le_mul_of_nonneg_left hord.2.2.2.2.2.2.2.2.2 hMpos.le).trans_eq (by ring)
        have hw_le_σ : w0 ≤ σ := by
          rw [hw0]; dsimp only [σ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hM2_ge : 1 ≤ M ^ 2 := one_le_pow₀ (by linarith : 1 ≤ M)
          have hM2_eq : 10 ^ 34 * M ^ 4 = (10 ^ 34 * M ^ 2) * M ^ 2 := by ring
          nlinarith only [hM2_ge, hM2_eq, sq_nonneg M]
        have : 2 * M * w0 ≤ 2 * M * σ := mul_le_mul_of_nonneg_left hw_le_σ (by positivity)
        linarith only [hmw, this])
      (fun θ hθ => by
        refine ⟨?_, (R_star_bounds hδ0 hδs θ).2⟩
        have hmvt := R_star_mvt_bound (θ := θ) (θ₀ := θ₂) hδ0 hδs (hM δ ⟨hδ0, hδs⟩)
        rw [hR2, abs_of_nonpos (sub_nonpos.mpr hθ.2)] at hmvt
        have hle := (abs_le.mp hmvt).1
        have h1 : M_R * -(θ - θ₂) ≤ M * (θ₂ - θ_ver_b w0) := by
          have : M_R * (θ₂ - θ) ≤ M * (θ₂ - θ) := mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hθ.2)
          have h2 : M * (θ₂ - θ) ≤ M * (θ₂ - θ_ver_b w0) := mul_le_mul_of_nonneg_left (by linarith [hθ.1]) hMpos.le
          linarith only [this, h2]
        linarith only [hle, h1])
      (fun θ _ => (R_star_bounds hδ0 hδs θ).2)
      (Or.inl ⟨rfl, rfl⟩) hu_cd hu_cs
  have hC0 : 1000 * (∫ x in C0, u x ^ 2 ∂μH[1]) ≤
      (1 / 30000000) * (∫ x in ext, ‖fderiv ℝ u x‖ ^ 2) + (1 / 300) * (∫ x in ext, u x ^ 2) := by
    set w0θ := θ_ver_a w0 - θ_hor_b w0
    set r0 := R_star δ (Real.pi / 4)
    have hr0_ge : 95 / 100 ≤ r0 := R_star_pi_div_four_ge hδ0 hδs
    have hr0_le : r0 ≤ 1 := (R_star_bounds hδ0 hδs (Real.pi / 4)).2
    have hw0θ_le : w0θ ≤ 4 * w0 := hord.2.2.2.2.2.2.2.2.1
    have hw0θ_pos : 0 < w0θ := by dsimp only [w0θ]; linarith [hord.2.2.1, hord.2.2.2.1, hw0_pos]
    have hMσ_tiny : M * σ ≤ 1 / 10000 := by
      dsimp only [σ]; have : M * (1 / (10 ^ 13 * M ^ 2)) = 1 / (10 ^ 13 * M) := by field_simp [hMpos.ne']
      rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hM2]
    have h4Mw_le_Mσ : 4 * M * w0 ≤ M * σ / 2 := by
      rw [hw0]; dsimp only [σ]
      have h1 : 4 * M * (1 / (10 ^ 34 * M ^ 4)) = 4 / (10 ^ 34 * M ^ 3) := by field_simp [hMpos.ne']
      have h2 : M * (1 / (10 ^ 13 * M ^ 2)) / 2 = 1 / (2 * 10 ^ 13 * M) := by field_simp [hMpos.ne']
      rw [h1, h2, div_le_div_iff₀ (by positivity) (by positivity)]
      have hM2_ge : 4 ≤ M ^ 2 := by nlinarith only [hM2]
      have hM3_eq : 10 ^ 34 * M ^ 3 = (10 ^ 34 * M) * M ^ 2 := by ring
      nlinarith only [hM2_ge, hM3_eq, hMpos]
    have hσ_def : σ = 1 / (10 ^ 13 * (M_R + 1) ^ 2) := rfl
    have hh_def : h = 1 / (10 ^ 13 * (M_R + 1)) := rfl
    refine corner_trace_one hM1 hM hw0 hσ_def hh_def
      (θ_a := θ_hor_b w0) (θ_b := θ_ver_a w0) (θ_l := θ_hor_b w0) (θ_r := θ_ver_a w0 + σ)
      (r_min := r0 - M * w0θ) (r_base := r0 + M * (w0θ + σ))
      (by linarith [hord.2.2.1, hord.2.2.2.1, hw0_pos]) hw0θ_le
      (Icc_subset_Icc le_rfl (by linarith))
      (by linarith [hord.1, hord.2.1, θ₁_gt, Real.pi_gt_three])
      (by linarith [hord.2.2.2.2.1, hord.2.2.2.2.2.1, θ₂_bounds.2, hσ_ub, Real.pi_gt_three])
      (by
        have hmw : M * w0θ ≤ 4 * M * w0 := (mul_le_mul_of_nonneg_left hw0θ_le hMpos.le).trans_eq (by ring)
        linarith only [hr0_ge, hmw, h4Mw_le_Mσ, hMσ_tiny])
      (by have h1 : 0 ≤ M * w0θ := mul_nonneg hMpos.le hw0θ_pos.le
          have h2 : 0 ≤ M * (w0θ + σ) := mul_nonneg hMpos.le (by linarith)
          linarith only [h1, h2])
      (by
        have hmw : M * w0θ ≤ 4 * M * w0 := (mul_le_mul_of_nonneg_left hw0θ_le hMpos.le).trans_eq (by ring)
        have hexp : M * (w0θ + σ) = M * w0θ + M * σ := by ring
        linarith only [hr0_le, hexp, hmw, h4Mw_le_Mσ, hMσ_tiny, hh_ub])
      (by
        have hmw : M * w0θ ≤ 4 * M * w0 := (mul_le_mul_of_nonneg_left hw0θ_le hMpos.le).trans_eq (by ring)
        have hdiff : (r0 + M * (w0θ + σ)) - (r0 - M * w0θ) = 2 * (M * w0θ) + M * σ := by ring
        linarith only [hdiff, hmw, h4Mw_le_Mσ])
      (fun θ hθ => by
        have hmvt := R_star_mvt_bound (θ := θ) (θ₀ := Real.pi / 4) hδ0 hδs (hM δ ⟨hδ0, hδs⟩)
        have habs : |θ - Real.pi / 4| ≤ w0θ := by
          rw [abs_le]; dsimp only [w0θ]; constructor <;> linarith [hθ.1, hθ.2, hord.2.2.1, hord.2.2.2.1, hw0_pos]
        have h1 : M_R * |θ - Real.pi / 4| ≤ M * w0θ :=
          (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans
            (mul_le_mul_of_nonneg_left habs hMpos.le)
        have h2 := abs_le.mp hmvt
        have hσ_term : 0 ≤ M * σ := mul_nonneg hMpos.le hσ_pos.le
        constructor
        · linarith only [h2.1, h1]
        · have : M * (w0θ + σ) = M * w0θ + M * σ := by ring
          linarith only [h2.2, h1, hσ_term, this])
      (fun θ hθ => by
        have hmvt := R_star_mvt_bound (θ := θ) (θ₀ := Real.pi / 4) hδ0 hδs (hM δ ⟨hδ0, hδs⟩)
        have habs : |θ - Real.pi / 4| ≤ w0θ + σ := by
          rw [abs_le]; dsimp only [w0θ]; constructor <;> linarith [hθ.1, hθ.2, hord.2.2.1, hord.2.2.2.1, hw0_pos, hσ_pos]
        have h1 : M_R * |θ - Real.pi / 4| ≤ M * (w0θ + σ) :=
          (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans
            (mul_le_mul_of_nonneg_left habs hMpos.le)
        linarith only [(abs_le.mp hmvt).2, h1])
      (Or.inl ⟨rfl, rfl⟩) hu_cd hu_cs
  -- Combine all 7 terms!
  have h1000 := mul_le_mul_of_nonneg_left hsplit (show (0 : ℝ) ≤ 1000 by norm_num)
  rw [hA1_eq, hA2_eq, hH1_eq, hV1_eq] at h1000
  linarith only [h1000, hC1, hC2, hC0]

/-! ### Helper 3: Sector exterior lower bound (`sectorExt_energy_lower`) -/

private lemma hasCompactSupport_sq_fn {f : Plane → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => f x ^ 2) :=
  HasCompactSupport.of_support_subset_isCompact hf.isCompact fun x hx =>
    subset_tsupport f fun h0 => hx (by dsimp only; rw [h0, zero_pow two_ne_zero])

private lemma hasCompactSupport_grad_fn {f : Plane → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => ‖fderiv ℝ f x‖ ^ 2) :=
  HasCompactSupport.of_support_subset_isCompact hf.isCompact fun x hx => by
    by_contra hnot
    have hev : f =ᶠ[𝓝 x] Function.const Plane (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have h0 : fderiv ℝ f x = 0 := by rw [hev.fderiv_eq, fderiv_const]; rfl
    exact hx (by dsimp only; rw [h0, norm_zero, zero_pow two_ne_zero])

lemma measurableSet_sectorExt : MeasurableSet sectorExt := by
  have h1 : MeasurableSet {p : Plane | 1 < ‖p - notchCenter‖} :=
    (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet
  have harg_meas : Measurable (fun p : Plane => RobinDisproof.SmoothDomainMod.planeArg (p - notchCenter)) := by
    have hc0 : Continuous (fun p : Plane => (p - notchCenter) 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp (continuous_id.sub continuous_const)
    have hc1 : Continuous (fun p : Plane => (p - notchCenter) 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp (continuous_id.sub continuous_const)
    have hmap : Continuous (fun p : Plane => (⟨(p - notchCenter) 0, (p - notchCenter) 1⟩ : ℂ)) := by
      have heq : (fun p : Plane => (⟨(p - notchCenter) 0, (p - notchCenter) 1⟩ : ℂ)) =
          fun p => ((p - notchCenter) 0 : ℂ) + ((p - notchCenter) 1 : ℂ) * Complex.I := by
        funext p; apply Complex.ext <;> simp
      rw [heq]
      exact (Complex.continuous_ofReal.comp hc0).add ((Complex.continuous_ofReal.comp hc1).mul continuous_const)
    exact Complex.measurable_arg.comp hmap.measurable
  have h2 : MeasurableSet {p : Plane | RobinDisproof.SmoothDomainMod.planeArg (p - notchCenter) < θ₁} :=
    measurableSet_lt harg_meas measurable_const
  have h3 : MeasurableSet {p : Plane | θ₂ < RobinDisproof.SmoothDomainMod.planeArg (p - notchCenter)} :=
    measurableSet_lt measurable_const harg_meas
  exact h1.inter (h2.union h3)

private lemma intervalIntegral_swap_le {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : ℝ → ℝ → ℝ} (hf : IntegrableOn (Function.uncurry f) (Ioc a b ×ˢ Ioc c d) volume) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hf' : Integrable (Function.uncurry f) ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rwa [Measure.prod_restrict]
  exact MeasureTheory.integral_integral_swap hf'

lemma sectorExt_energy_lower {β : ℝ} (hβ : 1 / 2 ≤ β)
    {u : Plane → ℝ} (hu_cd : ContDiff ℝ ∞ u) (hu_cs : HasCompactSupport u) :
    (-β ^ 2 + β - 1 / 2) * (∫ x in sectorExt, u x ^ 2) ≤
      (∫ x in sectorExt, ‖fderiv ℝ u x‖ ^ 2) -
        β * ((∫ θ in (-Real.pi)..θ₁, u (notchCenter + RobinDisproof.PolarHausdorff.polarPt 1 θ) ^ 2) +
             (∫ θ in θ₂..Real.pi, u (notchCenter + RobinDisproof.PolarHausdorff.polarPt 1 θ) ^ 2)) := by
  obtain ⟨R₀, hR₀⟩ := hu_cs.isBounded.subset_ball notchCenter
  set R := max (2 : ℝ) R₀
  have hR_gt1 : 1 < R := by dsimp only [R]; linarith [le_max_left (2 : ℝ) R₀]
  have hu_zero_out : ∀ x : Plane, R ≤ ‖x - notchCenter‖ → u x = 0 := by
    intro x hx; by_contra hne
    have hmem := hR₀ (subset_tsupport u (Function.mem_support.mpr hne))
    rw [Metric.mem_ball, dist_eq_norm] at hmem
    linarith [le_max_right (2 : ℝ) R₀]
  have hdu_zero_out : ∀ x : Plane, R < ‖x - notchCenter‖ → fderiv ℝ u x = 0 := by
    intro x hx
    have hev : u =ᶠ[𝓝 x] Function.const Plane (0 : ℝ) := by
      have hopen : IsOpen {y : Plane | R < ‖y - notchCenter‖} :=
        isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact hu_zero_out y hy.le
    rw [hev.fderiv_eq, fderiv_const]; rfl
  -- Helper: polar coordinates of sectorExt integral for any continuous compactly supported F vanishing outside ball(c, R)
  have hpol_c : Continuous (fun p : ℝ × ℝ => notchCenter + RobinDisproof.PolarHausdorff.polarPt p.1 p.2) :=
    continuous_const.add (RobinDisproof.PolarHausdorff.continuous_vec2.comp
      ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
       (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))))
  have hsec_eq : ∀ {F : Plane → ℝ}, Continuous F → HasCompactSupport F →
      (∀ x, R < ‖x - notchCenter‖ → F x = 0) →
      ∫ x in sectorExt, F x =
        (∫ θ in (-Real.pi)..θ₁, ∫ r in (1 : ℝ)..R, r * F (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ)) +
        (∫ θ in θ₂..Real.pi, ∫ r in (1 : ℝ)..R, r * F (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ)) := by
    intro F hFc hFcs hF0
    rw [← integral_indicator measurableSet_sectorExt,
        integral_plane_polar_iter notchCenter _ ((hFc.integrable_of_hasCompactSupport hFcs).indicator measurableSet_sectorExt)]
    have hrad : ∀ r ∈ Ioi (0 : ℝ),
        (∫ θ in (-Real.pi)..Real.pi,
            r * sectorExt.indicator F (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ)) =
        (Ioc (1 : ℝ) R).indicator
          (fun r => (∫ θ in (-Real.pi)..θ₁, r * F (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ)) +
                    (∫ θ in θ₂..Real.pi, r * F (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ))) r := by
      intro r (hr : 0 < r)
      have hnorm : ∀ θ, ‖notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ - notchCenter‖ = r := fun θ => by
        rw [add_sub_cancel_left, RobinDisproof.PolarHausdorff.norm_polarPt_of_nonneg hr.le]
      by_cases hmem : r ∈ Ioc (1 : ℝ) R
      · rw [indicator_of_mem hmem]
        have hF_r_c : Continuous (fun θ => r * F (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ)) :=
          continuous_const.mul (hFc.comp (hpol_c.comp (continuous_const.prodMk continuous_id)))
        have harg_eq : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
            RobinDisproof.SmoothDomainMod.planeArg (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ - notchCenter) = θ := by
          intro θ hθ
          rw [add_sub_cancel_left]
          obtain ⟨k, hk⟩ := RobinDisproof.SmoothDomainMod.planeArg_polarPt hr θ
          have hlo : -Real.pi < RobinDisproof.SmoothDomainMod.planeArg (RobinDisproof.SmoothDomainMod.polarPt r θ) :=
            Complex.neg_pi_lt_arg _
          have hhi : RobinDisproof.SmoothDomainMod.planeArg (RobinDisproof.SmoothDomainMod.polarPt r θ) ≤ Real.pi :=
            Complex.arg_le_pi _
          have hk0 : k = 0 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
              nlinarith only [hk, hlo, hθ.2, hk_le, Real.pi_pos]
            · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
              nlinarith only [hk, hhi, hθ.1, hk_ge, Real.pi_pos]
          change RobinDisproof.SmoothDomainMod.planeArg (RobinDisproof.SmoothDomainMod.polarPt r θ) = θ
          rw [hk, hk0]; simp
        have hsplit_int : ∫ θ in (-Real.pi)..Real.pi,
            r * sectorExt.indicator F (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ) =
            ∫ θ in Ioo (-Real.pi) Real.pi,
              r * sectorExt.indicator F (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ) := by
          rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
        rw [hsplit_int]
        have hcongr_oo : EqOn
            (fun θ => r * sectorExt.indicator F (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ))
            (fun θ => (Ioo (-Real.pi) θ₁ ∪ Ioo θ₂ Real.pi).indicator
              (fun t => r * F (notchCenter + RobinDisproof.PolarHausdorff.polarPt r t)) θ)
            (Ioo (-Real.pi) Real.pi) := by
          intro θ hθ
          by_cases hθ_in : θ ∈ Ioo (-Real.pi) θ₁ ∪ Ioo θ₂ Real.pi
          · have hin_sec : notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ ∈ sectorExt := by
              refine ⟨by rw [hnorm]; exact hmem.1, ?_⟩
              rw [harg_eq θ hθ]
              rcases hθ_in with h1 | h2
              · exact Or.inl h1.2
              · exact Or.inr h2.1
            dsimp only; rw [indicator_of_mem hθ_in, indicator_of_mem hin_sec]
          · have hout_sec : notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ ∉ sectorExt := by
              intro hsec
              have harg := harg_eq θ hθ
              rcases hsec.2 with h1 | h2
              · rw [harg] at h1; exact hθ_in (Or.inl ⟨hθ.1, h1⟩)
              · rw [harg] at h2; exact hθ_in (Or.inr ⟨h2, hθ.2⟩)
            dsimp only; rw [indicator_of_notMem hθ_in, indicator_of_notMem hout_sec, mul_zero]
        rw [setIntegral_congr_fun measurableSet_Ioo hcongr_oo,
            setIntegral_indicator (measurableSet_Ioo.union measurableSet_Ioo),
            inter_eq_right.mpr (union_subset (Ioo_subset_Ioo le_rfl (by linarith [θ₁_bounds.2, Real.pi_gt_three]))
              (Ioo_subset_Ioo (by linarith [θ₂_bounds.1, Real.pi_gt_three]) le_rfl)),
            setIntegral_union (by rw [Set.disjoint_left]; intro t h1 h2; linarith [h1.2, h2.1, θ_gap_bounds.1])
              measurableSet_Ioo
              (hF_r_c.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
              (hF_r_c.integrableOn_Icc.mono_set Ioo_subset_Icc_self),
            setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
            ← intervalIntegral.integral_of_le (by linarith [θ₁_gt, Real.pi_gt_three]),
            ← intervalIntegral.integral_of_le (by linarith [θ₂_bounds.2, Real.pi_gt_three])]
      · rw [indicator_of_notMem hmem]
        have hzero : ∀ θ, r * sectorExt.indicator F (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ) = 0 := by
          intro θ
          simp only [mem_Ioc, not_and_or, not_le, not_lt] at hmem
          rcases hmem with hle | hgt
          · rw [indicator_of_notMem (fun h => by have := h.1; rw [hnorm] at this; linarith), mul_zero]
          · by_cases hin : notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ ∈ sectorExt
            · rw [indicator_of_mem hin, hF0 _ (by rw [hnorm]; exact hgt), mul_zero]
            · rw [indicator_of_notMem hin, mul_zero]
        simp_rw [hzero, intervalIntegral.integral_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hrad,
        setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (show Ioc (1 : ℝ) R ⊆ Ioi (0 : ℝ) from fun r hr => zero_lt_one.trans hr.1),
        ← intervalIntegral.integral_of_le hR_gt1.le]
    have hc_f : Continuous (Function.uncurry fun r θ => r * F (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ)) :=
      continuous_fst.mul (hFc.comp hpol_c)
    have hi1 : IntervalIntegrable (fun r => ∫ θ in (-Real.pi)..θ₁, r * F (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ)) volume 1 R :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_f (-Real.pi) θ₁).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun r => ∫ θ in θ₂..Real.pi, r * F (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ)) volume 1 R :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_f θ₂ Real.pi).intervalIntegrable _ _
    have hsw1 := intervalIntegral_swap_le (a := 1) (b := R) (c := -Real.pi) (d := θ₁)
      hR_gt1.le (by linarith [θ₁_gt, Real.pi_gt_three])
      (f := fun r θ => r * F (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ))
      (hc_f.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) |>.mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
    have hsw2 := intervalIntegral_swap_le (a := 1) (b := R) (c := θ₂) (d := Real.pi)
      hR_gt1.le (by linarith [θ₂_bounds.2, Real.pi_gt_three])
      (f := fun r θ => r * F (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ))
      (hc_f.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) |>.mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
    rw [intervalIntegral.integral_add hi1 hi2, hsw1, hsw2]
  -- Apply hsec_eq to u^2 and ‖fderiv u‖^2
  have hu2_eq := hsec_eq (hu_cd.continuous.pow 2) (hasCompactSupport_sq_fn hu_cs)
    (fun x hx => by change u x ^ 2 = 0; rw [hu_zero_out x hx.le, zero_pow two_ne_zero])
  have hgr_eq := hsec_eq (((hu_cd.continuous_fderiv (by simp)).norm).pow 2) (hasCompactSupport_grad_fn hu_cs)
    (fun x hx => by change ‖fderiv ℝ u x‖ ^ 2 = 0; rw [hdu_zero_out x hx, norm_zero, zero_pow two_ne_zero])
  -- Pointwise 1D radial bound for every θ!
  have h1d : ∀ θ : ℝ,
      (-β ^ 2 + β - 1 / 2) * (∫ r in (1 : ℝ)..R, r * u (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ) ^ 2) ≤
        (∫ r in (1 : ℝ)..R, r * ‖fderiv ℝ u (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ)‖ ^ 2) -
          β * u (notchCenter + RobinDisproof.PolarHausdorff.polarPt 1 θ) ^ 2 := by
    intro θ
    have hur_c : Continuous (fun r => fderiv ℝ u (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ)
        (RobinDisproof.PolarHausdorff.polarPt 1 θ)) :=
      isBoundedBilinearMap_apply.continuous.comp
        (((hu_cd.continuous_fderiv (by simp)).comp (hpol_c.comp (continuous_id.prodMk continuous_const))).prodMk
          continuous_const)
    have hrad1 := RobinDisproof.OneDim.radial_exterior_1d (r₀ := 1) (R := R) hβ le_rfl hR_gt1.le
      (fun r _ => RobinDisproof.PolarHausdorff.hasDerivAt_polar_r (hu_cd.differentiable (by simp) _))
      hur_c.continuousOn
      (hu_zero_out _ (by rw [add_sub_cancel_left, RobinDisproof.PolarHausdorff.norm_polarPt_of_nonneg (by linarith)]))
    rw [if_pos rfl] at hrad1
    have hgr_ge : ∫ r in (1 : ℝ)..R, r * (fderiv ℝ u (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ)
          (RobinDisproof.PolarHausdorff.polarPt 1 θ)) ^ 2 ≤
        ∫ r in (1 : ℝ)..R, r * ‖fderiv ℝ u (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ)‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on hR_gt1.le
        ((continuous_id.mul (hur_c.pow 2)).intervalIntegrable _ _)
        ((continuous_id.mul ((((hu_cd.continuous_fderiv (by simp)).norm).pow 2).comp
          (hpol_c.comp (continuous_id.prodMk continuous_const)))).intervalIntegrable _ _)
        (fun r hr => ?_)
      have hrpos : 0 < r := by linarith [hr.1]
      rw [norm_fderiv_sq_polar_vec hrpos.ne' (hu_cd.differentiable (by simp) _)]
      nlinarith only [hrpos, sq_nonneg (fderiv ℝ u (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ)
        (RobinDisproof.PolarHausdorff.polarPt 1 (θ + Real.pi / 2)))]
    linarith only [hrad1, hgr_ge]
  -- Integrate h1d over [-π, θ₁] and [θ₂, π]!
  have hc_u2 : Continuous (Function.uncurry fun θ r => r * u (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ) ^ 2) :=
    continuous_snd.mul ((hu_cd.continuous.comp (hpol_c.comp (continuous_snd.prodMk continuous_fst))).pow 2)
  have hc_gr : Continuous (Function.uncurry fun θ r => r * ‖fderiv ℝ u (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ)‖ ^ 2) :=
    continuous_snd.mul ((((hu_cd.continuous_fderiv (by simp)).norm).pow 2).comp
      (hpol_c.comp (continuous_snd.prodMk continuous_fst)))
  have hc_bd : Continuous (fun θ => u (notchCenter + RobinDisproof.PolarHausdorff.polarPt 1 θ) ^ 2) :=
    (hu_cd.continuous.comp (hpol_c.comp (continuous_const.prodMk continuous_id))).pow 2
  have hint_arc : ∀ {a b : ℝ}, a ≤ b →
      (-β ^ 2 + β - 1 / 2) * (∫ θ in a..b, ∫ r in (1 : ℝ)..R, r * u (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ) ^ 2) ≤
        (∫ θ in a..b, ∫ r in (1 : ℝ)..R, r * ‖fderiv ℝ u (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ)‖ ^ 2) -
          β * (∫ θ in a..b, u (notchCenter + RobinDisproof.PolarHausdorff.polarPt 1 θ) ^ 2) := by
    intro a b hab
    have hi_u := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc_u2 1 R).intervalIntegrable (μ := volume) a b
    have hi_g := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc_gr 1 R).intervalIntegrable (μ := volume) a b
    have hi_b := hc_bd.intervalIntegrable (μ := volume) a b
    have hm := intervalIntegral.integral_mono_on hab (hi_u.const_mul _) (hi_g.sub (hi_b.const_mul β)) (fun θ _ => h1d θ)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi_g (hi_b.const_mul β),
        intervalIntegral.integral_const_mul] at hm
    exact hm
  have hA1 := hint_arc (by linarith [θ₁_gt, Real.pi_gt_three] : -Real.pi ≤ θ₁)
  have hA2 := hint_arc (by linarith [θ₂_bounds.2, Real.pi_gt_three] : θ₂ ≤ Real.pi)
  have hu2_eq' : ∫ x in sectorExt, u x ^ 2 =
      (∫ θ in (-Real.pi)..θ₁, ∫ r in (1 : ℝ)..R, r * u (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ) ^ 2) +
      (∫ θ in θ₂..Real.pi, ∫ r in (1 : ℝ)..R, r * u (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ) ^ 2) := hu2_eq
  have hgr_eq' : ∫ x in sectorExt, ‖fderiv ℝ u x‖ ^ 2 =
      (∫ θ in (-Real.pi)..θ₁, ∫ r in (1 : ℝ)..R, r * ‖fderiv ℝ u (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ)‖ ^ 2) +
      (∫ θ in θ₂..Real.pi, ∫ r in (1 : ℝ)..R, r * ‖fderiv ℝ u (notchCenter + RobinDisproof.PolarHausdorff.polarPt r θ)‖ ^ 2) := hgr_eq
  rw [hu2_eq', hgr_eq']
  linarith only [hA1, hA2]

/-! ### Helper 4: 2D Horizontal & Vertical Strip Push Inequalities -/

lemma measurableSet_stripHor (w0 : ℝ) : MeasurableSet (stripHor w0) := by
  have hx : Measurable (fun p : Plane => p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous.measurable
  have hy : Measurable (fun p : Plane => p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.measurable
  exact (hx measurableSet_Ioo).inter (hy measurableSet_Ioo)

lemma measurableSet_stripVer (w0 : ℝ) : MeasurableSet (stripVer w0) := by
  have hx : Measurable (fun p : Plane => p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous.measurable
  have hy : Measurable (fun p : Plane => p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.measurable
  exact (hx measurableSet_Ioo).inter (hy measurableSet_Ioo)

lemma measurableSet_squareIn (w0 : ℝ) : MeasurableSet (squareIn w0) := by
  have hx : Measurable (fun p : Plane => p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous.measurable
  have hy : Measurable (fun p : Plane => p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.measurable
  exact (hx measurableSet_Ioo).inter (hy measurableSet_Ioo)

lemma setIntegral_rect_plane {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : Plane → ℝ} (hFc : Continuous F) :
    ∫ p in {p : Plane | p 0 ∈ Ioo a b ∧ p 1 ∈ Ioo c d}, F p =
      ∫ x in a..b, ∫ y in c..d, F (RobinDisproof.PolarHausdorff.vec2 x y) := by
  have hmeas : MeasurableSet {p : Plane | p 0 ∈ Ioo a b ∧ p 1 ∈ Ioo c d} := by
    have hx : Measurable (fun p : Plane => p 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous.measurable
    have hy : Measurable (fun p : Plane => p 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.measurable
    exact (hx measurableSet_Ioo).inter (hy measurableSet_Ioo)
  rw [RobinDisproof.PolarHausdorff.setIntegral_plane_eq_prod hmeas F]
  have himg : RobinDisproof.PolarHausdorff.planeToProd '' {p : Plane | p 0 ∈ Ioo a b ∧ p 1 ∈ Ioo c d} =
      Ioo a b ×ˢ Ioo c d := by
    ext ⟨x, y⟩; constructor
    · rintro ⟨p, hp, hpeq⟩
      have hx : p 0 = x := congrArg Prod.fst hpeq
      have hy : p 1 = y := congrArg Prod.snd hpeq
      exact ⟨hx ▸ hp.1, hy ▸ hp.2⟩
    · rintro ⟨hx, hy⟩
      refine ⟨RobinDisproof.PolarHausdorff.vec2 x y, ?_, by simp [RobinDisproof.PolarHausdorff.planeToProd]⟩
      change (RobinDisproof.PolarHausdorff.vec2 x y) 0 ∈ Ioo a b ∧ (RobinDisproof.PolarHausdorff.vec2 x y) 1 ∈ Ioo c d
      rw [RobinDisproof.PolarHausdorff.vec2_zero, RobinDisproof.PolarHausdorff.vec2_one]
      exact ⟨hx, hy⟩
  have hi_rect : IntegrableOn (fun q : ℝ × ℝ => F (RobinDisproof.PolarHausdorff.vec2 q.1 q.2))
      (Ioo a b ×ˢ Ioo c d) (volume.prod volume) :=
    (hFc.comp RobinDisproof.PolarHausdorff.continuous_vec2).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc) |>.mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [himg, Measure.volume_eq_prod, setIntegral_prod _ hi_rect,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hcd]

lemma strip_push_2d_hor {β_e w0 : ℝ} (hβe : 0 < β_e) (hw0 : 0 < w0) (hw_ub : w0 < ell / 2)
    (hη1 : β_e * w0 < 1) {u : Plane → ℝ} (hu_cd : ContDiff ℝ ∞ u) :
    let β_s := β_e / (1 - β_e * w0)
    β_e * (∫ x in w0..(ell - w0), u (RobinDisproof.PolarHausdorff.vec2 x 0) ^ 2) ≤
      β_s * (∫ x in w0..(ell - w0), u (RobinDisproof.PolarHausdorff.vec2 x w0) ^ 2) +
        ∫ p in stripHor w0, ‖fderiv ℝ u p‖ ^ 2 := by
  intro β_s
  have hη0 : 0 < β_e * w0 := mul_pos hβe hw0
  have h1d : ∀ x ∈ Icc w0 (ell - w0),
      β_e * u (RobinDisproof.PolarHausdorff.vec2 x 0) ^ 2 ≤
        β_s * u (RobinDisproof.PolarHausdorff.vec2 x w0) ^ 2 +
          ∫ y in (0 : ℝ)..w0, ‖fderiv ℝ u (RobinDisproof.PolarHausdorff.vec2 x y)‖ ^ 2 := by
    intro x _
    have huy_c : Continuous (fun y => fderiv ℝ u (RobinDisproof.PolarHausdorff.vec2 x y)
        (RobinDisproof.PolarHausdorff.vec2 0 1)) :=
      isBoundedBilinearMap_apply.continuous.comp
        (((hu_cd.continuous_fderiv (by simp)).comp
          (RobinDisproof.PolarHausdorff.continuous_vec2.comp (continuous_const.prodMk continuous_id))).prodMk
          continuous_const)
    have hsp := RobinDisproof.OneDim.strip_push (a := 0) (w := w0) (η := β_e * w0)
      hw0.le hη0 hη1
      (fun y _ => RobinDisproof.PolarHausdorff.hasDerivAt_coord_y (hu_cd.differentiable (by simp) _))
      huy_c.continuousOn
    have hmul := mul_le_mul_of_nonneg_left hsp hβe.le
    have hsimp1 : β_e * (1 / (1 - β_e * w0) * u (RobinDisproof.PolarHausdorff.vec2 x w0) ^ 2 +
        (w0 - 0) / (β_e * w0) * ∫ y in (0 : ℝ)..w0,
          (fderiv ℝ u (RobinDisproof.PolarHausdorff.vec2 x y) (RobinDisproof.PolarHausdorff.vec2 0 1)) ^ 2) =
        β_s * u (RobinDisproof.PolarHausdorff.vec2 x w0) ^ 2 +
          ∫ y in (0 : ℝ)..w0,
            (fderiv ℝ u (RobinDisproof.PolarHausdorff.vec2 x y) (RobinDisproof.PolarHausdorff.vec2 0 1)) ^ 2 := by
      dsimp only [β_s]; field_simp [hβe.ne', hw0.ne', (by linarith : 1 - β_e * w0 ≠ 0)]; ring
    have hgr_ge : ∫ y in (0 : ℝ)..w0,
        (fderiv ℝ u (RobinDisproof.PolarHausdorff.vec2 x y) (RobinDisproof.PolarHausdorff.vec2 0 1)) ^ 2 ≤
        ∫ y in (0 : ℝ)..w0, ‖fderiv ℝ u (RobinDisproof.PolarHausdorff.vec2 x y)‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on hw0.le (huy_c.pow 2 |>.intervalIntegrable _ _)
        (((((hu_cd.continuous_fderiv (by simp)).norm).pow 2).comp
          (RobinDisproof.PolarHausdorff.continuous_vec2.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
        (fun y _ => ?_)
      rw [RobinDisproof.PolarHausdorff.norm_fderiv_sq_eq]
      linarith only [sq_nonneg (fderiv ℝ u (RobinDisproof.PolarHausdorff.vec2 x y) (RobinDisproof.PolarHausdorff.vec2 1 0))]
    linarith only [hmul, hsimp1, hgr_ge]
  have hc_u0 : Continuous (fun x => u (RobinDisproof.PolarHausdorff.vec2 x 0) ^ 2) :=
    (hu_cd.continuous.comp (RobinDisproof.PolarHausdorff.continuous_vec2.comp (continuous_id.prodMk continuous_const))).pow 2
  have hc_uw : Continuous (fun x => u (RobinDisproof.PolarHausdorff.vec2 x w0) ^ 2) :=
    (hu_cd.continuous.comp (RobinDisproof.PolarHausdorff.continuous_vec2.comp (continuous_id.prodMk continuous_const))).pow 2
  have hc_gr : Continuous (Function.uncurry fun x y => ‖fderiv ℝ u (RobinDisproof.PolarHausdorff.vec2 x y)‖ ^ 2) :=
    (((hu_cd.continuous_fderiv (by simp)).norm).pow 2).comp RobinDisproof.PolarHausdorff.continuous_vec2
  have hi_gr := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc_gr 0 w0).intervalIntegrable (μ := volume) w0 (ell - w0)
  have hm := intervalIntegral.integral_mono_on (by linarith)
    ((hc_u0.intervalIntegrable _ _).const_mul β_e)
    (((hc_uw.intervalIntegrable _ _).const_mul β_s).add hi_gr) h1d
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hc_uw.intervalIntegrable _ _).const_mul β_s) hi_gr,
      intervalIntegral.integral_const_mul,
      ← setIntegral_rect_plane (a := w0) (b := ell - w0) (c := 0) (d := w0)
        (F := fun x => ‖fderiv ℝ u x‖ ^ 2)
        (by linarith) hw0.le (((hu_cd.continuous_fderiv (by simp)).norm).pow 2)] at hm
  exact hm

lemma strip_push_2d_ver {β_e w0 : ℝ} (hβe : 0 < β_e) (hw0 : 0 < w0) (hw_ub : w0 < ell / 2)
    (hη1 : β_e * w0 < 1) {u : Plane → ℝ} (hu_cd : ContDiff ℝ ∞ u) :
    let β_s := β_e / (1 - β_e * w0)
    β_e * (∫ y in w0..(ell - w0), u (RobinDisproof.PolarHausdorff.vec2 0 y) ^ 2) ≤
      β_s * (∫ y in w0..(ell - w0), u (RobinDisproof.PolarHausdorff.vec2 w0 y) ^ 2) +
        ∫ p in stripVer w0, ‖fderiv ℝ u p‖ ^ 2 := by
  intro β_s
  have hη0 : 0 < β_e * w0 := mul_pos hβe hw0
  have h1d : ∀ y ∈ Icc w0 (ell - w0),
      β_e * u (RobinDisproof.PolarHausdorff.vec2 0 y) ^ 2 ≤
        β_s * u (RobinDisproof.PolarHausdorff.vec2 w0 y) ^ 2 +
          ∫ x in (0 : ℝ)..w0, ‖fderiv ℝ u (RobinDisproof.PolarHausdorff.vec2 x y)‖ ^ 2 := by
    intro y _
    have hux_c : Continuous (fun x => fderiv ℝ u (RobinDisproof.PolarHausdorff.vec2 x y)
        (RobinDisproof.PolarHausdorff.vec2 1 0)) :=
      isBoundedBilinearMap_apply.continuous.comp
        (((hu_cd.continuous_fderiv (by simp)).comp
          (RobinDisproof.PolarHausdorff.continuous_vec2.comp (continuous_id.prodMk continuous_const))).prodMk
          continuous_const)
    have hsp := RobinDisproof.OneDim.strip_push (a := 0) (w := w0) (η := β_e * w0)
      hw0.le hη0 hη1
      (fun x _ => RobinDisproof.PolarHausdorff.hasDerivAt_coord_x (hu_cd.differentiable (by simp) _))
      hux_c.continuousOn
    have hmul := mul_le_mul_of_nonneg_left hsp hβe.le
    have hsimp1 : β_e * (1 / (1 - β_e * w0) * u (RobinDisproof.PolarHausdorff.vec2 w0 y) ^ 2 +
        (w0 - 0) / (β_e * w0) * ∫ x in (0 : ℝ)..w0,
          (fderiv ℝ u (RobinDisproof.PolarHausdorff.vec2 x y) (RobinDisproof.PolarHausdorff.vec2 1 0)) ^ 2) =
        β_s * u (RobinDisproof.PolarHausdorff.vec2 w0 y) ^ 2 +
          ∫ x in (0 : ℝ)..w0,
            (fderiv ℝ u (RobinDisproof.PolarHausdorff.vec2 x y) (RobinDisproof.PolarHausdorff.vec2 1 0)) ^ 2 := by
      dsimp only [β_s]; field_simp [hβe.ne', hw0.ne', (by linarith : 1 - β_e * w0 ≠ 0)]; ring
    have hgr_ge : ∫ x in (0 : ℝ)..w0,
        (fderiv ℝ u (RobinDisproof.PolarHausdorff.vec2 x y) (RobinDisproof.PolarHausdorff.vec2 1 0)) ^ 2 ≤
        ∫ x in (0 : ℝ)..w0, ‖fderiv ℝ u (RobinDisproof.PolarHausdorff.vec2 x y)‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on hw0.le (hux_c.pow 2 |>.intervalIntegrable _ _)
        (((((hu_cd.continuous_fderiv (by simp)).norm).pow 2).comp
          (RobinDisproof.PolarHausdorff.continuous_vec2.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _)
        (fun x _ => ?_)
      rw [RobinDisproof.PolarHausdorff.norm_fderiv_sq_eq]
      linarith only [sq_nonneg (fderiv ℝ u (RobinDisproof.PolarHausdorff.vec2 x y) (RobinDisproof.PolarHausdorff.vec2 0 1))]
    linarith only [hmul, hsimp1, hgr_ge]
  have hc_u0 : Continuous (fun y => u (RobinDisproof.PolarHausdorff.vec2 0 y) ^ 2) :=
    (hu_cd.continuous.comp (RobinDisproof.PolarHausdorff.continuous_vec2.comp (continuous_const.prodMk continuous_id))).pow 2
  have hc_uw : Continuous (fun y => u (RobinDisproof.PolarHausdorff.vec2 w0 y) ^ 2) :=
    (hu_cd.continuous.comp (RobinDisproof.PolarHausdorff.continuous_vec2.comp (continuous_const.prodMk continuous_id))).pow 2
  have hc_gr_yx : Continuous (Function.uncurry fun y x => ‖fderiv ℝ u (RobinDisproof.PolarHausdorff.vec2 x y)‖ ^ 2) :=
    (((hu_cd.continuous_fderiv (by simp)).norm).pow 2).comp
      (RobinDisproof.PolarHausdorff.continuous_vec2.comp (continuous_snd.prodMk continuous_fst))
  have hi_gr := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc_gr_yx 0 w0).intervalIntegrable (μ := volume) w0 (ell - w0)
  have hm := intervalIntegral.integral_mono_on (by linarith)
    ((hc_u0.intervalIntegrable _ _).const_mul β_e)
    (((hc_uw.intervalIntegrable _ _).const_mul β_s).add hi_gr) h1d
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hc_uw.intervalIntegrable _ _).const_mul β_s) hi_gr,
      intervalIntegral.integral_const_mul] at hm
  have hswap : (∫ y in w0..(ell - w0), ∫ x in (0 : ℝ)..w0, ‖fderiv ℝ u (RobinDisproof.PolarHausdorff.vec2 x y)‖ ^ 2) =
      ∫ p in stripVer w0, ‖fderiv ℝ u p‖ ^ 2 := by
    dsimp only [stripVer]
    rw [setIntegral_rect_plane (a := 0) (b := w0) (c := w0) (d := ell - w0)
          (F := fun x => ‖fderiv ℝ u x‖ ^ 2)
          hw0.le (by linarith) (((hu_cd.continuous_fderiv (by simp)).norm).pow 2)]
    exact intervalIntegral_swap_le (by linarith) hw0.le
      (hc_gr_yx.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) |>.mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
  rw [hswap] at hm
  exact hm

end RobinDisproof.NotchEnergy
end

section
open MeasureTheory Set Filter Topology Real
open scoped ContDiff ENNReal NNReal

namespace RobinDisproof.FinalDisproof

open RobinDisproof.NotchedRadius
open RobinDisproof.NotchGeom
open RobinDisproof.NotchEnergy

abbrev Plane := OMA.S_arxiv_2610_34320.Plane

/-! ### Part 1: Elementary `tanh` lower bound & 2D inner-square lower bound -/

lemma tanh_lower_of_ge_19 {x : ℝ} (hx : 19 ≤ x) :
    1 - 1 / 1000000 ≤ Real.tanh x := by
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hexpm_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hden_pos : 0 < Real.exp x + Real.exp (-x) := by linarith
  have htanh_eq : Real.tanh x = 1 - 2 * Real.exp (-x) / (Real.exp x + Real.exp (-x)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    field_simp [hden_pos.ne']; ring
  rw [htanh_eq]
  have hfrac_le : 2 * Real.exp (-x) / (Real.exp x + Real.exp (-x)) ≤ 2 / Real.exp (2 * x) := by
    have heq : 2 / Real.exp (2 * x) = 2 * Real.exp (-x) / Real.exp x := by
      rw [show (2 : ℝ) * x = x + x by ring, Real.exp_add, Real.exp_neg]
      field_simp [hexp_pos.ne']
    rw [heq]
    exact div_le_div_of_nonneg_left (by positivity) hexp_pos (by linarith)
  have hexp38 : (2000000 : ℝ) ≤ Real.exp (2 * x) := by
    have h1 : (1 + 19 / 5 : ℝ) ≤ Real.exp (19 / 5) := by linarith [Real.add_one_le_exp (19 / 5 : ℝ)]
    have h2 : (1 + 19 / 5 : ℝ) ^ 10 ≤ Real.exp (19 / 5) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) h1 10
    have h3 : Real.exp (19 / 5) ^ 10 = Real.exp 38 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h4 : Real.exp 38 ≤ Real.exp (2 * x) := Real.exp_le_exp.mpr (by linarith)
    have h5 : (2000000 : ℝ) ≤ (1 + 19 / 5 : ℝ) ^ 10 := by norm_num
    linarith only [h2, h3, h4, h5]
  have h2div : 2 / Real.exp (2 * x) ≤ 1 / 1000000 := by
    rw [div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]; linarith only [hexp38]
  linarith only [hfrac_le, h2div]

private lemma intervalIntegral_swap_sq {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    (∫ x in a..b, ∫ y in a..b, f x y) = ∫ y in a..b, ∫ x in a..b, f x y := by
  simp_rw [intervalIntegral.integral_of_le hab]
  have hi : Integrable (Function.uncurry f) ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
    rw [Measure.prod_restrict]
    exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) |>.mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hi

lemma squareIn_energy_lower {w0 β_s : ℝ} (hw0 : 0 < w0) (hw_ub : w0 < 1 / 10000)
    (_hβs_nn : 0 ≤ β_s) (hβs_le : β_s ≤ 1000 + 1 / 100)
    {u : Plane → ℝ} (hu_cd : ContDiff ℝ ∞ u)
    (hmean : ∫ y in w0..(ell - w0), ∫ x in w0..(ell - w0),
      Real.cosh (1001 * ((ell - w0) - x)) * Real.cosh (1001 * ((ell - w0) - y)) *
        u (RobinDisproof.PolarHausdorff.vec2 x y) = 0) :
    let a := w0
    let b := ell - w0
    (-(1001 : ℝ) ^ 2 + 9 / (4 * (b - a) ^ 2)) * (∫ p in squareIn w0, u p ^ 2) ≤
      (∫ p in squareIn w0, ‖fderiv ℝ u p‖ ^ 2) -
        β_s * ((∫ x in a..b, u (RobinDisproof.PolarHausdorff.vec2 x a) ^ 2) +
               (∫ y in a..b, u (RobinDisproof.PolarHausdorff.vec2 a y) ^ 2)) := by
  intro a b
  set k : ℝ := 1001
  have hk : 0 < k := by norm_num
  have hell : ell = 1 / 50 := rfl
  have hab : a < b := by dsimp only [a, b]; linarith
  have hktanh : β_s ≤ k * Real.tanh (k * (b - a)) := by
    have h19 : 19 ≤ k * (b - a) := by dsimp only [k, a, b]; linarith
    have ht := tanh_lower_of_ge_19 h19
    have hm : k * (1 - 1 / 1000000) ≤ k * Real.tanh (k * (b - a)) :=
      mul_le_mul_of_nonneg_left ht hk.le
    dsimp only [k] at hm ⊢; linarith
  let ψ : ℝ → ℝ := fun t => Real.cosh (k * (b - t))
  have hψc : Continuous ψ := Real.continuous_cosh.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hψpos : ∀ t, 0 < ψ t := fun t => Real.cosh_pos _
  have hψd : ∀ t, HasDerivAt ψ (-k * Real.sinh (k * (b - t))) t := by
    intro t
    have hi : HasDerivAt (fun s => k * (b - s)) (-k) t := by
      simpa using ((hasDerivAt_const t b).sub (hasDerivAt_id t)).const_mul k
    have hc := (Real.hasDerivAt_cosh (k * (b - t))).comp t hi
    exact hc.congr_deriv (by ring)
  let ux : ℝ × ℝ → ℝ := fun p => fderiv ℝ u (RobinDisproof.PolarHausdorff.vec2 p.1 p.2)
    (RobinDisproof.PolarHausdorff.vec2 1 0)
  let uy : ℝ × ℝ → ℝ := fun p => fderiv ℝ u (RobinDisproof.PolarHausdorff.vec2 p.1 p.2)
    (RobinDisproof.PolarHausdorff.vec2 0 1)
  have hux_c : Continuous ux :=
    isBoundedBilinearMap_apply.continuous.comp
      (((hu_cd.continuous_fderiv (by simp)).comp RobinDisproof.PolarHausdorff.continuous_vec2).prodMk continuous_const)
  have huy_c : Continuous uy :=
    isBoundedBilinearMap_apply.continuous.comp
      (((hu_cd.continuous_fderiv (by simp)).comp RobinDisproof.PolarHausdorff.continuous_vec2).prodMk continuous_const)
  let w : ℝ × ℝ → ℝ := fun p => u (RobinDisproof.PolarHausdorff.vec2 p.1 p.2) / (ψ p.1 * ψ p.2)
  let wx : ℝ × ℝ → ℝ := fun p =>
    (ux p * ψ p.1 + k * Real.sinh (k * (b - p.1)) * u (RobinDisproof.PolarHausdorff.vec2 p.1 p.2)) /
      (ψ p.1 ^ 2 * ψ p.2)
  let wy : ℝ × ℝ → ℝ := fun p =>
    (uy p * ψ p.2 + k * Real.sinh (k * (b - p.2)) * u (RobinDisproof.PolarHausdorff.vec2 p.1 p.2)) /
      (ψ p.1 * ψ p.2 ^ 2)
  have hdx : ∀ x y, HasDerivAt (fun t => w (t, y)) (wx (x, y)) x := by
    intro x y
    have h1 : HasDerivAt (fun t => u (RobinDisproof.PolarHausdorff.vec2 t y)) (ux (x, y)) x :=
      RobinDisproof.PolarHausdorff.hasDerivAt_coord_x (hu_cd.differentiable (by simp) _)
    have h2 : HasDerivAt (fun t => ψ t * ψ y) (-k * Real.sinh (k * (b - x)) * ψ y) x :=
      (hψd x).mul_const (ψ y)
    have hq := h1.div h2 (mul_pos (hψpos x) (hψpos y)).ne'
    refine hq.congr_deriv ?_
    dsimp only [wx]; field_simp [(hψpos x).ne', (hψpos y).ne']; ring
  have hdy : ∀ x y, HasDerivAt (fun t => w (x, t)) (wy (x, y)) y := by
    intro x y
    have h1 : HasDerivAt (fun t => u (RobinDisproof.PolarHausdorff.vec2 x t)) (uy (x, y)) y :=
      RobinDisproof.PolarHausdorff.hasDerivAt_coord_y (hu_cd.differentiable (by simp) _)
    have h2 : HasDerivAt (fun t => ψ x * ψ t) (ψ x * (-k * Real.sinh (k * (b - y)))) y :=
      (hψd y).const_mul (ψ x)
    have hq := h1.div h2 (mul_pos (hψpos x) (hψpos y)).ne'
    refine hq.congr_deriv ?_
    dsimp only [wy]; field_simp [(hψpos x).ne', (hψpos y).ne']; ring
  have huc : Continuous (fun p : ℝ × ℝ => u (RobinDisproof.PolarHausdorff.vec2 p.1 p.2)) :=
    hu_cd.continuous.comp RobinDisproof.PolarHausdorff.continuous_vec2
  have hwc : Continuous w :=
    huc.div ((hψc.comp continuous_fst).mul (hψc.comp continuous_snd))
      (fun p => (mul_pos (hψpos p.1) (hψpos p.2)).ne')
  have hsh_c : Continuous (fun t => Real.sinh (k * (b - t))) :=
    Real.continuous_sinh.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hwxc : Continuous wx :=
    ((hux_c.mul (hψc.comp continuous_fst)).add
      ((continuous_const.mul (hsh_c.comp continuous_fst)).mul huc)).div
      (((hψc.comp continuous_fst).pow 2).mul (hψc.comp continuous_snd))
      (fun p => (mul_pos (pow_pos (hψpos p.1) 2) (hψpos p.2)).ne')
  have hwyc : Continuous wy :=
    ((huy_c.mul (hψc.comp continuous_snd)).add
      ((continuous_const.mul (hsh_c.comp continuous_snd)).mul huc)).div
      ((hψc.comp continuous_fst).mul ((hψc.comp continuous_snd).pow 2))
      (fun p => (mul_pos (hψpos p.1) (pow_pos (hψpos p.2) 2)).ne')
  -- Apply weighted_poincare_2d_square!
  have hmean_w : ∫ y in a..b, ∫ x in a..b, ψ x ^ 2 * ψ y ^ 2 * w (x, y) = 0 := by
    rw [← hmean]
    refine intervalIntegral.integral_congr fun y _ => intervalIntegral.integral_congr fun x _ => ?_
    dsimp only [w, ψ, k, b]; field_simp [(hψpos x).ne', (hψpos y).ne']
  have hpoinc := RobinDisproof.OneDim.weighted_poincare_2d_square hab hk hdx hdy hwc hwxc hwyc hmean_w
  dsimp only at hpoinc
  -- Convert ψ x^2 * ψ y^2 * w (x, y)^2 = u (vec2 x y)^2
  have hpoinc_u2 : (∫ y in a..b, ∫ x in a..b, ψ x ^ 2 * ψ y ^ 2 * w (x, y) ^ 2) =
      ∫ y in a..b, ∫ x in a..b, u (RobinDisproof.PolarHausdorff.vec2 x y) ^ 2 := by
    refine intervalIntegral.integral_congr fun y _ => intervalIntegral.integral_congr fun x _ => ?_
    dsimp only [w]; field_simp [(hψpos x).ne', (hψpos y).ne']
  -- 1D cosh ground state in x, integrated in y
  have hgs_x : (∫ y in a..b, ∫ x in a..b, ux (x, y) ^ 2) -
      k * Real.tanh (k * (b - a)) * (∫ y in a..b, u (RobinDisproof.PolarHausdorff.vec2 a y) ^ 2) =
      (∫ y in a..b, ∫ x in a..b, ψ x ^ 2 * ψ y ^ 2 * wx (x, y) ^ 2) -
        k ^ 2 * (∫ y in a..b, ∫ x in a..b, u (RobinDisproof.PolarHausdorff.vec2 x y) ^ 2) := by
    have hpt : ∀ y : ℝ,
        (∫ x in a..b, ux (x, y) ^ 2) - k * Real.tanh (k * (b - a)) * u (RobinDisproof.PolarHausdorff.vec2 a y) ^ 2 =
        (∫ x in a..b, ψ x ^ 2 * ψ y ^ 2 * wx (x, y) ^ 2) -
          k ^ 2 * (∫ x in a..b, u (RobinDisproof.PolarHausdorff.vec2 x y) ^ 2) := by
      intro y
      have h1 := RobinDisproof.OneDim.cosh_ground_state_1d hab.le hk
        (g := fun x => u (RobinDisproof.PolarHausdorff.vec2 x y))
        (g' := fun x => ux (x, y))
        (fun x _ => RobinDisproof.PolarHausdorff.hasDerivAt_coord_x (hu_cd.differentiable (by simp) _))
        (hux_c.comp (continuous_id.prodMk continuous_const)).continuousOn
      rw [h1]
      congr 1
      refine intervalIntegral.integral_congr fun x _ => ?_
      dsimp only [wx, ψ]; field_simp [(hψpos x).ne', (hψpos y).ne']
    have hc_ux : Continuous (Function.uncurry fun y x => ux (x, y) ^ 2) :=
      (hux_c.comp (continuous_snd.prodMk continuous_fst)).pow 2
    have hi_ux : IntervalIntegrable (fun y => ∫ x in a..b, ux (x, y) ^ 2) volume a b :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc_ux a b).intervalIntegrable _ _
    have hi_bd : IntervalIntegrable (fun y => u (RobinDisproof.PolarHausdorff.vec2 a y) ^ 2) volume a b :=
      ((huc.comp (continuous_const.prodMk continuous_id)).pow 2).intervalIntegrable _ _
    have hc_wx : Continuous (Function.uncurry fun y x => ψ x ^ 2 * ψ y ^ 2 * wx (x, y) ^ 2) :=
      (((hψc.comp continuous_snd).pow 2).mul ((hψc.comp continuous_fst).pow 2)).mul
        ((hwxc.comp (continuous_snd.prodMk continuous_fst)).pow 2)
    have hi_wx : IntervalIntegrable (fun y => ∫ x in a..b, ψ x ^ 2 * ψ y ^ 2 * wx (x, y) ^ 2) volume a b :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc_wx a b).intervalIntegrable _ _
    have hc_u2 : Continuous (Function.uncurry fun y x => u (RobinDisproof.PolarHausdorff.vec2 x y) ^ 2) :=
      (huc.comp (continuous_snd.prodMk continuous_fst)).pow 2
    have hi_u2 : IntervalIntegrable (fun y => ∫ x in a..b, u (RobinDisproof.PolarHausdorff.vec2 x y) ^ 2) volume a b :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc_u2 a b).intervalIntegrable _ _
    have hint := intervalIntegral.integral_congr (a := a) (b := b) (μ := volume) (fun y _ => hpt y)
    rw [intervalIntegral.integral_sub hi_ux (hi_bd.const_mul _),
        intervalIntegral.integral_sub hi_wx (hi_u2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
    exact hint
  -- 1D cosh ground state in y, integrated in x, then swapped to (∫ y, ∫ x)
  have hgs_y : (∫ y in a..b, ∫ x in a..b, uy (x, y) ^ 2) -
      k * Real.tanh (k * (b - a)) * (∫ x in a..b, u (RobinDisproof.PolarHausdorff.vec2 x a) ^ 2) =
      (∫ y in a..b, ∫ x in a..b, ψ x ^ 2 * ψ y ^ 2 * wy (x, y) ^ 2) -
        k ^ 2 * (∫ y in a..b, ∫ x in a..b, u (RobinDisproof.PolarHausdorff.vec2 x y) ^ 2) := by
    have hpt : ∀ x : ℝ,
        (∫ y in a..b, uy (x, y) ^ 2) - k * Real.tanh (k * (b - a)) * u (RobinDisproof.PolarHausdorff.vec2 x a) ^ 2 =
        (∫ y in a..b, ψ x ^ 2 * ψ y ^ 2 * wy (x, y) ^ 2) -
          k ^ 2 * (∫ y in a..b, u (RobinDisproof.PolarHausdorff.vec2 x y) ^ 2) := by
      intro x
      have h1 := RobinDisproof.OneDim.cosh_ground_state_1d hab.le hk
        (g := fun y => u (RobinDisproof.PolarHausdorff.vec2 x y))
        (g' := fun y => uy (x, y))
        (fun y _ => RobinDisproof.PolarHausdorff.hasDerivAt_coord_y (hu_cd.differentiable (by simp) _))
        (huy_c.comp (continuous_const.prodMk continuous_id)).continuousOn
      rw [h1]
      congr 1
      refine intervalIntegral.integral_congr fun y _ => ?_
      dsimp only [wy, ψ]; field_simp [(hψpos x).ne', (hψpos y).ne']
    have hc_uy : Continuous (Function.uncurry fun x y => uy (x, y) ^ 2) := huy_c.pow 2
    have hi_uy : IntervalIntegrable (fun x => ∫ y in a..b, uy (x, y) ^ 2) volume a b :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc_uy a b).intervalIntegrable _ _
    have hi_bd : IntervalIntegrable (fun x => u (RobinDisproof.PolarHausdorff.vec2 x a) ^ 2) volume a b :=
      ((huc.comp (continuous_id.prodMk continuous_const)).pow 2).intervalIntegrable _ _
    have hc_wy : Continuous (Function.uncurry fun x y => ψ x ^ 2 * ψ y ^ 2 * wy (x, y) ^ 2) :=
      (((hψc.comp continuous_fst).pow 2).mul ((hψc.comp continuous_snd).pow 2)).mul (hwyc.pow 2)
    have hi_wy : IntervalIntegrable (fun x => ∫ y in a..b, ψ x ^ 2 * ψ y ^ 2 * wy (x, y) ^ 2) volume a b :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc_wy a b).intervalIntegrable _ _
    have hc_u2xy : Continuous (Function.uncurry fun x y => u (RobinDisproof.PolarHausdorff.vec2 x y) ^ 2) := huc.pow 2
    have hi_u2 : IntervalIntegrable (fun x => ∫ y in a..b, u (RobinDisproof.PolarHausdorff.vec2 x y) ^ 2) volume a b :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc_u2xy a b).intervalIntegrable _ _
    have hint := intervalIntegral.integral_congr (a := a) (b := b) (μ := volume) (fun x _ => hpt x)
    rw [intervalIntegral.integral_sub hi_uy (hi_bd.const_mul _),
        intervalIntegral.integral_sub hi_wy (hi_u2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
    rw [intervalIntegral_swap_sq hab.le hc_uy,
        intervalIntegral_swap_sq hab.le hc_wy,
        intervalIntegral_swap_sq hab.le hc_u2xy] at hint
    exact hint
  -- Combine sums!
  have hsum_wxwy : (∫ y in a..b, ∫ x in a..b, ψ x ^ 2 * ψ y ^ 2 * (wx (x, y) ^ 2 + wy (x, y) ^ 2)) =
      (∫ y in a..b, ∫ x in a..b, ψ x ^ 2 * ψ y ^ 2 * wx (x, y) ^ 2) +
      (∫ y in a..b, ∫ x in a..b, ψ x ^ 2 * ψ y ^ 2 * wy (x, y) ^ 2) := by
    have hpt : ∀ y : ℝ,
        (∫ x in a..b, ψ x ^ 2 * ψ y ^ 2 * (wx (x, y) ^ 2 + wy (x, y) ^ 2)) =
        (∫ x in a..b, ψ x ^ 2 * ψ y ^ 2 * wx (x, y) ^ 2) +
        (∫ x in a..b, ψ x ^ 2 * ψ y ^ 2 * wy (x, y) ^ 2) := by
      intro y
      have h1 : IntervalIntegrable (fun x => ψ x ^ 2 * ψ y ^ 2 * wx (x, y) ^ 2) volume a b :=
        ((((hψc.pow 2).mul continuous_const).mul ((hwxc.comp (continuous_id.prodMk continuous_const)).pow 2))).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun x => ψ x ^ 2 * ψ y ^ 2 * wy (x, y) ^ 2) volume a b :=
        ((((hψc.pow 2).mul continuous_const).mul ((hwyc.comp (continuous_id.prodMk continuous_const)).pow 2))).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add h1 h2]
      exact intervalIntegral.integral_congr fun x _ => by ring
    have hc1 : Continuous (Function.uncurry fun y x => ψ x ^ 2 * ψ y ^ 2 * wx (x, y) ^ 2) :=
      (((hψc.comp continuous_snd).pow 2).mul ((hψc.comp continuous_fst).pow 2)).mul
        ((hwxc.comp (continuous_snd.prodMk continuous_fst)).pow 2)
    have hc2 : Continuous (Function.uncurry fun y x => ψ x ^ 2 * ψ y ^ 2 * wy (x, y) ^ 2) :=
      (((hψc.comp continuous_snd).pow 2).mul ((hψc.comp continuous_fst).pow 2)).mul
        ((hwyc.comp (continuous_snd.prodMk continuous_fst)).pow 2)
    have hi1 : IntervalIntegrable (fun y => ∫ x in a..b, ψ x ^ 2 * ψ y ^ 2 * wx (x, y) ^ 2) volume a b :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc1 a b).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun y => ∫ x in a..b, ψ x ^ 2 * ψ y ^ 2 * wy (x, y) ^ 2) volume a b :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc2 a b).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr (fun y _ => hpt y), intervalIntegral.integral_add hi1 hi2]
  have hsum_grad : (∫ p in squareIn w0, ‖fderiv ℝ u p‖ ^ 2) =
      (∫ y in a..b, ∫ x in a..b, ux (x, y) ^ 2) + (∫ y in a..b, ∫ x in a..b, uy (x, y) ^ 2) := by
    have hc_gr_xy : Continuous (Function.uncurry fun x y => ‖fderiv ℝ u (RobinDisproof.PolarHausdorff.vec2 x y)‖ ^ 2) :=
      (((hu_cd.continuous_fderiv (by simp)).norm).pow 2).comp RobinDisproof.PolarHausdorff.continuous_vec2
    dsimp only [squareIn]
    rw [setIntegral_rect_plane (F := fun p => ‖fderiv ℝ u p‖ ^ 2) hab.le hab.le (((hu_cd.continuous_fderiv (by simp)).norm).pow 2),
        intervalIntegral_swap_sq hab.le hc_gr_xy]
    have hpt : ∀ y : ℝ,
        (∫ x in a..b, ‖fderiv ℝ u (RobinDisproof.PolarHausdorff.vec2 x y)‖ ^ 2) =
        (∫ x in a..b, ux (x, y) ^ 2) + (∫ x in a..b, uy (x, y) ^ 2) := by
      intro y
      have h1 : IntervalIntegrable (fun x => ux (x, y) ^ 2) volume a b :=
        ((hux_c.comp (continuous_id.prodMk continuous_const)).pow 2).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun x => uy (x, y) ^ 2) volume a b :=
        ((huy_c.comp (continuous_id.prodMk continuous_const)).pow 2).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add h1 h2]
      exact intervalIntegral.integral_congr fun x _ => RobinDisproof.PolarHausdorff.norm_fderiv_sq_eq u _
    have hc1 : Continuous (Function.uncurry fun y x => ux (x, y) ^ 2) :=
      (hux_c.comp (continuous_snd.prodMk continuous_fst)).pow 2
    have hc2 : Continuous (Function.uncurry fun y x => uy (x, y) ^ 2) :=
      (huy_c.comp (continuous_snd.prodMk continuous_fst)).pow 2
    have hi1 : IntervalIntegrable (fun y => ∫ x in a..b, ux (x, y) ^ 2) volume a b :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc1 a b).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun y => ∫ x in a..b, uy (x, y) ^ 2) volume a b :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc2 a b).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr (fun y _ => hpt y), intervalIntegral.integral_add hi1 hi2]
  have hu2_sq : (∫ p in squareIn w0, u p ^ 2) =
      ∫ y in a..b, ∫ x in a..b, u (RobinDisproof.PolarHausdorff.vec2 x y) ^ 2 := by
    have hc_u2xy : Continuous (Function.uncurry fun x y => u (RobinDisproof.PolarHausdorff.vec2 x y) ^ 2) := huc.pow 2
    dsimp only [squareIn]
    rw [setIntegral_rect_plane (F := fun p => u p ^ 2) hab.le hab.le (hu_cd.continuous.pow 2),
        intervalIntegral_swap_sq hab.le hc_u2xy]
  have hbd_nn : 0 ≤ (∫ x in a..b, u (RobinDisproof.PolarHausdorff.vec2 x a) ^ 2) +
      (∫ y in a..b, u (RobinDisproof.PolarHausdorff.vec2 a y) ^ 2) :=
    add_nonneg (intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _)
      (intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _)
  have hβ_drop := mul_le_mul_of_nonneg_right hktanh hbd_nn
  rw [hpoinc_u2, hsum_wxwy] at hpoinc
  rw [hsum_grad, hu2_sq]
  dsimp only [k] at hpoinc hgs_x hgs_y hβ_drop ⊢
  linarith only [hpoinc, hgs_x, hgs_y, hβ_drop]

/-! ### Part 2: Nonemptiness of the admissible 2D subspace set for `Ω_star` -/

lemma notched_exists_admissible_subspace {δ : ℝ} (hδ0 : 0 < δ) (hδs : δ < 1 / 1000) :
    let Ω := RobinDisproof.SmoothDomainMod.polarDomain notchCenter (R_star δ)
    let ext := OMA.S_arxiv_2610_34320.exterior Ω
    ∃ W : Submodule ℝ (Plane → ℝ),
      Module.Finite ℝ W ∧ Module.finrank ℝ W = 2 ∧
      (∀ u ∈ W, ContDiff ℝ ∞ u ∧ HasCompactSupport u) ∧
      Function.Injective (fun u : W => ext.domRestrict u.val) := by
  intro Ω ext
  set p1 : Plane := notchCenter + RobinDisproof.PolarHausdorff.vec2 4 0
  set p2 : Plane := notchCenter + RobinDisproof.PolarHausdorff.vec2 8 0
  let φ : Plane → Plane → ℝ := fun q x => Real.smoothTransition (1 - ‖x - q‖ ^ 2)
  have hφ_cd : ∀ q : Plane, ContDiff ℝ ∞ (φ q) := by
    intro q
    have hnorm2 : ContDiff ℝ ∞ (fun x : Plane => ‖x - q‖ ^ 2) := by
      have heq : (fun x : Plane => ‖x - q‖ ^ 2) = fun x => (x 0 - q 0) ^ 2 + (x 1 - q 1) ^ 2 := by
        ext x; rw [RobinDisproof.PolarHausdorff.norm_plane_sq]; rfl
      rw [heq]
      have h0 : ContDiff ℝ ∞ (fun x : Plane => x 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Plane →L[ℝ] ℝ).contDiff
      have h1 : ContDiff ℝ ∞ (fun x : Plane => x 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff
      exact ((h0.sub contDiff_const).pow 2).add ((h1.sub contDiff_const).pow 2)
    exact Real.smoothTransition.contDiff.comp (contDiff_const.sub hnorm2)
  have hφ_cs : ∀ q : Plane, HasCompactSupport (φ q) := by
    intro q
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall q 1) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra hgt; push Not at hgt
    have h0 : φ q x = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith only [hgt])
    exact hx h0
  have hp1_mem : p1 ∈ ext := by
    have h1 : 1 < ‖p1 - notchCenter‖ := by
      dsimp only [p1]; rw [add_sub_cancel_left, RobinDisproof.PolarHausdorff.norm_vec2]; norm_num
    have h2 : R_star δ (RobinDisproof.SmoothDomainMod.planeArg (p1 - notchCenter)) ≤ 1 :=
      (R_star_bounds hδ0 hδs _).2
    have hcd := R_star_contDiff hδ0 hδs
    have hcl := RobinDisproof.SmoothDomainMod.polarDomain_closure (c := notchCenter)
      hcd (R_star_periodic δ) (fun t => by linarith [(R_star_bounds hδ0 hδs t).1])
    rw [show ext = (closure Ω)ᶜ from rfl, mem_compl_iff, hcl, mem_ofPred_eq]
    push Not
    refine ⟨fun h => by rw [h, sub_self, norm_zero] at h1; linarith, h2.trans_lt h1⟩
  have hp2_mem : p2 ∈ ext := by
    have h1 : 1 < ‖p2 - notchCenter‖ := by
      dsimp only [p2]; rw [add_sub_cancel_left, RobinDisproof.PolarHausdorff.norm_vec2]; norm_num
    have h2 : R_star δ (RobinDisproof.SmoothDomainMod.planeArg (p2 - notchCenter)) ≤ 1 :=
      (R_star_bounds hδ0 hδs _).2
    have hcd := R_star_contDiff hδ0 hδs
    have hcl := RobinDisproof.SmoothDomainMod.polarDomain_closure (c := notchCenter)
      hcd (R_star_periodic δ) (fun t => by linarith [(R_star_bounds hδ0 hδs t).1])
    rw [show ext = (closure Ω)ᶜ from rfl, mem_compl_iff, hcl, mem_ofPred_eq]
    push Not
    refine ⟨fun h => by rw [h, sub_self, norm_zero] at h1; linarith, h2.trans_lt h1⟩
  have h11 : φ p1 p1 = 1 := by simp [φ, Real.smoothTransition.one_of_one_le]
  have h22 : φ p2 p2 = 1 := by simp [φ, Real.smoothTransition.one_of_one_le]
  have hdist12 : ‖p1 - p2‖ ^ 2 = 16 := by
    have hsub : p1 - p2 = RobinDisproof.PolarHausdorff.vec2 (-4) 0 := by
      ext i; fin_cases i
      · change (notchCenter 0 + (RobinDisproof.PolarHausdorff.vec2 4 0) 0) -
          (notchCenter 0 + (RobinDisproof.PolarHausdorff.vec2 8 0) 0) =
          (RobinDisproof.PolarHausdorff.vec2 (-4) 0) 0
        simp only [RobinDisproof.PolarHausdorff.vec2_zero]; ring
      · change (notchCenter 1 + (RobinDisproof.PolarHausdorff.vec2 4 0) 1) -
          (notchCenter 1 + (RobinDisproof.PolarHausdorff.vec2 8 0) 1) =
          (RobinDisproof.PolarHausdorff.vec2 (-4) 0) 1
        simp only [RobinDisproof.PolarHausdorff.vec2_one]; ring
    rw [hsub, RobinDisproof.PolarHausdorff.norm_vec2_sq]; norm_num
  have h12 : φ p1 p2 = 0 := by
    dsimp only [φ]; rw [norm_sub_rev, hdist12]; exact Real.smoothTransition.zero_of_nonpos (by norm_num)
  have h21 : φ p2 p1 = 0 := by
    dsimp only [φ]; rw [hdist12]; exact Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hlin_ext : ∀ a b : ℝ, (∀ x ∈ ext, (a • φ p1 + b • φ p2) x = 0) → a = 0 ∧ b = 0 := by
    intro a b hz
    have h1 := hz p1 hp1_mem
    have h2 := hz p2 hp2_mem
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h11, h21, h12, h22, mul_one, mul_zero,
      add_zero, zero_add] at h1 h2
    exact ⟨h1, h2⟩
  let W : Submodule ℝ (Plane → ℝ) := Submodule.span ℝ ({φ p1, φ p2} : Set (Plane → ℝ))
  have hW_mem : ∀ v ∈ W, ∃ a b : ℝ, v = a • φ p1 + b • φ p2 := by
    intro v hv; rcases Submodule.mem_span_pair.mp hv with ⟨a, b, hab⟩; exact ⟨a, b, hab.symm⟩
  have hli : LinearIndependent ℝ ![φ p1, φ p2] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    obtain ⟨h0, h1⟩ := hlin_ext (c 0) (c 1) (fun x _ => by rw [hc]; rfl)
    fin_cases i <;> assumption
  refine ⟨W, Module.Finite.span_of_finite ℝ (Set.toFinite _), ?_, ?_, ?_⟩
  · have hspan : W = Submodule.span ℝ (Set.range ![φ p1, φ p2]) := by
      dsimp only [W]; congr 1; ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
    rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
  · intro u hu; obtain ⟨a, b, rfl⟩ := hW_mem u hu
    refine ⟨((hφ_cd p1).const_smul a).add ((hφ_cd p2).const_smul b), ?_⟩
    refine HasCompactSupport.of_support_subset_isCompact
      ((hφ_cs p1).isCompact.union (hφ_cs p2).isCompact) fun x hx => by
        by_contra hnot
        have h1 : φ p1 x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot (Or.inl h))
        have h2 : φ p2 x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot (Or.inr h))
        exact hx (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2, mul_zero, add_zero])
  · intro u v huv
    apply Subtype.ext
    obtain ⟨a, b, hab⟩ := hW_mem (u.val - v.val) (W.sub_mem u.prop v.prop)
    have hzero : ∀ x ∈ ext, (a • φ p1 + b • φ p2) x = 0 := by
      intro x hx; rw [← hab]
      exact sub_eq_zero.mpr (congrArg (fun fn => fn ⟨x, hx⟩) huv)
    obtain ⟨rfl, rfl⟩ := hlin_ext a b hzero
    simp only [zero_smul, add_zero] at hab
    exact sub_eq_zero.mp hab

/-! ### Part 3: Full Lower Bound on `secondLevel (-1000) Ω_star` & Main Disproof! -/

lemma notched_robinQuotient_ge_of_orth {M_R : ℝ} (hM1 : 1 ≤ M_R)
    (hM : ∀ δ ∈ Ioo (0 : ℝ) (1 / 1000), ∀ θ : ℝ, |deriv (R_star δ) θ| ≤ M_R)
    {w0 : ℝ} (hw0 : w0 = 1 / (10 ^ 34 * (M_R + 1) ^ 4))
    {u : Plane → ℝ} (hu_cd : ContDiff ℝ ∞ u) (hu_cs : HasCompactSupport u)
    (hne : ∃ x ∈ OMA.S_arxiv_2610_34320.exterior (RobinDisproof.SmoothDomainMod.polarDomain notchCenter (R_star (w0 / 100))), u x ≠ 0)
    (hmean : ∫ y in w0..(ell - w0), ∫ x in w0..(ell - w0),
      Real.cosh (1001 * ((ell - w0) - x)) * Real.cosh (1001 * ((ell - w0) - y)) *
        u (RobinDisproof.PolarHausdorff.vec2 x y) = 0) :
    -999000.9 ≤ OMA.S_arxiv_2610_34320.robinQuotient (-1000)
      (RobinDisproof.SmoothDomainMod.polarDomain notchCenter (R_star (w0 / 100))) u := by
  set δ := w0 / 100
  set Ω := RobinDisproof.SmoothDomainMod.polarDomain notchCenter (R_star δ)
  set ext := OMA.S_arxiv_2610_34320.exterior Ω
  set M := M_R + 1
  have hM2 : 2 ≤ M := by dsimp only [M]; linarith
  have hM4 : (16 : ℝ) ≤ M ^ 4 :=
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ M ^ 4 := pow_le_pow_left₀ (by norm_num) hM2 4
  have hw0_pos : 0 < w0 := by rw [hw0]; positivity
  have hw0_ub : w0 < 1 / 10000 := by
    rw [hw0, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hM4]
  have hell : ell = 1 / 50 := rfl
  have hext_open : IsOpen ext := isClosed_closure.isOpen_compl
  have hden_pos : 0 < ∫ x in ext, u x ^ 2 :=
    RobinDisproof.DiskSecondLevel.setIntegral_sq_pos_of_ne_zero hext_open hu_cd.continuous hu_cs hne
  -- Constants τ, β_e, β_s
  set τ : ℝ := 1 / 10000000
  set β_e : ℝ := 1000 / (1 - τ)
  set β_s : ℝ := β_e / (1 - β_e * w0)
  have h1mτ_pos : 0 < 1 - τ := by dsimp only [τ]; norm_num
  have hβe_pos : 0 < β_e := by dsimp only [β_e, τ]; norm_num
  have hβe_ge : 1 / 2 ≤ β_e := by dsimp only [β_e, τ]; norm_num
  have hβe_le : β_e ≤ 1000 + 1 / 1000 := by dsimp only [β_e, τ]; norm_num
  have hη1 : β_e * w0 < 1 / 1000000 := by
    have hw_tiny : w0 < 1 / 10 ^ 34 := by
      rw [hw0, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith only [hM4]
    nlinarith only [hβe_le, hw_tiny, hw0_pos]
  have hη1_lt1 : β_e * w0 < 1 := hη1.trans (by norm_num)
  have h1mη_pos : 0 < 1 - β_e * w0 := sub_pos.mpr hη1_lt1
  have hβs_nn : 0 ≤ β_s := div_nonneg hβe_pos.le h1mη_pos.le
  have hβs_le : β_s ≤ 1000 + 1 / 100 := by
    dsimp only [β_s]; rw [div_le_iff₀ h1mη_pos]
    nlinarith only [hβe_le, hη1]
  -- 1. Boundary trace decomposition
  have htr := frontier_notched_trace_decomp hM1 hM hw0 hu_cd hu_cs
  dsimp only at htr
  -- 2. Sector exterior lower bound
  have hsec := sectorExt_energy_lower hβe_ge hu_cd hu_cs
  -- 3. Strip pushes on stripHor and stripVer
  have hhor := strip_push_2d_hor hβe_pos hw0_pos (by linarith) hη1_lt1 hu_cd
  dsimp only at hhor
  have hver := strip_push_2d_ver hβe_pos hw0_pos (by linarith) hη1_lt1 hu_cd
  dsimp only at hver
  -- 4. Inner square lower bound
  have hsq := squareIn_energy_lower hw0_pos hw0_ub hβs_nn hβs_le hu_cd hmean
  dsimp only at hsq
  -- 5. Combine disjoint region integrals inside ext!
  have hreg := exterior_notched_regions hw0_pos hw0_ub
  dsimp only at hreg
  have hreg_sum : ∀ {F : Plane → ℝ}, Continuous F → HasCompactSupport F → (∀ x, 0 ≤ F x) →
      (∫ x in sectorExt, F x) + (∫ x in stripHor w0, F x) +
      (∫ x in stripVer w0, F x) + (∫ x in squareIn w0, F x) ≤ ∫ x in ext, F x := by
    intro F hFc hFcs hFnn
    have hi_ext : IntegrableOn F ext volume := (hFc.integrable_of_hasCompactSupport hFcs).integrableOn
    have hU_sub : sectorExt ∪ (stripHor w0 ∪ stripVer w0 ∪ squareIn w0) ⊆ ext :=
      union_subset hreg.1.1 (union_subset (union_subset hreg.1.2.1 hreg.1.2.2.1) hreg.1.2.2.2)
    have hmono := setIntegral_mono_set hi_ext (ae_of_all _ hFnn) hU_sub.eventuallyLE
    have hi_U := hi_ext.mono_set hU_sub
    rw [setIntegral_union hreg.2.1
          (((measurableSet_stripHor w0).union (measurableSet_stripVer w0)).union (measurableSet_squareIn w0))
          (hi_U.mono_set subset_union_left) (hi_U.mono_set subset_union_right),
        setIntegral_union (Disjoint.union_left hreg.2.2.2.1 hreg.2.2.2.2) (measurableSet_squareIn w0)
          (hi_U.mono_set (subset_union_left.trans subset_union_right))
          (hi_U.mono_set (subset_union_right.trans subset_union_right)),
        setIntegral_union hreg.2.2.1 (measurableSet_stripVer w0)
          (hi_U.mono_set ((subset_union_left.trans subset_union_left).trans subset_union_right))
          (hi_U.mono_set ((subset_union_right.trans subset_union_left).trans subset_union_right))] at hmono
    linarith only [hmono]
  have hgrad_disj := hreg_sum (F := fun x => ‖fderiv ℝ u x‖ ^ 2)
    (((hu_cd.continuous_fderiv (by simp)).norm).pow 2)
    (HasCompactSupport.of_support_subset_isCompact hu_cs.isCompact fun x hx => by
      by_contra hnot
      have hev : u =ᶠ[𝓝 x] Function.const Plane (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have h0 : fderiv ℝ u x = 0 := by rw [hev.fderiv_eq, fderiv_const]; rfl
      exact hx (by dsimp only; rw [h0, norm_zero, zero_pow two_ne_zero]))
    (fun _ => sq_nonneg _)
  have hu2_disj := hreg_sum (F := fun x => u x ^ 2) (hu_cd.continuous.pow 2)
    (HasCompactSupport.of_support_subset_isCompact hu_cs.isCompact fun x hx =>
      subset_tsupport u fun h0 => hx (by dsimp only; rw [h0, zero_pow two_ne_zero]))
    (fun _ => sq_nonneg _)
  -- Multiply (hsec + hhor + hver + hsq) by (1 - τ) > 0 and combine with htr!
  have hC0_E : (-999000.8 : ℝ) ≤ (1 - τ) * (-β_e ^ 2 + β_e - 1 / 2) := by
    dsimp only [β_e, τ]; norm_num
  have hC0_sq : (-999000.8 : ℝ) ≤ (1 - τ) * (-(1001 : ℝ) ^ 2 + 9 / (4 * ((ell - w0) - w0) ^ 2)) := by
    have hL_le : (ell - w0) - w0 ≤ 1 / 50 := by linarith
    have hL_pos : 0 < (ell - w0) - w0 := by linarith
    have hL2 : 4 * ((ell - w0) - w0) ^ 2 ≤ 4 * (1 / 50 : ℝ) ^ 2 := by nlinarith only [hL_le, hL_pos]
    have hdiv : 9 / (4 * (1 / 50 : ℝ) ^ 2) ≤ 9 / (4 * ((ell - w0) - w0) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hL2
    dsimp only [τ]; linarith only [hdiv]
  have h1mτ_mul : (1 - τ) * β_e = 1000 := by dsimp only [β_e, τ]; norm_num
  have hU_sec_nn : 0 ≤ ∫ x in sectorExt, u x ^ 2 := setIntegral_nonneg measurableSet_sectorExt (fun _ _ => sq_nonneg _)
  have hU_hor_nn : 0 ≤ ∫ x in stripHor w0, u x ^ 2 := setIntegral_nonneg (measurableSet_stripHor w0) (fun _ _ => sq_nonneg _)
  have hU_ver_nn : 0 ≤ ∫ x in stripVer w0, u x ^ 2 := setIntegral_nonneg (measurableSet_stripVer w0) (fun _ _ => sq_nonneg _)
  have hU_sq_nn : 0 ≤ ∫ x in squareIn w0, u x ^ 2 := setIntegral_nonneg (measurableSet_squareIn w0) (fun _ _ => sq_nonneg _)
  have hcomb_raw : (1 - τ) * ((-β_e ^ 2 + β_e - 1 / 2) * (∫ x in sectorExt, u x ^ 2) +
      (-(1001 : ℝ) ^ 2 + 9 / (4 * ((ell - w0) - w0) ^ 2)) * (∫ p in squareIn w0, u p ^ 2)) ≤
      (1 - τ) * (∫ x in ext, ‖fderiv ℝ u x‖ ^ 2) -
        1000 * ((∫ θ in (-Real.pi)..θ₁, u (notchCenter + RobinDisproof.PolarHausdorff.polarPt 1 θ) ^ 2) +
                (∫ θ in θ₂..Real.pi, u (notchCenter + RobinDisproof.PolarHausdorff.polarPt 1 θ) ^ 2) +
                (∫ x in w0..(ell - w0), u (RobinDisproof.PolarHausdorff.vec2 x 0) ^ 2) +
                (∫ y in w0..(ell - w0), u (RobinDisproof.PolarHausdorff.vec2 0 y) ^ 2)) := by
    have hsum4 : (-β_e ^ 2 + β_e - 1 / 2) * (∫ x in sectorExt, u x ^ 2) +
        (-(1001 : ℝ) ^ 2 + 9 / (4 * ((ell - w0) - w0) ^ 2)) * (∫ p in squareIn w0, u p ^ 2) ≤
        ((∫ x in sectorExt, ‖fderiv ℝ u x‖ ^ 2) + (∫ x in stripHor w0, ‖fderiv ℝ u x‖ ^ 2) +
         (∫ x in stripVer w0, ‖fderiv ℝ u x‖ ^ 2) + (∫ x in squareIn w0, ‖fderiv ℝ u x‖ ^ 2)) -
        β_e * ((∫ θ in (-Real.pi)..θ₁, u (notchCenter + RobinDisproof.PolarHausdorff.polarPt 1 θ) ^ 2) +
               (∫ θ in θ₂..Real.pi, u (notchCenter + RobinDisproof.PolarHausdorff.polarPt 1 θ) ^ 2) +
               (∫ x in w0..(ell - w0), u (RobinDisproof.PolarHausdorff.vec2 x 0) ^ 2) +
               (∫ y in w0..(ell - w0), u (RobinDisproof.PolarHausdorff.vec2 0 y) ^ 2)) := by
      dsimp only [β_s] at hsq
      linarith only [hsec, hhor, hver, hsq]
    have hsum4' := hsum4.trans (sub_le_sub_right hgrad_disj _)
    have hm := mul_le_mul_of_nonneg_left hsum4' h1mτ_pos.le
    have hring : (1 - τ) * ((∫ x in ext, ‖fderiv ℝ u x‖ ^ 2) -
        β_e * ((∫ θ in (-Real.pi)..θ₁, u (notchCenter + RobinDisproof.PolarHausdorff.polarPt 1 θ) ^ 2) +
               (∫ θ in θ₂..Real.pi, u (notchCenter + RobinDisproof.PolarHausdorff.polarPt 1 θ) ^ 2) +
               (∫ x in w0..(ell - w0), u (RobinDisproof.PolarHausdorff.vec2 x 0) ^ 2) +
               (∫ y in w0..(ell - w0), u (RobinDisproof.PolarHausdorff.vec2 0 y) ^ 2))) =
        (1 - τ) * (∫ x in ext, ‖fderiv ℝ u x‖ ^ 2) -
        ((1 - τ) * β_e) * ((∫ θ in (-Real.pi)..θ₁, u (notchCenter + RobinDisproof.PolarHausdorff.polarPt 1 θ) ^ 2) +
               (∫ θ in θ₂..Real.pi, u (notchCenter + RobinDisproof.PolarHausdorff.polarPt 1 θ) ^ 2) +
               (∫ x in w0..(ell - w0), u (RobinDisproof.PolarHausdorff.vec2 x 0) ^ 2) +
               (∫ y in w0..(ell - w0), u (RobinDisproof.PolarHausdorff.vec2 0 y) ^ 2)) := by ring
    rw [hring, h1mτ_mul] at hm
    exact hm
  have hlb_u2 : (-999000.8 : ℝ) * (∫ x in ext, u x ^ 2) ≤
      (1 - τ) * ((-β_e ^ 2 + β_e - 1 / 2) * (∫ x in sectorExt, u x ^ 2) +
      (-(1001 : ℝ) ^ 2 + 9 / (4 * ((ell - w0) - w0) ^ 2)) * (∫ p in squareIn w0, u p ^ 2)) := by
    have h1 := mul_le_mul_of_nonneg_right hC0_E hU_sec_nn
    have h2 := mul_le_mul_of_nonneg_right hC0_sq hU_sq_nn
    have h3 : (∫ x in sectorExt, u x ^ 2) + (∫ p in squareIn w0, u p ^ 2) ≤ ∫ x in ext, u x ^ 2 := by
      linarith only [hu2_disj, hU_hor_nn, hU_ver_nn]
    have h4 : (-999000.8 : ℝ) * (∫ x in ext, u x ^ 2) ≤
        (-999000.8 : ℝ) * ((∫ x in sectorExt, u x ^ 2) + (∫ p in squareIn w0, u p ^ 2)) :=
      mul_le_mul_of_nonpos_left h3 (by norm_num)
    have hring : (1 - τ) * ((-β_e ^ 2 + β_e - 1 / 2) * (∫ x in sectorExt, u x ^ 2) +
        (-(1001 : ℝ) ^ 2 + 9 / (4 * ((ell - w0) - w0) ^ 2)) * (∫ p in squareIn w0, u p ^ 2)) =
        ((1 - τ) * (-β_e ^ 2 + β_e - 1 / 2)) * (∫ x in sectorExt, u x ^ 2) +
        ((1 - τ) * (-(1001 : ℝ) ^ 2 + 9 / (4 * ((ell - w0) - w0) ^ 2))) * (∫ p in squareIn w0, u p ^ 2) := by ring
    linarith only [h1, h2, h4, hring]
  have hfinal_num : (-999000.9 : ℝ) * (∫ x in ext, u x ^ 2) ≤
      (∫ x in ext, ‖fderiv ℝ u x‖ ^ 2) + (-1000) * (∫ x in frontier Ω, u x ^ 2 ∂μH[1]) := by
    have hτ_eq : (1 - τ) * (∫ x in ext, ‖fderiv ℝ u x‖ ^ 2) =
        (∫ x in ext, ‖fderiv ℝ u x‖ ^ 2) - (1 / 10000000) * (∫ x in ext, ‖fderiv ℝ u x‖ ^ 2) := by
      dsimp only [τ]; ring
    linarith only [hlb_u2, hcomb_raw, htr, hτ_eq, hden_pos]
  dsimp only [OMA.S_arxiv_2610_34320.robinQuotient]
  rw [le_div_iff₀ hden_pos]
  exact hfinal_num

lemma notched_secondLevel_ge {M_R : ℝ} (hM1 : 1 ≤ M_R)
    (hM : ∀ δ ∈ Ioo (0 : ℝ) (1 / 1000), ∀ θ : ℝ, |deriv (R_star δ) θ| ≤ M_R)
    {w0 : ℝ} (hw0 : w0 = 1 / (10 ^ 34 * (M_R + 1) ^ 4)) :
    -999000.9 ≤ OMA.S_arxiv_2610_34320.secondLevel (-1000)
      (RobinDisproof.SmoothDomainMod.polarDomain notchCenter (R_star (w0 / 100))) := by
  set δ := w0 / 100
  set Ω := RobinDisproof.SmoothDomainMod.polarDomain notchCenter (R_star δ)
  set ext := OMA.S_arxiv_2610_34320.exterior Ω
  have hw0_pos : 0 < w0 := by rw [hw0]; positivity
  have hw0_ub : w0 < 1 / 10000 := by
    rw [hw0, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hM2 : 2 ≤ M_R + 1 := by linarith
    have hM4 : (16 : ℝ) ≤ (M_R + 1) ^ 4 :=
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ (M_R + 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hM2 4
    linarith only [hM4]
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδs : δ < 1 / 1000 := by dsimp only [δ]; linarith
  dsimp only [OMA.S_arxiv_2610_34320.secondLevel]
  have hne_S : {a | ∃ W : Submodule ℝ (Plane → ℝ),
      Module.Finite ℝ W ∧ Module.finrank ℝ W = 2 ∧
      (∀ u ∈ W, ContDiff ℝ ∞ u ∧ HasCompactSupport u) ∧
      Function.Injective (fun u : W => ext.domRestrict u.val) ∧
      a = sSup {b | ∃ u : W, u ≠ 0 ∧ b = OMA.S_arxiv_2610_34320.robinQuotient (-1000) Ω u.val}}.Nonempty := by
    obtain ⟨W, hfin, hdim, hreg, hinj⟩ := notched_exists_admissible_subspace hδ0 hδs
    exact ⟨_, W, hfin, hdim, hreg, hinj, rfl⟩
  refine le_csInf hne_S ?_
  rintro a ⟨W, hW_fin, hW_dim, hW_reg, hW_inj, rfl⟩
  have := hW_fin
  let B := Module.finBasisOfFinrankEq ℝ W hW_dim
  let ψ : ℝ → ℝ := fun t => Real.cosh (1001 * ((ell - w0) - t))
  let L : (Plane → ℝ) → ℝ := fun f =>
    ∫ y in w0..(ell - w0), ∫ x in w0..(ell - w0),
      ψ x * ψ y * f (RobinDisproof.PolarHausdorff.vec2 x y)
  have hL_lin : ∀ (c1 c2 : ℝ) {f1 f2 : Plane → ℝ}, Continuous f1 → Continuous f2 →
      L (c1 • f1 + c2 • f2) = c1 * L f1 + c2 * L f2 := by
    intro c1 c2 f1 f2 hf1 hf2
    have hψc : Continuous ψ := Real.continuous_cosh.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have hc1 : Continuous (Function.uncurry fun y x => ψ x * ψ y * f1 (RobinDisproof.PolarHausdorff.vec2 x y)) :=
      ((hψc.comp continuous_snd).mul (hψc.comp continuous_fst)).mul
        (hf1.comp (RobinDisproof.PolarHausdorff.continuous_vec2.comp (continuous_snd.prodMk continuous_fst)))
    have hc2 : Continuous (Function.uncurry fun y x => ψ x * ψ y * f2 (RobinDisproof.PolarHausdorff.vec2 x y)) :=
      ((hψc.comp continuous_snd).mul (hψc.comp continuous_fst)).mul
        (hf2.comp (RobinDisproof.PolarHausdorff.continuous_vec2.comp (continuous_snd.prodMk continuous_fst)))
    have hinner : ∀ y : ℝ,
        (∫ x in w0..(ell - w0), ψ x * ψ y * (c1 • f1 + c2 • f2) (RobinDisproof.PolarHausdorff.vec2 x y)) =
        c1 * (∫ x in w0..(ell - w0), ψ x * ψ y * f1 (RobinDisproof.PolarHausdorff.vec2 x y)) +
        c2 * (∫ x in w0..(ell - w0), ψ x * ψ y * f2 (RobinDisproof.PolarHausdorff.vec2 x y)) := by
      intro y
      have hi1 : IntervalIntegrable (fun x => ψ x * ψ y * f1 (RobinDisproof.PolarHausdorff.vec2 x y)) volume w0 (ell - w0) :=
        (((hψc.mul continuous_const).mul (hf1.comp (RobinDisproof.PolarHausdorff.continuous_vec2.comp (continuous_id.prodMk continuous_const))))).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x => ψ x * ψ y * f2 (RobinDisproof.PolarHausdorff.vec2 x y)) volume w0 (ell - w0) :=
        (((hψc.mul continuous_const).mul (hf2.comp (RobinDisproof.PolarHausdorff.continuous_vec2.comp (continuous_id.prodMk continuous_const))))).intervalIntegrable _ _
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (hi1.const_mul c1) (hi2.const_mul c2)]
      exact intervalIntegral.integral_congr fun x _ => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hy1 := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc1 w0 (ell - w0)).intervalIntegrable (μ := volume) w0 (ell - w0)
    have hy2 := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc2 w0 (ell - w0)).intervalIntegrable (μ := volume) w0 (ell - w0)
    dsimp only [L]
    rw [intervalIntegral.integral_congr (fun y _ => hinner y),
        intervalIntegral.integral_add (hy1.const_mul c1) (hy2.const_mul c2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  -- Pick nonzero u ∈ W with L u.val = 0
  have hex_u : ∃ u : W, u ≠ 0 ∧ L u.val = 0 := by
    by_cases h0 : L (B 0).val = 0
    · exact ⟨B 0, B.ne_zero 0, h0⟩
    · refine ⟨L (B 1).val • B 0 + (-L (B 0).val) • B 1, ?_, ?_⟩
      · intro hzero
        have hcoord : B.repr (L (B 1).val • B 0 + (-L (B 0).val) • B 1) 1 = -L (B 0).val := by
          rw [map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
              B.repr_self, B.repr_self, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)]
          ring
        rw [hzero, LinearEquiv.map_zero] at hcoord
        have : -L (B 0).val = 0 := by simpa using hcoord.symm
        exact h0 (neg_eq_zero.mp this)
      · change L (L (B 1).val • (B 0).val + (-L (B 0).val) • (B 1).val) = 0
        rw [hL_lin _ _ (hW_reg _ (B 0).prop).1.continuous (hW_reg _ (B 1).prop).1.continuous]
        ring
  obtain ⟨u, hune, hL0⟩ := hex_u
  have hne_ext : ∃ x ∈ ext, u.val x ≠ 0 := by
    by_contra h; push Not at h
    exact hune (hW_inj (by ext ⟨x, hx⟩; exact h x hx))
  have hq_ge := notched_robinQuotient_ge_of_orth hM1 hM hw0
    (hW_reg u.val u.prop).1 (hW_reg u.val u.prop).2 hne_ext hL0
  have hBdd := RobinDisproof.DiskSecondLevel.robinQuotient_bddAbove_of_finrank_two Ω W hW_fin hW_dim hW_reg hW_inj
  exact hq_ge.trans (le_csSup hBdd ⟨u, hune, rfl⟩)

theorem main_disproof : ¬ type_of% @OMA.S_arxiv_2610_34320.main := by
  intro hmain
  obtain ⟨M_R, hM1, hM⟩ := R_star_deriv_bound
  set w0 : ℝ := 1 / (10 ^ 34 * (M_R + 1) ^ 4)
  set δ := w0 / 100
  set Ω := RobinDisproof.SmoothDomainMod.polarDomain notchCenter (R_star δ)
  have hw0_pos : 0 < w0 := by positivity
  have hw0_ub : w0 < 1 / 10000 := by
    dsimp only [w0]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hM2 : 2 ≤ M_R + 1 := by linarith
    have hM4 : (16 : ℝ) ≤ (M_R + 1) ^ 4 :=
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ (M_R + 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hM2 4
    linarith only [hM4]
  have hδ0 : 0 < δ := by positivity
  have hδs : δ < 1 / 1000 := by dsimp only [δ]; linarith
  have hsmooth : OMA.S_arxiv_2610_34320.SmoothDomain Ω := notchedDomain_smooth hδ0 hδs
  have hper_ge : 2 * Real.pi * (1 + 1 / 600) ≤ OMA.S_arxiv_2610_34320.perimeter Ω :=
    perimeter_notched_ge hw0_pos hw0_ub
  set R : ℝ := OMA.S_arxiv_2610_34320.perimeter Ω / (2 * Real.pi)
  have hR_ge : 1 + 1 / 600 ≤ R := by
    dsimp only [R]; rw [le_div_iff₀ (by positivity)]; linarith
  have hR_pos : 0 < R := by linarith
  have hper_eq : OMA.S_arxiv_2610_34320.perimeter Ω =
      OMA.S_arxiv_2610_34320.perimeter (Metric.ball (0 : Plane) R) := by
    change OMA.S_arxiv_2610_34320.perimeter Ω = (μH[1] (frontier (Metric.ball (0 : Plane) R))).toReal
    rw [RobinDisproof.PolarHausdorff.hausdorffMeasure_frontier_ball 0 hR_pos,
        ENNReal.toReal_ofReal (by positivity)]
    dsimp only [R]; field_simp [(by positivity : 2 * Real.pi ≠ 0)]
  have hle : OMA.S_arxiv_2610_34320.secondLevel (-1000) Ω ≤
      OMA.S_arxiv_2610_34320.secondLevel (-1000) (Metric.ball (0 : Plane) R) :=
    (hmain Ω hsmooth (-1000) R hR_pos).2 hper_eq
  have hdisk_le : OMA.S_arxiv_2610_34320.secondLevel (-1000) (Metric.ball (0 : Plane) R) ≤ -999001 :=
    RobinDisproof.DiskSecondLevel.disk_secondLevel_le hR_ge
      (RobinDisproof.DiskUpper.disk_radial_quotient_bound hR_ge)
      (fun c f hf => integral_plane_polar_iter c f hf)
      (fun hu => RobinDisproof.PolarHausdorff.hasDerivAt_polar_r hu)
      (fun hu => hasDerivAt_polar_theta_vec hu)
      (fun hr hu => norm_fderiv_sq_polar_vec hr hu)
      (fun hg => setIntegral_frontier_ball_mul hR_pos hg)
  have hnotch_ge : -999000.9 ≤ OMA.S_arxiv_2610_34320.secondLevel (-1000) Ω :=
    notched_secondLevel_ge hM1 hM rfl
  linarith only [hle, hdisk_le, hnotch_ge]

end RobinDisproof.FinalDisproof
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2610_34320.main) :=
  RobinDisproof.FinalDisproof.main_disproof

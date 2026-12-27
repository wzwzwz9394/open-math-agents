import OMAReductions.R_lennard_jones_cluster_minimal_pair_distance_R1_H2_R1
import Mathlib

/-!
# Proof of `OMA.R_lennard_jones_cluster_minimal_pair_distance_R1_H2_R1.H1`

For a `29/40`-separated finite set `S ⊂ ℝ³` with `29/40 ≤ ‖a‖ ≤ 8`, points with `‖a‖ ≤ 1`
have `-pairEnergy ‖a‖ ≤ 0` and can be dropped. Around each remaining point `a` (`1 ≤ ‖a‖ ≤ 8`),
the open ball `B(a, r₀)` of radius `r₀ = 29/80` lies in the annulus `B(0, 8 + r₀) \ B(0, 1 - r₀)`
and the balls are pairwise disjoint.

We lower-bound `Vol(B(a, r₀) ∩ B(0, R)) / Vol(B(0, r₀))` by the spherical cap
`{y ∈ B(0, r₀) | y₀ < t₀}` with `t₀ = clamp((R² - ‖a‖² - r₀²)/(2‖a‖), -r₀, r₀)`, whose
volume fraction is `1/2 + 3/4 u - 1/4 u³` (`u = t₀ / r₀`), computed by Fubini's theorem.
Taking a 15-term positive linear combination of ball indicators `∑ αₖ · 1_{B(0, Rₖ) \ B(0, 1-r₀)}`
dominates `-pairEnergy ‖a‖` on `[1, 8]` (verified on 22 monotonic subintervals) with total
weighted volume `< 26`.
-/

namespace LJBoundedPacking

open OMA.S_lennard_jones_cluster_minimal_pair_distance
open Finset MeasureTheory Metric

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def r0 : ℝ := 29 / 80
private noncomputable def R1 : ℝ := 51 / 80

private lemma r0_pos : 0 < r0 := by norm_num [r0]
private lemma R1_pos : 0 < R1 := by norm_num [R1]

-- ============================================================================
-- Section 1: Householder reflection sending any unit vector to `e₀`
-- ============================================================================

private noncomputable def e0 : E3 := EuclideanSpace.single 0 (1 : ℝ)

private lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

private noncomputable def householder (u : E3) (hu : ‖u‖ = 1) : E3 ≃ₗᵢ[ℝ] E3 := by
  classical
  by_cases h : u = e0
  · exact LinearIsometryEquiv.refl ℝ E3
  · let w : E3 := u - e0
    have hw : w ≠ 0 := sub_ne_zero.mpr h
    have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    let f : E3 →ₗ[ℝ] E3 :=
      { toFun := fun x => x - (2 / ‖w‖ ^ 2 * @inner ℝ E3 _ w x) • w
        map_add' := fun x y => by
          rw [inner_add_right, mul_add, add_smul]
          module
        map_smul' := fun c x => by
          simp only [RingHom.id_apply, inner_smul_right]
          rw [show 2 / ‖w‖ ^ 2 * (c * @inner ℝ E3 _ w x) =
            c * (2 / ‖w‖ ^ 2 * @inner ℝ E3 _ w x) by ring, mul_smul, ← smul_sub] }
    have hnorm : ∀ x : E3, ‖f x‖ = ‖x‖ := by
      intro x
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right, real_inner_comm x w]
        field_simp [hw2]
        ring
      have h1 : 0 ≤ ‖f x‖ := norm_nonneg _
      have h2 : 0 ≤ ‖x‖ := norm_nonneg _
      nlinarith
    have hinv : ∀ x : E3, f (f x) = x := by
      intro x
      dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hcoef : 2 / ‖w‖ ^ 2 * (@inner ℝ E3 _ w x - 2 / ‖w‖ ^ 2 * @inner ℝ E3 _ w x * ‖w‖ ^ 2) =
          -(2 / ‖w‖ ^ 2 * @inner ℝ E3 _ w x) := by
        field_simp [hw2]; ring
      rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
    exact
      { toLinearEquiv := LinearEquiv.ofLinear f f (LinearMap.ext hinv) (LinearMap.ext hinv)
        norm_map' := hnorm }

private lemma householder_apply_u (u : E3) (hu : ‖u‖ = 1) :
    householder u hu u = e0 := by
  classical
  unfold householder
  split_ifs with h
  · simpa using h
  · let w : E3 := u - e0
    have hw : w ≠ 0 := sub_ne_zero.mpr h
    have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    change u - (2 / ‖w‖ ^ 2 * @inner ℝ E3 _ w u) • w = e0
    have hdot : 2 * @inner ℝ E3 _ w u = ‖w‖ ^ 2 := by
      have h1 : ‖w‖ ^ 2 = ‖u‖ ^ 2 - 2 * @inner ℝ E3 _ u e0 + ‖e0‖ ^ 2 := by
        dsimp [w]; rw [norm_sub_sq_real]
      have h2 : @inner ℝ E3 _ w u = ‖u‖ ^ 2 - @inner ℝ E3 _ u e0 := by
        dsimp [w]; rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm e0 u]
      rw [hu, norm_e0] at h1
      rw [hu] at h2
      linarith
    have hcoef : 2 / ‖w‖ ^ 2 * @inner ℝ E3 _ w u = 1 := by
      have : 2 / ‖w‖ ^ 2 * @inner ℝ E3 _ w u = (2 * @inner ℝ E3 _ w u) / ‖w‖ ^ 2 := by ring
      rw [this, hdot, div_self hw2]
    rw [hcoef, one_smul]
    dsimp [w]; abel

-- ============================================================================
-- Section 2: Spherical cap volume via Fubini
-- ============================================================================

private noncomputable def e3ToProd : E3 ≃ᵐ (ℝ × E2) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))

private lemma volume_preserving_e3ToProd : MeasurePreserving e3ToProd volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    (PiLp.volume_preserving_toLp (Fin 3)).symm (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 2)
  have h4 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))
      volume volume :=
    (MeasurePreserving.id volume).prod h3
  exact (h4.comp h2).comp h1

private lemma norm_sq_e3ToProd (y : E3) :
    ‖y‖ ^ 2 = (e3ToProd y).1 ^ 2 + ‖(e3ToProd y).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  change y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 + y.ofLp 2 ^ 2 =
    y.ofLp 0 ^ 2 + (y.ofLp 1 ^ 2 + y.ofLp 2 ^ 2)
  ring

private lemma fst_e3ToProd (y : E3) : (e3ToProd y).1 = y 0 := rfl

private lemma cap_volume_real (r t : ℝ) (hr : 0 < r) (ht1 : -r ≤ t) (ht2 : t ≤ r) :
    volume.real {y : E3 | ‖y‖ < r ∧ y 0 < t} =
      volume.real (ball (0 : E2) 1) * (r ^ 2 * (t + r) - (t ^ 3 + r ^ 3) / 3) := by
  let S : Set E3 := {y : E3 | ‖y‖ < r ∧ y 0 < t}
  let T : Set (ℝ × E2) := {p : ℝ × E2 | p.1 ^ 2 + ‖p.2‖ ^ 2 < r ^ 2 ∧ p.1 < t}
  have hpre : S = e3ToProd ⁻¹' T := by
    ext y
    simp only [S, T, Set.mem_setOf_eq, Set.mem_preimage]
    rw [← norm_sq_e3ToProd y, fst_e3ToProd]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith [norm_nonneg y], h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith [norm_nonneg y], h2⟩
  have hTmeas : MeasurableSet T := by
    refine MeasurableSet.inter ?_ ?_
    · exact isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.norm.pow 2)) continuous_const |>.measurableSet
    · exact isOpen_lt continuous_fst continuous_const |>.measurableSet
  have hvol_eq : volume S = volume T := by
    rw [hpre, volume_preserving_e3ToProd.measure_preimage hTmeas.nullMeasurableSet]
  have hprod : volume T = ∫⁻ x : ℝ, volume (Prod.mk x ⁻¹' T) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hTmeas]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' T) =
      if x ∈ Set.Ioo (-r) t then
        ENNReal.ofReal (volume.real (ball (0 : E2) 1) * (r ^ 2 - x ^ 2))
      else 0 := by
    intro x
    by_cases hx : x ∈ Set.Ioo (-r) t
    · rw [if_pos hx]
      have hx1 : -r < x := hx.1
      have hx2 : x < t := hx.2
      have hpos : 0 < r ^ 2 - x ^ 2 := by nlinarith
      have hset : Prod.mk x ⁻¹' T = ball (0 : E2) (Real.sqrt (r ^ 2 - x ^ 2)) := by
        ext z
        simp only [T, Set.mem_preimage, Set.mem_setOf_eq, mem_ball_zero_iff, hx2, and_true]
        constructor
        · intro hz
          have : ‖z‖ ^ 2 < (Real.sqrt (r ^ 2 - x ^ 2)) ^ 2 := by
            rw [Real.sq_sqrt hpos.le]; linarith
          nlinarith [norm_nonneg z, Real.sqrt_nonneg (r ^ 2 - x ^ 2)]
        · intro hz
          have : ‖z‖ ^ 2 < (Real.sqrt (r ^ 2 - x ^ 2)) ^ 2 := by
            nlinarith [norm_nonneg z]
          rw [Real.sq_sqrt hpos.le] at this
          linarith
      rw [hset, Measure.addHaar_ball_of_pos volume (0 : E2) (Real.sqrt_pos.mpr hpos)]
      rw [finrank_euclideanSpace_fin, Real.sq_sqrt hpos.le,
        ENNReal.ofReal_mul (measureReal_nonneg), mul_comm, measureReal_def,
        ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    · rw [if_neg hx]
      have hemp : Prod.mk x ⁻¹' T = ∅ := by
        ext z
        simp only [T, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        apply hx
        exact ⟨by nlinarith [norm_nonneg z], h2⟩
      rw [hemp, measure_empty]
  have hreal_eq : volume.real S =
      ∫ x in (-r)..t, volume.real (ball (0 : E2) 1) * (r ^ 2 - x ^ 2) := by
    rw [measureReal_def, hvol_eq, hprod]
    simp_rw [hslice]
    have hnn : ∀ x ∈ Set.Ioo (-r) t, 0 ≤ volume.real (ball (0 : E2) 1) * (r ^ 2 - x ^ 2) := by
      intro x hx
      refine mul_nonneg measureReal_nonneg ?_
      nlinarith [hx.1, hx.2]
    have hlim : (∫⁻ x : ℝ, if x ∈ Set.Ioo (-r) t then
        ENNReal.ofReal (volume.real (ball (0 : E2) 1) * (r ^ 2 - x ^ 2)) else 0) =
        ∫⁻ x in Set.Ioo (-r) t,
          ENNReal.ofReal (volume.real (ball (0 : E2) 1) * (r ^ 2 - x ^ 2)) := by
      rw [← lintegral_indicator measurableSet_Ioo]
      congr 1; ext x; by_cases hx : x ∈ Set.Ioo (-r) t <;> simp [Set.indicator, hx]
    rw [hlim]
    have hint : IntegrableOn (fun x : ℝ => volume.real (ball (0 : E2) 1) * (r ^ 2 - x ^ 2))
        (Set.Ioo (-r) t) volume :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioo hnn),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo hnn),
      intervalIntegral.integral_of_le ht1, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hreal_eq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, smul_eq_mul, integral_pow]
  ring

private lemma ball_volume_real_e3 (r : ℝ) (hr : 0 < r) :
    volume.real (ball (0 : E3) r) = volume.real (ball (0 : E2) 1) * (4 / 3 * r ^ 3) := by
  have hset : ball (0 : E3) r = {y : E3 | ‖y‖ < r ∧ y 0 < r} := by
    ext y
    simp only [mem_ball_zero_iff, Set.mem_setOf_eq, iff_self_and]
    intro hy
    have h0 : |y 0| ≤ ‖y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y (0 : Fin 3)
    linarith [(abs_le.mp h0).2]
  rw [hset, cap_volume_real r r hr (by linarith) le_rfl]
  ring

private noncomputable def capFrac (r R : ℝ) : ℝ :=
  let t0 := max (-r0) (min r0 ((R ^ 2 - r ^ 2 - r0 ^ 2) / (2 * r)))
  let u := t0 / r0
  1 / 2 + 3 / 4 * u - 1 / 4 * u ^ 3

private lemma capFrac_mono_t {u₁ u₂ : ℝ} (h1 : -1 ≤ u₁) (h2 : u₂ ≤ 1) (h12 : u₁ ≤ u₂) :
    1 / 2 + 3 / 4 * u₁ - 1 / 4 * u₁ ^ 3 ≤ 1 / 2 + 3 / 4 * u₂ - 1 / 4 * u₂ ^ 3 := by
  have hdiff : (1 / 2 + 3 / 4 * u₂ - 1 / 4 * u₂ ^ 3) - (1 / 2 + 3 / 4 * u₁ - 1 / 4 * u₁ ^ 3) =
      (u₂ - u₁) * (3 - (u₂ ^ 2 + u₂ * u₁ + u₁ ^ 2)) / 4 := by ring
  rw [← sub_nonneg, hdiff]
  have h3 : u₂ ^ 2 + u₂ * u₁ + u₁ ^ 2 ≤ 3 := by nlinarith [sq_nonneg (u₁ + u₂)]
  nlinarith

private lemma capFrac_anti_r {r₁ r₂ R : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hR : r0 ≤ R) :
    capFrac r₂ R ≤ capFrac r₁ R := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr₁₂
  unfold capFrac
  dsimp only
  have ht : (R ^ 2 - r₂ ^ 2 - r0 ^ 2) / (2 * r₂) ≤ (R ^ 2 - r₁ ^ 2 - r0 ^ 2) / (2 * r₁) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (R ^ 2 - r₁ ^ 2 - r0 ^ 2) * (2 * r₂) - (R ^ 2 - r₂ ^ 2 - r0 ^ 2) * (2 * r₁) =
        2 * (r₂ - r₁) * (R ^ 2 - r0 ^ 2 + r₁ * r₂) := by ring
    have hRr : 0 ≤ R ^ 2 - r0 ^ 2 := by nlinarith [r0_pos]
    nlinarith [mul_nonneg hr₁.le hr₂.le]
  have hclamp : max (-r0) (min r0 ((R ^ 2 - r₂ ^ 2 - r0 ^ 2) / (2 * r₂))) ≤
      max (-r0) (min r0 ((R ^ 2 - r₁ ^ 2 - r0 ^ 2) / (2 * r₁))) :=
    max_le_max_left _ (min_le_min_left _ ht)
  refine capFrac_mono_t ?_ ?_ (div_le_div_of_nonneg_right hclamp r0_pos.le)
  · rw [le_div_iff₀ r0_pos]; linarith [le_max_left (-r0) (min r0 ((R ^ 2 - r₂ ^ 2 - r0 ^ 2) / (2 * r₂)))]
  · rw [div_le_iff₀ r0_pos]
    have : max (-r0) (min r0 ((R ^ 2 - r₁ ^ 2 - r0 ^ 2) / (2 * r₁))) ≤ r0 :=
      max_le (by linarith [r0_pos]) (min_le_left _ _)
    linarith

private lemma ball_inter_ball_cap_le (a : E3) (R : ℝ) (ha : 1 ≤ ‖a‖) (hR : R1 ≤ R) :
    capFrac ‖a‖ R * volume.real (ball (0 : E3) r0) ≤
      volume.real (ball a r0 ∩ ball (0 : E3) R) := by
  have hr_pos : 0 < ‖a‖ := by linarith
  let r := ‖a‖
  let u : E3 := r⁻¹ • a
  have hu : ‖u‖ = 1 := by
    dsimp [u, r]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
  let H : E3 ≃ₗᵢ[ℝ] E3 := householder u hu
  have hHa : H a = r • e0 := by
    have ha_eq : a = r • u := by
      dsimp [u, r]
      rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    rw [ha_eq, map_smul, householder_apply_u u hu]
  have hpreH : H ⁻¹' (ball (r • e0) r0 ∩ ball (0 : E3) R) = ball a r0 ∩ ball (0 : E3) R := by
    ext y
    simp only [Set.mem_preimage, Set.mem_inter_iff, mem_ball]
    rw [← hHa, ← map_zero H, H.isometry.dist_eq, H.isometry.dist_eq, map_zero]
  have hvol1 : volume.real (ball a r0 ∩ ball (0 : E3) R) =
      volume.real (ball (r • e0) r0 ∩ ball (0 : E3) R) := by
    rw [← hpreH, measureReal_def, measureReal_def,
      H.measurePreserving.measure_preimage (measurableSet_ball.inter measurableSet_ball).nullMeasurableSet]
  have hvol2 : volume.real (ball (r • e0) r0 ∩ ball (0 : E3) R) =
      volume.real {y : E3 | ‖y‖ < r0 ∧ ‖y + r • e0‖ < R} := by
    have hpre : (fun y : E3 => y + r • e0) ⁻¹' (ball (r • e0) r0 ∩ ball (0 : E3) R) =
        {y : E3 | ‖y‖ < r0 ∧ ‖y + r • e0‖ < R} := by
      ext y
      simp [mem_ball, dist_eq_norm]
    rw [← hpre, measureReal_def, measureReal_def, measure_preimage_add_right]
  let t0 := max (-r0) (min r0 ((R ^ 2 - r ^ 2 - r0 ^ 2) / (2 * r)))
  have ht1 : -r0 ≤ t0 := le_max_left _ _
  have ht2 : t0 ≤ r0 := max_le (by linarith [r0_pos]) (min_le_left _ _)
  have hsub : {y : E3 | ‖y‖ < r0 ∧ y 0 < t0} ⊆ {y : E3 | ‖y‖ < r0 ∧ ‖y + r • e0‖ < R} := by
    intro y ⟨hy1, hy2⟩
    refine ⟨hy1, ?_⟩
    have hy0_gt : -r0 < y 0 := by
      have h0 : |y 0| ≤ ‖y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y (0 : Fin 3)
      linarith [(abs_le.mp h0).1]
    have ht0_gt : -r0 < t0 := lt_trans hy0_gt hy2
    have ht0_le : t0 ≤ (R ^ 2 - r ^ 2 - r0 ^ 2) / (2 * r) := by
      have hmax : t0 = min r0 ((R ^ 2 - r ^ 2 - r0 ^ 2) / (2 * r)) := by
        dsimp [t0]
        exact max_eq_right_of_lt (by
          by_contra hle
          push_neg at hle
          have : t0 = -r0 := max_eq_left hle
          linarith)
      rw [hmax]; exact min_le_right _ _
    have hinner : @inner ℝ E3 _ y e0 = y 0 := by
      simp [e0, EuclideanSpace.inner_single_right]
    have hsq : ‖y + r • e0‖ ^ 2 < R ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, hinner, norm_smul, norm_e0,
        Real.norm_eq_abs, abs_of_pos hr_pos, mul_one]
      have h2r : 2 * r * t0 ≤ R ^ 2 - r ^ 2 - r0 ^ 2 :=
        (le_div_iff₀ (by positivity)).mp ht0_le |> fun h => by linarith
      have hy_sq : ‖y‖ ^ 2 < r0 ^ 2 := by nlinarith [norm_nonneg y]
      nlinarith
    have hRpos : 0 < R := lt_of_lt_of_le R1_pos hR
    nlinarith [norm_nonneg (y + r • e0)]
  have hmeas_lt : volume {y : E3 | ‖y‖ < r0 ∧ ‖y + r • e0‖ < R} ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono (t := ball (0 : E3) r0) ?_) measure_ball_lt_top)
    intro y hy; exact mem_ball_zero_iff.mpr hy.1
  rw [hvol1, hvol2]
  calc capFrac ‖a‖ R * volume.real (ball (0 : E3) r0)
      = volume.real (ball (0 : E2) 1) * (r0 ^ 2 * (t0 + r0) - (t0 ^ 3 + r0 ^ 3) / 3) := by
        rw [ball_volume_real_e3 r0 r0_pos]
        unfold capFrac
        dsimp only [r, t0]
        field_simp [r0_pos.ne']
        ring
    _ = volume.real {y : E3 | ‖y‖ < r0 ∧ y 0 < t0} := (cap_volume_real r0 t0 r0_pos ht1 ht2).symm
    _ ≤ volume.real {y : E3 | ‖y‖ < r0 ∧ ‖y + r • e0‖ < R} := measureReal_mono hsub hmeas_lt

-- ============================================================================
-- Section 3: 15-term weighted ball-indicator bound and 22-interval check
-- ============================================================================

private noncomputable def weightVal (r : ℝ) : ℝ :=
  (1219 / 20000) * capFrac r (33 / 25) +
  (5623 / 100000) * capFrac r (7 / 5) +
  (2251 / 50000) * capFrac r (3 / 2) +
  (3247 / 100000) * capFrac r (81 / 50) +
  (2051 / 100000) * capFrac r (7 / 4) +
  (339 / 25000) * capFrac r (19 / 10) +
  (6 / 625) * capFrac r (21 / 10) +
  (143 / 25000) * capFrac r (47 / 20) +
  (61 / 20000) * capFrac r (53 / 20) +
  (151 / 100000) * capFrac r 3 +
  (83 / 100000) * capFrac r (7 / 2) +
  (9 / 25000) * capFrac r (21 / 5) +
  (13 / 100000) * capFrac r (26 / 5) +
  (1 / 25000) * capFrac r (33 / 5) +
  (1 / 50000) * capFrac r (42 / 5)

private lemma weightVal_anti {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) :
    weightVal r₂ ≤ weightVal r₁ := by
  unfold weightVal
  have hc : ∀ R : ℝ, r0 ≤ R → capFrac r₂ R ≤ capFrac r₁ R := fun R hR => capFrac_anti_r hr₁ h12 hR
  gcongr
  · exact hc _ (by norm_num [r0])
  · exact hc _ (by norm_num [r0])
  · exact hc _ (by norm_num [r0])
  · exact hc _ (by norm_num [r0])
  · exact hc _ (by norm_num [r0])
  · exact hc _ (by norm_num [r0])
  · exact hc _ (by norm_num [r0])
  · exact hc _ (by norm_num [r0])
  · exact hc _ (by norm_num [r0])
  · exact hc _ (by norm_num [r0])
  · exact hc _ (by norm_num [r0])
  · exact hc _ (by norm_num [r0])
  · exact hc _ (by norm_num [r0])
  · exact hc _ (by norm_num [r0])
  · exact hc _ (by norm_num [r0])

private lemma neg_pairEnergy_le_quarter (r : ℝ) : -pairEnergy r ≤ 1 / 4 := by
  unfold pairEnergy
  have h12 : (r ^ 12)⁻¹ = ((r ^ 6)⁻¹) ^ 2 := by
    rw [show (12 : ℕ) = 6 * 2 by norm_num, pow_mul, inv_pow]
  rw [h12]
  nlinarith [sq_nonneg ((r ^ 6)⁻¹ - 1 / 2)]

private lemma neg_pairEnergy_anti {r₁ r₂ : ℝ} (hr₁ : 113 / 100 ≤ r₁) (h12 : r₁ ≤ r₂) :
    -pairEnergy r₂ ≤ -pairEnergy r₁ := by
  unfold pairEnergy
  have h1 : 0 < r₁ ^ 6 := pow_pos (by linarith) 6
  have h2 : 0 < r₂ ^ 6 := pow_pos (by linarith) 6
  have hpow : r₁ ^ 6 ≤ r₂ ^ 6 := pow_le_pow_left₀ (by linarith) h12 6
  have hinv : (r₂ ^ 6)⁻¹ ≤ (r₁ ^ 6)⁻¹ := inv_anti₀ h1 hpow
  have hhalf : (r₁ ^ 6)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ h1 (by norm_num)]
    have : (113 / 100 : ℝ) ^ 6 ≤ r₁ ^ 6 := pow_le_pow_left₀ (by norm_num) hr₁ 6
    linarith [show (2 : ℝ) ≤ (113 / 100 : ℝ) ^ 6 by norm_num]
  have h12_1 : (r₁ ^ 12)⁻¹ = ((r₁ ^ 6)⁻¹) ^ 2 := by
    rw [show (12 : ℕ) = 6 * 2 by norm_num, pow_mul, inv_pow]
  have h12_2 : (r₂ ^ 12)⁻¹ = ((r₂ ^ 6)⁻¹) ^ 2 := by
    rw [show (12 : ℕ) = 6 * 2 by norm_num, pow_mul, inv_pow]
  rw [h12_1, h12_2]
  have : ((r₁ ^ 6)⁻¹ - ((r₁ ^ 6)⁻¹) ^ 2) - ((r₂ ^ 6)⁻¹ - ((r₂ ^ 6)⁻¹) ^ 2) =
      ((r₁ ^ 6)⁻¹ - (r₂ ^ 6)⁻¹) * (1 - (r₁ ^ 6)⁻¹ - (r₂ ^ 6)⁻¹) := by ring
  nlinarith

private lemma interval_check {r tL tR : ℝ} (hL : 113 / 100 ≤ tL) (hr1 : tL ≤ r) (hr2 : r ≤ tR)
    (hpt : -pairEnergy tL ≤ 111 / 100 * weightVal tR) :
    -pairEnergy r ≤ 111 / 100 * weightVal r := by
  have h1 : -pairEnergy r ≤ -pairEnergy tL := neg_pairEnergy_anti hL hr1
  have h2 : weightVal tR ≤ weightVal r := weightVal_anti (by linarith) hr2
  linarith

private lemma neg_pairEnergy_le_part1 {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 69 / 50) :
    -pairEnergy r ≤ 111 / 100 * weightVal r := by
  by_cases h1 : r ≤ 113 / 100
  · have hq := neg_pairEnergy_le_quarter r
    have hw := weightVal_anti (by linarith) h1
    have hpt : (1 / 4 : ℝ) ≤ 111 / 100 * weightVal (113 / 100) := by
      norm_num [weightVal, capFrac, r0]
    linarith
  push_neg at h1
  by_cases h2 : r ≤ 29 / 25
  · exact interval_check le_rfl h1.le h2 (by norm_num [pairEnergy, weightVal, capFrac, r0])
  push_neg at h2
  by_cases h3 : r ≤ 119 / 100
  · exact interval_check (by norm_num) h2.le h3 (by norm_num [pairEnergy, weightVal, capFrac, r0])
  push_neg at h3
  by_cases h4 : r ≤ 123 / 100
  · exact interval_check (by norm_num) h3.le h4 (by norm_num [pairEnergy, weightVal, capFrac, r0])
  push_neg at h4
  by_cases h5 : r ≤ 129 / 100
  · exact interval_check (by norm_num) h4.le h5 (by norm_num [pairEnergy, weightVal, capFrac, r0])
  push_neg at h5
  exact interval_check (by norm_num) h5.le hr2 (by norm_num [pairEnergy, weightVal, capFrac, r0])

private lemma neg_pairEnergy_le_part2 {r : ℝ} (hr1 : 69 / 50 ≤ r) (hr2 : r ≤ 111 / 50) :
    -pairEnergy r ≤ 111 / 100 * weightVal r := by
  by_cases h7 : r ≤ 3 / 2
  · exact interval_check (by norm_num) hr1 h7 (by norm_num [pairEnergy, weightVal, capFrac, r0])
  push_neg at h7
  by_cases h8 : r ≤ 163 / 100
  · exact interval_check (by norm_num) h7.le h8 (by norm_num [pairEnergy, weightVal, capFrac, r0])
  push_neg at h8
  by_cases h9 : r ≤ 44 / 25
  · exact interval_check (by norm_num) h8.le h9 (by norm_num [pairEnergy, weightVal, capFrac, r0])
  push_neg at h9
  by_cases h10 : r ≤ 19 / 10
  · exact interval_check (by norm_num) h9.le h10 (by norm_num [pairEnergy, weightVal, capFrac, r0])
  push_neg at h10
  by_cases h11 : r ≤ 41 / 20
  · exact interval_check (by norm_num) h10.le h11 (by norm_num [pairEnergy, weightVal, capFrac, r0])
  push_neg at h11
  exact interval_check (by norm_num) h11.le hr2 (by norm_num [pairEnergy, weightVal, capFrac, r0])

private lemma neg_pairEnergy_le_part3 {r : ℝ} (hr1 : 111 / 50 ≤ r) (hr2 : r ≤ 7 / 2) :
    -pairEnergy r ≤ 111 / 100 * weightVal r := by
  by_cases h13 : r ≤ 241 / 100
  · exact interval_check (by norm_num) hr1 h13 (by norm_num [pairEnergy, weightVal, capFrac, r0])
  push_neg at h13
  by_cases h14 : r ≤ 131 / 50
  · exact interval_check (by norm_num) h13.le h14 (by norm_num [pairEnergy, weightVal, capFrac, r0])
  push_neg at h14
  by_cases h15 : r ≤ 143 / 50
  · exact interval_check (by norm_num) h14.le h15 (by norm_num [pairEnergy, weightVal, capFrac, r0])
  push_neg at h15
  by_cases h16 : r ≤ 63 / 20
  · exact interval_check (by norm_num) h15.le h16 (by norm_num [pairEnergy, weightVal, capFrac, r0])
  push_neg at h16
  exact interval_check (by norm_num) h16.le hr2 (by norm_num [pairEnergy, weightVal, capFrac, r0])

private lemma neg_pairEnergy_le_part4 {r : ℝ} (hr1 : 7 / 2 ≤ r) (hr2 : r ≤ 8) :
    -pairEnergy r ≤ 111 / 100 * weightVal r := by
  by_cases h18 : r ≤ 401 / 100
  · exact interval_check (by norm_num) hr1 h18 (by norm_num [pairEnergy, weightVal, capFrac, r0])
  push_neg at h18
  by_cases h19 : r ≤ 443 / 100
  · exact interval_check (by norm_num) h18.le h19 (by norm_num [pairEnergy, weightVal, capFrac, r0])
  push_neg at h19
  by_cases h20 : r ≤ 26 / 5
  · exact interval_check (by norm_num) h19.le h20 (by norm_num [pairEnergy, weightVal, capFrac, r0])
  push_neg at h20
  by_cases h21 : r ≤ 163 / 25
  · exact interval_check (by norm_num) h20.le h21 (by norm_num [pairEnergy, weightVal, capFrac, r0])
  push_neg at h21
  exact interval_check (by norm_num) h21.le hr2 (by norm_num [pairEnergy, weightVal, capFrac, r0])

private lemma neg_pairEnergy_le_weightVal {r : ℝ} (hr1 : 1 ≤ r) (hr8 : r ≤ 8) :
    -pairEnergy r ≤ 111 / 100 * weightVal r := by
  by_cases ha : r ≤ 69 / 50
  · exact neg_pairEnergy_le_part1 hr1 ha
  by_cases hb : r ≤ 111 / 50
  · exact neg_pairEnergy_le_part2 (by linarith) hb
  by_cases hc : r ≤ 7 / 2
  · exact neg_pairEnergy_le_part3 (by linarith) hc
  exact neg_pairEnergy_le_part4 (by linarith) hr8

private lemma sum_capFrac_le (S₁ : Finset E3)
    (hge : ∀ a ∈ S₁, 1 ≤ ‖a‖)
    (hsep : ∀ a ∈ S₁, ∀ b ∈ S₁, a ≠ b → 29 / 40 ≤ dist a b)
    (R : ℝ) (hR : R1 ≤ R) :
    ∑ a ∈ S₁, capFrac ‖a‖ R ≤ (R ^ 3 - R1 ^ 3) / r0 ^ 3 := by
  let V0 := volume.real (ball (0 : E3) r0)
  have hV0_pos : 0 < V0 :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E3) r0_pos).ne' measure_ball_lt_top.ne
  let f : E3 → Set E3 := fun a => ball a r0 ∩ ball (0 : E3) R
  have hdisj : (↑S₁ : Set E3).PairwiseDisjoint f := by
    intro a ha b hb hab
    refine Set.disjoint_left.mpr fun x hxa hxb => ?_
    have h1 := mem_ball.mp hxa.1
    have h2 := mem_ball.mp hxb.1
    have h3 := hsep a ha b hb hab
    have h4 := dist_triangle_left a b x
    linarith [show (29 / 40 : ℝ) = 2 * r0 by norm_num [r0]]
  have hsub : (⋃ a ∈ S₁, f a) ⊆ ball (0 : E3) R \ ball (0 : E3) R1 := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hx
    refine ⟨hxa.2, ?_⟩
    rw [mem_ball_zero_iff, not_lt]
    have h1 : dist x a < r0 := mem_ball.mp hxa.1
    have h2 : 1 ≤ ‖a‖ := hge a ha
    have h3 : ‖a‖ - ‖x‖ ≤ dist x a := by
      rw [dist_comm, dist_eq_norm]
      exact norm_sub_norm_le a x
    linarith [show R1 = 1 - r0 by norm_num [R1, r0]]
  have hmeas_ann : volume (ball (0 : E3) R \ ball (0 : E3) R1) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top)
  have hmeas_f : ∀ a ∈ S₁, volume (f a) ≠ ⊤ := fun a _ =>
    ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_ball_lt_top)
  have hvol_le : ∑ a ∈ S₁, volume.real (f a) ≤ volume.real (ball (0 : E3) R \ ball (0 : E3) R1) := by
    rw [← measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_ball.inter measurableSet_ball)
      hmeas_f]
    exact measureReal_mono hsub hmeas_ann
  have hvol_ann : volume.real (ball (0 : E3) R \ ball (0 : E3) R1) =
      ((R ^ 3 - R1 ^ 3) / r0 ^ 3) * V0 := by
    have hsub_balls : ball (0 : E3) R1 ⊆ ball (0 : E3) R := ball_subset_ball hR
    have hvol_diff : volume.real (ball (0 : E3) R \ ball (0 : E3) R1) =
        volume.real (ball (0 : E3) R) - volume.real (ball (0 : E3) R1) := by
      rw [measureReal_def, measureReal_def, measureReal_def,
        measure_diff hsub_balls measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
        ENNReal.toReal_sub_of_le (measure_mono hsub_balls) measure_ball_lt_top.ne]
    rw [hvol_diff, ball_volume_real_e3 R (lt_of_lt_of_le R1_pos hR), ball_volume_real_e3 R1 R1_pos]
    dsimp [V0]
    rw [ball_volume_real_e3 r0 r0_pos]
    field_simp [r0_pos.ne']
  have hsum_cap : (∑ a ∈ S₁, capFrac ‖a‖ R) * V0 ≤ ((R ^ 3 - R1 ^ 3) / r0 ^ 3) * V0 := by
    calc (∑ a ∈ S₁, capFrac ‖a‖ R) * V0
        = ∑ a ∈ S₁, capFrac ‖a‖ R * V0 := Finset.sum_mul ..
      _ ≤ ∑ a ∈ S₁, volume.real (f a) :=
          Finset.sum_le_sum fun a ha => ball_inter_ball_cap_le a R (hge a ha) hR
      _ ≤ volume.real (ball (0 : E3) R \ ball (0 : E3) R1) := hvol_le
      _ = ((R ^ 3 - R1 ^ 3) / r0 ^ 3) * V0 := hvol_ann
  exact le_of_mul_le_mul_right hsum_cap hV0_pos

theorem main : OMA.R_lennard_jones_cluster_minimal_pair_distance_R1_H2_R1.H1 := by
  classical
  intro S _ hrad hsep
  let S₁ := S.filter (fun a => 1 ≤ ‖a‖)
  have hdrop : ∑ a ∈ S, -pairEnergy ‖a‖ ≤ ∑ a ∈ S₁, -pairEnergy ‖a‖ := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun a => 1 ≤ ‖a‖)]
    have hle0 : ∑ a ∈ S.filter (fun a => ¬ 1 ≤ ‖a‖), -pairEnergy ‖a‖ ≤ 0 := by
      refine Finset.sum_nonpos fun a ha => ?_
      have haS : a ∈ S := (Finset.mem_filter.mp ha).1
      have hlt1 : ‖a‖ < 1 := not_le.mp (Finset.mem_filter.mp ha).2
      have hpos : 0 < ‖a‖ := by linarith [(hrad a haS).1]
      unfold pairEnergy
      have h6 : ‖a‖ ^ 6 ≤ 1 := by
        calc ‖a‖ ^ 6 ≤ 1 ^ 6 := pow_le_pow_left₀ hpos.le hlt1.le 6
          _ = 1 := one_pow 6
      have h12 : ‖a‖ ^ 12 ≤ ‖a‖ ^ 6 := by
        calc ‖a‖ ^ 12 = ‖a‖ ^ 6 * ‖a‖ ^ 6 := by ring
          _ ≤ ‖a‖ ^ 6 * 1 := mul_le_mul_of_nonneg_left h6 (by positivity)
          _ = ‖a‖ ^ 6 := mul_one _
      have hinv : (‖a‖ ^ 6)⁻¹ ≤ (‖a‖ ^ 12)⁻¹ := inv_anti₀ (by positivity) h12
      linarith
    linarith
  have hS₁_ge : ∀ a ∈ S₁, 1 ≤ ‖a‖ := fun a ha => (Finset.mem_filter.mp ha).2
  have hS₁_sep : ∀ a ∈ S₁, ∀ b ∈ S₁, a ≠ b → 29 / 40 ≤ dist a b := fun a ha b hb hab =>
    hsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
  have hbound : ∀ R : ℝ, R1 ≤ R → ∑ a ∈ S₁, capFrac ‖a‖ R ≤ (R ^ 3 - R1 ^ 3) / r0 ^ 3 :=
    sum_capFrac_le S₁ hS₁_ge hS₁_sep
  have hsum_w : ∑ a ∈ S₁, -pairEnergy ‖a‖ ≤ 111 / 100 * ∑ a ∈ S₁, weightVal ‖a‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    exact neg_pairEnergy_le_weightVal (hS₁_ge a ha) (hrad a (Finset.mem_filter.mp ha).1).2
  have hW_expand : ∑ a ∈ S₁, weightVal ‖a‖ =
      (1219 / 20000) * ∑ a ∈ S₁, capFrac ‖a‖ (33 / 25) +
      (5623 / 100000) * ∑ a ∈ S₁, capFrac ‖a‖ (7 / 5) +
      (2251 / 50000) * ∑ a ∈ S₁, capFrac ‖a‖ (3 / 2) +
      (3247 / 100000) * ∑ a ∈ S₁, capFrac ‖a‖ (81 / 50) +
      (2051 / 100000) * ∑ a ∈ S₁, capFrac ‖a‖ (7 / 4) +
      (339 / 25000) * ∑ a ∈ S₁, capFrac ‖a‖ (19 / 10) +
      (6 / 625) * ∑ a ∈ S₁, capFrac ‖a‖ (21 / 10) +
      (143 / 25000) * ∑ a ∈ S₁, capFrac ‖a‖ (47 / 20) +
      (61 / 20000) * ∑ a ∈ S₁, capFrac ‖a‖ (53 / 20) +
      (151 / 100000) * ∑ a ∈ S₁, capFrac ‖a‖ 3 +
      (83 / 100000) * ∑ a ∈ S₁, capFrac ‖a‖ (7 / 2) +
      (9 / 25000) * ∑ a ∈ S₁, capFrac ‖a‖ (21 / 5) +
      (13 / 100000) * ∑ a ∈ S₁, capFrac ‖a‖ (26 / 5) +
      (1 / 25000) * ∑ a ∈ S₁, capFrac ‖a‖ (33 / 5) +
      (1 / 50000) * ∑ a ∈ S₁, capFrac ‖a‖ (42 / 5) := by
    simp only [weightVal, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hW_le : ∑ a ∈ S₁, weightVal ‖a‖ ≤
      (1219 / 20000) * (((33 / 25 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (5623 / 100000) * (((7 / 5 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (2251 / 50000) * (((3 / 2 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (3247 / 100000) * (((81 / 50 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (2051 / 100000) * (((7 / 4 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (339 / 25000) * (((19 / 10 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (6 / 625) * (((21 / 10 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (143 / 25000) * (((47 / 20 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (61 / 20000) * (((53 / 20 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (151 / 100000) * (((3 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (83 / 100000) * (((7 / 2 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (9 / 25000) * (((21 / 5 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (13 / 100000) * (((26 / 5 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (1 / 25000) * (((33 / 5 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (1 / 50000) * (((42 / 5 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) := by
    rw [hW_expand]
    gcongr
    · exact hbound _ (by norm_num [R1])
    · exact hbound _ (by norm_num [R1])
    · exact hbound _ (by norm_num [R1])
    · exact hbound _ (by norm_num [R1])
    · exact hbound _ (by norm_num [R1])
    · exact hbound _ (by norm_num [R1])
    · exact hbound _ (by norm_num [R1])
    · exact hbound _ (by norm_num [R1])
    · exact hbound _ (by norm_num [R1])
    · exact hbound _ (by norm_num [R1])
    · exact hbound _ (by norm_num [R1])
    · exact hbound _ (by norm_num [R1])
    · exact hbound _ (by norm_num [R1])
    · exact hbound _ (by norm_num [R1])
    · exact hbound _ (by norm_num [R1])
  have hnum : 111 / 100 * (
      (1219 / 20000) * (((33 / 25 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (5623 / 100000) * (((7 / 5 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (2251 / 50000) * (((3 / 2 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (3247 / 100000) * (((81 / 50 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (2051 / 100000) * (((7 / 4 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (339 / 25000) * (((19 / 10 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (6 / 625) * (((21 / 10 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (143 / 25000) * (((47 / 20 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (61 / 20000) * (((53 / 20 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (151 / 100000) * (((3 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (83 / 100000) * (((7 / 2 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (9 / 25000) * (((21 / 5 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (13 / 100000) * (((26 / 5 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (1 / 25000) * (((33 / 5 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3) +
      (1 / 50000) * (((42 / 5 : ℝ) ^ 3 - R1 ^ 3) / r0 ^ 3)) ≤ 26 := by
    norm_num [R1, r0]
  linarith

end LJBoundedPacking

theorem OMA.solution : OMA.R_lennard_jones_cluster_minimal_pair_distance_R1_H2_R1.H1 :=
  LJBoundedPacking.main


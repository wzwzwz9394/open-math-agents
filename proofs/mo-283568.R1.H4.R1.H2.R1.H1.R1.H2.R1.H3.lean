import OMAReductions.R_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3

open OMA.S_mo_283568 OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1
open MeasureTheory Metric Set
open scoped Topology

noncomputable def solid (l : ℕ) (u : S2 → ℝ) (y : E3) : ℝ :=
  ‖y‖ ^ l * radialExtend u y

noncomputable def radius (l : ℕ) : ℝ := (2 * ((l : ℝ) + 1))⁻¹

noncomputable def energy (u : S2 → ℝ) : ℝ :=
  ∫ p : S2, (u p)^2 ∂((volume : Measure E3).toSphere)

noncomputable def ballEnergy (f : E3 → ℝ) (x : E3) (r : ℝ) : ℝ :=
  ∫ y in ball x r, (f y)^2

private lemma solid_smul_sphere (l : ℕ) (u : S2 → ℝ) (p : S2) {t : ℝ} (ht : 0 < t) :
    solid l u (t • (p : E3)) = t^l * u p := by
  have hp : ‖(p : E3)‖ = 1 := by simpa using p.property
  have hn : ‖t • (p : E3)‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht.le, hp, mul_one]
  have hz : t • (p : E3) ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne ht.ne')
  rw [solid, hn, radialExtend, dif_neg hz]
  congr 2
  apply Subtype.ext
  change ‖t • (p : E3)‖⁻¹ • (t • (p : E3)) = (p : E3)
  rw [hn, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

private lemma solid_measurable (l : ℕ) {u : S2 → ℝ} (hu : Continuous u) :
    Measurable (solid l u) := by
  apply measurable_of_continuousOn_compl_singleton 0
  rw [continuousOn_iff_continuous_domRestrict]
  let e := homeomorphUnitSphereProd E3
  have he (y : ({0}ᶜ : Set E3)) :
      solid l u y = ‖(y : E3)‖^l * u (e y).1 := by
    simp only [solid, radialExtend, dif_neg (show (y : E3) ≠ 0 from y.property)]
    congr 2
    apply Subtype.ext
    change ‖(y : E3)‖⁻¹ • (y : E3) = ((e y).1 : E3)
    simp [e, homeomorphUnitSphereProd_apply_fst_coe]
  change Continuous (fun y : ({0}ᶜ : Set E3) => solid l u y)
  simp_rw [he]
  exact (continuous_norm.comp continuous_subtype_val).pow l |>.mul
    (hu.comp (continuous_fst.comp e.continuous))

private lemma solid_integrable (l : ℕ) {u : S2 → ℝ} (hu : Continuous u) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun y => (solid l u y)^2) (ball 0 R) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  refine IntegrableOn.of_bound measure_ball_lt_top ((solid_measurable l hu).pow_const 2).aestronglyMeasurable
    ((R^l * |B|)^2) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  have hyn : ‖y‖ ≤ R := by simpa using (mem_ball.mp hy).le
  have hv : ‖radialExtend u y‖ ≤ |B| := by
    unfold radialExtend
    split
    · simp
    · exact (hB _ (mem_univ _)).trans (le_abs_self _)
  rw [norm_pow, solid, norm_mul, norm_pow, norm_norm]
  gcongr

private lemma radial_integral (l : ℕ) {R : ℝ} (hR : 0 < R) :
    (∫ t : Ioi (0 : ℝ), (Iio R).indicator (fun t : ℝ => t ^ (2*l)) t
      ∂Measure.volumeIoiPow 2) = R^(2*l+3) / (2*l+3 : ℕ) := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul]
  · rw [integral_subtype_comap measurableSet_Ioi
      (fun t : ℝ => Real.toNNReal (t ^ 2) • (Iio R).indicator (fun t : ℝ => t ^ (2*l)) t)]
    calc
      _ = ∫ t in Ioi (0 : ℝ), (Iio R).indicator (fun t : ℝ => t^(2*l+2)) t := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        change (Real.toNNReal (t^2)) • (Iio R).indicator (fun t : ℝ => t^(2*l)) t = _
        rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _)]
        by_cases h : t ∈ Iio R
        · rw [indicator_of_mem h, indicator_of_mem h, smul_eq_mul, pow_add]
          ring
        · simp [indicator_of_notMem h]
      _ = ∫ t in Ioo 0 R, t ^ (2*l+2) := by
        rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
      _ = _ := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le,
          integral_pow]
        have hk : 2*l+2+1 = 2*l+3 := by omega
        rw [← Nat.cast_succ, Nat.succ_eq_add_one, hk]
        simp
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

private lemma solid_ball_formula (l : ℕ) (u : S2 → ℝ) {R : ℝ} (hR : 0 < R) :
    ballEnergy (solid l u) 0 R = energy u * (R^(2*l+3) / (2*l+3 : ℕ)) := by
  let e := homeomorphUnitSphereProd E3
  let f : E3 → ℝ := (ball 0 R).indicator fun y => (solid l u y)^2
  let F : S2 × Ioi (0 : ℝ) → ℝ :=
    fun z => (u z.1)^2 * (Iio R).indicator (fun t : ℝ => t^(2*l)) z.2
  have hp (z : S2 × Ioi (0 : ℝ)) : f (e.symm z) = F z := by
    have ht : 0 < (z.2 : ℝ) := z.2.property
    have hn : ‖(z.1 : E3)‖ = 1 := by simpa using z.1.property
    have hz : (e.symm z : E3) = (z.2 : ℝ) • (z.1 : E3) := homeomorphUnitSphereProd_symm_apply_coe ..
    have hm : (e.symm z : E3) ∈ ball 0 R ↔ (z.2 : ℝ) ∈ Iio R := by
      rw [hz, mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le, hn, mul_one]
      rfl
    change (ball (0 : E3) R).indicator (fun y => (solid l u y)^2) (e.symm z) =
      (u z.1)^2 * (Iio R).indicator (fun t : ℝ => t^(2*l)) z.2
    by_cases h : (z.2 : ℝ) ∈ Iio R
    · rw [ indicator_of_mem (hm.mpr h), indicator_of_mem h, hz, solid_smul_sphere l u z.1 ht,
        mul_pow, ← pow_mul, Nat.mul_comm l 2, mul_comm]
    · rw [indicator_of_notMem (h ∘ hm.mp), indicator_of_notMem h, mul_zero]
  have hdim : Module.finrank ℝ E3 - 1 = 2 := by simp [E3]
  have hp' : (fun y : ({0}ᶜ : Set E3) => f y) = F ∘ e := by
    funext y
    simpa [e.symm_apply_apply] using hp (e y)
  calc
    _ = ∫ y : E3, f y := (integral_indicator measurableSet_ball).symm
    _ = ∫ y : ({0}ᶜ : Set E3), f y ∂((volume : Measure E3).comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
    _ = ∫ z, F z ∂((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow 2)) := by
      rw [hp']
      have hm := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
      rw [hdim] at hm
      exact hm.integral_comp e.measurableEmbedding F
    _ = energy u * (∫ t : Ioi (0 : ℝ), (Iio R).indicator (fun t : ℝ => t^(2*l)) t
        ∂Measure.volumeIoiPow 2) :=
      integral_prod_mul (fun p : S2 => (u p)^2)
        (fun t : Ioi (0 : ℝ) => (Iio R).indicator (fun t : ℝ => t^(2*l)) t)
    _ = _ := by rw [radial_integral l hR]

theorem bound : H3 := by
  intro l u hu x
  let r := radius l
  let R := 1 + r
  have hL : (1 : ℝ) ≤ (l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  have hr : 0 < r := by unfold r radius; positivity
  have hR : 0 < R := by unfold R; positivity
  have hinv : r * (2 * ((l : ℝ) + 1)) = 1 := inv_mul_cancel₀ (by positivity)
  have hrle : r ≤ 1 / 2 := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hL)]
  have hsub : ball (x : E3) r ⊆ ball (0 : E3) R := by
    intro y hy
    have hx : dist (x : E3) 0 = 1 := x.property
    have hy' := mem_ball.mp hy
    exact mem_ball.mpr (by linarith [dist_triangle y (x : E3) 0])
  have hpow : R^(2*l+2) ≤ 3 := by
    calc
      _ ≤ (Real.exp r)^(2*l+2) := by
        apply pow_le_pow_left₀ hR.le
        simpa [R, add_comm] using Real.add_one_le_exp r
      _ = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        linarith
      _ ≤ _ := Real.exp_one_lt_three.le
  have hfrac : R^(2*l+3) / (2*l+3 : ℕ) ≤ 8*r := by
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast
    rw [show 2*l+3 = (2*l+2)+1 by omega, pow_succ]
    have hb := mul_le_mul_of_nonneg_right hpow hR.le
    dsimp [R] at hb
    nlinarith
  calc
    _ ≤ ballEnergy (solid l u) 0 R :=
      integral_mono_measure (Measure.restrict_mono hsub le_rfl) (ae_of_all _ fun y => sq_nonneg _)
        (solid_integrable l hu hR)
    _ = energy u * (R^(2*l+3) / (2*l+3 : ℕ)) := solid_ball_formula l u hR
    _ ≤ _ := by
      change _ ≤ 8 * r * energy u
      rw [mul_comm (8 * r)]
      exact mul_le_mul_of_nonneg_left hfrac (integral_nonneg fun _ => sq_nonneg _)

end OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 :=
  OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3.bound

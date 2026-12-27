import OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4

open Set MeasureTheory ProbabilityTheory
open scoped Interval NNReal

open private kineticMode initialDensity from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
open private frequency from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
open private transportMode transportDensity gaussianMode from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private noncomputable def leftProfile (x : ℝ) : ℝ :=
  if Real.sin (Real.pi / 2 * x) < 0 then 1 else 0
private noncomputable def wave (k : ℕ) (x : ℝ) := Real.sin (frequency k * x)

private lemma profile_measurable : Measurable leftProfile := by
  unfold leftProfile
  exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
    measurable_const measurable_const

private lemma profile_abs_le (x : ℝ) : |leftProfile x| ≤ 1 := by
  unfold leftProfile
  split_ifs <;> norm_num

private lemma profile_periodic : Function.Periodic leftProfile 4 := by
  intro x
  have h : Real.pi / 2 * (x + 4) = Real.pi / 2 * x + 2 * Real.pi := by ring
  simp [leftProfile, h, Real.sin_add_two_pi]

private lemma profile_reflect (x : ℝ) : leftProfile (2 - x) = leftProfile x := by
  have h : Real.pi / 2 * (2 - x) = Real.pi - Real.pi / 2 * x := by ring
  simp [leftProfile, h, Real.sin_pi_sub]

private lemma wave_periodic (k : ℕ) : Function.Periodic (wave k) 4 := by
  intro x
  have h : frequency k * (x + 4) = frequency k * x + (↑(2 * k + 1) : ℝ) * (2 * Real.pi) := by
    push_cast
    unfold frequency
    ring
  simp only [wave, h, Real.sin_add_nat_mul_two_pi]

private lemma wave_reflect (k : ℕ) (x : ℝ) : wave k (2 - x) = wave k x := by
  have h : frequency k * (2 - x) = (↑(2 * k + 1) : ℝ) * Real.pi - frequency k * x := by
    push_cast
    unfold frequency
    ring
  rw [wave, h, Real.sin_nat_mul_pi_sub, pow_add, pow_mul]
  simp [wave]

private lemma bounded_interval {g : ℝ → ℝ} (hg : Measurable g)
    (h : ∀ x, |g x| ≤ 1) (S T : ℝ) : IntervalIntegrable g volume S T := by
  rw [intervalIntegrable_iff]
  refine (integrableOn_const (C := (1 : ℝ)) (by simp [uIoc])).mono'
    hg.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simpa [Real.norm_eq_abs] using h x

private lemma shift_int (k : ℕ) (s t S T : ℝ) :
    IntervalIntegrable (fun x => wave k (x + s) * leftProfile (x + t)) volume S T :=
  bounded_interval ((by unfold wave; fun_prop : Measurable fun x => wave k (x + s)).mul
      (profile_measurable.comp (by fun_prop))) (fun x => by
    change |wave k (x + s) * leftProfile (x + t)| ≤ 1
    rw [abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one _) (profile_abs_le _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)) S T

private lemma left_initial (k : ℕ) :
    (∫ x in (-1 : ℝ)..1, wave k x * leftProfile x) = -(frequency k)⁻¹ := by
  have hL : (∫ x in (-1 : ℝ)..0, wave k x * leftProfile x) =
      ∫ x in (-1 : ℝ)..0, wave k x := by
    simp only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    have h₀ : Real.pi / 2 * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hx.2
    have h₁ : -Real.pi < Real.pi / 2 * x := by nlinarith [Real.pi_pos, hx.1]
    rcases eq_or_lt_of_le h₀ with hzero | hneg
    · have hx0 : x = 0 := (mul_eq_zero.mp hzero).resolve_left (by positivity)
      simp [hx0, wave]
    · simp [leftProfile, Real.sin_neg_of_neg_of_neg_pi_lt hneg h₁]
  have hR : (∫ x in (0 : ℝ)..1, wave k x * leftProfile x) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    trans ∫ _x in Ioc (0 : ℝ) 1, (0 : ℝ)
    · apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      have h₀ : 0 < Real.pi / 2 * x := mul_pos (by positivity) hx.1
      have h₁ : Real.pi / 2 * x < Real.pi := by nlinarith [Real.pi_pos, hx.2]
      simp [leftProfile, (Real.sin_pos_of_pos_of_lt_pi h₀ h₁).not_gt]
    · simp
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (shift_int k 0 0 (-1) 0) (shift_int k 0 0 0 1)
  simp only [add_zero] at hsplit
  rw [← hsplit, hL, hR, add_zero]
  have hpos : 0 < frequency k := by unfold frequency; positivity
  have hcos : Real.cos (frequency k) = 0 := by
    rw [show frequency k = Real.pi / 2 + (k : ℝ) * Real.pi by unfold frequency; ring,
      Real.cos_add, Real.cos_pi_div_two, Real.sin_nat_mul_pi]
    ring
  unfold wave
  rw [intervalIntegral.integral_comp_mul_left Real.sin hpos.ne', integral_sin]
  simp [hcos, Real.cos_neg, smul_eq_mul, mul_comm]

private noncomputable def slice (k : ℕ) (u : ℝ) :=
  ∫ x in (-1 : ℝ)..1, wave k x * leftProfile (x - u)

private lemma symmetric_slice (k : ℕ) (u : ℝ) :
    slice k u + slice k (-u) = -(2 * (frequency k)⁻¹) * Real.cos (frequency k * u) := by
  let g := fun x => wave k x * leftProfile (x - u)
  let f := fun x => wave k (x + u) * leftProfile x
  have hgsym (x : ℝ) : g (2 - x) = wave k x * leftProfile (x + u) := by
    dsimp [g]
    rw [wave_reflect, show 2 - x - u = 2 - (x + u) by ring, profile_reflect]
  have hfsym (x : ℝ) : f (2 - x) = wave k (x - u) * leftProfile x := by
    dsimp [f]
    rw [show 2 - x + u = 2 - (x - u) by ring, wave_reflect, profile_reflect]
  have hgi (S T : ℝ) : IntervalIntegrable g volume S T := by
    simpa [g, sub_eq_add_neg] using shift_int k 0 (-u) S T
  have hfi (S T : ℝ) : IntervalIntegrable f volume S T := by
    simpa [f] using shift_int k u 0 S T
  have hperiod : Function.Periodic f 4 := by
    intro x
    dsimp [f]
    rw [show x + 4 + u = (x + u) + 4 by ring, wave_periodic, profile_periodic]
  have hshift : (∫ x in (-1 : ℝ)..3, g x) = ∫ x in (-1 : ℝ)..3, f x := by
    have h := intervalIntegral.integral_comp_sub_right (a := (-1 : ℝ)) (b := 3) f u
    have h' := hperiod.intervalIntegral_add_eq (-1 - u) (-1)
    change (∫ x in -1 - u..-1 - u + 4, f x) = ∫ x in -1..-1 + 4, f x at h'
    have h₃ : (3 : ℝ) - u = -1 - u + 4 := by ring
    have h₄ : (-1 : ℝ) + 4 = 3 := by norm_num
    rw [← h₃, h₄] at h'
    simpa [f, g] using h.trans h'
  change (∫ x in (-1 : ℝ)..1, g x) +
    (∫ x in (-1 : ℝ)..1, wave k x * leftProfile (x - -u)) = _
  have hgReflect : (∫ x in (-1 : ℝ)..1, wave k x * leftProfile (x - -u)) =
      ∫ x in (1 : ℝ)..3, g x := by
    simpa only [hgsym, sub_neg_eq_add, show (2 : ℝ) - 1 = 1 by norm_num,
      show (2 : ℝ) - -1 = 3 by norm_num] using
        intervalIntegral.integral_comp_sub_left (a := (-1 : ℝ)) (b := 1) g 2
  have hfReflect : (∫ x in (1 : ℝ)..3, f x) =
      ∫ x in (-1 : ℝ)..1, wave k (x - u) * leftProfile x := by
    simpa only [hfsym, show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) - -1 = 3 by norm_num]
      using (intervalIntegral.integral_comp_sub_left (a := (-1 : ℝ)) (b := 1) f 2).symm
  rw [hgReflect, intervalIntegral.integral_add_adjacent_intervals (hgi _ _) (hgi _ _), hshift,
    ← intervalIntegral.integral_add_adjacent_intervals (hfi (-1) 1) (hfi 1 3), hfReflect]
  have hi := shift_int k (-u) 0 (-1) 1
  simp only [add_zero, ← sub_eq_add_neg] at hi
  rw [← intervalIntegral.integral_add (hfi (-1) 1) hi]
  have heq (x : ℝ) :
      f x + wave k (x - u) * leftProfile x =
        (2 * Real.cos (frequency k * u)) * (wave k x * leftProfile x) := by
    unfold f wave
    rw [mul_add, mul_sub, Real.sin_add, Real.sin_sub]
    ring
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul, left_initial]
  ring

private noncomputable abbrev normalLaw : Measure ℝ := gaussianReal 0 1

private lemma gaussian_cos (a : ℝ) :
    (∫ v, Real.cos (a * v) ∂normalLaw) = Real.exp (-a ^ 2 / 2) := by
  let f := fun v : ℝ => Complex.exp (((v * a : ℝ) : ℂ) * Complex.I)
  have hf : Integrable f normalLaw :=
    (integrable_const (1 : ℝ)).mono' (by unfold f; fun_prop)
      (ae_of_all _ fun v => by simp [f, Complex.norm_exp])
  have h := Complex.reCLM.integral_comp_comm hf
  have hchar : (∫ v, f v ∂normalLaw) = Complex.exp (-(a : ℂ) ^ 2 / 2) := by
    simpa [normalLaw, charFun_apply_real, f, mul_comm, neg_div] using
      (charFun_gaussianReal (μ := 0) (v := 1) a)
  rw [hchar] at h
  simpa [f, mul_comm, ← Complex.ofReal_pow, Complex.exp_re] using h

private lemma expected_slice (k : ℕ) (t : ℝ) :
    (∫ v, slice k (t * v) ∂normalLaw) = gaussianMode k t := by
  let g := fun v : ℝ => slice k (t * v)
  have hgMeas : Measurable g := by
    have h : Measurable (fun p : ℝ × ℝ => wave k p.2 * leftProfile (p.2 - t * p.1)) :=
      (by unfold wave; fun_prop : Measurable (fun p : ℝ × ℝ => wave k p.2)).mul
        (profile_measurable.comp (by fun_prop))
    simpa [g, slice, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      using (h.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioc (-1 : ℝ) 1))).measurable
  have hg : Integrable g normalLaw := by
    refine (integrable_const (2 : ℝ)).mono' hgMeas.aestronglyMeasurable ?_
    apply ae_of_all
    intro v
    change ‖∫ x in (-1 : ℝ)..1, wave k x * leftProfile (x - t * v)‖ ≤ 2
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x => wave k x * leftProfile (x - t * v)) (a := (-1 : ℝ)) (b := 1)
      (C := 1) (by
        intro x _
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (Real.abs_sin_le_one _) (profile_abs_le _) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _))
    norm_num at h
    exact h
  have hm : normalLaw.map (fun x => -x) = normalLaw := by
    simpa [normalLaw] using (gaussianReal_map_neg (μ := 0) (v := 1))
  have hgneg : Integrable (fun v => g (-v)) normalLaw :=
    (show MeasurePreserving (fun v : ℝ => -v) normalLaw normalLaw from ⟨by fun_prop, hm⟩).integrable_comp_of_integrable hg
  have he : (∫ v, g (-v) ∂normalLaw) = ∫ v, g v ∂normalLaw := by
    rw [← integral_map (by fun_prop : AEMeasurable (fun x : ℝ => -x) normalLaw)
      hgMeas.aestronglyMeasurable, hm]
  have h : (∫ v, g v ∂normalLaw) + (∫ v, g (-v) ∂normalLaw) =
      -(2 * (frequency k)⁻¹) * Real.exp (-(frequency k * t) ^ 2 / 2) := by
    rw [← integral_add hg hgneg, ← gaussian_cos, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun v => by
      simpa [g, mul_neg, mul_assoc] using symmetric_slice k (t * v)
  rw [he] at h
  change (∫ v, g v ∂normalLaw) = gaussianMode k t
  unfold gaussianMode
  linarith only [h, show -(2 * (frequency k)⁻¹) * Real.exp (-(frequency k * t) ^ 2 / 2) =
    2 * (-Real.exp (-(frequency k * t) ^ 2 / 2) / frequency k) by ring]

private noncomputable def coords : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma coords_preserving : MeasurePreserving coords :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

private lemma coords_apply (v : Plane) : coords v = (v 0, v 1) := rfl

private lemma gaussian_marginal (g : ℝ → ℝ) :
    (∫ v : Plane, (2 * Real.pi)⁻¹ * Real.exp (-(1 / 2) * ‖v‖ ^ 2) * g (v 0)) =
      ∫ v, g v ∂normalLaw := by
  rw [normalLaw, integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  have h (v : Plane) : (2 * Real.pi)⁻¹ * Real.exp (-(1 / 2) * ‖v‖ ^ 2) * g (v 0) =
      (gaussianPDFReal 0 1 (coords v).1 * g (coords v).1) * gaussianPDFReal 0 1 (coords v).2 := by
    rw [coords_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [show -(1 / 2 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) =
        - (v 0 ^ 2 / (2 * 1)) + - (v 1 ^ 2 / (2 * 1)) by ring, Real.exp_add]
    have hs := Real.sq_sqrt (show 0 ≤ 2 * Real.pi by positivity)
    field_simp [show Real.sqrt (2 * Real.pi) ≠ 0 by positivity]
    rw [hs, mul_comm (g _)]
  simp_rw [h]
  rw [coords_preserving.integral_comp coords.measurableEmbedding
      (fun z => (gaussianPDFReal 0 1 z.1 * g z.1) * gaussianPDFReal 0 1 z.2), Measure.volume_eq_prod,
    integral_prod_mul (fun x => gaussianPDFReal 0 1 x * g x) (gaussianPDFReal 0 1),
    integral_gaussianPDFReal_eq_one _ (by norm_num : (1 : NNReal) ≠ 0), mul_one]
  simp [smul_eq_mul]

private lemma kinetic_free (r : ℝ) (hr : 0 < r) (k : ℕ) (t : ℝ) :
    transportMode r k t = gaussianMode k t := by
  let w := fun x v : ℝ => wave k x * leftProfile (x - t * v)
  have hv (x : Plane) :
      (∫ v : Plane, Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2 * x 0)) *
        transportDensity r t x v) =
      (2 * r)⁻¹ * ∫ v : ℝ, w (x 0) v ∂normalLaw := by
    rw [← integral_const_mul, ← gaussian_marginal]
    apply integral_congr_ae
    exact ae_of_all _ fun v => by
      unfold transportDensity initialDensity w leftProfile wave frequency
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      change _ * ((if Real.sin (Real.pi / 2 * (x 0 - t * v 0)) < 0 then (2 * r)⁻¹ else 0) * _) = _
      split_ifs <;> ring
  unfold transportMode kineticMode
  simp_rw [hv]
  let D := Icc (-1 : ℝ) 1 ×ˢ Icc (-r) r
  have hrect : {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r} = coords ⁻¹' D := by
    ext x
    simp only [D, mem_setOf_eq, mem_preimage, coords_apply, mem_prod, mem_Icc, abs_le]
  rw [hrect]
  change (∫ x in coords ⁻¹' D, (2 * r)⁻¹ * ∫ v : ℝ, w (coords x).1 v ∂normalLaw) = _
  rw [coords_preserving.setIntegral_preimage_emb coords.measurableEmbedding
    (fun z => (2 * r)⁻¹ * ∫ v : ℝ, w z.1 v ∂normalLaw) D, Measure.volume_eq_prod]
  unfold D
  rw [← Measure.prod_restrict, integral_fun_fst (fun x => (2 * r)⁻¹ * ∫ v : ℝ, w x v ∂normalLaw)]
  have hmass : (volume.restrict (Icc (-r) r)).real univ = 2 * r := by
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [hmass, smul_eq_mul, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hInt : Integrable (fun p : ℝ × ℝ => w p.1 p.2)
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod normalLaw) := by
    haveI : IsFiniteMeasure (volume.restrict (Icc (-1 : ℝ) 1)) :=
      ⟨by simp [Real.volume_Icc]⟩
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact ((by unfold wave; fun_prop : Measurable fun p : ℝ × ℝ => wave k p.1).mul
        (profile_measurable.comp (by fun_prop))).aestronglyMeasurable
    · change ‖wave k p.1 * leftProfile (p.1 - t * p.2)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one _) (profile_abs_le _) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
  rw [integral_integral_swap hInt]
  simpa [w, slice, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Icc_eq_integral_Ioc] using expected_slice k t

end OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4

theorem OMA.solution :
    OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 :=
  OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4.kinetic_free

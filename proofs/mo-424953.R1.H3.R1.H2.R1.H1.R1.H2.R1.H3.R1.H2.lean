import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- The covering calculation comes from the sibling reduction
-- mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.

open Set Topology

namespace OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma norm_sq_E2 (v : E2) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  rw [Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma e2_ext {u v : E2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Complex-plane identification of `E2`. -/
private noncomputable def e2ToComplex : E2 ≃ₜ ℂ where
  toFun v := Complex.equivRealProdCLM.symm (v 0, v 1)
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  left_inv v := e2_ext rfl rfl
  right_inv z := Complex.ext rfl rfl
  continuous_toFun := by
    have h0 : Continuous (fun v : E2 => v 0) :=
      PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0
    have h1 : Continuous (fun v : E2 => v 1) :=
      PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1
    exact Complex.equivRealProdCLM.symm.continuous.comp (h0.prodMk h1)
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_re
    · exact Complex.continuous_im

/-- Norm preservation of `e2ToComplex`. -/
private lemma norm_e2ToComplex (v : E2) : ‖e2ToComplex v‖ = ‖v‖ := by
  have h1 : ‖e2ToComplex v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_E2, Complex.sq_norm, Complex.normSq_apply]
    change v 0 * v 0 + v 1 * v 1 = (v 0) ^ 2 + (v 1) ^ 2
    ring
  nlinarith [norm_nonneg (e2ToComplex v), norm_nonneg v]

/-- 2D No-Retraction Theorem via homotopy lifting along `ℝ → AddCircle (2 * π)`. -/
private lemma no_retraction_closedBall_sphere :
    ¬ ∃ r : Metric.closedBall (0 : E2) 1 → Metric.sphere (0 : E2) 1,
      Continuous r ∧ ∀ x : Metric.closedBall (0 : E2) 1, ‖x.1‖ = 1 → (r x).1 = x.1 := by
  rintro ⟨r, hr_cont, hr_id⟩
  let toCircle : Metric.sphere (0 : E2) 1 → Circle := fun y =>
    ⟨e2ToComplex y.1, by
      simp [Submonoid.unitSphere, norm_e2ToComplex, mem_sphere_zero_iff_norm.mp y.2]⟩
  have htoCircle_cont : Continuous toCircle :=
    (e2ToComplex.continuous.comp continuous_subtype_val).subtype_mk _
  let q : Metric.closedBall (0 : E2) 1 → AddCircle (2 * Real.pi) :=
    AddCircle.homeomorphCircle'.symm ∘ toCircle ∘ r
  have hq_cont : Continuous q :=
    AddCircle.homeomorphCircle'.symm.continuous.comp (htoCircle_cont.comp hr_cont)
  let ray : unitInterval × unitInterval → Metric.closedBall (0 : E2) 1 := fun p =>
    ⟨(p.1 : ℝ) • WithLp.toLp 2 ![Real.cos (2 * Real.pi * (p.2 : ℝ)),
        Real.sin (2 * Real.pi * (p.2 : ℝ))], by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg p.1.2.1]
      have hunit : ‖(WithLp.toLp 2 ![Real.cos (2 * Real.pi * (p.2 : ℝ)),
          Real.sin (2 * Real.pi * (p.2 : ℝ))] : E2)‖ = 1 := by
        have hsq : ‖(WithLp.toLp 2 ![Real.cos (2 * Real.pi * (p.2 : ℝ)),
            Real.sin (2 * Real.pi * (p.2 : ℝ))] : E2)‖ ^ 2 = 1 := by
          rw [norm_sq_E2]
          change (Real.cos (2 * Real.pi * (p.2 : ℝ))) ^ 2 +
            (Real.sin (2 * Real.pi * (p.2 : ℝ))) ^ 2 = 1
          exact Real.cos_sq_add_sin_sq _
        nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (2 * Real.pi * (p.2 : ℝ)),
          Real.sin (2 * Real.pi * (p.2 : ℝ))] : E2)]
      rw [hunit, mul_one]
      exact p.1.2.2⟩
  have hray_cont : Continuous ray := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_subtype_val.comp continuous_fst).smul ?_
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Real.continuous_cos.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
    · exact Real.continuous_sin.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
  let F : C(unitInterval × unitInterval, AddCircle (2 * Real.pi)) := ⟨q ∘ ray, hq_cont.comp hray_cont⟩
  have hcov : IsCoveringMap ((↑) : ℝ → AddCircle (2 * Real.pi)) :=
    AddCircle.isCoveringMap_coe (2 * Real.pi)
  have hF0 : ∀ t : unitInterval, F (0, t) = q ⟨0, by simp⟩ := by
    intro t
    change q (ray (0, t)) = q ⟨0, by simp⟩
    congr 1
    apply Subtype.ext
    change ((0 : ℝ) • _) = 0
    simp
  obtain ⟨e₀, he₀⟩ := QuotientAddGroup.mk_surjective (q ⟨0, by simp⟩)
  let f₀ : C(unitInterval, ℝ) := ContinuousMap.const unitInterval e₀
  have hF_init : ∀ t : unitInterval, F (0, t) = ((f₀ t : ℝ) : AddCircle (2 * Real.pi)) := by
    intro t
    rw [hF0 t]
    exact he₀.symm
  let L : C(unitInterval × unitInterval, ℝ) := hcov.liftHomotopy F f₀ hF_init
  have hL_lifts : ∀ s t : unitInterval, ((L (s, t) : ℝ) : AddCircle (2 * Real.pi)) = F (s, t) :=
    fun s t => congrFun (hcov.liftHomotopy_lifts F f₀ hF_init) (s, t)
  have hL_zero : ∀ t : unitInterval, L (0, t) = e₀ :=
    fun t => hcov.liftHomotopy_zero F f₀ hF_init t
  have hF_end : ∀ s : unitInterval, F (s, 1) = F (s, 0) := by
    intro s
    change q (ray (s, 1)) = q (ray (s, 0))
    congr 1
    apply Subtype.ext
    apply e2_ext
    · change (s : ℝ) * Real.cos (2 * Real.pi * 1) = (s : ℝ) * Real.cos (2 * Real.pi * 0)
      simp [Real.cos_two_pi]
    · change (s : ℝ) * Real.sin (2 * Real.pi * 1) = (s : ℝ) * Real.sin (2 * Real.pi * 0)
      simp [Real.sin_two_pi]
  have hdiff_zero : ∀ s : unitInterval, L (s, 1) - L (s, 0) = 0 := by
    have hcont : Continuous (fun s : unitInterval => L (s, 1) - L (s, 0)) :=
      (L.continuous.comp (continuous_id.prodMk continuous_const)).sub
        (L.continuous.comp (continuous_id.prodMk continuous_const))
    have hcomp : (((↑) : ℝ → AddCircle (2 * Real.pi)) ∘ (fun s : unitInterval => L (s, 1) - L (s, 0))) =
        (((↑) : ℝ → AddCircle (2 * Real.pi)) ∘ (fun _ : unitInterval => (0 : ℝ))) := by
      funext s
      simp only [Function.comp_apply, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zero]
      rw [hL_lifts s 1, hL_lifts s 0, hF_end s, sub_self]
    have heq := hcov.eq_of_comp_eq hcont continuous_const hcomp (0 : unitInterval) (by
      rw [hL_zero 1, hL_zero 0, sub_self])
    exact fun s => congrFun heq s
  have hF_top : ∀ t : unitInterval, F (1, t) = ((2 * Real.pi * (t : ℝ) : ℝ) : AddCircle (2 * Real.pi)) := by
    intro t
    change AddCircle.homeomorphCircle'.symm (toCircle (r (ray (1, t)))) = _
    have hnorm : ‖(ray (1, t)).1‖ = 1 := by
      have hsq : ‖(ray (1, t)).1‖ ^ 2 = 1 := by
        rw [norm_sq_E2]
        change (1 * Real.cos (2 * Real.pi * (t : ℝ))) ^ 2 +
          (1 * Real.sin (2 * Real.pi * (t : ℝ))) ^ 2 = 1
        simp [Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (ray (1, t)).1]
    have hr1 : (r (ray (1, t))).1 = (ray (1, t)).1 := hr_id (ray (1, t)) hnorm
    apply AddCircle.homeomorphCircle'.injective
    rw [AddCircle.homeomorphCircle'.apply_symm_apply, AddCircle.homeomorphCircle'_apply_mk]
    apply Subtype.ext
    rw [Circle.coe_exp]
    change e2ToComplex (r (ray (1, t))).1 = Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)
    rw [hr1]
    apply Complex.ext
    · change 1 * Real.cos (2 * Real.pi * (t : ℝ)) =
        (Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)).re
      rw [Complex.exp_ofReal_mul_I_re, one_mul]
    · change 1 * Real.sin (2 * Real.pi * (t : ℝ)) =
        (Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)).im
      rw [Complex.exp_ofReal_mul_I_im, one_mul]
  have hL10_zero : ((L (1, 0) : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
    rw [hL_lifts 1 0, hF_top 0]
    simp
  have htop_eq : ∀ t : unitInterval, L (1, t) = L (1, 0) + 2 * Real.pi * (t : ℝ) := by
    have hcont1 : Continuous (fun t : unitInterval => L (1, t)) :=
      L.continuous.comp (continuous_const.prodMk continuous_id)
    have hcont2 : Continuous (fun t : unitInterval => L (1, 0) + 2 * Real.pi * (t : ℝ)) :=
      continuous_const.add (continuous_const.mul continuous_subtype_val)
    have hcomp : (((↑) : ℝ → AddCircle (2 * Real.pi)) ∘ (fun t : unitInterval => L (1, t))) =
        (((↑) : ℝ → AddCircle (2 * Real.pi)) ∘ (fun t : unitInterval => L (1, 0) + 2 * Real.pi * (t : ℝ))) := by
      funext t
      simp only [Function.comp_apply, QuotientAddGroup.mk_add]
      rw [hL_lifts 1 t, hF_top t, hL10_zero, zero_add]
    have heq := hcov.eq_of_comp_eq hcont1 hcont2 hcomp (0 : unitInterval) (by simp)
    exact fun t => congrFun heq t
  have h1 := hdiff_zero 1
  have h2 := htop_eq 1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hval : ((1 : unitInterval) : ℝ) = 1 := rfl
  rw [hval, mul_one] at h2
  linarith

end OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 :=
  OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2.no_retraction_closedBall_sphere

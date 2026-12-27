import OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2

open Set MeasureTheory
open scoped Interval InnerProductSpace

open private IsKinetic kineticMode initialDensity initialDensity_measurable transport_measurable
  collision from OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
open private transportDensity transportMode collisionDensity collisionMode from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private def rect (r : ℝ) := {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}
private noncomputable def test (k : ℕ) (x : Plane) :=
  Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2 * x 0))

private lemma test_measurable (k : ℕ) : Measurable (test k) := by
  unfold test
  exact Real.measurable_sin.comp (((EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.const_mul _).const_mul _)

private lemma rect_finite (r : ℝ) : volume (rect r) ≠ ⊤ := by
  refine ne_of_lt ((measure_mono ?_).trans_lt
    (measure_closedBall_lt_top (μ := volume) (x := (0 : Plane)) (r := 1 + |r|)))
  intro x hx
  change |x 0| ≤ 1 ∧ |x 1| ≤ r at hx
  have hx1 : |x 1| ≤ |r| := hx.2.trans (le_abs_self r)
  have hs : ‖x‖ ^ 2 = |x 0| ^ 2 + |x 1| ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]
  have hsq := add_le_add
    (pow_le_pow_left₀ (abs_nonneg _) hx.1 2)
    (pow_le_pow_left₀ (abs_nonneg _) hx1 2)
  have h : ‖x‖ ≤ 1 + |r| := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    nlinarith [abs_nonneg r]
  simpa [Metric.mem_closedBall, dist_zero_right] using h

private lemma gauss_integrable (b : ℝ) (hb : 0 < b) :
    Integrable (fun v : Plane => Real.exp (-b * ‖v‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b := (b : ℂ)) (by simpa) 0 (0 : Plane)).norm
  convert h using 1
  ext v
  simp [Complex.norm_exp, Complex.mul_re, ← Complex.ofReal_pow]

private lemma mode_measurable (r : ℝ) (k : ℕ) {G : ℝ → Plane → Plane → ℝ}
    (hG : Measurable fun p : ℝ × Plane × Plane => G p.1 p.2.1 p.2.2) :
    Measurable (fun t => kineticMode r k (G t)) := by
  have hg : Measurable (fun p : (ℝ × Plane) × Plane =>
      test k p.1.2 * G p.1.1 p.1.2 p.2) :=
    ((test_measurable k).comp measurable_fst.snd).mul
      (hG.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  change Measurable (fun t => ∫ x in rect r, ∫ v, test k x * G t x v)
  exact (hg.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable

private lemma mode_inner_integrable_and_bound (k : ℕ) {g : Plane → Plane → ℝ}
    (hg : Measurable fun p : Plane × Plane => g p.1 p.2) {U : Plane → ℝ}
    (hU : Integrable U) (h : ∀ x v, |g x v| ≤ U v) (x : Plane) :
    Integrable (fun v => test k x * g x v) ∧
      |∫ v, test k x * g x v| ≤ ∫ v, U v := by
  have hb : ∀ v, ‖test k x * g x v‖ ≤ U v := by
    intro v
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)).trans
      ((one_mul _).trans_le (h x v))
  refine ⟨hU.mono' ?_ (ae_of_all _ hb), ?_⟩
  · exact ((hg.comp (measurable_const.prodMk measurable_id)).const_mul _).aestronglyMeasurable
  · rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hU (ae_of_all _ hb)

private lemma mode_outer_integrable_and_bound (r : ℝ) (k : ℕ) {g : Plane → Plane → ℝ}
    (hg : Measurable fun p : Plane × Plane => g p.1 p.2) {U : Plane → ℝ}
    (hU : Integrable U) (h : ∀ x v, |g x v| ≤ U v) :
    IntegrableOn (fun x => ∫ v, test k x * g x v) (rect r) ∧
      |kineticMode r k g| ≤ ∫ _x in rect r, (∫ v, U v) := by
  have hc : IntegrableOn (fun _ : Plane => ∫ v, U v) (rect r) :=
    integrableOn_const (rect_finite r)
  have hm : Measurable fun p : Plane × Plane => test k p.1 * g p.1 p.2 :=
    ((test_measurable k).comp measurable_fst).mul hg
  have hb : ∀ x, ‖∫ v, test k x * g x v‖ ≤ ∫ v, U v := by
    intro x
    rw [Real.norm_eq_abs]
    exact (mode_inner_integrable_and_bound k hg hU h x).2
  refine ⟨hc.mono' hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (ae_of_all _ hb), ?_⟩
  change |∫ x in rect r, ∫ v, test k x * g x v| ≤ _
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hc (ae_of_all _ hb)

private lemma mode_interval (r : ℝ) (k : ℕ) {G : ℝ → Plane → Plane → ℝ}
    (hG : Measurable fun p : ℝ × Plane × Plane => G p.1 p.2.1 p.2.2)
    {U : Plane → ℝ} (hU : Integrable U) (h : ∀ t ≥ 0, ∀ x v, |G t x v| ≤ U v)
    {S T : ℝ} (hS : 0 ≤ S) (hST : S ≤ T) :
    IntervalIntegrable (fun t => kineticMode r k (G t)) volume S T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hST]
  apply (integrableOn_const (C := ∫ _x in rect r, ∫ v, U v)
    (μ := volume) (s := Ioc S T) (by simp)).mono'
    (mode_measurable r k hG).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hg : Measurable (fun p : Plane × Plane => G t p.1 p.2) :=
    hG.comp (measurable_const.prodMk measurable_id)
  rw [Real.norm_eq_abs]
  exact (mode_outer_integrable_and_bound r k hg hU (h t (hS.trans ht.1.le))).2

private lemma transport_slice_measurable (r t : ℝ) :
    Measurable (fun p : Plane × Plane => transportDensity r t p.1 p.2) := by
  let f := fun s (p : Plane × Plane) => transportDensity r s p.1 p.2
  have h : Measurable (Function.uncurry f) := transport_measurable (initialDensity_measurable r)
  exact Measurable.of_uncurry_left (f := f) (x := t) h

set_option maxHeartbeats 1400000 in
theorem mild_mode :
    OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro r c A β hr hβ k F hF S T hS hST
  let B := (2 * r)⁻¹ * (2 * Real.pi)⁻¹
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hU := (gauss_integrable β hβ).const_mul A
  have hV := (gauss_integrable (1 / 2) (by norm_num)).const_mul B
  have hFbound (t : ℝ) (ht : 0 ≤ t) (x v : Plane) :
      |F t x v| ≤ A * Real.exp (-β * ‖v‖ ^ 2) := by
    rw [abs_of_nonneg (hF.2.1 t ht x v)]
    exact hF.2.2.1 t ht x v
  have hDmeas : Measurable fun p : ℝ × Plane × Plane =>
      transportDensity r p.1 p.2.1 p.2.2 := transport_measurable (initialDensity_measurable r)
  have hDbound (t : ℝ) (x v : Plane) :
      |transportDensity r t x v| ≤ B * Real.exp (-(1 / 2) * ‖v‖ ^ 2) := by
    unfold transportDensity initialDensity
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      dsimp [B]
      ring_nf
      rfl
    · simp only [zero_mul, abs_zero]
      positivity
  have hfi := mode_interval r k hF.1 hU hFbound hS hST
  have hdi : IntervalIntegrable (transportMode r k) volume S T :=
    mode_interval r k hDmeas hV (fun t _ => hDbound t) hS hST
  refine ⟨hfi, hdi, ?_⟩
  have hpoint (t : ℝ) (ht : 0 ≤ t) :
      collisionMode r c k F t = kineticMode r k (F t) - transportMode r k t := by
    have hdensity (x v : Plane) : collisionDensity c F t x v =
        F t x v - transportDensity r t x v := by
      have h := hF.2.2.2.2 t ht (x - t • v) v
      rw [sub_add_cancel] at h
      have hline (s : ℝ) : x - t • v + s • v = x - (t - s) • v := by module
      simp_rw [hline] at h
      unfold collisionDensity transportDensity
      exact (eq_sub_iff_add_eq).2 (by rw [add_comm]; exact h.symm)
    have hfmeas : Measurable (fun p : Plane × Plane => F t p.1 p.2) :=
      hF.1.comp (measurable_const.prodMk measurable_id)
    have hdmeas := transport_slice_measurable r t
    have hfi := mode_outer_integrable_and_bound r k hfmeas hU (hFbound t ht)
    have hdi := mode_outer_integrable_and_bound r k hdmeas hV (hDbound t)
    change (∫ x in rect r, ∫ v, test k x * collisionDensity c F t x v) =
      (∫ x in rect r, ∫ v, test k x * F t x v) -
      (∫ x in rect r, ∫ v, test k x * transportDensity r t x v)
    rw [← integral_sub hfi.1 hdi.1]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    simp_rw [hdensity, mul_sub]
    exact integral_sub (mode_inner_integrable_and_bound k hfmeas hU (hFbound t ht) x).1
      (mode_inner_integrable_and_bound k hdmeas hV (hDbound t) x).1
  have hEq : (∫ t in S..T, collisionMode r c k F t) =
      ∫ t in S..T, kineticMode r k (F t) - transportMode r k t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hST]
    exact fun t ht => hpoint t (hS.trans ht.1)
  rw [hEq, intervalIntegral.integral_sub hfi hdi]
  ring

end OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution :
    OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 :=
  OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2.mild_mode

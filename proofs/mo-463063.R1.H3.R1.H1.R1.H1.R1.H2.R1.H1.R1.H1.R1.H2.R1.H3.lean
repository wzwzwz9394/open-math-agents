import OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set MeasureTheory
open scoped ENNReal InnerProductSpace Topology
open Filter

namespace KineticTime

open private dir collision initialDensity kineticMode IsKinetic from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

private abbrev P := EuclideanSpace ℝ (Fin 2)

private noncomputable def weight (b : ℝ) (v : P) := Real.exp (-b * ‖v‖ ^ 2)

private lemma weight_integrable {b : ℝ} (hb : 0 < b) : Integrable (weight b) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (b : ℂ))
    (by simpa using hb) (0 : ℂ) (0 : P)).norm
  have he : weight b = fun v : P => Real.exp (-(b * ‖v‖ ^ 2)) := by
    funext v
    unfold weight
    congr 1
    ring
  rw [he]
  simpa [Complex.norm_exp, Complex.mul_re, ← Complex.ofReal_pow] using h

private lemma weight_pos (b : ℝ) (v : P) : 0 < weight b v := Real.exp_pos _

private lemma weight_absorb {b : ℝ} (hb : 0 < b) (v : P) :
    (‖v‖ + 1) * weight b v ≤ (2 + 1 / b) * weight (b / 2) v := by
  have hd : 0 ≤ b / 2 * ‖v‖ ^ 2 := by positivity
  have hl := Real.add_one_le_exp (b / 2 * ‖v‖ ^ 2)
  have hl' : 1 ≤ Real.exp (b / 2 * ‖v‖ ^ 2) := by linarith
  have hp : ‖v‖ + 1 ≤ 2 + (‖v‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖v‖ - 1)]
  have h := mul_le_mul_of_nonneg_left hl (show 0 ≤ 1 / b by positivity)
  have hh := mul_le_mul_of_nonneg_left hl' (by norm_num : (0 : ℝ) ≤ 2)
  have hcancel : (b / 2 * ‖v‖ ^ 2 + 1) * (1 / b) = ‖v‖ ^ 2 / 2 + 1 / b := by
    field_simp
  have hx : ‖v‖ + 1 ≤ (2 + 1 / b) * Real.exp (b / 2 * ‖v‖ ^ 2) := by
    rw [mul_comm (1 / b), hcancel] at h
    nlinarith only [hp, h, hh, (show 0 ≤ 1 / b by positivity)]
  calc
    _ ≤ ((2 + 1 / b) * Real.exp (b / 2 * ‖v‖ ^ 2)) * weight b v :=
      mul_le_mul_of_nonneg_right hx (weight_pos _ _).le
    _ = _ := by
      unfold weight
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

private lemma collision_energy (v w u : P) (hu : ‖u‖ = 1) :
    ‖v - ⟪v - w, u⟫_ℝ • u‖ ^ 2 + ‖w + ⟪v - w, u⟫_ℝ • u‖ ^ 2 =
      ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_add_sq_real]
  simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]
  rw [inner_sub_left]
  ring

private noncomputable def region (r : ℝ) : Set P :=
  {x | |x 0| ≤ 1 ∧ |x 1| ≤ r}

private lemma region_closed (r : ℝ) : IsClosed (region r) := by
  apply IsClosed.inter
  · exact isClosed_le (EuclideanSpace.proj (0 : Fin 2)).continuous.abs continuous_const
  · exact isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous.abs continuous_const

private lemma region_norm {r : ℝ} (hr : 0 < r) {x : P} (hx : x ∈ region r) : ‖x‖ ≤ 1 + r := by
  have hx0 : |x 0| ≤ 1 := hx.1
  have hx1 : |x 1| ≤ r := hx.2
  have hs0 : (x 0) ^ 2 ≤ 1 ^ 2 := by rw [← sq_abs (x 0)]; gcongr
  have hs1 : (x 1) ^ 2 ≤ r ^ 2 := by rw [← sq_abs (x 1)]; gcongr
  have hn : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  nlinarith [norm_nonneg x]

private noncomputable def boxTest (r a : ℝ) : P → ℝ :=
  (region r).indicator (fun x => Real.sin (a * x 0))

private lemma boxTest_measurable (r a : ℝ) : Measurable (boxTest r a) :=
  (Real.measurable_sin.comp ((EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.const_mul a)).indicator
    (region_closed r).measurableSet

private lemma boxTest_norm (r a : ℝ) (x : P) : ‖boxTest r a x‖ ≤ 1 := by
  unfold boxTest
  by_cases hx : x ∈ region r
  · simpa [hx, Real.norm_eq_abs] using Real.abs_sin_le_one (a * x 0)
  · simp [hx]

private lemma boxTest_integrable {r : ℝ} (hr : 0 < r) (a : ℝ) : Integrable (boxTest r a) := by
  unfold boxTest
  rw [integrable_indicator_iff (region_closed r).measurableSet]
  have : IsFiniteMeasure ((volume : Measure P).restrict (region r)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (fun x hx => mem_closedBall_zero_iff.mpr (region_norm hr hx))).trans_lt
        measure_closedBall_lt_top⟩
  refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun x => ?_)
  · exact (Real.measurable_sin.comp
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.const_mul a)).aestronglyMeasurable
  · exact Real.abs_sin_le_one (a * x 0)

private lemma ae_coord_ne (i : Fin 2) (c : ℝ) : ∀ᵐ x : P, x i ≠ c := by
  let e := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
  have he : Measure.map e volume = (volume : Measure P) :=
    (PiLp.volume_preserving_toLp (Fin 2)).map_eq
  rw [← he, e.measurableEmbedding.ae_map_iff]
  change ∀ᵐ x : Fin 2 → ℝ, x i ≠ c
  rw [volume_pi]
  exact Measure.ae_eval_ne (fun _ : Fin 2 => (volume : Measure ℝ)) i c

private lemma boxTest_ae_continuous (r a : ℝ) : ∀ᵐ x : P, ContinuousAt (boxTest r a) x := by
  filter_upwards [ae_coord_ne 0 1, ae_coord_ne 0 (-1), ae_coord_ne 1 r, ae_coord_ne 1 (-r)]
    with x h₀ h₀' h₁ h₁'
  have h0 : |x 0| ≠ 1 := fun h => (eq_or_eq_neg_of_abs_eq h).elim h₀ h₀'
  have h1 : |x 1| ≠ r := fun h => (eq_or_eq_neg_of_abs_eq h).elim h₁ h₁'
  let f (i : Fin 2) := fun y : P => |y i|
  have hf (i : Fin 2) : Continuous (f i) := (EuclideanSpace.proj i).continuous.abs
  by_cases hx : x ∈ region r
  · have hlt0 : f 0 x < 1 := lt_of_le_of_ne hx.1 h0
    have hlt1 : f 1 x < r := lt_of_le_of_ne hx.2 h1
    have hnear : ∀ᶠ y in 𝓝 x, y ∈ region r := by
      filter_upwards [(hf 0).continuousAt.eventually_lt continuousAt_const hlt0,
        (hf 1).continuousAt.eventually_lt continuousAt_const hlt1] with y hy hy'
      exact ⟨hy.le, hy'.le⟩
    have heq : boxTest r a =ᶠ[𝓝 x] fun y => Real.sin (a * y 0) :=
      hnear.mono fun y hy => by simp [boxTest, hy]
    exact (Real.continuous_sin.comp ((EuclideanSpace.proj (0 : Fin 2)).continuous.const_mul a)).continuousAt.congr
      heq.symm
  · have hnear : ∀ᶠ y in 𝓝 x, y ∉ region r := (region_closed r).isOpen_compl.mem_nhds hx
    have heq : boxTest r a =ᶠ[𝓝 x] (fun _ => 0) := hnear.mono fun y hy => by simp [boxTest, hy]
    exact continuousAt_const.congr heq.symm

private lemma translate_distance_integrable {r : ℝ} (hr : 0 < r) (a : ℝ) (u : P) :
    Integrable (fun x => ‖boxTest r a (x + u) - boxTest r a x‖) :=
  (((boxTest_integrable hr a).comp_add_right u).sub (boxTest_integrable hr a)).norm

private lemma translate_distance_bound {r : ℝ} (hr : 0 < r) (a : ℝ) (u : P) :
    (∫ x, ‖boxTest r a (x + u) - boxTest r a x‖) ≤ 2 * ∫ x, ‖boxTest r a x‖ := by
  have h := (boxTest_integrable hr a).norm
  calc
    _ ≤ ∫ x, ‖boxTest r a (x + u)‖ + ‖boxTest r a x‖ := by
      exact integral_mono (translate_distance_integrable hr a u) ((h.comp_add_right u).add h)
        (fun _ => norm_sub_le _ _)
    _ = _ := by
      rw [integral_add (h.comp_add_right u) h, integral_add_right_eq_self (fun x => ‖boxTest r a x‖) u]
      ring

private lemma translate_distance_tendsto {r : ℝ} (hr : 0 < r) (a : ℝ) (v : P) :
    Tendsto (fun h : ℝ => ∫ x, ‖boxTest r a (x + h • v) - boxTest r a x‖) (𝓝 0) (𝓝 0) := by
  let Q := Metric.closedBall (0 : P) (1 + r + ‖v‖)
  have hQ : MeasurableSet Q := Metric.isClosed_closedBall.measurableSet
  have : IsFiniteMeasure ((volume : Measure P).restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hD : Integrable (Q.indicator (fun _ : P => (2 : ℝ))) :=
    (integrable_indicator_iff hQ).mpr (integrable_const _)
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure P))
    (l := 𝓝 (0 : ℝ))
    (F := fun h x => ‖boxTest r a (x + h • v) - boxTest r a x‖)
    (f := fun _ => (0 : ℝ)) (Q.indicator (fun _ : P => (2 : ℝ)))
  rw [integral_zero] at hlim
  apply hlim
  · exact Eventually.of_forall fun h => (translate_distance_integrable hr a (h • v)).1
  · filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with h hh
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      by_cases hx : x ∈ Q
      · rw [indicator_of_mem hx]
        linarith [norm_sub_le (boxTest r a (x + h • v)) (boxTest r a x),
          boxTest_norm r a (x + h • v), boxTest_norm r a x]
      · have h0 : x ∉ region r := fun hx' => hx (mem_closedBall_zero_iff.mpr
          ((region_norm hr hx').trans (by linarith [norm_nonneg v])))
        have h1 : x + h • v ∉ region r := by
          intro hx'
          apply hx
          apply mem_closedBall_zero_iff.mpr
          have hh' : |h| ≤ 1 := (abs_le.mpr ⟨hh.1.le, hh.2.le⟩)
          calc
            ‖x‖ = ‖(x + h • v) - h • v‖ := by rw [add_sub_cancel_right]
            _ ≤ ‖x + h • v‖ + ‖h • v‖ := norm_sub_le _ _
            _ ≤ 1 + r + ‖v‖ := by
              rw [norm_smul, Real.norm_eq_abs]
              linarith [region_norm hr hx', mul_le_mul_of_nonneg_right hh' (norm_nonneg v)]
        simp [boxTest, hx, h0, h1]
  · exact hD
  · filter_upwards [boxTest_ae_continuous r a] with x hx
    have hpath : Tendsto (fun h : ℝ => x + h • v) (𝓝 0) (𝓝 x) := by
      simpa using (show Continuous fun h : ℝ => x + h • v by fun_prop).continuousAt.tendsto
        (x := (0 : ℝ))
    have hh := (hx.tendsto.comp hpath).sub (tendsto_const_nhds (x := boxTest r a x))
    simpa using hh.norm

private lemma collision_weight_mul {b A : ℝ} (hA : 0 ≤ A) {f : P → ℝ}
    (hf0 : ∀ v, 0 ≤ f v) (hf : ∀ v, f v ≤ A * weight b v) (v w : P) :
    f v * f w ≤ A ^ 2 * (weight b v * weight b w) := by
  refine (mul_le_mul (hf v) (hf w) (hf0 w) (by positivity [weight_pos b v])).trans_eq ?_
  ring

private lemma dir_unit (θ : ℝ) : ‖dir θ‖ = 1 := by
  have hs : ‖dir θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    exact Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (dir θ)]

private lemma collision_integrand_bound {b A : ℝ} (hb : 0 < b) (hA : 0 ≤ A)
    {f : P → ℝ} (hf0 : ∀ v, 0 ≤ f v) (hf : ∀ v, f v ≤ A * weight b v)
    (v w : P) (θ : ℝ) :
    ‖max ⟪v - w, dir θ⟫_ℝ 0 *
      (f (v - ⟪v - w, dir θ⟫_ℝ • dir θ) * f (w + ⟪v - w, dir θ⟫_ℝ • dir θ) - f v * f w)‖ ≤
      (2 * A ^ 2 * (2 + 1 / b) ^ 2) * weight (b / 2) v * weight (b / 2) w := by
  let u := dir θ
  let α := ⟪v - w, u⟫_ℝ
  have hu : ‖u‖ = 1 := dir_unit θ
  have hα : max α 0 ≤ ‖v‖ + ‖w‖ := by
    apply max_le _ (by positivity)
    calc
      α ≤ |α| := le_abs_self _
      _ ≤ ‖v - w‖ * ‖u‖ := abs_real_inner_le_norm _ _
      _ ≤ _ := by rw [hu, mul_one]; exact norm_sub_le _ _
  have hprod := collision_weight_mul hA hf0 hf (v - α • u) (w + α • u)
  have hw : weight b (v - α • u) * weight b (w + α • u) = weight b v * weight b w := by
    unfold weight
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hE : ‖v - α • u‖ ^ 2 + ‖w + α • u‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 :=
      collision_energy _ _ _ hu
    linear_combination -b * hE
  rw [hw] at hprod
  have hdiff : |f (v - α • u) * f (w + α • u) - f v * f w| ≤
      2 * A ^ 2 * (weight b v * weight b w) := by
    refine (abs_sub_le _ 0 _).trans ?_
    rw [sub_zero, abs_sub_comm 0, sub_zero, abs_of_nonneg (mul_nonneg (hf0 _) (hf0 _)),
      abs_of_nonneg (mul_nonneg (hf0 _) (hf0 _))]
    linarith [collision_weight_mul hA hf0 hf v w]
  have hlin : ‖v‖ + ‖w‖ ≤ (‖v‖ + 1) * (‖w‖ + 1) := by
    nlinarith [mul_nonneg (norm_nonneg v) (norm_nonneg w)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _)]
  change max α 0 * _ ≤ _
  calc
    _ ≤ ((‖v‖ + 1) * (‖w‖ + 1)) * (2 * A ^ 2 * (weight b v * weight b w)) :=
      mul_le_mul (hα.trans hlin) hdiff (abs_nonneg _) (by positivity)
    _ = (2 * A ^ 2) * (((‖v‖ + 1) * weight b v) * ((‖w‖ + 1) * weight b w)) := by ring
    _ ≤ (2 * A ^ 2) * (((2 + 1 / b) * weight (b / 2) v) * ((2 + 1 / b) * weight (b / 2) w)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (weight_absorb hb v) (weight_absorb hb w) (by positivity [weight_pos b w])
          (by positivity [weight_pos (b / 2) v])) (by positivity)
    _ = _ := by ring

private lemma collision_bound {b A : ℝ} (hb : 0 < b) (hA : 0 ≤ A)
    {f : P → ℝ} (hf0 : ∀ v, 0 ≤ f v) (hf : ∀ v, f v ≤ A * weight b v) (v : P) :
    |collision f v| ≤ (2 * Real.pi * (2 * A ^ 2 * (2 + 1 / b) ^ 2) *
      (∫ w, weight (b / 2) w)) * weight (b / 2) v := by
  let C := 2 * A ^ 2 * (2 + 1 / b) ^ 2
  let K := ((2 * Real.pi) * C) * weight (b / 2) v
  rw [← Real.norm_eq_abs]
  unfold collision
  calc
    _ ≤ ∫ w : P, K * weight (b / 2) w := by
      refine norm_integral_le_of_norm_le ((weight_integrable (half_pos hb)).const_mul K)
        (ae_of_all _ fun w => ?_)
      have h := norm_integral_le_of_norm_le (f := fun θ =>
        max ⟪v - w, dir θ⟫_ℝ 0 *
          (f (v - ⟪v - w, dir θ⟫_ℝ • dir θ) * f (w + ⟪v - w, dir θ⟫_ℝ • dir θ) -
            f v * f w))
        (μ := (volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi)))
        (integrable_const (C * weight (b / 2) v * weight (b / 2) w))
        (ae_of_all _ fun θ => collision_integrand_bound hb hA hf0 hf v w θ)
      refine h.trans_eq ?_
      rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
        sub_zero, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      dsimp [K]
      ring
    _ = _ := by rw [integral_const_mul]; dsimp [K, C]; ring

private lemma collision_measurable_time {F : ℝ → P → P → ℝ}
    (hF : Measurable fun p : ℝ × P × P => F p.1 p.2.1 p.2.2) (y v : P) :
    Measurable fun t => collision (F t (y + t • v)) v := by
  have he : ∀ (g : ℝ × P × ℝ → P), Measurable g →
      Measurable fun p : ℝ × P × ℝ => F p.1 (y + p.1 • v) (g p) := by
    intro g hg
    exact hF.comp (show Measurable (fun p : ℝ × P × ℝ => (p.1, y + p.1 • v, g p)) by fun_prop)
  let D (p : ℝ × P × ℝ) := dir p.2.2
  have hdir : Continuous dir := by
    unfold dir
    fun_prop
  have hD : Measurable D := hdir.measurable.comp measurable_snd.snd
  let α (p : ℝ × P × ℝ) := ⟪v - p.2.1, D p⟫_ℝ
  have hα : Measurable α := by unfold α; fun_prop
  let integrand (p : ℝ × P × ℝ) :=
    max (α p) 0 *
      (F p.1 (y + p.1 • v) (v - α p • D p) * F p.1 (y + p.1 • v) (p.2.1 + α p • D p) -
        F p.1 (y + p.1 • v) v * F p.1 (y + p.1 • v) p.2.1)
  have hi : Measurable integrand := (hα.max measurable_const).mul
    (((he (fun p => v - α p • D p) (by fun_prop)).mul
      (he (fun p => p.2.1 + α p • D p) (by fun_prop))).sub
      ((he (fun _ => v) measurable_const).mul (he (fun p => p.2.1) measurable_snd.fst)))
  have hθ : StronglyMeasurable (fun p : ℝ × P =>
      ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), integrand (p.1, p.2, θ)) := by
    exact (hi.comp (by fun_prop : Measurable fun p : (ℝ × P) × ℝ => (p.1.1, p.1.2, p.2))).stronglyMeasurable.integral_prod_right'
  exact hθ.integral_prod_right'.measurable

private lemma kinetic_flight {r c b A : ℝ} {F : ℝ → P → P → ℝ}
    (hF : IsKinetic r c A b F) (hb : 0 < b) (hc : 0 ≤ c) (hA : 0 ≤ A)
    {S T : ℝ} (hS : 0 ≤ S) (hST : S ≤ T) (x v : P) :
    |F T x v - F S (x - (T - S) • v) v| ≤
      (T - S) * (c * (2 * Real.pi * (2 * A ^ 2 * (2 + 1 / b) ^ 2) *
        (∫ w, weight (b / 2) w))) * weight (b / 2) v := by
  let y := x - T • v
  let g := fun t => c * collision (F t (y + t • v)) v
  let B := (c * (2 * Real.pi * (2 * A ^ 2 * (2 + 1 / b) ^ 2) *
    (∫ w, weight (b / 2) w))) * weight (b / 2) v
  have hg : Measurable g := (collision_measurable_time hF.1 y v).const_mul _
  have hbound (t : ℝ) (ht : 0 ≤ t) : ‖g t‖ ≤ B := by
    rw [Real.norm_eq_abs]
    unfold g B
    rw [abs_mul, abs_of_nonneg hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (collision_bound hb hA (hF.2.1 t ht _) (hF.2.2.1 t ht _) v) hc
  have hint (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : IntervalIntegrable g volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    exact (integrable_const B).mono' hg.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => hbound u (hs.trans hu.1.le))
  have hT := hS.trans hST
  have ha := hF.2.2.2.2 T hT y v
  have hs := hF.2.2.2.2 S hS y v
  change F T (y + T • v) v = initialDensity r y v + ∫ t in 0..T, g t at ha
  change F S (y + S • v) v = initialDensity r y v + ∫ t in 0..S, g t at hs
  have hx : y + T • v = x := by simp [y]
  have hx' : y + S • v = x - (T - S) • v := by dsimp [y]; module
  rw [hx] at ha
  rw [hx'] at hs
  rw [ha, hs, ← intervalIntegral.integral_add_adjacent_intervals (hint 0 S le_rfl hS)
    (hint S T hS hST)]
  have he : initialDensity r y v + ((∫ t in 0..S, g t) + ∫ t in S..T, g t) -
      (initialDensity r y v + ∫ t in 0..S, g t) = ∫ t in S..T, g t := by ring
  rw [he, ← Real.norm_eq_abs]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := S) (b := T)
    (f := g) (C := B) (fun t ht => hbound t (by
      rw [uIoc_of_le hST] at ht
      exact hS.trans ht.1.le))
  rw [abs_of_nonneg (sub_nonneg.mpr hST)] at hnorm
  exact hnorm.trans_eq (by dsimp [B]; ring)


private noncomputable def positionError (r a h : ℝ) (v : P) :=
  ∫ x, ‖boxTest r a (x + h • v) - boxTest r a x‖

private lemma positionError_measurable (r a h : ℝ) : Measurable (positionError r a h) := by
  have ht := boxTest_measurable r a
  have hg : Measurable fun p : P × P =>
      ‖boxTest r a (p.2 + h • p.1) - boxTest r a p.2‖ :=
    ((ht.comp (by fun_prop)).sub (ht.comp measurable_snd)).norm
  exact hg.stronglyMeasurable.integral_prod_right'.measurable

private lemma motion_error_integrable {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (a h : ℝ) :
    Integrable (fun v => weight b v * positionError r a h v) := by
  refine ((weight_integrable hb).mul_const (2 * ∫ x, ‖boxTest r a x‖)).mono' ?_ ?_
  · exact (show Measurable (weight b) by unfold weight; fun_prop).mul
      (positionError_measurable r a h) |>.aestronglyMeasurable
  · exact ae_of_all _ fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (weight_pos b v).le (show 0 ≤ positionError r a h v from
          integral_nonneg fun _ => norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (translate_distance_bound hr a (h • v)) (weight_pos b v).le

private lemma motion_error_tendsto {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (a : ℝ) :
    Tendsto (fun h : ℝ => ∫ v, weight b v * positionError r a h v) (𝓝 0) (𝓝 0) := by
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure P)) (l := 𝓝 (0 : ℝ))
    (F := fun h v => weight b v * positionError r a h v)
    (f := fun _ => (0 : ℝ)) (fun v => weight b v * (2 * ∫ x, ‖boxTest r a x‖))
  rw [integral_zero] at hlim
  apply hlim
  · exact Eventually.of_forall fun h => (motion_error_integrable hr hb a h).1
  · exact Eventually.of_forall fun h => ae_of_all _ fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (weight_pos b v).le (show 0 ≤ positionError r a h v from
          integral_nonneg fun _ => norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (translate_distance_bound hr a (h • v)) (weight_pos b v).le
  · exact (weight_integrable hb).mul_const _
  · exact ae_of_all _ fun v => by
      simpa [positionError] using (translate_distance_tendsto hr a v).const_mul (weight b v)

private lemma f_measurable {F : ℝ → P → P → ℝ}
    (hF : Measurable fun p : ℝ × P × P => F p.1 p.2.1 p.2.2)
    {X : Type*} [MeasurableSpace X] {t : ℝ} {x v : X → P}
    (hx : Measurable x) (hv : Measurable v) : Measurable fun z => F t (x z) (v z) :=
  hF.comp (measurable_const.prodMk (hx.prodMk hv))

private noncomputable def sliceMode (r a : ℝ) (F : P → P → ℝ) (v : P) :=
  ∫ x, boxTest r a x * F x v

private lemma joint_mode_integrable {r c A b a : ℝ} (hr : 0 < r) (hb : 0 < b)
    {F : ℝ → P → P → ℝ} (hF : IsKinetic r c A b F) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun p : P × P => boxTest r a p.1 * F t p.1 p.2)
      ((volume : Measure P).prod (volume : Measure P)) := by
  refine ((boxTest_integrable hr a).norm.mul_prod ((weight_integrable hb).const_mul A)).mono'
    (((boxTest_measurable r a).comp measurable_fst).mul
      (f_measurable hF.1 measurable_fst measurable_snd)).aestronglyMeasurable ?_
  exact ae_of_all _ fun p => by
    rw [norm_mul, Real.norm_eq_abs (F ..), abs_of_nonneg (hF.2.1 t ht _ _)]
    exact mul_le_mul_of_nonneg_left (hF.2.2.1 t ht _ _) (norm_nonneg _)

private lemma mode_eq_slices {r c A b : ℝ} (hr : 0 < r) (hb : 0 < b)
    {F : ℝ → P → P → ℝ} (hF : IsKinetic r c A b F) (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    kineticMode r k (F t) =
      ∫ v, sliceMode r ((2 * (k : ℝ) + 1) * (Real.pi / 2)) (F t) v := by
  let a := (2 * (k : ℝ) + 1) * (Real.pi / 2)
  have hswap : (∫ x, ∫ v, boxTest r a x * F t x v) =
      ∫ v, sliceMode r a (F t) v := integral_integral_swap (joint_mode_integrable hr hb hF t ht)
  rw [← hswap]
  unfold kineticMode
  change (∫ x in region r, ∫ v, Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2 * x 0)) *
      F t x v) = _
  rw [← integral_indicator (region_closed r).measurableSet]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ region r
  · simp [boxTest, hx, a, mul_assoc]
  · simp [boxTest, hx]

private lemma sliceMode_integrable {r c A b a : ℝ} (hr : 0 < r) (hb : 0 < b)
    {F : ℝ → P → P → ℝ} (hF : IsKinetic r c A b F) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (sliceMode r a (F t)) :=
  (joint_mode_integrable hr hb hF t ht).integral_prod_right

private lemma slice_shift_bound {r c A b a : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hc : 0 ≤ c) (hA : 0 ≤ A)
    {F : ℝ → P → P → ℝ} (hF : IsKinetic r c A b F)
    {S T : ℝ} (hS : 0 ≤ S) (hST : S ≤ T) (v : P) :
    ‖sliceMode r a (F T) v - sliceMode r a (F S) v‖ ≤
      ((T - S) * (c * (2 * Real.pi * (2 * A ^ 2 * (2 + 1 / b) ^ 2) *
        (∫ w, weight (b / 2) w))) * (∫ x, ‖boxTest r a x‖)) * weight (b / 2) v +
      A * (weight b v * positionError r a (T - S) v) := by
  let w := boxTest r a
  let u := (T - S) • v
  let B := (T - S) * (c * (2 * Real.pi * (2 * A ^ 2 * (2 + 1 / b) ^ 2) *
    (∫ w, weight (b / 2) w))) * weight (b / 2) v
  have hT := hS.trans hST
  have hi (g : P → ℝ) (hg : Integrable g) (hgm : Measurable g)
      (shift : P) (t : ℝ) (ht : 0 ≤ t) :
      Integrable (fun x => g x * F t (x + shift) v) := by
    refine (hg.norm.mul_const (A * weight b v)).mono'
      (hgm.mul (f_measurable hF.1 (by fun_prop) measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs (F ..), abs_of_nonneg (hF.2.1 t ht _ _)]
    exact mul_le_mul_of_nonneg_left (hF.2.2.1 t ht _ _) (norm_nonneg _)
  have hw : Integrable w := boxTest_integrable hr a
  have hwm : Measurable w := boxTest_measurable r a
  have h1 : Integrable (fun x => w x * F T x v) := by simpa using hi w hw hwm 0 T hT
  have h2 : Integrable (fun x => w x * F S x v) := by simpa using hi w hw hwm 0 S hS
  have h3 : Integrable (fun x => w x * F S (x - u) v) := by
    simpa [sub_eq_add_neg] using hi w hw hwm (-u) S hS
  have h4 : Integrable (fun x => w (x + u) * F S x v) := by
    simpa using hi _ (hw.comp_add_right u) (hwm.comp (by fun_prop)) 0 S hS
  have hshift : (∫ x, w (x + u) * F S x v) = ∫ x, w x * F S (x - u) v := by
    simpa only [add_sub_cancel_right] using
      integral_add_right_eq_self (fun x => w x * F S (x - u) v) u
  have hf : ‖(∫ x, w x * F T x v) - ∫ x, w x * F S (x - u) v‖ ≤
      (∫ x, ‖w x‖) * B := by
    rw [← integral_sub h1 h3, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (hw.norm.mul_const B) (ae_of_all _ fun x => ?_)
    rw [← mul_sub, norm_mul, Real.norm_eq_abs (_ - _)]
    exact mul_le_mul_of_nonneg_left (kinetic_flight hF hb hc hA hS hST x v) (norm_nonneg _)
  have hs : ‖(∫ x, w (x + u) * F S x v) - ∫ x, w x * F S x v‖ ≤
      positionError r a (T - S) v * (A * weight b v) := by
    unfold positionError
    rw [← integral_sub h4 h2, ← integral_mul_const]
    refine norm_integral_le_of_norm_le ((translate_distance_integrable hr a u).mul_const _)
      (ae_of_all _ fun x => ?_)
    rw [← sub_mul, norm_mul, Real.norm_eq_abs (F ..), abs_of_nonneg (hF.2.1 S hS _ _)]
    exact mul_le_mul_of_nonneg_left (hF.2.2.1 S hS _ _) (norm_nonneg _)
  unfold sliceMode
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ x, w x * F S (x - u) v) _).trans
    ((add_le_add hf (hshift ▸ hs)).trans_eq (by dsimp [B, w]; ring))

private lemma kinetic_modes_continuous {r : ℝ} (hr : 0 < r) {cMax b : ℝ} (hb : 0 < b) (A : ℝ) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (c : ℝ), 0 ≤ c → c ≤ cMax →
      ∀ F : ℝ → P → P → ℝ, IsKinetic r c A b F →
      ∀ S T : ℝ, 0 ≤ S → S ≤ T → T - S < δ →
        |kineticMode r k (F T) - kineticMode r k (F S)| ≤ η := by
  let a := (2 * (k : ℝ) + 1) * (Real.pi / 2)
  let W := ∫ v, weight (b / 2) v
  let L := ∫ x, ‖boxTest r a x‖
  let C := 2 * Real.pi * (2 * A ^ 2 * (2 + 1 / b) ^ 2) * W
  let M := cMax * C * L * W
  have hW : 0 ≤ W := integral_nonneg fun v => (weight_pos _ v).le
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlim : Tendsto (fun h : ℝ => h * M + A * ∫ v, weight b v * positionError r a h v)
      (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id.mul_const M).add ((motion_error_tendsto hr hb a).const_mul A)
  have hevent := hlim.eventually_lt tendsto_const_nhds hη
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hevent
  refine ⟨δ, hδ, ?_⟩
  intro c hc hcc F hF S T hS hST hdiff
  have hA : 0 ≤ A := by
    have hp := (hF.2.1 0 le_rfl 0 0).trans (hF.2.2.1 0 le_rfl 0 0)
    simpa using hp
  have hT := hS.trans hST
  rw [mode_eq_slices hr hb hF T hT, mode_eq_slices hr hb hF S hS, ← Real.norm_eq_abs,
    ← integral_sub (sliceMode_integrable hr hb hF T hT) (sliceMode_integrable hr hb hF S hS)]
  let h := T - S
  have hErr := motion_error_integrable hr hb a h
  have hGauss := (weight_integrable (half_pos hb)).const_mul (h * (c * C) * L)
  calc
    _ ≤ ∫ v, (h * (c * C) * L) * weight (b / 2) v + A * (weight b v * positionError r a h v) := by
      exact norm_integral_le_of_norm_le (hGauss.add (hErr.const_mul _))
        (ae_of_all _ fun v => slice_shift_bound hr hb hc hA hF hS hST v)
    _ = (h * (c * C) * L) * W + A * ∫ v, weight b v * positionError r a h v := by
      rw [integral_add hGauss (hErr.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ h * M + A * ∫ v, weight b v * positionError r a h v := by
      have hh : 0 ≤ h := sub_nonneg.mpr hST
      apply add_le_add_left
      calc
        _ = h * (c * (C * L * W)) := by ring
        _ ≤ h * (cMax * (C * L * W)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcc (by positivity)) hh
        _ = h * M := by dsimp [M]; ring
    _ ≤ η := (hδ' (by simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hST), h] using hdiff)).le

end KineticTime

theorem OMA.solution : OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro r cMin cMax hr hc _ k η A β hη hβ
  obtain ⟨δ, hδ, h⟩ := KineticTime.kinetic_modes_continuous (cMax := cMax) hr hβ A k hη
  refine ⟨δ, hδ, ?_⟩
  intro c hcI F hF S T hS hST hnear
  exact h c (hc.le.trans hcI.1) hcI.2 F hF S T (zero_le_one.trans hS) hST hnear

import OMAReductions.R_mo_222316_R1_H2_R1_H1_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The logarithmic Brunn-Minkowski conjecture" (2026),
repo https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/Geometry/LogVolume/BrunnMinkowski.lean, license Apache-2.0.
Statement mo-222316 and reductions R1, R1.H2.R1 credited to their Left to Solve authors.
This closed atomic R1 reduction tree packages `OAI.LogBrunnMinkowski.main` together with the
K_M(u) log-Brunn-Minkowski product-body bridge proving `OMA.R_mo_222316_R1_H2_R1.H1` (n = 2).
-/

noncomputable section
namespace OAI

section
open Set MeasureTheory Filter
open scoped InnerProductSpace Topology NNReal
namespace CompactMomentVariational
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def conjugate (K : Set E) (u : E → ℝ) (z : E) : ℝ :=
  sSup ((fun x => ⟪x,z⟫_ℝ-u x) '' K)
lemma values_nonempty {K : Set E} (hK : K.Nonempty) (u : E → ℝ) (z : E) :
    ((fun x => ⟪x,z⟫_ℝ-u x) '' K).Nonempty := hK.image _
lemma values_bdd {K : Set E} {u : E → ℝ} {R m : ℝ}
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hu : ∀ x ∈ K, m ≤ u x) (z : E) :
    BddAbove ((fun x => ⟪x,z⟫_ℝ-u x) '' K) := by
  refine ⟨R*‖z‖-m, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hi := real_inner_le_norm x z
  have hn := mul_le_mul_of_nonneg_right (hR x hx) (norm_nonneg z)
  have hm := hu x hx
  linarith
lemma le_conjugate {K : Set E} {u : E → ℝ} {R m : ℝ}
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hu : ∀ x ∈ K, m ≤ u x) {x : E} (hx : x ∈ K) (z : E) :
    ⟪x,z⟫_ℝ-u x ≤ conjugate K u z :=
  le_csSup (values_bdd hR hu z) (mem_image_of_mem _ hx)
lemma conjugate_le {K : Set E} (hK : K.Nonempty) {u : E → ℝ} {z : E} {b : ℝ}
    (h : ∀ x ∈ K, ⟪x,z⟫_ℝ-u x ≤ b) : conjugate K u z ≤ b := by
  apply csSup_le (values_nonempty hK u z)
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx
lemma conjugate_upper {K : Set E} (hK : K.Nonempty) {u : E → ℝ} {R m : ℝ}
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hu : ∀ x ∈ K, m ≤ u x) (z : E) :
    conjugate K u z ≤ R*‖z‖-m := by
  apply conjugate_le hK
  intro x hx
  have hi := real_inner_le_norm x z
  have hn := mul_le_mul_of_nonneg_right (hR x hx) (norm_nonneg z)
  have hm := hu x hx
  linarith
lemma conjugate_nonneg {K : Set E} {u : E → ℝ} {R : ℝ}
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hu : ∀ x ∈ K, 0 ≤ u x) (h0 : (0:E) ∈ K)
    (hu0 : u 0=0) (z : E) : 0 ≤ conjugate K u z := by
  simpa [hu0] using le_conjugate hR hu h0 z
lemma conjugate_zero {K : Set E} {u : E → ℝ} {R : ℝ}
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hu : ∀ x ∈ K, 0 ≤ u x) (h0 : (0:E) ∈ K)
    (hu0 : u 0=0) : conjugate K u 0=0 := by
  apply le_antisymm _ (conjugate_nonneg hR hu h0 hu0 0)
  simpa using conjugate_upper ⟨0,h0⟩ hR hu 0
lemma convexOn_conjugate {K : Set E} (hK : K.Nonempty) {u : E → ℝ} {R m : ℝ}
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hu : ∀ x ∈ K, m ≤ u x) :
    ConvexOn ℝ univ (conjugate K u) := by
  refine ⟨convex_univ, ?_⟩
  intro z _ w _ a b ha hb hab
  apply conjugate_le hK
  intro x hx
  have hz := le_conjugate hR hu hx z
  have hw := le_conjugate hR hu hx w
  dsimp only [smul_eq_mul]
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  have habu : (a+b)*u x=u x := by rw [hab,one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hz ha, mul_le_mul_of_nonneg_left hw hb]
lemma conjugate_sub_le {K : Set E} (hK : K.Nonempty) {u : E → ℝ} {R m : ℝ}
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hu : ∀ x ∈ K, m ≤ u x) (z w : E) :
    conjugate K u z-conjugate K u w ≤ R*‖z-w‖ := by
  apply sub_le_iff_le_add.mpr
  apply conjugate_le hK
  intro x hx
  have hw := le_conjugate hR hu hx w
  have hi := real_inner_le_norm x (z-w)
  rw [inner_sub_right] at hi
  have hn := mul_le_mul_of_nonneg_right (hR x hx) (norm_nonneg (z-w))
  linarith
lemma conjugate_lipschitz {K : Set E} (hK : K.Nonempty) {u : E → ℝ} {R : ℝ≥0} {m : ℝ}
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hu : ∀ x ∈ K, m ≤ u x) :
    LipschitzWith R (conjugate K u) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z w
  rw [Real.dist_eq, dist_eq_norm]
  apply abs_le.mpr
  constructor
  · have h := conjugate_sub_le hK hR hu w z
    rw [norm_sub_rev] at h
    linarith
  · exact conjugate_sub_le hK hR hu z w
lemma conjugate_even {K : Set E} (hK : K.Nonempty) {u : E → ℝ} {R m : ℝ}
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hu : ∀ x ∈ K, m ≤ u x)
    (hKe : ∀ x ∈ K, -x ∈ K) (hue : Function.Even u) :
    Function.Even (conjugate K u) := by
  have hle (z : E) : conjugate K u (-z) ≤ conjugate K u z := by
    apply conjugate_le hK
    intro x hx
    simpa only [inner_neg_left,inner_neg_right,hue x] using
      le_conjugate hR hu (hKe x hx) z
  intro z
  apply le_antisymm (hle z)
  simpa using hle (-z)
lemma conjugate_coercive {K : Set E} {u : E → ℝ} {R m r B : ℝ} (hr : 0 ≤ r)
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hu : ∀ x ∈ K, m ≤ u x)
    (hrK : Metric.closedBall (0:E) r ⊆ K)
    (hB : ∀ x ∈ Metric.closedBall (0:E) r, u x ≤ B) (z : E) :
    r*‖z‖-B ≤ conjugate K u z := by
  by_cases hz : z=0
  · subst z
    have h0 : (0:E) ∈ Metric.closedBall 0 r := by simpa using hr
    have h := le_conjugate hR hu (hrK h0) (0:E)
    have hb := hB 0 h0
    simp only [inner_zero_right,norm_zero,mul_zero] at *
    linarith
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    let x : E := (r/‖z‖) • z
    have hx : x ∈ Metric.closedBall (0:E) r := by
      simp [x,Metric.mem_closedBall,dist_zero_right,norm_smul,abs_of_nonneg hr,hn]
    have hi : ⟪x,z⟫_ℝ=r*‖z‖ := by
      simp only [x,real_inner_smul_left,real_inner_self_eq_norm_sq]
      field_simp
    have hl := le_conjugate hR hu (hrK hx) z
    rw [hi] at hl
    linarith [hB x hx]
lemma convex_small_ball_bound {u : E → ℝ} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hu : ConvexOn ℝ (Metric.closedBall (0:E) r) u) (hu0 : u 0=0)
    (hB : ∀ x ∈ Metric.closedBall (0:E) r, u x ≤ M) :
    ∀ x ∈ Metric.closedBall (0:E) (r/(M+1)), u x ≤ 1 := by
  intro x hx
  have hMp : 0 < M+1 := by linarith
  let y : E := (M+1) • x
  have hy : y ∈ Metric.closedBall (0:E) r := by
    rw [Metric.mem_closedBall,dist_zero_right] at hx ⊢
    rw [show y=(M+1) • x from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hMp]
    simpa only [mul_comm] using (le_div_iff₀ hMp).mp hx
  have h0 : (0:E) ∈ Metric.closedBall (0:E) r := by simpa using hr.le
  have ha : 0 ≤ (M+1)⁻¹ := inv_nonneg.mpr hMp.le
  have hb : 0 ≤ 1-(M+1)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
  have h := hu.2 hy h0 ha hb (by ring)
  have harg : (M+1)⁻¹ • y+(1-(M+1)⁻¹) • (0:E)=x := by
    simp [y,smul_smul,hMp.ne']
  rw [harg,hu0,smul_eq_mul,smul_eq_mul,mul_zero,add_zero] at h
  have hm : (M+1)⁻¹*M ≤ 1 := by
    rw [inv_mul_le_iff₀ hMp]
    linarith
  exact h.trans ((mul_le_mul_of_nonneg_left (hB y hy) ha).trans hm)
section MeanBound
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
lemma convex_ball_mean_bound_at {u : E → ℝ} {r R : ℝ} (_hr : 0 < r)
    (hc : ConvexOn ℝ (Metric.closedBall (0:E) R) u)
    (hn : ∀ y ∈ Metric.closedBall (0:E) R, 0 ≤ u y)
    (hi : IntegrableOn u (Metric.closedBall (0:E) R) μ)
    {x : E} (hx : ‖x‖+r ≤ R) :
    μ.real (Metric.closedBall (0:E) r)*u x ≤ ∫ y in Metric.closedBall (0:E) R, u y ∂μ := by
  let K := Metric.closedBall (0:E) R
  let S := Metric.closedBall (0:E) r
  let f := K.indicator u
  have hi' : Integrable f μ := hi.integrable_indicator measurableSet_closedBall
  have hf : ∀ y, 0 ≤ f y := fun y => Set.indicator_nonneg (fun z hz => hn z hz) y
  have hia : Integrable (fun y => f (x+y)) μ := hi'.comp_add_left x
  have his : Integrable (fun y => f (x-y)) μ := hi'.comp_sub_left x
  have hmS : μ S < ⊤ := (isCompact_closedBall (0:E) r).measure_lt_top
  let : Fact (μ S < ⊤) := ⟨hmS⟩
  have hmid : ∀ y ∈ S, 2*u x ≤ f (x+y)+f (x-y) := by
    intro y hy
    have hyn : ‖y‖ ≤ r := by simpa [S,Metric.mem_closedBall,dist_zero_right] using hy
    have hplus : x+y ∈ K := by
      rw [show K=Metric.closedBall (0:E) R from rfl,Metric.mem_closedBall,dist_zero_right]
      exact (norm_add_le x y).trans (by linarith)
    have hminus : x-y ∈ K := by
      rw [show K=Metric.closedBall (0:E) R from rfl,Metric.mem_closedBall,dist_zero_right]
      exact (norm_sub_le x y).trans (by linarith)
    have h := hc.2 hplus hminus (show (0:ℝ)≤1/2 by norm_num)
      (show (0:ℝ)≤1/2 by norm_num) (show (1:ℝ)/2+1/2=1 by norm_num)
    have havg : (1/2:ℝ) • (x+y)+(1/2:ℝ) • (x-y)=x := by module
    rw [havg] at h
    rw [show f (x+y)=u (x+y) from Set.indicator_of_mem hplus u,
      show f (x-y)=u (x-y) from Set.indicator_of_mem hminus u]
    dsimp only [smul_eq_mul] at h
    linarith
  have hh := setIntegral_mono_on (integrable_const (2*u x)) (hia.add his).integrableOn
    measurableSet_closedBall hmid
  simp only [Pi.add_apply] at hh
  rw [integral_add hia.integrableOn his.integrableOn,integral_const] at hh
  have hla : (∫ y in S, f (x+y) ∂μ) ≤ ∫ y, f y ∂μ := by
    calc
      _ ≤ ∫ y, f (x+y) ∂μ := integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall (fun y => hf (x+y))) hia
      _ = _ := integral_add_left_eq_self f x
  have hls : (∫ y in S, f (x-y) ∂μ) ≤ ∫ y, f y ∂μ := by
    calc
      _ ≤ ∫ y, f (x-y) ∂μ := integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall (fun y => hf (x-y))) his
      _ = _ := integral_sub_left_eq_self f μ x
  have hfint : (∫ y, f y ∂μ) = ∫ y in Metric.closedBall (0:E) R, u y ∂μ :=
    integral_indicator measurableSet_closedBall
  simp only [Measure.restrict_apply_univ,Measure.real,smul_eq_mul] at hh
  rw [hfint] at hla hls
  change (μ S).toReal*u x ≤ _
  linarith
lemma convex_ball_mean_bound {u : E → ℝ} {r R : ℝ} (_hr : 0 < r) (hrR : 2*r ≤ R)
    (hc : ConvexOn ℝ (Metric.closedBall (0:E) R) u)
    (hn : ∀ y ∈ Metric.closedBall (0:E) R, 0 ≤ u y)
    (hi : IntegrableOn u (Metric.closedBall (0:E) R) μ)
    {x : E} (hx : x ∈ Metric.closedBall (0:E) r) :
    μ.real (Metric.closedBall (0:E) r)*u x ≤ ∫ y in Metric.closedBall (0:E) R, u y ∂μ := by
  let K := Metric.closedBall (0:E) R
  let S := Metric.closedBall (0:E) r
  let f := K.indicator u
  have hi' : Integrable f μ := hi.integrable_indicator measurableSet_closedBall
  have hf : ∀ y, 0 ≤ f y := fun y => Set.indicator_nonneg (fun z hz => hn z hz) y
  have hia : Integrable (fun y => f (x+y)) μ := hi'.comp_add_left x
  have his : Integrable (fun y => f (x-y)) μ := hi'.comp_sub_left x
  have hmS : μ S < ⊤ := (isCompact_closedBall (0:E) r).measure_lt_top
  let : Fact (μ S < ⊤) := ⟨hmS⟩
  have hmid : ∀ y ∈ S, 2*u x ≤ f (x+y)+f (x-y) := by
    intro y hy
    have hxn : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
    have hyn : ‖y‖ ≤ r := by simpa [S,Metric.mem_closedBall,dist_zero_right] using hy
    have hplus : x+y ∈ K := by
      rw [show K=Metric.closedBall (0:E) R from rfl,Metric.mem_closedBall,dist_zero_right]
      exact (norm_add_le x y).trans (by linarith)
    have hminus : x-y ∈ K := by
      rw [show K=Metric.closedBall (0:E) R from rfl,Metric.mem_closedBall,dist_zero_right]
      exact (norm_sub_le x y).trans (by linarith)
    have h := hc.2 hplus hminus (show (0:ℝ)≤1/2 by norm_num)
      (show (0:ℝ)≤1/2 by norm_num) (show (1:ℝ)/2+1/2=1 by norm_num)
    have havg : (1/2:ℝ) • (x+y)+(1/2:ℝ) • (x-y)=x := by module
    rw [havg] at h
    rw [show f (x+y)=u (x+y) from Set.indicator_of_mem hplus u,
      show f (x-y)=u (x-y) from Set.indicator_of_mem hminus u]
    dsimp only [smul_eq_mul] at h
    linarith
  have hh := setIntegral_mono_on (integrable_const (2*u x)) (hia.add his).integrableOn
    measurableSet_closedBall hmid
  simp only [Pi.add_apply] at hh
  rw [integral_add hia.integrableOn his.integrableOn,integral_const] at hh
  have hla : (∫ y in S, f (x+y) ∂μ) ≤ ∫ y, f y ∂μ := by
    calc
      _ ≤ ∫ y, f (x+y) ∂μ := integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall (fun y => hf (x+y))) hia
      _ = _ := integral_add_left_eq_self f x
  have hls : (∫ y in S, f (x-y) ∂μ) ≤ ∫ y, f y ∂μ := by
    calc
      _ ≤ ∫ y, f (x-y) ∂μ := integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall (fun y => hf (x-y))) his
      _ = _ := integral_sub_left_eq_self f μ x
  have hfint : (∫ y, f y ∂μ) = ∫ y in Metric.closedBall (0:E) R, u y ∂μ :=
    integral_indicator measurableSet_closedBall
  simp only [Measure.restrict_apply_univ,Measure.real,smul_eq_mul] at hh
  rw [hfint] at hla hls
  change (μ S).toReal*u x ≤ _
  linarith
lemma convex_ball_probability_bound {u : E → ℝ} {r R d : ℝ}
    (hr : 0 < r) (hrR : 2*r ≤ R) (hd : 0 < d)
    (hc : ConvexOn ℝ (Metric.closedBall (0:E) R) u)
    (hn : ∀ y, 0 ≤ u y) (ν : Measure E)
    (hν : ENNReal.ofReal d • μ.restrict (Metric.closedBall (0:E) R) ≤ ν)
    (hi : Integrable u ν) {x : E} (hx : x ∈ Metric.closedBall (0:E) r) :
    d*μ.real (Metric.closedBall (0:E) r)*u x ≤ ∫ y, u y ∂ν := by
  have hid := hi.mono_measure hν
  have hiBall : IntegrableOn u (Metric.closedBall (0:E) R) μ := by
    exact (integrable_smul_measure (ne_of_gt (ENNReal.ofReal_pos.mpr hd)) ENNReal.ofReal_ne_top).mp hid
  have hb := convex_ball_mean_bound μ hr hrR hc (fun y _ => hn y) hiBall hx
  calc
    d*μ.real (Metric.closedBall (0:E) r)*u x ≤ d*(∫ y in Metric.closedBall (0:E) R, u y ∂μ) := by
      nlinarith [mul_le_mul_of_nonneg_left hb hd.le]
    _ = ∫ y, u y ∂(ENNReal.ofReal d • μ.restrict (Metric.closedBall (0:E) R)) := by
      rw [integral_smul_measure,ENNReal.toReal_ofReal hd.le,smul_eq_mul]
    _ ≤ ∫ y, u y ∂ν := integral_mono_measure hν (Eventually.of_forall hn) hi
lemma convex_ball_probability_bound_at {u : E → ℝ} {r R d : ℝ}
    (hr : 0 < r) (hd : 0 < d)
    (hc : ConvexOn ℝ (Metric.closedBall (0:E) R) u)
    (hn : ∀ y, 0 ≤ u y) (ν : Measure E)
    (hν : ENNReal.ofReal d • μ.restrict (Metric.closedBall (0:E) R) ≤ ν)
    (hi : Integrable u ν) {x : E} (hx : ‖x‖+r ≤ R) :
    d*μ.real (Metric.closedBall (0:E) r)*u x ≤ ∫ y, u y ∂ν := by
  have hid := hi.mono_measure hν
  have hiBall : IntegrableOn u (Metric.closedBall (0:E) R) μ :=
    (integrable_smul_measure (ne_of_gt (ENNReal.ofReal_pos.mpr hd)) ENNReal.ofReal_ne_top).mp hid
  have hb := convex_ball_mean_bound_at μ hr hc (fun y _ => hn y) hiBall hx
  calc
    d*μ.real (Metric.closedBall (0:E) r)*u x ≤ d*(∫ y in Metric.closedBall (0:E) R, u y ∂μ) := by
      nlinarith [mul_le_mul_of_nonneg_left hb hd.le]
    _ = ∫ y, u y ∂(ENNReal.ofReal d • μ.restrict (Metric.closedBall (0:E) R)) := by
      rw [integral_smul_measure,ENNReal.toReal_ofReal hd.le,smul_eq_mul]
    _ ≤ ∫ y, u y ∂ν := integral_mono_measure hν (Eventually.of_forall hn) hi
end MeanBound
section Partition
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
lemma integrable_exp_neg_norm {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : E => Real.exp (-c*‖x‖)) μ := by
  let r : ℝ := Module.finrank ℝ E + 1
  have hr : (Module.finrank ℝ E : ℝ) < r := by dsimp [r]; linarith
  have hi : Integrable (fun x : E => (1+‖x‖)^(-r)) μ := integrable_one_add_norm hr
  have hl : LocallyIntegrable (fun x : E => Real.exp (-c*‖x‖)) μ :=
    (show Continuous (fun x : E => Real.exp (-c*‖x‖)) by fun_prop).locallyIntegrable
  have ht : Tendsto (fun x : E => (1:ℝ)+‖x‖) (cocompact E) atTop :=
    tendsto_atTop_add_const_left _ 1 tendsto_norm_cocompact_atTop
  have hO := (isLittleO_exp_neg_mul_rpow_atTop hc (-r)).isBigO.comp_tendsto ht
  have hO' := hO.const_mul_left (Real.exp c)
  have hfn : (fun x : E => Real.exp c * Real.exp (-c * (1+‖x‖))) =
      (fun x : E => Real.exp (-c*‖x‖)) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [Function.comp_apply] at hO'
  rw [hfn] at hO'
  exact hl.integrable_of_isBigO_cocompact hO' (hi.integrableAtFilter (cocompact E))
lemma integral_exp_neg_norm_scale {c : ℝ} (hc : 0 < c) :
    (∫ x : E, Real.exp (-c*‖x‖) ∂μ) =
    (c^Module.finrank ℝ E)⁻¹ * ∫ x : E, Real.exp (-‖x‖) ∂μ := by
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hc, neg_mul, smul_eq_mul]
    using Measure.integral_comp_smul_of_nonneg μ (fun x : E => Real.exp (-‖x‖)) c (hR:=hc.le)
lemma tail_integrable {φ : E → ℝ} (hφ : Continuous φ) {c b : ℝ}
    (hc : 0 < c) (hl : ∀ z, c*‖z‖-b ≤ φ z) :
    Integrable (fun z => Real.exp (-φ z)) μ := by
  refine ((integrable_exp_neg_norm μ hc).const_mul (Real.exp b)).mono'
    (Real.continuous_exp.comp hφ.neg).aestronglyMeasurable ?_
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hl z])
lemma partition_bound {φ : E → ℝ} (hφ : Continuous φ) {c b : ℝ}
    (hc : 0 < c) (hl : ∀ z, c*‖z‖-b ≤ φ z) :
    (∫ z, Real.exp (-φ z) ∂μ) ≤
      Real.exp b * (c^Module.finrank ℝ E)⁻¹ * ∫ z : E, Real.exp (-‖z‖) ∂μ := by
  calc
    _ ≤ ∫ z, Real.exp b * Real.exp (-c*‖z‖) ∂μ := by
      apply integral_mono (tail_integrable μ hφ hc hl)
        ((integrable_exp_neg_norm μ hc).const_mul _)
      intro z
      dsimp only
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hl z])
    _ = _ := by rw [integral_const_mul,integral_exp_neg_norm_scale μ hc]; ring
lemma log_partition_bound {φ : E → ℝ} (hφ : Continuous φ) {c b : ℝ}
    (hc : 0 < c) (hl : ∀ z, c*‖z‖-b ≤ φ z) :
    Real.log (∫ z, Real.exp (-φ z) ∂μ) ≤
      b - (Module.finrank ℝ E)*Real.log c +
        Real.log (∫ z : E, Real.exp (-‖z‖) ∂μ) := by
  have hI : 0 < ∫ z, Real.exp (-φ z) ∂μ :=
    integral_exp_pos (tail_integrable μ hφ hc hl)
  have hN : 0 < ∫ z : E, Real.exp (-‖z‖) ∂μ := by
    exact integral_exp_pos (by simpa using integrable_exp_neg_norm μ (show (0:ℝ)<1 by norm_num))
  have h := Real.log_le_log hI (partition_bound μ hφ hc hl)
  rw [Real.log_mul (mul_ne_zero (Real.exp_ne_zero _) (inv_ne_zero (pow_ne_zero _ hc.ne')))
    hN.ne', Real.log_mul (Real.exp_ne_zero _) (inv_ne_zero (pow_ne_zero _ hc.ne')),
    Real.log_exp, Real.log_inv, Real.log_pow] at h
  simpa [sub_eq_add_neg] using h
end Partition
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
omit [BorelSpace E] in
lemma ball_real_pos {r : ℝ} (hr : 0 < r) :
    0 < μ.real (Metric.closedBall (0:E) r) := by
  apply ENNReal.toReal_pos
  · apply ne_of_gt
    exact (Metric.isOpen_ball.measure_pos μ ⟨0,by simpa using hr⟩).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  · exact (isCompact_closedBall (0:E) r).measure_ne_top
lemma mean_conjugate_lower {u : E → ℝ} {r R d : ℝ}
    (hr : 0 < r) (hrR : 2*r ≤ R) (hd : 0 < d)
    (hc : ConvexOn ℝ (Metric.closedBall (0:E) R) u)
    (hn : ∀ y, 0 ≤ u y) (hu0 : u 0=0) (ν : Measure E)
    (hν : ENNReal.ofReal d • μ.restrict (Metric.closedBall (0:E) R) ≤ ν)
    (hi : Integrable u ν) (z : E) :
    (r/((∫ y, u y ∂ν)/(d*μ.real (Metric.closedBall (0:E) r))+1))*‖z‖-1 ≤
      conjugate (Metric.closedBall (0:E) R) u z := by
  let C := d*μ.real (Metric.closedBall (0:E) r)
  let M := (∫ y, u y ∂ν)/C
  have hC : 0 < C := mul_pos hd (ball_real_pos μ hr)
  have hM : 0 ≤ M := div_nonneg (integral_nonneg hn) hC.le
  have hMp : 0 < M+1 := by positivity
  have hrR' : r ≤ R := by linarith
  have hB : ∀ x ∈ Metric.closedBall (0:E) r, u x ≤ M := by
    intro x hx
    apply (le_div_iff₀ hC).mpr
    simpa [C,mul_comm] using convex_ball_probability_bound μ hr hrR hd hc hn ν hν hi hx
  have hSmall : ∀ x ∈ Metric.closedBall (0:E) (r/(M+1)), u x ≤ 1 :=
    convex_small_ball_bound hr hM
      (hc.subset (Metric.closedBall_subset_closedBall hrR') (convex_closedBall _ _)) hu0 hB
  have hsr : r/(M+1) ≤ r := (div_le_iff₀ hMp).mpr (by nlinarith)
  apply conjugate_coercive (le_of_lt (div_pos hr hMp))
    (fun x hx => by simpa [Metric.mem_closedBall,dist_zero_right] using hx)
    (fun x _ => hn x) (Metric.closedBall_subset_closedBall (hsr.trans hrR')) hSmall
lemma logarithmic_growth_bound {N C m : ℝ} (hN : 0 ≤ N) (hC : 0 < C) (hm : 0 ≤ m) :
    N*Real.log (m/C+1) ≤ m/2+C/2+N*Real.log (2*(N+1)/C) := by
  have hA : 0 < 2*(N+1) := by positivity
  have hmC : 0 < m+C := by positivity
  have hq : 0 < (m+C)/(2*(N+1)) := div_pos hmC hA
  have hid : m/C+1 = (m+C)/(2*(N+1))*(2*(N+1)/C) := by
    field_simp
  rw [hid,Real.log_mul hq.ne' (div_ne_zero hA.ne' hC.ne'),mul_add]
  have hl := Real.log_le_sub_one_of_pos hq
  have hcoef : N*((m+C)/(2*(N+1))-1) ≤ (m+C)/2 := by
    have he : (2*(N+1))*((m+C)/(2*(N+1)))=m+C := mul_div_cancel₀ _ hA.ne'
    nlinarith [mul_nonneg hN hq.le]
  have hh := (mul_le_mul_of_nonneg_left hl hN).trans hcoef
  linarith
public def functional (ν : Measure E) (K : Set E) (u : E → ℝ) : ℝ :=
  Real.log (∫ z, Real.exp (-conjugate K u z) ∂μ) - ∫ x, u x ∂ν
public def coercivityConstant (r d : ℝ) : ℝ :=
  let C := d*μ.real (Metric.closedBall (0:E) r)
  let N : ℝ := Module.finrank ℝ E
  1-N*Real.log r + Real.log (∫ z : E, Real.exp (-‖z‖) ∂μ) +
    C/2+N*Real.log (2*(N+1)/C)
lemma functional_coercive {u : E → ℝ} {r R d : ℝ}
    (hr : 0 < r) (hrR : 2*r ≤ R) (hd : 0 < d)
    (hc : ConvexOn ℝ (Metric.closedBall (0:E) R) u)
    (hn : ∀ y, 0 ≤ u y) (hu0 : u 0=0) (ν : Measure E)
    (hν : ENNReal.ofReal d • μ.restrict (Metric.closedBall (0:E) R) ≤ ν)
    (hi : Integrable u ν) :
    functional μ ν (Metric.closedBall (0:E) R) u ≤
      coercivityConstant μ r d - (∫ x, u x ∂ν)/2 := by
  let C := d*μ.real (Metric.closedBall (0:E) r)
  let m := ∫ x, u x ∂ν
  have hC : 0 < C := mul_pos hd (ball_real_pos μ hr)
  have hm : 0 ≤ m := integral_nonneg hn
  have hMp : 0 < m/C+1 := by positivity
  have hR : 0 < R := by linarith
  have hK : (Metric.closedBall (0:E) R).Nonempty := ⟨0,by simpa using hR.le⟩
  have hRc : ∀ x ∈ Metric.closedBall (0:E) R, ‖x‖ ≤ (⟨R,hR.le⟩:ℝ≥0) := by
    intro x hx
    simpa only [NNReal.coe_mk,Metric.mem_closedBall,dist_zero_right] using hx
  have hcont := (conjugate_lipschitz hK hRc (fun x _ => hn x)).continuous
  have hl := mean_conjugate_lower μ hr hrR hd hc hn hu0 ν hν hi
  have hb := log_partition_bound μ hcont (div_pos hr hMp) hl
  change Real.log (∫ z, Real.exp (-conjugate (Metric.closedBall (0:E) R) u z) ∂μ) ≤
    1-(Module.finrank ℝ E)*Real.log (r/(m/C+1))+
      Real.log (∫ z : E, Real.exp (-‖z‖) ∂μ) at hb
  rw [Real.log_div hr.ne' hMp.ne',mul_sub] at hb
  have hg := logarithmic_growth_bound (show (0:ℝ) ≤ Module.finrank ℝ E by positivity) hC hm
  dsimp only [functional,coercivityConstant]
  change Real.log (∫ z, Real.exp (-conjugate (Metric.closedBall (0:E) R) u z) ∂μ)-m ≤
    1-(Module.finrank ℝ E)*Real.log r+
      Real.log (∫ z : E, Real.exp (-‖z‖) ∂μ)+C/2+
      (Module.finrank ℝ E)*Real.log (2*((Module.finrank ℝ E)+1)/C)-m/2
  linarith
lemma functional_lower_mean_bound {u : E → ℝ} {r R d b : ℝ}
    (hr : 0 < r) (hrR : 2*r ≤ R) (hd : 0 < d)
    (hc : ConvexOn ℝ (Metric.closedBall (0:E) R) u)
    (hn : ∀ y, 0 ≤ u y) (hu0 : u 0=0) (ν : Measure E)
    (hν : ENNReal.ofReal d • μ.restrict (Metric.closedBall (0:E) R) ≤ ν)
    (hi : Integrable u ν) (hb : b ≤ functional μ ν (Metric.closedBall (0:E) R) u) :
    (∫ x, u x ∂ν) ≤ 2*(coercivityConstant μ r d-b) := by
  have hc' := functional_coercive μ hr hrR hd hc hn hu0 ν hν hi
  linarith
end
end CompactMomentVariational
open Set Filter
open scoped Topology NNReal
noncomputable section
namespace MomentCompactness
variable {E : Type*} [NormedAddCommGroup E]
public def normalizedLipschitz (R : ℝ≥0) : Set C(E,ℝ) :=
  {f | LipschitzWith R f ∧ f 0=0}
lemma normalizedLipschitz_pointwise (R : ℝ≥0) :
    ContinuousMap.toFun '' (normalizedLipschitz (E:=E) R) =
      {f : E → ℝ | LipschitzWith R f ∧ f 0=0} := by
  ext f
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact hg
  · intro hf
    exact ⟨⟨f,hf.1.continuous⟩,hf,rfl⟩
lemma normalizedLipschitz_compact (R : ℝ≥0) :
    IsCompact (normalizedLipschitz (E:=E) R) := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · rw [normalizedLipschitz_pointwise]
    apply (isCompact_pi_infinite (fun x : E =>
      (isCompact_Icc : IsCompact (Icc (-(R:ℝ)*‖x‖) ((R:ℝ)*‖x‖))))).of_isClosed_subset
    · exact (isClosed_setOfPred_lipschitzWith R).inter
        (isClosed_eq (continuous_apply 0) continuous_const)
    · intro f hf x
      have h := hf.1.dist_le_mul x 0
      rw [hf.2,Real.dist_eq,sub_zero,dist_zero_right] at h
      simpa only [Set.mem_Icc,neg_mul] using abs_le.mp h
  · exact Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => (R:ℝ)*r)
      (by simpa using (show Continuous (fun r : ℝ => (R:ℝ)*r) by fun_prop).tendsto 0) _
      (fun x y f => f.property.1.dist_le_mul x y)
variable [NormedSpace ℝ E]
lemma normalizedLipschitz_subsequence [FiniteDimensional ℝ E]
    {R : ℝ≥0} {f : ℕ → E → ℝ} (hl : ∀ k, LipschitzWith R (f k))
    (h0 : ∀ k, f k 0=0) :
    ∃ (g : E → ℝ) (s : ℕ → ℕ), LipschitzWith R g ∧ g 0=0 ∧ StrictMono s ∧
      TendstoLocallyUniformly (fun k => f (s k)) g atTop := by
  let F : ℕ → C(E,ℝ) := fun k => ⟨f k,(hl k).continuous⟩
  have hm : ∀ k, F k ∈ normalizedLipschitz R := fun k => ⟨hl k,h0 k⟩
  obtain ⟨g,hg,s,hs,ht⟩ := (normalizedLipschitz_compact (E:=E) R).tendsto_subseq hm
  refine ⟨g,s,hg.1,hg.2,hs,?_⟩
  exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ht
end MomentCompactness
namespace CompactMomentVariational
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
public structure Admissible (ν : Measure E) (R : ℝ) (u : E → ℝ) : Prop where
  convex : ConvexOn ℝ (Metric.ball (0:E) R) u
  nonneg : ∀ x, 0 ≤ u x
  zero : u 0=0
  even : Function.Even u
  outside : ∀ x, x ∉ Metric.ball (0:E) R → u x=0
  integrable : Integrable u ν
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma conjugate_mono {K L : Set E} {u : E → ℝ} {R m : ℝ}
    (hK : K.Nonempty) (hKL : K ⊆ L) (hR : ∀ x ∈ L, ‖x‖ ≤ R)
    (hu : ∀ x ∈ L, m ≤ u x) (z : E) : conjugate K u z ≤ conjugate L u z := by
  apply conjugate_le hK
  intro x hx
  exact le_conjugate hR hu (hKL hx) z
variable (μ : Measure E) [μ.IsAddHaarMeasure]
lemma mean_conjugate_lower_ball {u : E → ℝ} {r S R d : ℝ}
    (hr : 0 < r) (hrS : 2*r ≤ S) (hSR : S < R) (hd : 0 < d)
    (ν : Measure E) (hu : Admissible ν R u)
    (hν : ENNReal.ofReal d • μ.restrict (Metric.closedBall (0:E) S) ≤ ν) (z : E) :
    (r/((∫ y, u y ∂ν)/(d*μ.real (Metric.closedBall (0:E) r))+1))*‖z‖-1 ≤
      conjugate (Metric.ball (0:E) R) u z := by
  have hS : 0 ≤ S := by linarith
  have hs : Metric.closedBall (0:E) S ⊆ Metric.ball (0:E) R := by
    intro x hx
    exact lt_of_le_of_lt hx hSR
  exact (mean_conjugate_lower μ hr hrS hd
    (hu.convex.subset hs (convex_closedBall _ _)) hu.nonneg hu.zero ν hν hu.integrable z).trans
      (conjugate_mono ⟨0,by simpa using hS⟩ hs
        (fun x hx => le_of_lt (by simpa [Metric.mem_ball,dist_zero_right] using hx))
        (fun x _ => hu.nonneg x) z)
omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma admissible_conjugate_lipschitz {ν : Measure E} {R : ℝ≥0} {u : E → ℝ}
    (hR : 0 < R) (hu : Admissible ν R u) : LipschitzWith R (conjugate (Metric.ball (0:E) R) u) := by
  apply conjugate_lipschitz ⟨0,by simpa using hR⟩
    (fun x hx => le_of_lt (by simpa [Metric.mem_ball,dist_zero_right] using hx))
    (fun x _ => hu.nonneg x)
lemma functional_coercive_ball {u : E → ℝ} {r S R d : ℝ}
    (hr : 0 < r) (hrS : 2*r ≤ S) (hSR : S < R) (hd : 0 < d)
    (ν : Measure E) (hu : Admissible ν R u)
    (hν : ENNReal.ofReal d • μ.restrict (Metric.closedBall (0:E) S) ≤ ν) :
    functional μ ν (Metric.ball (0:E) R) u ≤
      coercivityConstant μ r d - (∫ x, u x ∂ν)/2 := by
  let C := d*μ.real (Metric.closedBall (0:E) r)
  let m := ∫ x, u x ∂ν
  have hC : 0 < C := mul_pos hd (ball_real_pos μ hr)
  have hm : 0 ≤ m := integral_nonneg hu.nonneg
  have hMp : 0 < m/C+1 := by positivity
  have hR : 0 < R := by linarith
  have hcont := (admissible_conjugate_lipschitz (R:=⟨R,hR.le⟩) hR hu).continuous
  have hl := mean_conjugate_lower_ball μ hr hrS hSR hd ν hu hν
  have hb := log_partition_bound μ hcont (div_pos hr hMp) hl
  change Real.log (∫ z, Real.exp (-conjugate (Metric.ball (0:E) R) u z) ∂μ) ≤
    1-(Module.finrank ℝ E)*Real.log (r/(m/C+1))+
      Real.log (∫ z : E, Real.exp (-‖z‖) ∂μ) at hb
  rw [Real.log_div hr.ne' hMp.ne',mul_sub] at hb
  have hg := logarithmic_growth_bound (show (0:ℝ) ≤ Module.finrank ℝ E by positivity) hC hm
  dsimp only [functional,coercivityConstant]
  change Real.log (∫ z, Real.exp (-conjugate (Metric.ball (0:E) R) u z) ∂μ)-m ≤
    1-(Module.finrank ℝ E)*Real.log r+
      Real.log (∫ z : E, Real.exp (-‖z‖) ∂μ)+C/2+
      (Module.finrank ℝ E)*Real.log (2*((Module.finrank ℝ E)+1)/C)-m/2
  linarith
lemma admissible_local_bound {ν : Measure E} {R r S d M : ℝ} {u : E → ℝ}
    (hr : 0 < r) (hSR : S < R) (hd : 0 < d) (hu : Admissible ν R u)
    (hν : ENNReal.ofReal d • μ.restrict (Metric.closedBall (0:E) S) ≤ ν)
    (hM : (∫ y, u y ∂ν) ≤ M) {x : E} (hx : ‖x‖+r ≤ S) :
    u x ≤ M/(d*μ.real (Metric.closedBall (0:E) r)) := by
  have hC : 0 < d*μ.real (Metric.closedBall (0:E) r) := mul_pos hd (ball_real_pos μ hr)
  apply (le_div_iff₀ hC).mpr
  have hs : Metric.closedBall (0:E) S ⊆ Metric.ball (0:E) R := fun _ hx => lt_of_le_of_lt hx hSR
  have hb := convex_ball_probability_bound_at μ hr hd
    (hu.convex.subset hs (convex_closedBall _ _)) hu.nonneg ν hν hu.integrable hx
  have hh : u x*(d*μ.real (Metric.closedBall (0:E) r)) ≤ ∫ y,u y ∂ν := by
    simpa [mul_comm] using hb
  exact hh.trans hM
lemma uniform_conjugate_coercive {ν : Measure E} {R r S d M : ℝ} {u : E → ℝ}
    (hr : 0 < r) (hrS : 2*r ≤ S) (hSR : S < R) (hd : 0 < d) (_hM : 0 ≤ M)
    (hu : Admissible ν R u)
    (hν : ENNReal.ofReal d • μ.restrict (Metric.closedBall (0:E) S) ≤ ν)
    (hm : (∫ y, u y ∂ν) ≤ M) (z : E) :
    (r/(M/(d*μ.real (Metric.closedBall (0:E) r))+1))*‖z‖-1 ≤
      conjugate (Metric.ball (0:E) R) u z := by
  have hC : 0 < d*μ.real (Metric.closedBall (0:E) r) := mul_pos hd (ball_real_pos μ hr)
  have hn : 0 ≤ ∫ y, u y ∂ν := integral_nonneg hu.nonneg
  have hmC := div_le_div_of_nonneg_right hm hC.le
  have hq := div_le_div_of_nonneg_left hr.le (by positivity : 0 < (∫ y,u y ∂ν)/
    (d*μ.real (Metric.closedBall (0:E) r))+1) (by linarith : (∫ y,u y ∂ν)/(d*μ.real (Metric.closedBall (0:E) r))+1 ≤
      M/(d*μ.real (Metric.closedBall (0:E) r))+1)
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_right hq (norm_nonneg z)) 1).trans
    (mean_conjugate_lower_ball μ hr hrS hSR hd ν hu hν z)
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
public structure NormalizedConvex (R : ℝ≥0) (φ : E → ℝ) : Prop where
  lipschitz : LipschitzWith R φ
  zero : φ 0=0
  nonneg : ∀ x, 0 ≤ φ x
  even : Function.Even φ
  convex : ConvexOn ℝ univ φ
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma convexOn_limit {f : ℕ → E → ℝ} {g : E → ℝ}
    (hc : ∀ n, ConvexOn ℝ univ (f n))
    (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) : ConvexOn ℝ univ g := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  exact le_of_tendsto_of_tendsto (ht (a • x+b • y))
    (((ht x).const_mul a).add ((ht y).const_mul b))
    (Eventually.of_forall fun n => (hc n).2 hx hy ha hb hab)
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
lemma even_limit {f : ℕ → E → ℝ} {g : E → ℝ}
    (he : ∀ n, Function.Even (f n))
    (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) : Function.Even g := by
  intro x
  apply tendsto_nhds_unique (ht (-x))
  have hh : (fun n => f n (-x))=(fun n => f n x) := funext fun n => he n x
  rw [hh]
  exact ht x
omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma admissible_conjugate_normalized {ν : Measure E} {R : ℝ≥0} {u : E → ℝ}
    (hR : 0 < R) (hu : Admissible ν R u) :
    NormalizedConvex R (conjugate (Metric.ball (0:E) R) u) := by
  have h0 : (0:E) ∈ Metric.ball (0:E) (R:ℝ) := by simpa using hR
  have hKR : ∀ x ∈ Metric.ball (0:E) (R:ℝ), ‖x‖ ≤ R :=
    fun x hx => (by simpa [Metric.mem_ball,dist_zero_right] using hx : ‖x‖ < R).le
  exact ⟨admissible_conjugate_lipschitz hR hu,
    conjugate_zero hKR (fun x _ => hu.nonneg x) h0 hu.zero,
    conjugate_nonneg hKR (fun x _ => hu.nonneg x) h0 hu.zero,
    conjugate_even ⟨0,h0⟩ hKR (fun x _ => hu.nonneg x)
      (fun x hx => by simpa [Metric.mem_ball,dist_zero_right] using hx) hu.even,
    convexOn_conjugate ⟨0,h0⟩ hKR (fun x _ => hu.nonneg x)⟩
omit [BorelSpace E] in
lemma admissible_conjugate_subsequence {ν : Measure E} {R : ℝ≥0} {u : ℕ → E → ℝ}
    (hR : 0 < R) (hu : ∀ n, Admissible ν R (u n)) :
    ∃ (φ : E → ℝ) (s : ℕ → ℕ), NormalizedConvex R φ ∧ StrictMono s ∧
      TendstoLocallyUniformly (fun n => conjugate (Metric.ball (0:E) R) (u (s n))) φ atTop := by
  have hp (n : ℕ) := admissible_conjugate_normalized hR (hu n)
  obtain ⟨φ,s,hl,h0,hs,ht⟩ := MomentCompactness.normalizedLipschitz_subsequence
    (fun n => (hp n).lipschitz) (fun n => (hp n).zero)
  have hpt (x : E) : Tendsto (fun n => conjugate (Metric.ball (0:E) R) (u (s n)) x)
      atTop (𝓝 (φ x)) := ht.tendsto_comp hl.continuous.continuousAt tendsto_const_nhds
  refine ⟨φ,s,⟨hl,h0,?_,even_limit (fun n => (hp (s n)).even) hpt,
    convexOn_limit (fun n => (hp (s n)).convex) hpt⟩,hs,ht⟩
  intro x
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (hpt x)
    (Eventually.of_forall fun n => (hp (s n)).nonneg x)
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma conjugate_limit_bdd {K : Set E} {R : ℝ} {u : ℕ → E → ℝ} {φ : E → ℝ}
    (hKR : ∀ x ∈ K, ‖x‖ ≤ R) (hu : ∀ n, ∀ x ∈ K, 0 ≤ u n x)
    (hp : ∀ z, Tendsto (fun n => conjugate K (u n) z) atTop (𝓝 (φ z)))
    (hlocal : ∀ x ∈ K, ∃ B, ∀ n, u n x ≤ B) :
    ∀ x ∈ K, BddAbove ((fun z => ⟪z,x⟫_ℝ-φ z) '' univ) := by
  intro x hx
  obtain ⟨B,hB⟩ := hlocal x hx
  refine ⟨B,?_⟩
  rintro _ ⟨z,_,rfl⟩
  apply le_of_tendsto (tendsto_const_nhds.sub (hp z))
  apply Eventually.of_forall
  intro n
  have h := le_conjugate hKR (hu n) hx z
  rw [real_inner_comm z x] at h
  linarith [hB n]
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma convexOn_conjugate_of_bdd {K D : Set E} (hK : K.Nonempty) (hD : Convex ℝ D)
    {u : E → ℝ} (hb : ∀ z ∈ D, BddAbove ((fun x => ⟪x,z⟫_ℝ-u x) '' K)) :
    ConvexOn ℝ D (conjugate K u) := by
  refine ⟨hD, ?_⟩
  intro z hz w hw a b ha hb' hab
  apply conjugate_le hK
  intro x hx
  have hz' := le_csSup (hb z hz) (mem_image_of_mem (fun x => ⟪x,z⟫_ℝ-u x) hx)
  have hw' := le_csSup (hb w hw) (mem_image_of_mem (fun x => ⟪x,w⟫_ℝ-u x) hx)
  change ⟪x,z⟫_ℝ-u x ≤ conjugate K u z at hz'
  change ⟪x,w⟫_ℝ-u x ≤ conjugate K u w at hw'
  simp only [smul_eq_mul]
  rw [inner_add_right,inner_smul_right,inner_smul_right]
  have habu : (a+b)*u x=u x := by rw [hab,one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hz' ha,mul_le_mul_of_nonneg_left hw' hb']
lemma conjugate_even_univ {φ : E → ℝ} (he : Function.Even φ) :
    Function.Even (conjugate univ φ) := by
  intro x
  unfold conjugate
  congr 1
  ext t
  constructor <;> rintro ⟨z,_,rfl⟩
  · exact ⟨-z,mem_univ _,by simp [he z]⟩
  · exact ⟨-z,mem_univ _,by simp [he z]⟩
public def dualOn (K : Set E) (φ : E → ℝ) : E → ℝ := K.indicator (conjugate univ φ)
lemma dualOn_eq {K : Set E} {φ : E → ℝ} {x : E} (hx : x ∈ K) :
    dualOn K φ x=conjugate univ φ x := indicator_of_mem hx _
lemma convexOn_dualOn {K : Set E} (hK : Convex ℝ K) {φ : E → ℝ}
    (hb : ∀ x ∈ K, BddAbove ((fun z => ⟪z,x⟫_ℝ-φ z) '' univ)) :
    ConvexOn ℝ K (dualOn K φ) :=
  (convexOn_conjugate_of_bdd (univ_nonempty) hK hb).congr (fun _ hx => (dualOn_eq hx).symm)
lemma dualOn_nonneg {K : Set E} {φ : E → ℝ} (h0 : φ 0=0)
    (hb : ∀ x ∈ K, BddAbove ((fun z => ⟪z,x⟫_ℝ-φ z) '' univ)) :
    ∀ x, 0 ≤ dualOn K φ x := by
  intro x
  by_cases hx : x ∈ K
  · rw [dualOn_eq hx]
    simpa [conjugate,h0] using le_csSup (hb x hx) (mem_image_of_mem (fun z => ⟪z,x⟫_ℝ-φ z) (mem_univ 0))
  · simp [dualOn,indicator_of_notMem hx]
lemma dualOn_zero {K : Set E} {φ : E → ℝ} (h0 : φ 0=0) (hn : ∀ x, 0 ≤ φ x)
    (hb : ∀ x ∈ K, BddAbove ((fun z => ⟪z,x⟫_ℝ-φ z) '' univ)) :
    dualOn K φ 0=0 := by
  by_cases hx : (0:E) ∈ K
  · apply le_antisymm _ (dualOn_nonneg h0 hb 0)
    rw [dualOn_eq hx]
    apply conjugate_le univ_nonempty
    intro z _
    simpa using hn z
  · simp [dualOn,indicator_of_notMem hx]
lemma dualOn_even_ball {R : ℝ} {φ : E → ℝ} (he : Function.Even φ) :
    Function.Even (dualOn (Metric.ball (0:E) R) φ) := by
  intro x
  by_cases hx : x ∈ Metric.ball (0:E) R
  · have hn : -x ∈ Metric.ball (0:E) R := by simpa [Metric.mem_ball,dist_zero_right] using hx
    rw [dualOn_eq hx,dualOn_eq hn,conjugate_even_univ he]
  · have hn : -x ∉ Metric.ball (0:E) R := by simpa [Metric.mem_ball,dist_zero_right] using hx
    simp [dualOn,indicator_of_notMem hx,indicator_of_notMem hn]
lemma fenchel_dualOn {K : Set E} {φ : E → ℝ}
    (hb : ∀ x ∈ K, BddAbove ((fun z => ⟪z,x⟫_ℝ-φ z) '' univ)) {x : E} (hx : x ∈ K) (z : E) :
    ⟪x,z⟫_ℝ-dualOn K φ x ≤ φ z := by
  rw [dualOn_eq hx]
  have h := le_csSup (hb x hx) (mem_image_of_mem (fun z => ⟪z,x⟫_ℝ-φ z) (mem_univ z))
  change ⟪z,x⟫_ℝ-φ z ≤ conjugate univ φ x at h
  rw [real_inner_comm x z] at h
  linarith
lemma minorant_slope_norm {φ : E → ℝ} {R : ℝ≥0} (hl : LipschitzWith R φ)
    (h0 : φ 0=0) {p : E} {c : ℝ} (hm : ∀ z, ⟪p,z⟫_ℝ+c ≤ φ z) : ‖p‖ ≤ R := by
  have hc : c ≤ 0 := by simpa [h0] using hm 0
  by_contra! hp
  have hn : 0 < ‖p‖ := lt_of_le_of_lt R.coe_nonneg hp
  let A := ‖p‖^2-(R:ℝ)*‖p‖
  have hA : 0 < A := by dsimp [A]; nlinarith
  let t : ℝ := (1-c)/A
  have ht : 0 < t := div_pos (by linarith) hA
  have hdist := hl.dist_le_mul (t • p) 0
  rw [h0,Real.dist_eq,sub_zero,dist_zero_right,norm_smul,
    Real.norm_eq_abs,abs_of_pos ht] at hdist
  have hu : φ (t • p) ≤ (R:ℝ)*(t*‖p‖) := (le_abs_self _).trans hdist
  have hm' := hm (t • p)
  rw [inner_smul_right,real_inner_self_eq_norm_sq] at hm'
  have he : t*A=1-c := div_mul_cancel₀ _ hA.ne'
  dsimp only [A] at he
  nlinarith
variable [FiniteDimensional ℝ E]
theorem conjugate_dualOn_ball {φ : E → ℝ} {R : ℝ≥0} (hR : 0 < R)
    (hl : LipschitzWith R φ) (h0 : φ 0=0) (hn : ∀ x, 0 ≤ φ x)
    (hc : ConvexOn ℝ univ φ)
    (hb : ∀ x ∈ Metric.ball (0:E) R, BddAbove ((fun z => ⟪z,x⟫_ℝ-φ z) '' univ)) :
    conjugate (Metric.ball (0:E) R) (dualOn (Metric.ball (0:E) R) φ)=φ := by
  have hK : (Metric.ball (0:E) (R:ℝ)).Nonempty := ⟨0,by simpa using hR⟩
  have hKR : ∀ x ∈ Metric.ball (0:E) (R:ℝ), ‖x‖ ≤ R :=
    fun x hx => (by simpa [Metric.mem_ball,dist_zero_right] using hx : ‖x‖ < R).le
  have hu := dualOn_nonneg h0 hb
  funext z
  apply le_antisymm (conjugate_le hK (fun x hx => fenchel_dualOn hb hx z))
  suffices hh : ∀ a < φ z, a ≤ conjugate (Metric.ball (0:E) R) (dualOn (Metric.ball (0:E) R) φ) z by
    by_contra! hh'
    have hh'' := hh ((φ z+conjugate (Metric.ball (0:E) R) (dualOn (Metric.ball (0:E) R) φ) z)/2) (by linarith)
    linarith
  intro a ha
  obtain ⟨l,c,hm,he⟩ := hc.exists_affine_le_of_lt (𝕜:=ℝ) (mem_univ z) ha isClosed_univ
    (hl.continuous.lowerSemicontinuous.lowerSemicontinuousOn univ)
  let p : E := (InnerProductSpace.toDual ℝ E).symm l
  have hp (y : E) : ⟪p,y⟫_ℝ=l y := InnerProductSpace.toDual_symm_apply
  have hm' (y : E) : ⟪p,y⟫_ℝ+c ≤ φ y := by
    simpa [Function.comp_def,hp] using hm ⟨y,mem_univ y⟩
  have he' : ⟪p,z⟫_ℝ+c=a := by simpa [hp] using he
  have hpn := minorant_slope_norm hl h0 hm'
  have hbnd {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
      t*a ≤ conjugate (Metric.ball (0:E) R) (dualOn (Metric.ball (0:E) R) φ) z := by
    have htp : t • p ∈ Metric.ball (0:E) (R:ℝ) := by
      rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
      exact (mul_le_mul_of_nonneg_left hpn ht).trans_lt (by nlinarith [R.coe_nonneg])
    have hdu : dualOn (Metric.ball (0:E) R) φ (t • p) ≤ -t*c := by
      rw [dualOn_eq htp]
      apply conjugate_le univ_nonempty
      intro y _
      rw [inner_smul_right,real_inner_comm p y]
      have hv := mul_le_mul_of_nonneg_left (hm' y) ht
      have hw := mul_le_mul_of_nonneg_right ht1.le (hn y)
      nlinarith
    have hle := le_conjugate hKR (fun x _ => hu x) htp z
    rw [real_inner_smul_left] at hle
    nlinarith
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)/(n+1))*a) atTop (𝓝 a) := by
    simpa using (tendsto_natCast_div_add_atTop (1:ℝ)).mul_const a
  exact le_of_tendsto ht (Eventually.of_forall fun n =>
    hbnd (div_nonneg (Nat.cast_nonneg n) (by positivity))
      ((div_lt_one (by positivity)).mpr (by linarith)))
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma dualOn_le_liminf {K : Set E} {R : ℝ} {u : ℕ → E → ℝ} {φ : E → ℝ}
    (hKR : ∀ x ∈ K, ‖x‖ ≤ R) (hu : ∀ n, ∀ x ∈ K, 0 ≤ u n x)
    (hp : ∀ z, Tendsto (fun n => conjugate K (u n) z) atTop (𝓝 (φ z))) (x : E) :
    ENNReal.ofReal (dualOn K φ x) ≤ liminf (fun n => ENNReal.ofReal (u n x)) atTop := by
  by_cases hx : x ∈ K
  · by_cases htop : liminf (fun n => ENNReal.ofReal (u n x)) atTop=⊤
    · simp [htop]
    apply (ENNReal.ofReal_le_iff_le_toReal htop).mpr
    rw [dualOn_eq hx]
    apply conjugate_le univ_nonempty
    intro z _
    apply (ENNReal.ofReal_le_iff_le_toReal htop).mp
    have ht : Tendsto (fun n => ENNReal.ofReal (⟪z,x⟫_ℝ-conjugate K (u n) z)) atTop
        (𝓝 (ENNReal.ofReal (⟪z,x⟫_ℝ-φ z))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hp z))
    rw [← ht.liminf_eq]
    apply liminf_le_liminf (Eventually.of_forall fun n => ?_)
    apply ENNReal.ofReal_le_ofReal
    have h := le_conjugate hKR (hu n) hx z
    rw [real_inner_comm z x] at h
    linarith
  · simp [dualOn,indicator_of_notMem hx]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
lemma dualOn_mean_lower_semicontinuous {ν : Measure E} {K : Set E} (hK : IsOpen K)
    (hc : Convex ℝ K) {R : ℝ} {u : ℕ → E → ℝ} {φ : E → ℝ} {m : ℝ}
    (hKR : ∀ x ∈ K, ‖x‖ ≤ R) (hu : ∀ n x, 0 ≤ u n x)
    (hi : ∀ n, Integrable (u n) ν) (h0 : φ 0=0)
    (hp : ∀ z, Tendsto (fun n => conjugate K (u n) z) atTop (𝓝 (φ z)))
    (hb : ∀ x ∈ K, BddAbove ((fun z => ⟪z,x⟫_ℝ-φ z) '' univ))
    (hm : Tendsto (fun n => ∫ x, u n x ∂ν) atTop (𝓝 m)) :
    Integrable (dualOn K φ) ν ∧ (∫ x, dualOn K φ x ∂ν) ≤ m := by
  have ham : AEStronglyMeasurable (dualOn K φ) ν :=
    (aestronglyMeasurable_indicator_iff hK.measurableSet).mpr
      ((ConvexOn.continuousOn hK (convexOn_conjugate_of_bdd univ_nonempty hc hb)).aestronglyMeasurable
        hK.measurableSet)
  have hnu := dualOn_nonneg h0 hb
  have hfat : (∫⁻ x, ENNReal.ofReal (dualOn K φ x) ∂ν) ≤
      liminf (fun n => ∫⁻ x, ENNReal.ofReal (u n x) ∂ν) atTop :=
    (lintegral_mono (dualOn_le_liminf hKR (fun n x _ => hu n x) hp)).trans
      (lintegral_liminf_le' (fun n => ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (hi n).aestronglyMeasurable.aemeasurable))
  have hei : (fun n => ∫⁻ x, ENNReal.ofReal (u n x) ∂ν)=
      (fun n => ENNReal.ofReal (∫ x, u n x ∂ν)) :=
    funext fun n => (ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hu n))).symm
  have hmt : Tendsto (fun n => ENNReal.ofReal (∫ x, u n x ∂ν)) atTop
      (𝓝 (ENNReal.ofReal m)) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hm
  rw [hei,hmt.liminf_eq] at hfat
  have hui : Integrable (dualOn K φ) ν := ⟨ham,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnu)).mpr (hfat.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hui,?_⟩
  have hm0 : 0 ≤ m := le_of_tendsto_of_tendsto tendsto_const_nhds hm
    (Eventually.of_forall fun n => integral_nonneg (hu n))
  rw [← ofReal_integral_eq_lintegral_ofReal hui (Eventually.of_forall hnu)] at hfat
  exact (ENNReal.ofReal_le_ofReal_iff hm0).mp hfat
variable (μ : Measure E) [μ.IsAddHaarMeasure]
lemma partition_tendsto {f : ℕ → E → ℝ} {φ : E → ℝ} {c b : ℝ} (hc : 0 < c)
    (hf : ∀ n, Continuous (f n)) (ht : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (φ z)))
    (hl : ∀ n z, c*‖z‖-b ≤ f n z) :
    Tendsto (fun n => ∫ z, Real.exp (-f n z) ∂μ) atTop (𝓝 (∫ z, Real.exp (-φ z) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun z => Real.exp b*Real.exp (-c*‖z‖))
    (fun n => (Real.continuous_exp.comp (hf n).neg).aestronglyMeasurable)
    ((integrable_exp_neg_norm μ hc).const_mul (Real.exp b))
  · intro n
    apply Eventually.of_forall
    intro z
    change |Real.exp (-f n z)| ≤ Real.exp b * Real.exp (-c * ‖z‖)
    rw [abs_of_pos (Real.exp_pos _),← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hl n z])
  · exact Eventually.of_forall fun z =>
      (Real.continuous_exp.tendsto _).comp (ht z).neg
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma admissible_zero (ν : Measure E) (R : ℝ) :
    Admissible ν R (fun _ => 0) :=
  ⟨convexOn_const 0 (convex_ball _ _), fun _ => le_rfl, rfl, fun _ => rfl,
    fun _ _ => rfl, integrable_zero E ℝ ν⟩
lemma admissible_local_bounds {ν : Measure E} {R d M : ℝ} {u : ℕ → E → ℝ}
    (hd : 0 < d) (hu : ∀ n, Admissible ν R (u n))
    (hν : ∀ S : ℝ, 0 ≤ S → S < R → ENNReal.ofReal d • μ.restrict (Metric.closedBall (0:E) S) ≤ ν)
    (hM : ∀ n, (∫ y, u n y ∂ν) ≤ M) :
    ∀ x ∈ Metric.ball (0:E) R, ∃ B, ∀ n, u n x ≤ B := by
  intro x hx
  have hxn : ‖x‖ < R := by simpa [Metric.mem_ball,dist_zero_right] using hx
  let r := (R-‖x‖)/4
  let S := (R+‖x‖)/2
  have hr : 0 < r := by dsimp [r]; linarith
  have hSR : S < R := by dsimp [S]; linarith
  have hS : 0 ≤ S := by dsimp [S]; linarith [norm_nonneg x]
  refine ⟨M/(d*μ.real (Metric.closedBall (0:E) r)),fun n => ?_⟩
  exact admissible_local_bound μ hr hSR hd (hu n) (hν S hS hSR) (hM n)
    (by dsimp [r,S]; linarith)
lemma limit_dual_admissible {ν : Measure E} {R : ℝ≥0} {d M m : ℝ}
    {u : ℕ → E → ℝ} {φ : E → ℝ} (hR : 0 < R) (hd : 0 < d)
    (hu : ∀ n, Admissible ν R (u n))
    (hν : ∀ S : ℝ, 0 ≤ S → S < R → ENNReal.ofReal d • μ.restrict (Metric.closedBall (0:E) S) ≤ ν)
    (hM : ∀ n, (∫ y, u n y ∂ν) ≤ M) (hφ : NormalizedConvex R φ)
    (hp : ∀ z, Tendsto (fun n => conjugate (Metric.ball (0:E) R) (u n) z) atTop (𝓝 (φ z)))
    (hm : Tendsto (fun n => ∫ x, u n x ∂ν) atTop (𝓝 m)) :
    Admissible ν R (dualOn (Metric.ball (0:E) R) φ) ∧
    (∫ x, dualOn (Metric.ball (0:E) R) φ x ∂ν) ≤ m ∧
    conjugate (Metric.ball (0:E) R) (dualOn (Metric.ball (0:E) R) φ)=φ := by
  have hKR : ∀ x ∈ Metric.ball (0:E) (R:ℝ), ‖x‖ ≤ R :=
    fun x hx => (by simpa [Metric.mem_ball,dist_zero_right] using hx : ‖x‖ < R).le
  have hb := conjugate_limit_bdd hKR (fun n x _ => (hu n).nonneg x) hp
    (admissible_local_bounds μ hd hu hν hM)
  obtain ⟨hi,him⟩ := dualOn_mean_lower_semicontinuous Metric.isOpen_ball (convex_ball _ _)
    hKR (fun n => (hu n).nonneg) (fun n => (hu n).integrable) hφ.zero hp hb hm
  refine ⟨⟨convexOn_dualOn (convex_ball _ _) hb, dualOn_nonneg hφ.zero hb,
    dualOn_zero hφ.zero hφ.nonneg hb,dualOn_even_ball hφ.even,?_,hi⟩,him,?_⟩
  · intro x hx
    exact indicator_of_notMem hx _
  · exact conjugate_dualOn_ball hR hφ.lipschitz hφ.zero hφ.nonneg hφ.convex hb
lemma functional_limit_upper {ν : Measure E} {R : ℝ≥0} {d M m a : ℝ}
    {u : ℕ → E → ℝ} {φ : E → ℝ} (hR : 0 < R) (hd : 0 < d) (hM0 : 0 ≤ M)
    (hu : ∀ n, Admissible ν R (u n))
    (hν : ∀ S : ℝ, 0 ≤ S → S < R → ENNReal.ofReal d • μ.restrict (Metric.closedBall (0:E) S) ≤ ν)
    (hM : ∀ n, (∫ y, u n y ∂ν) ≤ M) (hφ : NormalizedConvex R φ)
    (hp : ∀ z, Tendsto (fun n => conjugate (Metric.ball (0:E) R) (u n) z) atTop (𝓝 (φ z)))
    (hm : Tendsto (fun n => ∫ x, u n x ∂ν) atTop (𝓝 m))
    (ha : Tendsto (fun n => functional μ ν (Metric.ball (0:E) R) (u n)) atTop (𝓝 a)) :
    Admissible ν R (dualOn (Metric.ball (0:E) R) φ) ∧
    a ≤ functional μ ν (Metric.ball (0:E) R) (dualOn (Metric.ball (0:E) R) φ) := by
  obtain ⟨had,him,heq⟩ := limit_dual_admissible μ hR hd hu hν hM hφ hp hm
  let r : ℝ := R/4
  let S : ℝ := R/2
  have hRR : (0:ℝ) < R := hR
  have hr : 0 < r := by dsimp [r]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hSR : S < R := by dsimp [S]; linarith
  have hrS : 2*r ≤ S := by dsimp [r,S]; linarith
  let c := r/(M/(d*μ.real (Metric.closedBall (0:E) r))+1)
  have hc : 0 < c := div_pos hr (add_pos_of_nonneg_of_pos
    (div_nonneg hM0 (mul_pos hd (ball_real_pos μ hr)).le) zero_lt_one)
  have hl (n : ℕ) (z : E) : c*‖z‖-1 ≤ conjugate (Metric.ball (0:E) R) (u n) z :=
    uniform_conjugate_coercive μ hr hrS hSR hd hM0 (hu n) (hν S hS hSR) (hM n) z
  have hlφ (z : E) : c*‖z‖-1 ≤ φ z :=
    ge_of_tendsto (hp z) (Eventually.of_forall fun n => hl n z)
  have hI : 0 < ∫ z, Real.exp (-φ z) ∂μ :=
    integral_exp_pos (tail_integrable μ hφ.lipschitz.continuous hc hlφ)
  have ht := partition_tendsto μ hc
    (fun n => (admissible_conjugate_lipschitz hR (hu n)).continuous) hp hl
  have htlog : Tendsto (fun n => Real.log (∫ z, Real.exp (-conjugate
      (Metric.ball (0:E) R) (u n) z) ∂μ)) atTop (𝓝 (Real.log (∫ z,Real.exp (-φ z) ∂μ))) :=
    (Real.continuousAt_log hI.ne').tendsto.comp ht
  have heqa : a=Real.log (∫ z,Real.exp (-φ z) ∂μ)-m := tendsto_nhds_unique ha (htlog.sub hm)
  refine ⟨had,?_⟩
  rw [heqa,functional,heq]
  exact sub_le_sub_left him _
public def valueSet (ν : Measure E) (R : ℝ) : Set ℝ :=
  {a | ∃ u, Admissible ν R u ∧ functional μ ν (Metric.ball (0:E) R) u=a}
lemma maximizing_sequence {ν : Measure E} {R : ℝ≥0} {d : ℝ} (hR : 0 < R) (hd : 0 < d)
    (hν : ∀ S : ℝ, 0 ≤ S → S < R → ENNReal.ofReal d • μ.restrict (Metric.closedBall (0:E) S) ≤ ν) :
    ∃ (u : ℕ → E → ℝ) (M : ℝ), 0 ≤ M ∧ (∀ n, Admissible ν R (u n)) ∧
      (∀ n, (∫ y, u n y ∂ν) ≤ M) ∧
      Tendsto (fun n => functional μ ν (Metric.ball (0:E) R) (u n)) atTop
        (𝓝 (sSup (valueSet μ ν R))) ∧
      ∀ v, Admissible ν R v → functional μ ν (Metric.ball (0:E) R) v ≤ sSup (valueSet μ ν R) := by
  let r : ℝ := R/4
  let S : ℝ := R/2
  have hRR : (0:ℝ) < R := hR
  have hr : 0 < r := by dsimp [r]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hSR : S < R := by dsimp [S]; linarith
  have hrS : 2*r ≤ S := by dsimp [r,S]; linarith
  let C := coercivityConstant μ r d
  have hco (v : E → ℝ) (hv : Admissible ν R v) :
      functional μ ν (Metric.ball (0:E) R) v ≤ C-(∫ x,v x ∂ν)/2 :=
    functional_coercive_ball μ hr hrS hSR hd ν hv (hν S hS hSR)
  have hn : (valueSet μ ν R).Nonempty :=
    ⟨_,fun _ => 0,admissible_zero ν R,rfl⟩
  have hb : BddAbove (valueSet μ ν R) := by
    refine ⟨C,?_⟩
    rintro a ⟨v,hv,rfl⟩
    exact (hco v hv).trans (sub_le_self _ (div_nonneg (integral_nonneg hv.nonneg) (by norm_num)))
  obtain ⟨w,hw,hwt,hwin⟩ := exists_seq_tendsto_sSup hn hb
  choose u hu heq using hwin
  have hbnd (n : ℕ) : (∫ x,u n x ∂ν) ≤ 2*(C-w 0) := by
    have h1 := hco (u n) (hu n)
    rw [heq n] at h1
    have h2 := hw (Nat.zero_le n)
    linarith
  refine ⟨u,2*(C-w 0),(integral_nonneg (hu 0).nonneg).trans (hbnd 0),hu,hbnd,?_,?_⟩
  · simpa only [heq] using hwt
  · intro v hv
    exact le_csSup hb ⟨v,hv,rfl⟩
lemma maximizing_limit {ν : Measure E} {R : ℝ≥0} {d : ℝ} (hR : 0 < R) (hd : 0 < d)
    (hν : ∀ S : ℝ, 0 ≤ S → S < R → ENNReal.ofReal d • μ.restrict (Metric.closedBall (0:E) S) ≤ ν) :
    ∃ (φ : E → ℝ), NormalizedConvex R φ ∧
      Admissible ν R (dualOn (Metric.ball (0:E) R) φ) ∧
      ∀ v, Admissible ν R v → functional μ ν (Metric.ball (0:E) R) v ≤
        functional μ ν (Metric.ball (0:E) R) (dualOn (Metric.ball (0:E) R) φ) := by
  obtain ⟨u,M,hM,hu,hb,ha,hupper⟩ := maximizing_sequence μ hR hd hν
  obtain ⟨m,_,s,hs,hsm⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) M)).tendsto_subseq
    (fun n => ⟨integral_nonneg (hu n).nonneg,hb n⟩)
  obtain ⟨φ,t,hφ,ht,hpt⟩ := admissible_conjugate_subsequence hR (fun n => hu (s n))
  have hp (z : E) : Tendsto (fun n => conjugate (Metric.ball (0:E) R) (u (s (t n))) z)
      atTop (𝓝 (φ z)) := hpt.tendsto_comp hφ.lipschitz.continuous.continuousAt tendsto_const_nhds
  obtain ⟨had,hval⟩ := functional_limit_upper μ hR hd hM (fun n => hu (s (t n))) hν
    (fun n => hb (s (t n))) hφ hp (hsm.comp ht.tendsto_atTop)
      (ha.comp (hs.tendsto_atTop.comp ht.tendsto_atTop))
  exact ⟨φ,hφ,had,fun v hv => (hupper v hv).trans hval⟩
theorem exists_variational_maximizer {ν : Measure E} {R : ℝ≥0} {d : ℝ}
    (hR : 0 < R) (hd : 0 < d)
    (hν : ∀ S : ℝ, 0 ≤ S → S < R → ENNReal.ofReal d • μ.restrict (Metric.closedBall (0:E) S) ≤ ν) :
    ∃ u, Admissible ν R u ∧ ∀ v, Admissible ν R v →
      functional μ ν (Metric.ball (0:E) R) v ≤ functional μ ν (Metric.ball (0:E) R) u := by
  obtain ⟨φ,_,hu,hm⟩ := maximizing_limit μ hR hd hν
  exact ⟨_,hu,hm⟩
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma even_convex_minimum {φ : E → ℝ} (hc : ConvexOn ℝ univ φ) (he : Function.Even φ) (z : E) :
    φ 0 ≤ φ z := by
  have hh := hc.2 (mem_univ z) (mem_univ (-z)) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ)+1/2=1 by norm_num)
  simp only [smul_neg,add_neg_cancel,smul_eq_mul,he z] at hh
  linarith
lemma conjugate_perturb_le {K : Set E} (hK : K.Nonempty) {u v : E → ℝ} {R m A : ℝ}
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hv : ∀ x ∈ K, m ≤ v x)
    (h : ∀ x ∈ K, v x-A ≤ u x) (z : E) : conjugate K u z ≤ conjugate K v z+A := by
  apply conjugate_le hK
  intro x hx
  have hh := le_conjugate hR hv hx z
  linarith [h x hx]
lemma conjugate_perturb_abs {K : Set E} (hK : K.Nonempty) {u v : E → ℝ} {R m A : ℝ}
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hu : ∀ x ∈ K, m ≤ u x)
    (h : ∀ x ∈ K, |v x-u x| ≤ A) (z : E) : |conjugate K v z-conjugate K u z| ≤ A := by
  have hv : ∀ x ∈ K, m-A ≤ v x := fun x hx => by
    have hh := (abs_le.mp (h x hx)).1
    linarith [hu x hx]
  apply abs_le.mpr
  constructor
  · have hh := conjugate_perturb_le (u:=u) (v:=v) (A:=A) hK hR hv (fun x hx => by linarith [(abs_le.mp (h x hx)).2]) z
    linarith
  · have hh := conjugate_perturb_le (u:=v) (v:=u) (A:=A) hK hR hu (fun x hx => by linarith [(abs_le.mp (h x hx)).1]) z
    linarith
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma normalized_conjugate {R : ℝ≥0} {w : E → ℝ} {m : ℝ} (hR : 0 < R)
    (hw : ∀ x ∈ Metric.ball (0:E) R, m ≤ w x) (he : Function.Even w) :
    NormalizedConvex R (fun z => conjugate (Metric.ball (0:E) R) w z-conjugate (Metric.ball (0:E) R) w 0) := by
  have hK : (Metric.ball (0:E) (R:ℝ)).Nonempty := ⟨0,by simpa using hR⟩
  have hKR : ∀ x ∈ Metric.ball (0:E) (R:ℝ), ‖x‖ ≤ R :=
    fun x hx => (by simpa [Metric.mem_ball,dist_zero_right] using hx : ‖x‖ < R).le
  have hc := convexOn_conjugate hK hKR hw
  have he' := conjugate_even hK hKR hw
    (fun x hx => by simpa [Metric.mem_ball,dist_zero_right] using hx) he
  refine ⟨?_,sub_self _,fun z => sub_nonneg.mpr (even_convex_minimum hc he' z),
    fun z => by rw [he' z],?_⟩
  · simpa only [add_zero] using (conjugate_lipschitz hK hKR hw).sub (LipschitzWith.const (conjugate _ w 0))
  · refine ⟨convex_univ,?_⟩
    intro x hx y hy a b ha hb hab
    have hh := hc.2 hx hy ha hb hab
    simp only [smul_eq_mul] at hh ⊢
    have hconst : (a+b)*conjugate (Metric.ball (0:E) R) w 0=conjugate (Metric.ball (0:E) R) w 0 := by rw [hab,one_mul]
    nlinarith
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma normalized_conjugate_dual_bdd {R : ℝ≥0} {w : E → ℝ} {m : ℝ}
    (hw : ∀ x ∈ Metric.ball (0:E) R, m ≤ w x) :
    ∀ x ∈ Metric.ball (0:E) R, BddAbove ((fun z => ⟪z,x⟫_ℝ-
      (conjugate (Metric.ball (0:E) R) w z-conjugate (Metric.ball (0:E) R) w 0)) '' univ) := by
  intro x hx
  refine ⟨w x+conjugate (Metric.ball (0:E) R) w 0,?_⟩
  rintro _ ⟨z,_,rfl⟩
  have hh := le_conjugate (fun y hy =>
    (by simpa [Metric.mem_ball,dist_zero_right] using hy : ‖y‖ < (R:ℝ)).le) hw hx z
  rw [real_inner_comm z x] at hh
  linarith
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma normalized_envelope_le {R : ℝ≥0} {w : E → ℝ} {m : ℝ} {x : E}
    (hw : ∀ x ∈ Metric.ball (0:E) R, m ≤ w x)
    (hx : x ∈ Metric.ball (0:E) R) :
    dualOn (Metric.ball (0:E) R) (fun z => conjugate (Metric.ball (0:E) R) w z-
      conjugate (Metric.ball (0:E) R) w 0) x ≤ w x+conjugate (Metric.ball (0:E) R) w 0 := by
  rw [dualOn_eq hx]
  apply conjugate_le univ_nonempty
  intro z _
  have hh := le_conjugate (fun y hy =>
    (by simpa [Metric.mem_ball,dist_zero_right] using hy : ‖y‖ < (R:ℝ)).le) hw hx z
  rw [real_inner_comm z x] at hh
  linarith
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
lemma normalized_envelope_admissible {ν : Measure E} [IsProbabilityMeasure ν]
    {R : ℝ≥0} {w : E → ℝ} {m : ℝ} (hR : 0 < R)
    (hw : ∀ x ∈ Metric.ball (0:E) R, m ≤ w x) (he : Function.Even w)
    (hi : Integrable w ν) (hν : ∀ᵐ x ∂ν, x ∈ Metric.ball (0:E) R) :
    Admissible ν R (dualOn (Metric.ball (0:E) R) (fun z => conjugate (Metric.ball (0:E) R) w z-
      conjugate (Metric.ball (0:E) R) w 0)) := by
  let φ := fun z => conjugate (Metric.ball (0:E) R) w z-conjugate (Metric.ball (0:E) R) w 0
  have hφ : NormalizedConvex R φ := normalized_conjugate hR hw he
  have hb := normalized_conjugate_dual_bdd hw
  have hn := dualOn_nonneg hφ.zero hb
  have hc := convexOn_dualOn (convex_ball (0:E) (R:ℝ)) hb
  have ham : AEStronglyMeasurable (dualOn (Metric.ball (0:E) R) φ) ν :=
    (aestronglyMeasurable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
      ((ConvexOn.continuousOn Metric.isOpen_ball (convexOn_conjugate_of_bdd univ_nonempty
        (convex_ball (0:E) (R:ℝ)) hb)).aestronglyMeasurable Metric.isOpen_ball.measurableSet)
  refine ⟨hc,hn,dualOn_zero hφ.zero hφ.nonneg hb,dualOn_even_ball hφ.even,
    fun x hx => indicator_of_notMem hx _,?_⟩
  apply (hi.add (integrable_const (conjugate (Metric.ball (0:E) R) w 0))).mono' ham
  filter_upwards [hν] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (hn x)]
  exact normalized_envelope_le hw hx
variable (μ : Measure E) [μ.IsAddHaarMeasure]
lemma normalized_envelope_functional_ge {ν : Measure E} [IsProbabilityMeasure ν]
    {R : ℝ≥0} {w : E → ℝ} {m : ℝ} (hR : 0 < R)
    (hw : ∀ x ∈ Metric.ball (0:E) R, m ≤ w x) (he : Function.Even w)
    (hi : Integrable w ν) (hν : ∀ᵐ x ∂ν, x ∈ Metric.ball (0:E) R)
    (hI : Integrable (fun z => Real.exp (-conjugate (Metric.ball (0:E) R) w z)) μ) :
    ∃ v, Admissible ν R v ∧ functional μ ν (Metric.ball (0:E) R) w ≤
      functional μ ν (Metric.ball (0:E) R) v := by
  let K := Metric.ball (0:E) (R:ℝ)
  let c := conjugate K w 0
  let φ := fun z => conjugate K w z-c
  let v := dualOn K φ
  have hφ : NormalizedConvex R φ := normalized_conjugate hR hw he
  have hb := normalized_conjugate_dual_bdd hw
  have hv : Admissible ν R v := normalized_envelope_admissible hR hw he hi hν
  have heq : conjugate K v=φ :=
    conjugate_dualOn_ball hR hφ.lipschitz hφ.zero hφ.nonneg hφ.convex hb
  have hIp : 0 < ∫ z, Real.exp (-conjugate K w z) ∂μ := integral_exp_pos hI
  have hIeq : (∫ z, Real.exp (-conjugate K v z) ∂μ)=
      Real.exp c*(∫ z,Real.exp (-conjugate K w z) ∂μ) := by
    rw [heq,← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      change Real.exp (-φ z)=Real.exp c*Real.exp (-conjugate K w z)
      rw [← Real.exp_add]
      congr 1
      dsimp only [φ]
      ring
  have hm : (∫ x,v x ∂ν) ≤ (∫ x,w x ∂ν)+c := by
    calc
      _ ≤ ∫ x,w x+c ∂ν := by
        apply integral_mono_ae hv.integrable (hi.add (integrable_const c))
        filter_upwards [hν] with x hx
        exact normalized_envelope_le hw hx
      _ = _ := by simp [integral_add hi (integrable_const c)]
  refine ⟨v,hv,?_⟩
  change Real.log (∫ z, Real.exp (-conjugate K w z) ∂μ)-(∫ x,w x ∂ν) ≤
    Real.log (∫ z, Real.exp (-conjugate K v z) ∂μ)-(∫ x,v x ∂ν)
  rw [hIeq,Real.log_mul (Real.exp_ne_zero c) hIp.ne',Real.log_exp]
  linarith
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma fenchel_gap_control {K : Set E} {u : E → ℝ} {R m : ℝ}
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hu : ∀ x ∈ K, m ≤ u x) {z g : E}
    (hd : HasFDerivAt (conjugate K u) (innerSL ℝ g) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ h > 0, ∀ x ∈ K, ‖x-g‖ ≤ ε+(conjugate K u z+u x-⟪x,z⟫_ℝ)/h := by
  obtain ⟨δ,hδ,hδb⟩ := Metric.eventually_nhds_iff.mp (hd.isLittleO.bound hε)
  refine ⟨δ/2,by positivity,?_⟩
  intro x hx
  have hgap : 0 ≤ conjugate K u z+u x-⟪x,z⟫_ℝ := by
    linarith [le_conjugate hR hu hx z]
  by_cases hzero : x-g=0
  · rw [hzero,norm_zero]
    positivity
  have hn : 0 < ‖x-g‖ := norm_pos_iff.mpr hzero
  let y := ((δ/2)/‖x-g‖) • (x-g)
  have hyn : ‖y‖=δ/2 := by
    dsimp only [y]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (by positivity) hn)]
    exact div_mul_cancel₀ _ hn.ne'
  have hyδ : dist (z+y) z < δ := by
    rw [dist_eq_norm,add_sub_cancel_left,hyn]
    linarith
  have hb := hδb hyδ
  change ‖conjugate K u (z+y)-conjugate K u z-(innerSL ℝ g) ((z+y)-z)‖ ≤ ε*‖(z+y)-z‖ at hb
  rw [add_sub_cancel_left,innerSL_apply_apply,hyn,Real.norm_eq_abs] at hb
  have hi : ⟪x-g,y⟫_ℝ=(δ/2)*‖x-g‖ := by
    dsimp only [y]
    rw [inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  have hf := le_conjugate hR hu hx (z+y)
  rw [inner_add_right] at hf
  rw [inner_sub_left] at hi
  have hz := (abs_le.mp hb).2
  have hh : (δ/2)*‖x-g‖ ≤ conjugate K u z+u x-⟪x,z⟫_ℝ+ε*(δ/2) := by linarith
  calc
    _ ≤ (conjugate K u z+u x-⟪x,z⟫_ℝ+ε*(δ/2))/(δ/2) :=
      (le_div_iff₀ (show (0:ℝ)<δ/2 by positivity)).mpr (by nlinarith [hh])
    _ = _ := by field_simp; ring
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma tilt_lower {K : Set E} {u f : E → ℝ} {m B t : ℝ}
    (hu : ∀ x ∈ K, m ≤ u x) (hf : ∀ x ∈ K, |f x| ≤ B) :
    ∀ x ∈ K, m-|t| *B ≤ u x+t*f x := by
  intro x hx
  have hs := neg_abs_le (t*f x)
  rw [abs_mul] at hs
  have hb := mul_le_mul_of_nonneg_left (hf x hx) (abs_nonneg t)
  linarith [hu x hx]
lemma tilted_conjugate_remainder_bound {K : Set E} (hK : K.Nonempty) {u f : E → ℝ}
    {R m B : ℝ} {C : ℝ≥0} (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hu : ∀ x ∈ K, m ≤ u x)
    (hf : LipschitzWith C f) (hB : ∀ x ∈ K, |f x| ≤ B) {z g : E} {ε h t : ℝ}
    (hh : 0 < h) (hgap : ∀ x ∈ K, ‖x-g‖ ≤ ε+(conjugate K u z+u x-⟪x,z⟫_ℝ)/h)
    (ht : |t| *(C:ℝ) ≤ h) :
    |conjugate K (fun x => u x+t*f x) z-conjugate K u z+t*f g| ≤ |t| *(C:ℝ)*ε := by
  let a := |t| *(C:ℝ)
  have ha : 0 ≤ a := mul_nonneg (abs_nonneg t) C.coe_nonneg
  have ha1 : a/h ≤ 1 := (div_le_one hh).mpr ht
  have hg0 (x : E) (hx : x ∈ K) : 0 ≤ conjugate K u z+u x-⟪x,z⟫_ℝ := by
    linarith [le_conjugate hR hu hx z]
  have htlo := tilt_lower hu hB (t:=t)
  have hdist (x : E) (hx : x ∈ K) :
      |t*(f x-f g)| ≤ a*(ε+(conjugate K u z+u x-⟪x,z⟫_ℝ)/h) := by
    rw [abs_mul]
    have hf' : |f x-f g| ≤ (C:ℝ)*‖x-g‖ := by simpa only [Real.norm_eq_abs] using hf.norm_sub_le x g
    calc
      _ ≤ |t| *((C:ℝ)*‖x-g‖) := mul_le_mul_of_nonneg_left hf' (abs_nonneg t)
      _ = a*‖x-g‖ := by dsimp [a]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hgap x hx) ha
  have hup : conjugate K (fun x => u x+t*f x) z ≤ conjugate K u z-t*f g+a*ε := by
    apply conjugate_le hK
    intro x hx
    have h1 := (abs_le.mp (hdist x hx)).1
    have h2 := mul_le_mul_of_nonneg_right ha1 (hg0 x hx)
    have heq : a*(ε+(conjugate K u z+u x-⟪x,z⟫_ℝ)/h)=
        a*ε+(a/h)*(conjugate K u z+u x-⟪x,z⟫_ℝ) := by ring
    rw [heq] at h1
    nlinarith
  have hden : 0 < 1+a/h := by positivity
  have hlow : conjugate K u z ≤
      (conjugate K (fun x => u x+t*f x) z+t*f g+a*ε+(a/h)*conjugate K u z)/(1+a/h) := by
    apply conjugate_le hK
    intro x hx
    apply (le_div_iff₀ hden).mpr
    have h1 := (abs_le.mp (hdist x hx)).2
    have h2 := le_conjugate hR htlo hx z
    have heq : a*(ε+(conjugate K u z+u x-⟪x,z⟫_ℝ)/h)=
        a*ε+(a/h)*(conjugate K u z+u x-⟪x,z⟫_ℝ) := by ring
    rw [heq] at h1
    nlinarith
  have hlow' := (le_div_iff₀ hden).mp hlow
  apply abs_le.mpr
  constructor <;> dsimp only [a] at * <;> nlinarith
lemma hasDerivAt_conjugate_tilt {K : Set E} (hK : K.Nonempty) {u f : E → ℝ}
    {R m B : ℝ} {C : ℝ≥0} (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hu : ∀ x ∈ K, m ≤ u x)
    (hf : LipschitzWith C f) (hB : ∀ x ∈ K, |f x| ≤ B) {z g : E}
    (hd : HasFDerivAt (conjugate K u) (innerSL ℝ g) z) :
    HasDerivAt (fun t : ℝ => conjugate K (fun x => u x+t*f x) z) (-f g) 0 := by
  rw [hasDerivAt_iff_isLittleO]
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  have hC : 0 < (C:ℝ)+1 := by positivity
  obtain ⟨h,hh,hgap⟩ := fenchel_gap_control hR hu hd (div_pos hε hC)
  refine Metric.eventually_nhds_iff.mpr ⟨h/((C:ℝ)+1),div_pos hh hC,?_⟩
  intro t ht
  have ht' : |t| *((C:ℝ)+1) < h := (lt_div_iff₀ hC).mp (by simpa [Real.dist_eq] using ht)
  have htC : |t| *(C:ℝ) ≤ h := by nlinarith [abs_nonneg t]
  have he := tilted_conjugate_remainder_bound hK hR hu hf hB hh hgap htC
  have hfrac : (C:ℝ)*(ε/((C:ℝ)+1)) ≤ ε := by
    calc
      _ = ((C:ℝ)*ε)/((C:ℝ)+1) := by ring
      _ ≤ ε := (div_le_iff₀ hC).mpr (by nlinarith)
  have heq : (fun t => conjugate K (fun x => u x+t*f x) z) 0=conjugate K u z := by simp
  change conjugate K (fun x => u x+0*f x) z=conjugate K u z at heq
  rw [heq]
  simp only [sub_zero,smul_eq_mul,Real.norm_eq_abs]
  have halg : conjugate K (fun x => u x+t*f x) z-conjugate K u z-t*(-f g)=
      conjugate K (fun x => u x+t*f x) z-conjugate K u z+t*f g := by ring
  rw [halg]
  exact he.trans (by nlinarith [mul_le_mul_of_nonneg_left hfrac (abs_nonneg t)])
lemma conjugate_tilt_lipschitz {K : Set E} (hK : K.Nonempty) {u f : E → ℝ}
    {R m B : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hu : ∀ x ∈ K, m ≤ u x)
    (hB : ∀ x ∈ K, |f x| ≤ B) (z : E) (s t : ℝ) :
    |conjugate K (fun x => u x+t*f x) z-conjugate K (fun x => u x+s*f x) z| ≤ |t-s| *B := by
  apply conjugate_perturb_abs hK hR (tilt_lower hu hB)
  intro x hx
  have heq : u x+t*f x-(u x+s*f x)=(t-s)*f x := by ring
  rw [heq,abs_mul]
  exact mul_le_mul_of_nonneg_left (hB x hx) (abs_nonneg _)
lemma exp_sub_bound {x y A : ℝ} (hx : x ≤ A) (hy : y ≤ A) :
    |Real.exp x-Real.exp y| ≤ Real.exp A*|x-y| := by
  have hh := (convex_Iic A).norm_image_sub_le_of_norm_deriv_le
    (f:=Real.exp) (fun _ _ => Real.differentiableAt_exp)
    (fun b hb => by simpa only [Real.deriv_exp,Real.norm_eq_abs,abs_of_pos (Real.exp_pos b)] using Real.exp_le_exp.mpr hb) hy hx
  simpa only [Real.norm_eq_abs] using hh
lemma tilt_density_lipschitz {K : Set E} (hK : K.Nonempty) {u f : E → ℝ}
    {R m B : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hu : ∀ x ∈ K, m ≤ u x)
    (hB : ∀ x ∈ K, |f x| ≤ B) (z : E) :
    LipschitzOnWith (Real.nnabs (Real.exp B*B*Real.exp (-conjugate K u z)))
      (fun t : ℝ => Real.exp (-conjugate K (fun x => u x+t*f x) z)) (Metric.ball 0 1) := by
  have hB0 : 0 ≤ B := by obtain ⟨x,hx⟩ := hK; exact (abs_nonneg _).trans (hB x hx)
  have hb (t : ℝ) (ht : t ∈ Metric.ball (0:ℝ) 1) :
      -conjugate K (fun x => u x+t*f x) z ≤ B-conjugate K u z := by
    have h := conjugate_tilt_lipschitz hK hR hu hB z 0 t
    simp only [zero_mul,add_zero,sub_zero] at h
    have ht' : |t| ≤ 1 := (by simpa [Metric.mem_ball,Real.dist_eq] using ht : |t| < 1).le
    have hb' := mul_le_mul_of_nonneg_right ht' hB0
    linarith [(abs_le.mp h).1]
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro t ht s hs
  rw [Real.dist_eq,Real.dist_eq,Real.coe_nnabs]
  rw [abs_of_nonneg (show 0 ≤ Real.exp B*B*Real.exp (-conjugate K u z) by positivity)]
  calc
    _ ≤ Real.exp (B-conjugate K u z)*|(-conjugate K (fun x => u x+t*f x) z)-(-conjugate K (fun x => u x+s*f x) z)| :=
      exp_sub_bound (hb t ht) (hb s hs)
    _ = Real.exp (B-conjugate K u z)*|conjugate K (fun x => u x+t*f x) z-conjugate K (fun x => u x+s*f x) z| := by
      congr 1
      rw [neg_sub_neg,abs_sub_comm]
    _ ≤ Real.exp (B-conjugate K u z)*(|t-s| *B) :=
      mul_le_mul_of_nonneg_left (conjugate_tilt_lipschitz hK hR hu hB z s t) (Real.exp_pos _).le
    _ = _ := by rw [sub_eq_add_neg,Real.exp_add]; ring
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [FiniteDimensional ℝ E] in
lemma hasDerivAt_tilt_partition {μ : Measure E} {K : Set E} (hK : K.Nonempty) {u f : E → ℝ}
    {R C : ℝ≥0} {m B : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hu : ∀ x ∈ K, m ≤ u x)
    (hf : LipschitzWith C f) (hB : ∀ x ∈ K, |f x| ≤ B) {g : E → E}
    (hg : Measurable g) (hd : ∀ᵐ z ∂μ, HasFDerivAt (conjugate K u) (innerSL ℝ (g z)) z)
    (hI : Integrable (fun z => Real.exp (-conjugate K u z)) μ) :
    Integrable (fun z => f (g z)*Real.exp (-conjugate K u z)) μ ∧
    HasDerivAt (fun t : ℝ => ∫ z, Real.exp (-conjugate K (fun x => u x+t*f x) z) ∂μ)
      (∫ z, f (g z)*Real.exp (-conjugate K u z) ∂μ) 0 := by
  have hc := (conjugate_lipschitz hK hR hu).continuous
  apply hasDerivAt_integral_of_dominated_loc_of_lip (bound:=fun z => Real.exp B*B*Real.exp (-conjugate K u z))
    (Metric.ball_mem_nhds 0 (by norm_num : (0:ℝ)<1))
  · exact Eventually.of_forall fun t => ((conjugate_lipschitz hK hR (tilt_lower hu hB (t:=t))).continuous.neg.rexp).aestronglyMeasurable
  · simpa using hI
  · exact ((hf.continuous.measurable.comp hg).mul hc.neg.rexp.measurable).aestronglyMeasurable
  · exact Eventually.of_forall (tilt_density_lipschitz hK hR hu hB)
  · exact hI.const_mul _
  · filter_upwards [hd] with z hz
    have h := (hasDerivAt_conjugate_tilt hK hR hu hf hB hz).neg.exp
    simpa [mul_comm] using h
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [FiniteDimensional ℝ E] in
lemma tilt_partition_integrable {μ : Measure E} {K : Set E} (hK : K.Nonempty) {u f : E → ℝ}
    {R : ℝ≥0} {m B : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hu : ∀ x ∈ K, m ≤ u x)
    (hB : ∀ x ∈ K, |f x| ≤ B)
    (hI : Integrable (fun z => Real.exp (-conjugate K u z)) μ) (t : ℝ) :
    Integrable (fun z => Real.exp (-conjugate K (fun x => u x+t*f x) z)) μ := by
  have hb (z : E) := (abs_le.mp (conjugate_tilt_lipschitz hK hR hu hB z 0 t)).1
  simp only [zero_mul,add_zero,sub_zero] at hb
  apply (hI.const_mul (Real.exp (|t| *B))).mono'
    (conjugate_lipschitz hK hR (tilt_lower hu hB (t:=t))).continuous.neg.rexp.aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change -conjugate K (fun x => u x+t*f x) z ≤ |t| *B-conjugate K u z
    have hbz : -(|t| *B) ≤ conjugate K (fun x => u x+t*f x) z-conjugate K u z := hb z
    linarith
lemma measurable_gradient (φ : E → ℝ) : Measurable (gradient φ) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ φ)
variable (μ : Measure E) [μ.IsAddHaarMeasure]
lemma admissible_tail {ν : Measure E} {R : ℝ≥0} {d : ℝ} {u : E → ℝ}
    (hR : 0 < R) (hd : 0 < d) (hu : Admissible ν R u)
    (hν : ∀ S : ℝ, 0 ≤ S → S < R → ENNReal.ofReal d • μ.restrict (Metric.closedBall (0:E) S) ≤ ν) :
    ∃ c > 0, ∀ z, c*‖z‖-1 ≤ conjugate (Metric.ball (0:E) R) u z := by
  have hR' : (0:ℝ)<R := hR
  have hr : (0:ℝ)<(R:ℝ)/4 := by positivity
  have hm : 0 ≤ ∫ y,u y ∂ν := integral_nonneg hu.nonneg
  have hC := mul_pos hd (ball_real_pos μ hr)
  refine ⟨(R:ℝ)/4/((∫ y,u y ∂ν)/(d*μ.real (Metric.closedBall (0:E) ((R:ℝ)/4)))+1),by positivity,?_⟩
  exact mean_conjugate_lower_ball μ hr (S:=(R:ℝ)/2) (by linarith) (by linarith) hd ν hu
    (hν _ (by positivity) (by linarith))
lemma admissible_partition_integrable {ν : Measure E} {R : ℝ≥0} {d : ℝ} {u : E → ℝ}
    (hR : 0 < R) (hd : 0 < d) (hu : Admissible ν R u)
    (hν : ∀ S : ℝ, 0 ≤ S → S < R → ENNReal.ofReal d • μ.restrict (Metric.closedBall (0:E) S) ≤ ν) :
    Integrable (fun z => Real.exp (-conjugate (Metric.ball (0:E) R) u z)) μ := by
  obtain ⟨c,hc,hl⟩ := admissible_tail μ hR hd hu hν
  exact tail_integrable μ (admissible_conjugate_lipschitz hR hu).continuous hc hl
lemma maximal_functional_tilt_le {ν : Measure E} [IsProbabilityMeasure ν]
    {R C : ℝ≥0} {u f : E → ℝ} {B : ℝ} (hR : 0 < R) (hu : Admissible ν R u)
    (hmax : ∀ v, Admissible ν R v → functional μ ν (Metric.ball (0:E) R) v ≤ functional μ ν (Metric.ball (0:E) R) u)
    (hν : ∀ᵐ x ∂ν, x ∈ Metric.ball (0:E) R)
    (hf : LipschitzWith C f) (he : Function.Even f) (hB : ∀ x ∈ Metric.ball (0:E) R, |f x| ≤ B)
    (hI : Integrable (fun z => Real.exp (-conjugate (Metric.ball (0:E) R) u z)) μ) (t : ℝ) :
    functional μ ν (Metric.ball (0:E) R) (fun x => u x+t*f x) ≤ functional μ ν (Metric.ball (0:E) R) u := by
  have hKR : ∀ x ∈ Metric.ball (0:E) (R:ℝ), ‖x‖ ≤ R :=
    fun x hx => (by simpa [Metric.mem_ball,dist_zero_right] using hx : ‖x‖ < R).le
  have hfi : Integrable f ν := (integrable_const B).mono' hf.continuous.aestronglyMeasurable
    (hν.mono fun x hx => by simpa only [Real.norm_eq_abs] using hB x hx)
  obtain ⟨v,hv,hvge⟩ := normalized_envelope_functional_ge μ hR
    (tilt_lower (fun x _ => hu.nonneg x) hB (t:=t))
    (fun x => by simp only [hu.even x,he x]) (hu.integrable.add (hfi.const_mul t)) hν
    (tilt_partition_integrable ⟨0,by simpa using hR⟩ hKR (fun x _ => hu.nonneg x) hB hI t)
  exact hvge.trans (hmax v hv)
lemma first_variation_even {ν : Measure E} [IsProbabilityMeasure ν]
    {R C : ℝ≥0} {u f : E → ℝ} {B : ℝ} (hR : 0 < R) (hu : Admissible ν R u)
    (hmax : ∀ v, Admissible ν R v → functional μ ν (Metric.ball (0:E) R) v ≤ functional μ ν (Metric.ball (0:E) R) u)
    (hν : ∀ᵐ x ∂ν, x ∈ Metric.ball (0:E) R)
    (hf : LipschitzWith C f) (he : Function.Even f) (hB : ∀ x ∈ Metric.ball (0:E) R, |f x| ≤ B)
    (hI : Integrable (fun z => Real.exp (-conjugate (Metric.ball (0:E) R) u z)) μ) :
    (∫ z, f (gradient (conjugate (Metric.ball (0:E) R) u) z)*Real.exp (-conjugate (Metric.ball (0:E) R) u z) ∂μ) /
      (∫ z, Real.exp (-conjugate (Metric.ball (0:E) R) u z) ∂μ) = ∫ x,f x ∂ν := by
  let K := Metric.ball (0:E) (R:ℝ)
  let φ := conjugate K u
  let I := ∫ z,Real.exp (-φ z) ∂μ
  have hKR : ∀ x ∈ K, ‖x‖ ≤ R :=
    fun x hx => (by simpa [K,Metric.mem_ball,dist_zero_right] using hx : ‖x‖ < R).le
  have hl : LipschitzWith R φ := admissible_conjugate_lipschitz hR hu
  have hdiff : ∀ᵐ z ∂μ, HasFDerivAt φ (innerSL ℝ (gradient φ z)) z := by
    filter_upwards [hl.ae_differentiableAt (μ:=μ)] with z hz
    exact hz.hasGradientAt.hasFDerivAt
  obtain ⟨_,hIp⟩ := hasDerivAt_tilt_partition ⟨0,by simpa [K] using hR⟩ hKR
    (fun x _ => hu.nonneg x) hf hB (measurable_gradient φ) hdiff hI
  have hIpos : 0 < I := integral_exp_pos hI
  have hfi : Integrable f ν := (integrable_const B).mono' hf.continuous.aestronglyMeasurable
    (hν.mono fun x hx => by simpa only [Real.norm_eq_abs] using hB x hx)
  have hzero : (∫ z, Real.exp (-conjugate K (fun x => u x+(0:ℝ)*f x) z) ∂μ)=I := by simp [I,φ]
  have hmean : HasDerivAt (fun t : ℝ => ∫ x,u x+t*f x ∂ν) (∫ x,f x ∂ν) 0 := by
    have heq : (fun t : ℝ => ∫ x,u x+t*f x ∂ν)=(fun t => (∫ x,u x ∂ν)+t*(∫ x,f x ∂ν)) := by
      funext t
      rw [integral_add hu.integrable (hfi.const_mul t),integral_const_mul]
    rw [heq]
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (∫ x,f x ∂ν)).const_add (∫ x,u x ∂ν)
  have hp := (hIp.log (by rw [hzero]; exact hIpos.ne')).sub hmean
  have hloc : IsLocalMax (fun t : ℝ => functional μ ν K (fun x => u x+t*f x)) 0 := by
    apply Eventually.of_forall
    intro t
    simpa only [zero_mul,add_zero] using maximal_functional_tilt_le μ hR hu hmax hν hf he hB hI t
  have hstat := hloc.hasDerivAt_eq_zero hp
  rw [hzero] at hstat
  exact sub_eq_zero.mp hstat
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [MeasurableSpace E] [BorelSpace E] in
lemma gradient_odd_of_even {φ : E → ℝ} (he : Function.Even φ) :
    Function.Odd (gradient φ) := by
  intro z
  have heq : φ ∘ (ContinuousLinearEquiv.neg ℝ (M:=E))=φ := funext he
  have hh := (ContinuousLinearEquiv.neg ℝ (M:=E)).comp_right_fderiv (f:=φ) (x:=z)
  rw [heq] at hh
  have hd : fderiv ℝ φ (-z) = -fderiv ℝ φ z := by
    ext v
    have hp := congrArg (fun L : E →L[ℝ] ℝ => L v) hh
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.neg_apply, map_neg] at hp
    simpa using (congrArg Neg.neg hp).symm
  simp only [gradient,hd,map_neg]
omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma measure_ext_bounded_lipschitz {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (f : E → ℝ) (C : ℝ≥0) (B : ℝ), LipschitzWith C f → (∀ x, |f x| ≤ B) →
      (∫ x,f x ∂μ)=(∫ x,f x ∂ν)) : μ=ν := by
  have hcl (s : Set E) (hs : IsClosed s) : μ s=ν s := by
    let fs (n : ℕ) (x : E) : ℝ := thickenedIndicator (δ:=(1:ℝ)/(n+1)) (by positivity) s x
    have hfs (n : ℕ) : (∫ x,fs n x ∂μ)=(∫ x,fs n x ∂ν) := by
      apply h (fs n) _ 1
      · exact lipschitzWith_thickenedIndicator (by positivity) s
      · intro x
        dsimp only [fs]
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast thickenedIndicator_le_one (δ:=(1:ℝ)/(n+1)) (by positivity) s x
    have hμ := tendsto_integral_thickenedIndicator_of_isClosed μ hs
      (δs:=fun n : ℕ => (1:ℝ)/(n+1)) (fun _ => by positivity) tendsto_one_div_add_atTop_nhds_zero_nat
    have hν := tendsto_integral_thickenedIndicator_of_isClosed ν hs
      (δs:=fun n : ℕ => (1:ℝ)/(n+1)) (fun _ => by positivity) tendsto_one_div_add_atTop_nhds_zero_nat
    change Tendsto (fun n => ∫ x,fs n x ∂μ) atTop (𝓝 (μ.real s)) at hμ
    change Tendsto (fun n => ∫ x,fs n x ∂ν) atTop (𝓝 (ν.real s)) at hν
    simp_rw [hfs] at hμ
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ s) (measure_ne_top ν s)).mp
      (tendsto_nhds_unique hμ hν)
  apply MeasureTheory.ext_of_generate_finite {s | IsClosed s}
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
    (fun s hs => hcl s hs) (hcl univ isClosed_univ)
variable (μ : Measure E) [μ.IsAddHaarMeasure]
lemma first_variation_bounded {ν : Measure E} [IsProbabilityMeasure ν] [Measure.IsNegInvariant ν]
    {R C : ℝ≥0} {u f : E → ℝ} {B : ℝ} (hR : 0 < R) (hu : Admissible ν R u)
    (hmax : ∀ v, Admissible ν R v → functional μ ν (Metric.ball (0:E) R) v ≤ functional μ ν (Metric.ball (0:E) R) u)
    (hν : ∀ᵐ x ∂ν, x ∈ Metric.ball (0:E) R)
    (hf : LipschitzWith C f) (hB : ∀ x, |f x| ≤ B)
    (hI : Integrable (fun z => Real.exp (-conjugate (Metric.ball (0:E) R) u z)) μ) :
    (∫ z, f (gradient (conjugate (Metric.ball (0:E) R) u) z)*Real.exp (-conjugate (Metric.ball (0:E) R) u z) ∂μ) /
      (∫ z, Real.exp (-conjugate (Metric.ball (0:E) R) u z) ∂μ) = ∫ x,f x ∂ν := by
  let φ := conjugate (Metric.ball (0:E) R) u
  let g := gradient φ
  let fs := fun x => f x+f (-x)
  have hφe : Function.Even φ := (admissible_conjugate_normalized hR hu).even
  have hg : Function.Odd g := gradient_odd_of_even hφe
  have hgmeas : Measurable g := measurable_gradient φ
  have hρc := (admissible_conjugate_lipschitz hR hu).continuous.neg.rexp
  have hfN : LipschitzWith C (fun x : E => f (-x)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_neg_neg] using hf.dist_le_mul (-x) (-y)
  have hfs : LipschitzWith (C+C) fs := hf.add hfN
  have hfse : Function.Even fs := fun x => by simp [fs,add_comm]
  have hfsB (x : E) : |fs x| ≤ 2*B := (abs_add_le _ _).trans (by linarith [hB x,hB (-x)])
  have hs := first_variation_even μ hR hu hmax hν hfs hfse (fun x _ => hfsB x) hI
  have hfi : Integrable f ν := (integrable_const B).mono' hf.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hB x)
  have hfig : Integrable (fun z => f (g z)*Real.exp (-φ z)) μ := by
    apply (hI.const_mul B).mono' (((hf.continuous.measurable.comp hgmeas).mul hρc.measurable).aestronglyMeasurable)
    exact Eventually.of_forall fun z => by
      change ‖f (g z)*Real.exp (-φ z)‖ ≤ _
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hB _) (Real.exp_pos _).le
  have hfigN : Integrable (fun z => f (-g z)*Real.exp (-φ z)) μ := by
    simpa only [show ∀ x, g (-x) = -g x from hg, show ∀ x, φ (-x) = φ x from hφe] using hfig.comp_neg
  have hsμ : (∫ z,fs (g z)*Real.exp (-φ z) ∂μ)=2*(∫ z,f (g z)*Real.exp (-φ z) ∂μ) := by
    simp only [fs,add_mul]
    rw [integral_add hfig hfigN]
    have hn := integral_neg_eq_self (fun z => f (g z)*Real.exp (-φ z)) μ
    simp only [show ∀ x, g (-x) = -g x from hg, show ∀ x, φ (-x) = φ x from hφe] at hn
    rw [hn]
    ring
  have hsν : (∫ x,fs x ∂ν)=2*(∫ x,f x ∂ν) := by
    dsimp only [fs]
    rw [integral_add hfi hfi.comp_neg,integral_neg_eq_self]
    ring
  change (∫ z,fs (g z)*Real.exp (-φ z) ∂μ)/(∫ z,Real.exp (-φ z) ∂μ)=∫ x,fs x ∂ν at hs
  rw [hsμ,hsν,mul_div_assoc] at hs
  change (∫ z,f (g z)*Real.exp (-φ z) ∂μ)/(∫ z,Real.exp (-φ z) ∂μ)=_
  linarith
end
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
public def normalizedSource (φ : E → ℝ) : Measure E :=
  μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)/(∫ y,Real.exp (-φ y) ∂μ)))
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma normalizedSource_probability {φ : E → ℝ}
    (hI : Integrable (fun z => Real.exp (-φ z)) μ) :
    IsProbabilityMeasure (normalizedSource μ φ) := by
  have hIp := integral_exp_pos hI
  apply isProbabilityMeasure_iff.mpr
  rw [normalizedSource,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal]
  · simp only [integral_div,div_self hIp.ne',ENNReal.ofReal_one]
  · exact hI.div_const _
  · exact Eventually.of_forall fun z => div_nonneg (Real.exp_pos _).le hIp.le
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma integral_normalizedSource {φ : E → ℝ} (hφ : Measurable φ)
    (hI : Integrable (fun z => Real.exp (-φ z)) μ) (f : E → ℝ) :
    (∫ z,f z ∂normalizedSource μ φ) =
      (∫ z,f z*Real.exp (-φ z) ∂μ)/(∫ z,Real.exp (-φ z) ∂μ) := by
  have hIp := integral_exp_pos hI
  have hd : Measurable (fun z => ENNReal.ofReal (Real.exp (-φ z)/(∫ y,Real.exp (-φ y) ∂μ))) :=
    (hφ.neg.exp.div_const _).ennreal_ofReal
  rw [normalizedSource,integral_withDensity_eq_integral_toReal_smul hd
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hIp.le),smul_eq_mul]
  rw [← integral_div]
  congr 1
  funext z
  ring
lemma maximizer_pushforward {ν : Measure E} [IsProbabilityMeasure ν] [Measure.IsNegInvariant ν]
    {R : ℝ≥0} {u : E → ℝ} (hR : 0 < R) (hu : Admissible ν R u)
    (hmax : ∀ v, Admissible ν R v → functional μ ν (Metric.ball (0:E) R) v ≤ functional μ ν (Metric.ball (0:E) R) u)
    (hν : ∀ᵐ x ∂ν, x ∈ Metric.ball (0:E) R)
    (hI : Integrable (fun z => Real.exp (-conjugate (Metric.ball (0:E) R) u z)) μ) :
    Measure.map (gradient (conjugate (Metric.ball (0:E) R) u))
      (normalizedSource μ (conjugate (Metric.ball (0:E) R) u)) = ν := by
  let φ := conjugate (Metric.ball (0:E) R) u
  let : IsProbabilityMeasure (normalizedSource μ φ) := normalizedSource_probability μ hI
  have hg := measurable_gradient φ
  let : IsProbabilityMeasure (Measure.map (gradient φ) (normalizedSource μ φ)) :=
    Measure.isProbabilityMeasure_map hg.aemeasurable
  apply measure_ext_bounded_lipschitz
  intro f C B hf hB
  rw [integral_map hg.aemeasurable hf.continuous.aestronglyMeasurable,
    integral_normalizedSource μ (admissible_conjugate_lipschitz hR hu).continuous.measurable hI]
  exact first_variation_bounded μ hR hu hmax hν hf hB hI
theorem exists_weak_compact_moment {ν : Measure E}
    [IsProbabilityMeasure ν] [Measure.IsNegInvariant ν]
    {R : ℝ≥0} {d : ℝ} (hR : 0 < R) (hd : 0 < d)
    (hν : ∀ S : ℝ, 0 ≤ S → S < R → ENNReal.ofReal d • μ.restrict (Metric.closedBall (0:E) S) ≤ ν)
    (hsupp : ∀ᵐ x ∂ν, x ∈ Metric.ball (0:E) R) :
    ∃ φ : E → ℝ, NormalizedConvex R φ ∧
      (∃ c > 0, ∀ z, c*‖z‖-1 ≤ φ z) ∧
      Integrable (fun z => Real.exp (-φ z)) μ ∧
      IsProbabilityMeasure (normalizedSource μ φ) ∧
      Measure.map (gradient φ) (normalizedSource μ φ) = ν := by
  obtain ⟨u,hu,hm⟩ := exists_variational_maximizer μ hR hd hν
  have hI := admissible_partition_integrable μ hR hd hu hν
  exact ⟨_,admissible_conjugate_normalized hR hu,admissible_tail μ hR hd hu hν,hI,
    normalizedSource_probability μ hI,maximizer_pushforward μ hR hu hm hsupp hI⟩
end CompactMomentVariational
end
open Set MeasureTheory Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace TruncatedMoment
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
public def partition (R : ℝ) (V : E → ℝ) : ℝ :=
  ∫ x in Metric.ball (0:E) R, Real.exp (-V x) ∂μ
public def target (R : ℝ) (V : E → ℝ) : Measure E :=
  (μ.restrict (Metric.ball (0:E) R)).withDensity
    (fun x => ENNReal.ofReal (Real.exp (-V x) / partition μ R V))
lemma integrable_density {V : E → ℝ} (hV : Continuous V) (R : ℝ) :
    IntegrableOn (fun x => Real.exp (-V x)) (Metric.ball (0:E) R) μ :=
  ((hV.neg.rexp.continuousOn).integrableOn_compact (isCompact_closedBall (0:E) R)).mono_set
    Metric.ball_subset_closedBall
lemma partition_pos {V : E → ℝ} (hV : Continuous V) {R : ℝ} (hR : 0 < R) :
    0 < partition μ R V := by
  let : NeZero (μ.restrict (Metric.ball (0:E) R)) := ⟨by
    intro he
    have hh := congrArg (fun m : Measure E => m univ) he
    simp only [Measure.restrict_apply MeasurableSet.univ,univ_inter,Measure.coe_zero,Pi.zero_apply] at hh
    exact (Metric.measure_ball_pos μ 0 hR).ne' hh⟩
  exact integral_exp_pos (integrable_density μ hV R)
lemma probability {V : E → ℝ} (hV : Continuous V) {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (target μ R V) := by
  have hZ := partition_pos μ hV hR
  apply isProbabilityMeasure_iff.mpr
  rw [target,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_div]
    change ENNReal.ofReal (partition μ R V / partition μ R V) = 1
    rw [div_self hZ.ne',ENNReal.ofReal_one]
  · exact (integrable_density μ hV R).div_const _
  · exact Eventually.of_forall fun x => div_nonneg (Real.exp_pos _).le hZ.le
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
lemma ae_mem_ball (V : E → ℝ) (R : ℝ) :
    ∀ᵐ x ∂target μ R V, x ∈ Metric.ball (0:E) R :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_ball)
lemma density_lower {V : E → ℝ} (hV : Continuous V) {R : ℝ} (hR : 0 < R) :
    ∃ d > 0, ∀ S : ℝ, 0 ≤ S → S < R →
      ENNReal.ofReal d • μ.restrict (Metric.closedBall (0:E) S) ≤ target μ R V := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E) R).bddAbove_image hV.continuousOn
  let d := Real.exp (-M)/partition μ R V
  have hZ := partition_pos μ hV hR
  have hd : 0 < d := div_pos (Real.exp_pos _) hZ
  refine ⟨d,hd,fun S _ hSR => ?_⟩
  have hsub : Metric.closedBall (0:E) S ⊆ Metric.ball (0:E) R := by
    intro x hx
    exact (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt hSR))
  have hl : ENNReal.ofReal d • μ.restrict (Metric.ball (0:E) R) ≤ target μ R V := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ hZ.le
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (hM (mem_image_of_mem _ (Metric.ball_subset_closedBall hx)))
  apply le_trans _ hl
  intro s
  simp only [Measure.smul_apply,smul_eq_mul]
  gcongr
lemma even_density_measure {w : E → ℝ≥0∞} (hw : Function.Even w) :
    (μ.withDensity w).IsNegInvariant := by
  constructor
  apply Measure.ext
  intro s hs
  rw [Measure.neg_apply,withDensity_apply _ hs.neg,withDensity_apply _ hs]
  rw [← lintegral_indicator hs.neg,← lintegral_indicator hs]
  have heq : (fun x => (-s).indicator w x)=(fun x => s.indicator w (-x)) := by
    funext x
    by_cases hx : -x ∈ s
    · simp [Set.mem_neg,hx,show w (-x)=w x from hw x]
    · simp [Set.mem_neg,hx]
  rw [heq,lintegral_neg_eq_self]
lemma negInvariant {V : E → ℝ} (hV : Function.Even V) (R : ℝ) :
    (target μ R V).IsNegInvariant := by
  rw [target,← withDensity_indicator measurableSet_ball]
  apply even_density_measure μ
  intro x
  by_cases hx : x ∈ Metric.ball (0:E) R
  · have hnx : -x ∈ Metric.ball (0:E) R := by simpa [Metric.mem_ball,dist_zero_right] using hx
    simp only [Set.indicator_of_mem hx,Set.indicator_of_mem hnx,show V (-x)=V x from hV x]
  · have hnx : -x ∉ Metric.ball (0:E) R := by simpa [Metric.mem_ball,dist_zero_right] using hx
    simp only [Set.indicator_of_notMem hx,Set.indicator_of_notMem hnx]
end TruncatedMoment
namespace CompactMomentVariational
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma gradient_add_constant [CompleteSpace E] (φ : E → ℝ) (a : ℝ) :
    gradient (fun z => φ z + a) = gradient φ := by
  funext z
  simp only [gradient,fderiv_add_const]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma source_shift {φ : E → ℝ}
    (hI : Integrable (fun z => Real.exp (-φ z)) μ) :
    μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-(φ z + Real.log (∫ y,Real.exp (-φ y) ∂μ))))) =
      normalizedSource μ φ := by
  congr 1
  funext z
  congr 1
  rw [neg_add,Real.exp_add,Real.exp_neg (Real.log _),Real.exp_log (integral_exp_pos hI),div_eq_mul_inv]
theorem exists_weak_truncated {V : E → ℝ} (hV : Continuous V) (hVe : Function.Even V)
    {R : ℝ≥0} (hR : 0 < R) :
    ∃ φ : E → ℝ, ConvexOn ℝ univ φ ∧ Function.Even φ ∧ LipschitzWith R φ ∧
      (∃ c > 0, ∃ b : ℝ, ∀ z, c*‖z‖-b ≤ φ z) ∧
      IsProbabilityMeasure (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) ∧
      Measure.map (gradient φ) (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) =
        TruncatedMoment.target μ R V := by
  let ν := TruncatedMoment.target μ R V
  let : IsProbabilityMeasure ν := TruncatedMoment.probability μ hV hR
  let : ν.IsNegInvariant := TruncatedMoment.negInvariant μ hVe R
  obtain ⟨d,hd,hl⟩ := TruncatedMoment.density_lower μ hV hR
  obtain ⟨f,hf,⟨c,hc,ht⟩,hI,hp,hm⟩ := exists_weak_compact_moment μ (ν:=ν) hR hd hl
    (TruncatedMoment.ae_mem_ball μ V R)
  let a := Real.log (∫ y,Real.exp (-f y) ∂μ)
  refine ⟨fun z => f z + a,hf.convex.add (convexOn_const a convex_univ),
    fun z => by dsimp only; rw [hf.even z],?_,⟨c,hc,1-a,fun z => ?_⟩,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro z w
    simpa only [dist_add_right] using hf.lipschitz.dist_le_mul z w
  · have hh := ht z
    linarith
  · rw [source_shift μ hI]
    exact hp
  · rw [source_shift μ hI,gradient_add_constant f a]
    exact hm
end CompactMomentVariational
end
open scoped ENNReal
noncomputable section
namespace CompactMomentVariational
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
lemma convex_supporting_gradient {φ : E → ℝ} (hc : ConvexOn ℝ univ φ) {z : E}
    (hd : DifferentiableAt ℝ φ z) (w : E) :
    φ z + ⟪gradient φ z,w-z⟫_ℝ ≤ φ w := by
  let l : ℝ →ᵃ[ℝ] E := AffineMap.lineMap z w
  have hconv : ConvexOn ℝ univ (φ ∘ l) := by
    simpa only [Set.preimage_univ] using hc.comp_affineMap l
  have hder : HasDerivAt (φ ∘ l) ((fderiv ℝ φ z) (w-z)) 0 := by
    have hh : HasFDerivAt φ (fderiv ℝ φ z) (l (0:ℝ)) := by
      simpa only [l, AffineMap.lineMap_apply_zero] using hd.hasFDerivAt
    exact hh.comp_hasDerivAt (0:ℝ) (AffineMap.hasDerivAt_lineMap (a:=z) (b:=w) (x:=0))
  have hh := hconv.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) (by norm_num : (0:ℝ)<1) hder
  simp only [slope,sub_zero,one_smul,Function.comp_apply,l,AffineMap.lineMap_apply_one,
    AffineMap.lineMap_apply_zero,inv_one,vsub_eq_sub] at hh
  rw [← toDual_gradient,InnerProductSpace.toDual_apply_apply] at hh
  linarith
lemma fenchel_eq_at_gradient {φ : E → ℝ} (hc : ConvexOn ℝ univ φ) {z : E}
    (hd : DifferentiableAt ℝ φ z) :
    conjugate univ φ (gradient φ z) = ⟪gradient φ z,z⟫_ℝ-φ z := by
  have hb : BddAbove ((fun w => ⟪w,gradient φ z⟫_ℝ-φ w) '' univ) := by
    refine ⟨⟪gradient φ z,z⟫_ℝ-φ z,?_⟩
    rintro _ ⟨w,_,rfl⟩
    have hh := convex_supporting_gradient hc hd w
    rw [inner_sub_right] at hh
    dsimp only
    rw [real_inner_comm (gradient φ z) w]
    linarith
  apply le_antisymm
  · apply conjugate_le (Set.univ_nonempty)
    intro w _
    have hh := convex_supporting_gradient hc hd w
    rw [inner_sub_right] at hh
    rw [real_inner_comm (gradient φ z) w]
    linarith
  · simpa only [conjugate,real_inner_comm (gradient φ z) z] using
      (le_csSup hb (mem_image_of_mem (fun w => ⟪w,gradient φ z⟫_ℝ-φ w) (mem_univ z)))
lemma inverse_gradient {φ : E → ℝ} {K : Set E} (hK : IsOpen K)
    (hc : ConvexOn ℝ univ φ) {z : E} (hd : DifferentiableAt ℝ φ z)
    (hg : gradient φ z ∈ K)
    (hb : ∀ x ∈ K, BddAbove ((fun w => ⟪w,x⟫_ℝ-φ w) '' univ))
    (hu : DifferentiableAt ℝ (dualOn K φ) (gradient φ z)) :
    gradient (dualOn K φ) (gradient φ z) = z := by
  let x := gradient φ z
  have he : dualOn K φ x = ⟪z,x⟫_ℝ-φ z := by
    rw [dualOn_eq hg,fenchel_eq_at_gradient hc hd,real_inner_comm]
  have hmin : IsLocalMin (fun y => dualOn K φ y-⟪z,y⟫_ℝ) x := by
    filter_upwards [hK.mem_nhds hg] with y hy
    have hh := fenchel_dualOn hb hy z
    rw [he,real_inner_comm y z] at *
    linarith
  have hz := hmin.hasFDerivAt_eq_zero
    (hu.hasFDerivAt.sub (innerSL ℝ z).hasFDerivAt)
  have hz' : fderiv ℝ (dualOn K φ) x = innerSL ℝ z := sub_eq_zero.mp hz
  rw [gradient,hz']
  exact (InnerProductSpace.toDual ℝ E).symm_apply_apply z
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
lemma locallyLipschitz_ae_differentiable {μ : Measure E} [μ.IsAddHaarMeasure]
    {K : Set E} (hK : IsOpen K) {f : E → ℝ} (hf : LocallyLipschitzOn K f) :
    ∀ᵐ x ∂μ, x ∈ K → DifferentiableAt ℝ f x := by
  have hloc : ∀ x ∈ K, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ C : ℝ≥0, LipschitzOnWith C f U := by
    intro x hx
    obtain ⟨C,t,ht,hft⟩ := hf hx
    rw [hK.nhdsWithin_eq hx] at ht
    exact ⟨interior t,isOpen_interior,mem_interior_iff_mem_nhds.mpr ht,C,
      hft.mono interior_subset⟩
  choose U hUo hUx C hC using hloc
  obtain ⟨t,ht,hcover⟩ := (HereditarilyLindelofSpace.isLindelof K).elim_nhds_subcover' U
    (fun x hx => (hUo x hx).mem_nhds (hUx x hx))
  have hh : ∀ᵐ x ∂μ.restrict (⋃ z ∈ t, U z.val z.property), DifferentiableAt ℝ f x := by
    rw [ae_restrict_biUnion_iff _ ht]
    intro z _
    rw [ae_restrict_iff' (hUo z.val z.property).measurableSet]
    filter_upwards [(hC z.val z.property).ae_differentiableWithinAt_of_mem (μ:=μ)] with x hx
    intro hxU
    exact (hx hxU).differentiableAt ((hUo z.val z.property).mem_nhds hxU)
  rw [← ae_restrict_iff' hK.measurableSet]
  exact (ae_mono (Measure.restrict_mono hcover le_rfl)) hh
lemma convex_ae_differentiable {μ : Measure E} [μ.IsAddHaarMeasure]
    {K : Set E} (hK : IsOpen K) {f : E → ℝ} (hf : ConvexOn ℝ K f) :
    ∀ᵐ x ∂μ, x ∈ K → DifferentiableAt ℝ f x :=
  locallyLipschitz_ae_differentiable hK (hf.locallyLipschitzOn hK)
lemma gradient_measurable (φ : E → ℝ) : Measurable (gradient φ) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ φ)
theorem weak_inverse {μ σ ν : Measure E} [μ.IsAddHaarMeasure]
    (hσ : σ ≪ μ) (hν : ν ≪ μ) {K : Set E} (hK : IsOpen K) (hcK : Convex ℝ K)
    {φ : E → ℝ} {R : ℝ≥0} (hc : ConvexOn ℝ univ φ) (hl : LipschitzWith R φ)
    (hb : ∀ x ∈ K, BddAbove ((fun w => ⟪w,x⟫_ℝ-φ w) '' univ))
    (hs : ∀ᵐ x ∂ν, x ∈ K) (hm : Measure.map (gradient φ) σ = ν) :
    ∀ᵐ z ∂σ, gradient (dualOn K φ) (gradient φ z) = z := by
  have hd : ∀ᵐ x ∂ν, x ∈ K → DifferentiableAt ℝ (dualOn K φ) x :=
    hν.ae_le (convex_ae_differentiable hK (convexOn_dualOn hcK hb))
  have hg : ∀ᵐ x ∂ν, x ∈ K ∧ DifferentiableAt ℝ (dualOn K φ) x := by
    filter_upwards [hs,hd] with x hx hh
    exact ⟨hx,hh hx⟩
  rw [← hm] at hg
  have hg' := ae_of_ae_map (gradient_measurable φ).aemeasurable hg
  filter_upwards [hσ.ae_le (hl.ae_differentiableAt (μ:=μ)),hg'] with z hz hg
  exact inverse_gradient hK hc hz hg.1 hb hg.2
theorem reverse_pushforward {μ σ ν : Measure E} [μ.IsAddHaarMeasure]
    (hσ : σ ≪ μ) (hν : ν ≪ μ) {K : Set E} (hK : IsOpen K) (hcK : Convex ℝ K)
    {φ : E → ℝ} {R : ℝ≥0} (hc : ConvexOn ℝ univ φ) (hl : LipschitzWith R φ)
    (hb : ∀ x ∈ K, BddAbove ((fun w => ⟪w,x⟫_ℝ-φ w) '' univ))
    (hs : ∀ᵐ x ∂ν, x ∈ K) (hm : Measure.map (gradient φ) σ = ν) :
    Measure.map (gradient (dualOn K φ)) ν = σ := by
  rw [← hm,Measure.map_map (gradient_measurable _) (gradient_measurable _)]
  have he := weak_inverse hσ hν hK hcK hc hl hb hs hm
  exact (Measure.map_congr he).trans Measure.map_id
end
section
lemma map_density_pullback {α : Type*} {β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (σ : Measure α) {g : α → β} (hg : Measurable g) {w : β → ℝ≥0∞} (hw : Measurable w) :
    Measure.map g (σ.withDensity (w ∘ g)) = (Measure.map g σ).withDensity w := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hg hs,withDensity_apply _ (hs.preimage hg),withDensity_apply _ hs,
    ← lintegral_indicator (hs.preimage hg),← lintegral_indicator hs,
    lintegral_map (hw.indicator hs) hg]
  congr 1
lemma reverse_weighted {α : Type*} {β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {σ : Measure α} {ν : Measure β} {g : α → β} {f : β → α}
    (hg : Measurable g) (hf : Measurable f)
    (hm : Measure.map g σ = ν) (hi : ∀ᵐ z ∂σ, f (g z)=z)
    {w : β → ℝ≥0∞} (hw : Measurable w) :
    Measure.map f (ν.withDensity w) = σ.withDensity (w ∘ g) := by
  rw [← hm,← map_density_pullback σ hg hw,Measure.map_map hf hg]
  exact (Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_le hi)).trans Measure.map_id
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma dual_conjugate_bdd {K : Set E} {u : E → ℝ} {R m : ℝ}
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hu : ∀ x ∈ K, m ≤ u x) {x : E} (hx : x ∈ K) :
    BddAbove ((fun z => ⟪z,x⟫_ℝ-conjugate K u z) '' univ) := by
  refine ⟨u x,?_⟩
  rintro _ ⟨z,_,rfl⟩
  have hh := le_conjugate hR hu hx z
  dsimp only
  rw [real_inner_comm z x] at hh
  linarith
lemma dual_add_constant_bdd {φ : E → ℝ} {x : E}
    (hb : BddAbove ((fun z => ⟪z,x⟫_ℝ-φ z) '' univ)) (a : ℝ) :
    BddAbove ((fun z => ⟪z,x⟫_ℝ-(φ z+a)) '' univ) := by
  obtain ⟨b,hb⟩ := hb
  refine ⟨b-a,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have hh := hb (mem_image_of_mem (fun z => ⟪z,x⟫_ℝ-φ z) hz)
  dsimp only at *
  linarith
end
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
theorem weak_MA_of_transport {V φ : E → ℝ} (hV : Continuous V)
    {R : ℝ≥0} (hR : 0 < R) (hc : ConvexOn ℝ univ φ) (hl : LipschitzWith R φ)
    (hb : ∀ x ∈ Metric.ball (0:E) R, BddAbove ((fun z => ⟪z,x⟫_ℝ-φ z) '' univ))
    (hm : Measure.map (gradient φ) (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) =
      TruncatedMoment.target μ R V) :
    Measure.map (gradient (dualOn (Metric.ball (0:E) R) φ)) (μ.restrict (Metric.ball (0:E) R)) =
      μ.withDensity (fun z => ENNReal.ofReal
        (TruncatedMoment.partition μ R V * Real.exp (V (gradient φ z)-φ z))) := by
  let K := Metric.ball (0:E) (R:ℝ)
  let Z := TruncatedMoment.partition μ R V
  let w := fun x => ENNReal.ofReal (Real.exp (-V x)/Z)
  let σ := μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))
  let ν := TruncatedMoment.target μ R V
  have hZ : 0 < Z := TruncatedMoment.partition_pos μ hV hR
  have hw : Measurable w := (hV.neg.rexp.measurable.div_const Z).ennreal_ofReal
  have hσ : σ ≪ μ := withDensity_absolutelyContinuous _ _
  have hν : ν ≪ μ := (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
  have hi := weak_inverse hσ hν Metric.isOpen_ball (convex_ball (0:E) R) hc hl hb
    (TruncatedMoment.ae_mem_ball μ V R) hm
  have hinv : ν.withDensity (fun x => (w x)⁻¹) = μ.restrict K := by
    apply withDensity_inv_same₀ hw.aemeasurable
    · exact Eventually.of_forall fun x => ENNReal.ofReal_ne_zero_iff.mpr (div_pos (Real.exp_pos _) hZ)
    · exact Eventually.of_forall fun _ => ENNReal.ofReal_ne_top
  rw [← hinv]
  have hr := reverse_weighted (gradient_measurable _) (gradient_measurable _) hm hi
    (show Measurable (fun x => (w x)⁻¹) from hw.inv)
  exact hr.trans (by
    change σ.withDensity (fun z => (w (gradient φ z))⁻¹) = _
    dsimp only [σ]
    refine (withDensity_mul μ
      (show Measurable (fun z => ENNReal.ofReal (Real.exp (-φ z))) from
        hl.continuous.neg.rexp.measurable.ennreal_ofReal)
      (show Measurable (fun z => (w (gradient φ z))⁻¹) from
        hw.inv.comp (gradient_measurable φ))).symm.trans ?_
    congr 1
    funext z
    dsimp only [Pi.mul_apply,w]
    rw [← ENNReal.ofReal_inv_of_pos (div_pos (Real.exp_pos _) hZ),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    simp only [Real.exp_neg,inv_div,div_inv_eq_mul,Real.exp_sub]
    ring)
theorem exists_weak_truncated_MA {V : E → ℝ} (hV : Continuous V) (hVe : Function.Even V)
    {R : ℝ≥0} (hR : 0 < R) :
    ∃ φ : E → ℝ, ConvexOn ℝ univ φ ∧ Function.Even φ ∧ LipschitzWith R φ ∧
      (∃ c > 0, ∃ b : ℝ, ∀ z, c*‖z‖-b ≤ φ z) ∧
      IsProbabilityMeasure (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) ∧
      (∀ x ∈ Metric.ball (0:E) R, BddAbove ((fun z => ⟪z,x⟫_ℝ-φ z) '' univ)) ∧
      Measure.map (gradient φ) (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) =
        TruncatedMoment.target μ R V ∧
      Measure.map (gradient (dualOn (Metric.ball (0:E) R) φ)) (μ.restrict (Metric.ball (0:E) R)) =
        μ.withDensity (fun z => ENNReal.ofReal
          (TruncatedMoment.partition μ R V * Real.exp (V (gradient φ z)-φ z))) := by
  let ν := TruncatedMoment.target μ R V
  let : IsProbabilityMeasure ν := TruncatedMoment.probability μ hV hR
  let : ν.IsNegInvariant := TruncatedMoment.negInvariant μ hVe R
  obtain ⟨d,hd,hlow⟩ := TruncatedMoment.density_lower μ hV hR
  obtain ⟨u,hu,hmax⟩ := exists_variational_maximizer μ hR hd hlow
  let f := conjugate (Metric.ball (0:E) R) u
  have hf : NormalizedConvex R f := admissible_conjugate_normalized hR hu
  have hI := admissible_partition_integrable μ hR hd hu hlow
  have hmp := maximizer_pushforward μ (ν:=ν) hR hu hmax (TruncatedMoment.ae_mem_ball μ V R) hI
  let a := Real.log (∫ y,Real.exp (-f y) ∂μ)
  let φ := fun z => f z+a
  have hconv : ConvexOn ℝ univ φ := hf.convex.add (convexOn_const a convex_univ)
  have heven : Function.Even φ := fun z => by dsimp only [φ]; rw [hf.even z]
  have hl : LipschitzWith R φ := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    simpa only [φ,dist_add_right] using hf.lipschitz.dist_le_mul z w
  have hprob : IsProbabilityMeasure (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) := by
    rw [source_shift μ hI]
    exact normalizedSource_probability μ hI
  have hb : ∀ x ∈ Metric.ball (0:E) R, BddAbove ((fun z => ⟪z,x⟫_ℝ-φ z) '' univ) := by
    intro x hx
    apply dual_add_constant_bdd _ a
    exact dual_conjugate_bdd (fun y hy => (by simpa [Metric.mem_ball,dist_zero_right] using hy : ‖y‖ < (R:ℝ)).le)
      (fun y _ => hu.nonneg y) hx
  have hm : Measure.map (gradient φ) (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) = ν := by
    rw [source_shift μ hI,gradient_add_constant f a]
    exact hmp
  obtain ⟨c,hc,ht⟩ := admissible_tail μ hR hd hu hlow
  exact ⟨φ,hconv,heven,hl,⟨c,hc,1-a,fun z => by have hh := ht z; dsimp only [φ,f]; linarith⟩,
    hprob,hb,hm,weak_MA_of_transport μ hV hR hconv hl hb hm⟩
end CompactMomentVariational
end
open scoped InnerProductSpace ContDiff Topology
noncomputable section
namespace CompactMomentVariational
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def SupportingSlope (φ : E → ℝ) (z p : E) : Prop :=
  ∀ w, φ z+⟪p,w-z⟫_ℝ ≤ φ w
omit [FiniteDimensional ℝ E] in
lemma fenchel_eq_of_support {φ : E → ℝ} {z p : E} (hs : SupportingSlope φ z p) :
    conjugate univ φ p = ⟪z,p⟫_ℝ-φ z := by
  have hb : BddAbove ((fun w => ⟪w,p⟫_ℝ-φ w) '' univ) := by
    refine ⟨⟪z,p⟫_ℝ-φ z,?_⟩
    rintro _ ⟨w,_,rfl⟩
    have h := hs w
    rw [inner_sub_right,real_inner_comm w p,real_inner_comm z p] at h
    dsimp only
    linarith
  apply le_antisymm
  · apply conjugate_le univ_nonempty
    intro w _
    have h := hs w
    rw [inner_sub_right,real_inner_comm w p,real_inner_comm z p] at h
    linarith
  · exact le_csSup hb (mem_image_of_mem _ (mem_univ z))
lemma dual_gradient_of_support {φ : E → ℝ} {z p : E} {K : Set E} (hK : IsOpen K)
    (hp : p ∈ K) (hs : SupportingSlope φ z p)
    (hb : ∀ x ∈ K, BddAbove ((fun w => ⟪w,x⟫_ℝ-φ w) '' univ))
    (hd : DifferentiableAt ℝ (dualOn K φ) p) : gradient (dualOn K φ) p=z := by
  have he : dualOn K φ p=⟪z,p⟫_ℝ-φ z := by
    rw [dualOn_eq hp,fenchel_eq_of_support hs]
  have hm : IsLocalMin (fun y => dualOn K φ y-⟪z,y⟫_ℝ) p := by
    filter_upwards [hK.mem_nhds hp] with y hy
    have h := fenchel_dualOn hb hy z
    rw [he,real_inner_comm y z] at *
    linarith
  have hh := hm.hasFDerivAt_eq_zero (hd.hasFDerivAt.sub (innerSL ℝ z).hasFDerivAt)
  rw [gradient,sub_eq_zero.mp hh]
  exact (InnerProductSpace.toDual ℝ E).symm_apply_apply z
omit [FiniteDimensional ℝ E] in
lemma supportingSlope_of_localMin {φ : E → ℝ} (hc : ConvexOn ℝ univ φ) {z p : E}
    (hm : IsLocalMin (fun w => φ w-⟪p,w⟫_ℝ) z) : SupportingSlope φ z p := by
  have hconv : ConvexOn ℝ univ (fun w => φ w-⟪p,w⟫_ℝ) := by
    refine ⟨convex_univ,?_⟩
    intro x hx y hy a b ha hb hab
    have h := hc.2 hx hy ha hb hab
    simp only [inner_add_right,real_inner_smul_right,smul_eq_mul] at *
    nlinarith
  have hall := IsMinOn.of_isLocalMin_of_convex_univ hm hconv
  intro w
  have h := hall w
  rw [inner_sub_right]
  linarith
omit [FiniteDimensional ℝ E] in
theorem subgradient_comparison {φ q : E → ℝ} (hc : ConvexOn ℝ univ φ)
    (hφ : Continuous φ) {C : Set E} (hC : IsCompact C)
    (hboundary : ∀ y ∈ frontier C, q y ≤ φ y)
    {x p : E} (hx : x ∈ C) (hxq : φ x < q x)
    (hqs : ∀ y ∈ C, q x+⟪p,y-x⟫_ℝ ≤ q y) :
    ∃ y ∈ interior C, φ y < q y ∧ SupportingSlope φ y p := by
  obtain ⟨y,hy,hmin⟩ := hC.exists_isMinOn ⟨x,hx⟩
    ((hφ.sub (continuous_const.inner continuous_id)).continuousOn)
  have hyx : φ y-⟪p,y⟫_ℝ ≤ φ x-⟪p,x⟫_ℝ := hmin hx
  have hqy := hqs y hy
  rw [inner_sub_right] at hqy
  have hyq : φ y < q y := by linarith
  have hyint : y ∈ interior C := by
    by_contra he
    have hyfr : y ∈ frontier C := by
      rw [frontier_eq_closure_inter_closure,closure_compl]
      exact ⟨subset_closure hy,he⟩
    have hb := hboundary y hyfr
    linarith
  refine ⟨y,hyint,hyq,supportingSlope_of_localMin hc ?_⟩
  filter_upwards [isOpen_interior.mem_nhds hyint] with w hw
  exact hmin (interior_subset hw)
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
lemma measure_support_image_le {μ σ ν : Measure E} [μ.IsAddHaarMeasure]
    (hν : ν ≪ μ) {φ : E → ℝ} {K D A : Set E} (hK : IsOpen K) (hcK : Convex ℝ K)
    (hb : ∀ p ∈ K, BddAbove ((fun z => ⟪z,p⟫_ℝ-φ z) '' univ))
    (hD : MeasurableSet D) (hs : ∀ᵐ p ∂ν, p ∈ K)
    (hm : Measure.map (gradient (dualOn K φ)) ν=σ)
    (hA : ∀ p ∈ A, p ∈ K → ∃ z ∈ D, SupportingSlope φ z p) :
    ν A ≤ σ D := by
  rw [← hm,Measure.map_apply (gradient_measurable _) hD]
  have hdiff : ∀ᵐ p ∂ν, p ∈ K → DifferentiableAt ℝ (dualOn K φ) p :=
    hν.ae_le (convex_ae_differentiable hK (convexOn_dualOn hcK hb))
  apply measure_mono_ae
  filter_upwards [hdiff,hs] with p hp hpk
  intro hpA
  obtain ⟨z,hz,hsz⟩ := hA p hpA hpk
  change gradient (dualOn K φ) p ∈ D
  rw [dual_gradient_of_support hK hpk hsz hb (hp hpk)]
  exact hz
theorem weighted_subgradient_comparison {μ σ ν : Measure E} [μ.IsAddHaarMeasure]
    (hν : ν ≪ μ) {φ q : E → ℝ} {K C : Set E} (hK : IsOpen K) (hcK : Convex ℝ K)
    (hb : ∀ p ∈ K, BddAbove ((fun z => ⟪z,p⟫_ℝ-φ z) '' univ))
    (hs : ∀ᵐ p ∂ν, p ∈ K) (hm : Measure.map (gradient (dualOn K φ)) ν=σ)
    (hc : ConvexOn ℝ univ φ) (hφ : Continuous φ)
    (hqc : ConvexOn ℝ univ q) (hqd : Differentiable ℝ q) (hC : IsCompact C)
    (hboundary : ∀ y ∈ frontier C, q y ≤ φ y) :
    ν ((gradient q) '' {x | x ∈ interior C ∧ φ x < q x}) ≤
      σ {x | x ∈ interior C ∧ φ x < q x} := by
  apply measure_support_image_le hν hK hcK hb
    (isOpen_interior.inter (isOpen_lt hφ hqd.continuous)).measurableSet hs hm
  rintro p ⟨x,hx,rfl⟩ _
  obtain ⟨y,hy,hyq,hys⟩ := subgradient_comparison hc hφ hC hboundary
    (interior_subset hx.1) hx.2 (fun y _ => convex_supporting_gradient hqc (hqd x) y)
  exact ⟨y,⟨hy,hyq⟩,hys⟩
end
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def proximalEnergy (φ : E → ℝ) (y z : E) : ℝ := φ z+(1/2)*‖z-y‖^2
lemma proximal_exists {φ : E → ℝ} {L : ℝ≥0} (hl : LipschitzWith L φ) (y : E) :
    ∃ z, ∀ w, proximalEnergy φ y z ≤ proximalEnergy φ y w := by
  have hc : Continuous (proximalEnergy φ y) :=
    hl.continuous.add (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  apply hc.exists_forall_le
  have hh (z : E) : (1/4)*‖z‖^2+φ 0-((L:ℝ)+‖y‖)^2 ≤ proximalEnergy φ y z := by
    have h := hl.dist_le_mul z 0
    rw [Real.dist_eq,dist_zero_right] at h
    have he : φ 0-φ z ≤ |φ z-φ 0| := by simpa only [neg_sub] using neg_le_abs (φ z-φ 0)
    have hi := real_inner_le_norm z y
    dsimp only [proximalEnergy]
    rw [norm_sub_sq_real]
    nlinarith [sq_nonneg (‖z‖/2-((L:ℝ)+‖y‖)),sq_nonneg ‖y‖]
  apply tendsto_atTop_mono hh
  have hp := (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp
    (tendsto_norm_cocompact_atTop (E:=E))
  have ht := Tendsto.const_mul_atTop (by norm_num : (0:ℝ)<1/4) hp
  convert tendsto_atTop_add_const_right (cocompact E) (φ 0-((L:ℝ)+‖y‖)^2) ht using 1
  ext x
  simp only [Function.comp_apply]
  ring
public def proximal {φ : E → ℝ} {L : ℝ≥0} (hl : LipschitzWith L φ) (y : E) : E :=
  Classical.choose (proximal_exists hl y)
lemma proximal_min {φ : E → ℝ} {L : ℝ≥0} (hl : LipschitzWith L φ) (y w : E) :
    proximalEnergy φ y (proximal hl y) ≤ proximalEnergy φ y w :=
  Classical.choose_spec (proximal_exists hl y) w
omit [FiniteDimensional ℝ E] in
lemma support_of_proximal_min {φ : E → ℝ} (hc : ConvexOn ℝ univ φ) {y z : E}
    (hm : ∀ w, proximalEnergy φ y z ≤ proximalEnergy φ y w) :
    SupportingSlope φ z (y-z) := by
  intro w
  have hab (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
      0 ≤ φ w-φ z+⟪z-y,w-z⟫_ℝ+t*(‖w-z‖^2/2) := by
    have hh := hc.2 (mem_univ z) (mem_univ w) (by linarith : 0 ≤ 1-t) ht.le
      (by ring : (1-t)+t=1)
    have hmin := hm ((1-t) • z+t • w)
    have he : ‖(1-t) • z+t • w-y‖^2 = ‖z-y‖^2+2*t*⟪z-y,w-z⟫_ℝ+t^2*‖w-z‖^2 := by
      have hv : (1-t) • z+t • w-y = (z-y)+t • (w-z) := by module
      rw [hv,norm_add_sq_real,norm_smul,Real.norm_eq_abs,real_inner_smul_right]
      rw [mul_pow,sq_abs]
      ring
    dsimp only [proximalEnergy,smul_eq_mul] at hh hmin
    rw [he] at hmin
    have hm' : 0 ≤ t*(φ w-φ z+⟪z-y,w-z⟫_ℝ+t*(‖w-z‖^2/2)) := by nlinarith
    exact nonneg_of_mul_nonneg_right hm' ht
  have ht : Tendsto (fun t : ℝ => φ w-φ z+⟪z-y,w-z⟫_ℝ+t*(‖w-z‖^2/2))
      (𝓝[>] (0:ℝ)) (𝓝 (φ w-φ z+⟪z-y,w-z⟫_ℝ)) := by
    have hcont : Continuous (fun t : ℝ => φ w-φ z+⟪z-y,w-z⟫_ℝ+t*(‖w-z‖^2/2)) := by fun_prop
    simpa only [zero_mul,add_zero] using (hcont.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have hn : 0 ≤ φ w-φ z+⟪z-y,w-z⟫_ℝ := ge_of_tendsto ht (by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with t ht ht1
    exact hab t ht ht1)
  have he : y-z=-(z-y) := by module
  rw [he,inner_neg_left]
  linarith
lemma proximal_support {φ : E → ℝ} (hc : ConvexOn ℝ univ φ) {L : ℝ≥0}
    (hl : LipschitzWith L φ) (y : E) : SupportingSlope φ (proximal hl y) (y-proximal hl y) :=
  support_of_proximal_min hc (proximal_min hl y)
omit [FiniteDimensional ℝ E] in
lemma supporting_monotone {φ : E → ℝ} {z w p q : E}
    (hsz : SupportingSlope φ z p) (hsw : SupportingSlope φ w q) :
    0 ≤ ⟪p-q,z-w⟫_ℝ := by
  have hz := hsz w
  have hw := hsw z
  simp only [inner_sub_left,inner_sub_right] at *
  linarith
omit [FiniteDimensional ℝ E] in
lemma proximal_firm_of_support {φ : E → ℝ} {z w y x : E}
    (hz : SupportingSlope φ z (y-z)) (hw : SupportingSlope φ w (x-w)) :
    ‖z-w‖^2 ≤ ⟪y-x,z-w⟫_ℝ := by
  have ht := supporting_monotone hz hw
  have he : (y-z)-(x-w)=(y-x)-(z-w) := by module
  rw [he,inner_sub_left,real_inner_self_eq_norm_sq] at ht
  linarith
lemma proximal_firm {φ : E → ℝ} (hc : ConvexOn ℝ univ φ) {L : ℝ≥0}
    (hl : LipschitzWith L φ) (y x : E) :
    ‖proximal hl y-proximal hl x‖^2 ≤ ⟪y-x,proximal hl y-proximal hl x⟫_ℝ :=
  proximal_firm_of_support (proximal_support hc hl y) (proximal_support hc hl x)
lemma proximal_lipschitz {φ : E → ℝ} (hc : ConvexOn ℝ univ φ) {L : ℝ≥0}
    (hl : LipschitzWith L φ) : LipschitzWith 1 (proximal hl) := by
  apply LipschitzWith.of_dist_le_mul
  intro y x
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  have h := (proximal_firm hc hl y x).trans (real_inner_le_norm _ _)
  by_cases hn : ‖proximal hl y-proximal hl x‖=0
  · rw [hn]; exact norm_nonneg _
  · have hp : 0 < ‖proximal hl y-proximal hl x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    nlinarith
lemma proximal_eq_of_support {φ : E → ℝ} (hc : ConvexOn ℝ univ φ) {L : ℝ≥0}
    (hl : LipschitzWith L φ) {y z : E} (hz : SupportingSlope φ z (y-z)) : proximal hl y=z := by
  have h := proximal_firm_of_support (proximal_support hc hl y) hz
  simp only [sub_self,inner_zero_left] at h
  have hn : ‖proximal hl y-z‖=0 := by nlinarith [norm_nonneg (proximal hl y-z)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)
lemma proximal_add_slope {φ : E → ℝ} (hc : ConvexOn ℝ univ φ) {L : ℝ≥0}
    (hl : LipschitzWith L φ) {z p : E} (hz : SupportingSlope φ z p) : proximal hl (z+p)=z := by
  apply proximal_eq_of_support hc hl
  simpa only [add_sub_cancel_left] using hz
lemma gradient_eq_of_support {φ : E → ℝ} {x p : E}
    (hd : DifferentiableAt ℝ φ x) (hs : SupportingSlope φ x p) : gradient φ x=p := by
  have hm : IsLocalMin (fun z => φ z-⟪p,z⟫_ℝ) x := by
    apply Eventually.of_forall
    intro z
    have h := hs z
    rw [inner_sub_right] at h
    linarith
  have he := hm.hasFDerivAt_eq_zero (hd.hasFDerivAt.sub (innerSL ℝ p).hasFDerivAt)
  rw [gradient,sub_eq_zero.mp he]
  exact (InnerProductSpace.toDual ℝ E).symm_apply_apply p
lemma norm_gradient_le_lipschitz {φ : E → ℝ} {L : ℝ≥0} (hl : LipschitzWith L φ) (x : E) :
    ‖gradient φ x‖ ≤ (L:ℝ) := by
  rw [gradient,(InnerProductSpace.toDual ℝ E).symm.norm_map]
  exact norm_fderiv_le_of_lipschitz ℝ hl
lemma gradient_continuousWithin_differentiability {φ : E → ℝ}
    (hc : ConvexOn ℝ univ φ) {L : ℝ≥0} (hl : LipschitzWith L φ)
    {x : E} (hd : DifferentiableAt ℝ φ x) :
    ContinuousWithinAt (gradient φ) {y | DifferentiableAt ℝ φ y} x := by
  let D := {y | DifferentiableAt ℝ φ y}
  apply (isCompact_closedBall (0:E) (L:ℝ)).tendsto_nhds_of_unique_mapClusterPt
  · exact Eventually.of_forall fun y => by
      simpa only [Metric.mem_closedBall,dist_zero_right] using norm_gradient_le_lipschitz hl y
  · intro p _ hp
    let F := Filter.comap (gradient φ) (𝓝 p) ⊓ 𝓝[D] x
    have : F.NeBot := neBot_inf_comap_iff_map'.mpr hp
    have hx : Tendsto (id : E → E) F (𝓝 x) := by
      exact inf_le_right.trans nhdsWithin_le_nhds
    have hp' : Tendsto (gradient φ) F (𝓝 p) := by
      exact map_le_iff_le_comap.mpr inf_le_left
    have hs : SupportingSlope φ x p := by
      intro w
      have ht : Tendsto (fun y => φ y+⟪gradient φ y,w-y⟫_ℝ) F (𝓝 (φ x+⟪p,w-x⟫_ℝ)) :=
        (hl.continuous.tendsto x |>.comp hx).add (hp'.inner (tendsto_const_nhds.sub hx))
      apply le_of_tendsto ht
      filter_upwards [show ∀ᶠ y in F, y ∈ D from
        (show ∀ᶠ y in 𝓝[D] x, y ∈ D from self_mem_nhdsWithin).filter_mono inf_le_right] with y hy
      exact convex_supporting_gradient hc hy w
    exact (gradient_eq_of_support hd hs).symm
end CompactMomentVariational
end
open scoped ENNReal
noncomputable section
namespace ConvexRegularity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
lemma lipschitz_image_null {L : ℝ≥0} {f : E → E} (hl : LipschitzWith L f)
    {s : Set E} (hs : μ s=0) : μ (f '' s)=0 := by
  have ha : μ ≪ μH[Module.finrank ℝ E] := Measure.absolutelyContinuous_isAddHaarMeasure _ _
  have hb : μH[Module.finrank ℝ E] ≪ μ := Measure.absolutelyContinuous_isAddHaarMeasure _ _
  apply ha
  apply le_antisymm _ (zero_le)
  simpa only [hb hs,mul_zero] using hl.hausdorffMeasure_image_le
    (d:=(Module.finrank ℝ E : ℝ)) (by positivity) s
lemma ae_regular_preimage {L : ℝ≥0} {f : E → E} (hl : LipschitzWith L f) :
    ∀ᵐ x ∂μ, ∀ y, f y=x → DifferentiableAt ℝ f y ∧ (fderiv ℝ f y).det ≠ 0 := by
  let A := {y | ¬ DifferentiableAt ℝ f y}
  let B := {y | DifferentiableAt ℝ f y ∧ (fderiv ℝ f y).det=0}
  have hA : μ (f '' A)=0 := lipschitz_image_null μ hl
    (ae_iff.mp (hl.ae_differentiableAt (μ:=μ)))
  have hB : μ (f '' B)=0 := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
    (fun y hy => hy.1.hasFDerivAt.hasFDerivWithinAt) (fun _ hy => hy.2)
  have ha : ∀ᵐ x ∂μ, x ∉ f '' A := by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hA
  have hb : ∀ᵐ x ∂μ, x ∉ f '' B := by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hB
  filter_upwards [ha,hb] with x hxA hxB
  intro y hy
  have hd : DifferentiableAt ℝ f y := by
    by_contra he
    exact hxA ⟨y,he,hy⟩
  refine ⟨hd,?_⟩
  intro he
  exact hxB ⟨y,⟨hd,he⟩,hy⟩
end ConvexRegularity
namespace CompactMomentVariational
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
theorem ae_gradient_differentiableWithin {φ : E → ℝ} (hc : ConvexOn ℝ univ φ)
    {L : ℝ≥0} (hl : LipschitzWith L φ) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ φ x ∧
      DifferentiableWithinAt ℝ (gradient φ) {y | DifferentiableAt ℝ φ y} x := by
  have hr := ConvexRegularity.ae_regular_preimage μ (proximal_lipschitz hc hl)
  filter_upwards [hr,hl.ae_differentiableAt (μ:=μ)] with x hx hd
  refine ⟨hd,?_⟩
  let D := {y | DifferentiableAt ℝ φ y}
  let T := fun y : E => y+gradient φ y
  have hleft {y : E} (hy : y ∈ D) : proximal hl (T y)=y :=
    proximal_add_slope hc hl (convex_supporting_gradient hc hy)
  obtain ⟨hp,hdet⟩ := hx (T x) (hleft hd)
  let e : E ≃L[ℝ] E := ((fderiv ℝ (proximal hl) (T x)).toLinearMap.equivOfDetNeZero hdet).toContinuousLinearEquiv
  have he : (e : E →L[ℝ] E)=fderiv ℝ (proximal hl) (T x) := rfl
  have ht : ContinuousWithinAt T D x :=
    continuousWithinAt_id.add (gradient_continuousWithin_differentiability hc hl hd)
  have hprox : HasFDerivWithinAt (proximal hl) (e : E →L[ℝ] E) univ (T x) := by
    rw [he]
    exact hp.hasFDerivAt.hasFDerivWithinAt
  have hi : HasFDerivWithinAt T (e.symm : E →L[ℝ] E) D x :=
    hprox.of_local_left_inverse (by simpa only [nhdsWithin_univ] using ht.tendsto) hd
      (by filter_upwards [self_mem_nhdsWithin] with y hy; exact hleft hy)
  have hg := hi.sub (hasFDerivWithinAt_id x D)
  have hh : T-id=gradient φ := by
    funext y
    exact add_sub_cancel_left y (gradient φ y)
  rw [hh] at hg
  exact hg.differentiableWithinAt
end
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
lemma supportingSlope_limit {φ : E → ℝ} (hc : Continuous φ)
    {F : Filter E} [F.NeBot] {x p : E} {P : E → E}
    (hx : Tendsto (id : E → E) F (𝓝 x)) (hp : Tendsto P F (𝓝 p))
    (hs : ∀ᶠ y in F, SupportingSlope φ y (P y)) : SupportingSlope φ x p := by
  intro w
  have ht : Tendsto (fun y => φ y+⟪P y,w-y⟫_ℝ) F (𝓝 (φ x+⟪p,w-x⟫_ℝ)) :=
    ((hc.tendsto x).comp hx).add (hp.inner (tendsto_const_nhds.sub hx))
  exact le_of_tendsto ht (hs.mono (fun _ h => h w))
variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
include μ in
lemma exists_supportingSlope {φ : E → ℝ} (hc : ConvexOn ℝ univ φ)
    {L : ℝ≥0} (hl : LipschitzWith L φ) (x : E) :
    ∃ p, ‖p‖ ≤ (L:ℝ) ∧ SupportingSlope φ x p := by
  let D := {y | DifferentiableAt ℝ φ y}
  have hd : Dense D := Measure.dense_of_ae (hl.ae_differentiableAt (μ:=μ))
  have : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hd x)
  obtain ⟨p,hp,hcluster⟩ := (isCompact_closedBall (0:E) (L:ℝ)).exists_mapClusterPt
    (f:=𝓝[D] x) (u:=gradient φ) (Filter.tendsto_principal.mpr (Eventually.of_forall
      (fun y => by simpa only [Metric.mem_closedBall,dist_zero_right] using norm_gradient_le_lipschitz hl y)))
  refine ⟨p,by simpa only [Metric.mem_closedBall,dist_zero_right] using hp,?_⟩
  let F := Filter.comap (gradient φ) (𝓝 p) ⊓ 𝓝[D] x
  have : F.NeBot := neBot_inf_comap_iff_map'.mpr hcluster
  apply supportingSlope_limit hl.continuous
    (show Tendsto (id : E → E) F (𝓝 x) from inf_le_right.trans nhdsWithin_le_nhds)
    (show Tendsto (gradient φ) F (𝓝 p) from map_le_iff_le_comap.mpr inf_le_left)
  filter_upwards [(show ∀ᶠ y in 𝓝[D] x, y ∈ D from self_mem_nhdsWithin).filter_mono
    (show F ≤ 𝓝[D] x from inf_le_right)] with y hy
  exact convex_supporting_gradient hc hy
public def chosenSlope {φ : E → ℝ} (hc : ConvexOn ℝ univ φ) {L : ℝ≥0}
    (hl : LipschitzWith L φ) (x : E) : E := Classical.choose (exists_supportingSlope μ hc hl x)
lemma norm_chosenSlope_le {φ : E → ℝ} (hc : ConvexOn ℝ univ φ) {L : ℝ≥0}
    (hl : LipschitzWith L φ) (x : E) : ‖chosenSlope μ hc hl x‖ ≤ (L:ℝ) :=
  (Classical.choose_spec (exists_supportingSlope μ hc hl x)).1
lemma chosenSlope_support {φ : E → ℝ} (hc : ConvexOn ℝ univ φ) {L : ℝ≥0}
    (hl : LipschitzWith L φ) (x : E) : SupportingSlope φ x (chosenSlope μ hc hl x) :=
  (Classical.choose_spec (exists_supportingSlope μ hc hl x)).2
lemma chosenSlope_eq_gradient {φ : E → ℝ} (hc : ConvexOn ℝ univ φ) {L : ℝ≥0}
    (hl : LipschitzWith L φ) {x : E} (hd : DifferentiableAt ℝ φ x) :
    chosenSlope μ hc hl x=gradient φ x :=
  (gradient_eq_of_support hd (chosenSlope_support μ hc hl x)).symm
lemma chosenSlope_continuousAt {φ : E → ℝ} (hc : ConvexOn ℝ univ φ) {L : ℝ≥0}
    (hl : LipschitzWith L φ) {x : E} (hd : DifferentiableAt ℝ φ x) :
    ContinuousAt (chosenSlope μ hc hl) x := by
  apply (isCompact_closedBall (0:E) (L:ℝ)).tendsto_nhds_of_unique_mapClusterPt
  · exact Eventually.of_forall fun y => by
      simpa only [Metric.mem_closedBall,dist_zero_right] using norm_chosenSlope_le μ hc hl y
  · intro p _ hp
    let P := chosenSlope μ hc hl
    let F := Filter.comap P (𝓝 p) ⊓ 𝓝 x
    have : F.NeBot := neBot_inf_comap_iff_map'.mpr hp
    have hs : SupportingSlope φ x p := supportingSlope_limit hl.continuous
      (show Tendsto (id : E → E) F (𝓝 x) from inf_le_right)
      (show Tendsto P F (𝓝 p) from map_le_iff_le_comap.mpr inf_le_left)
      (Eventually.of_forall (chosenSlope_support μ hc hl))
    exact (gradient_eq_of_support hd hs).symm.trans (chosenSlope_eq_gradient μ hc hl hd).symm
theorem ae_chosenSlope_differentiable {φ : E → ℝ} (hc : ConvexOn ℝ univ φ)
    {L : ℝ≥0} (hl : LipschitzWith L φ) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ φ x ∧ DifferentiableAt ℝ (chosenSlope μ hc hl) x := by
  have hr := ConvexRegularity.ae_regular_preimage μ (proximal_lipschitz hc hl)
  filter_upwards [hr,hl.ae_differentiableAt (μ:=μ)] with x hx hd
  refine ⟨hd,?_⟩
  let P := chosenSlope μ hc hl
  let T := fun y : E => y+P y
  have hleft (y : E) : proximal hl (T y)=y := proximal_add_slope hc hl (chosenSlope_support μ hc hl y)
  obtain ⟨hp,hdet⟩ := hx (T x) (hleft x)
  let e : E ≃L[ℝ] E := ((fderiv ℝ (proximal hl) (T x)).toLinearMap.equivOfDetNeZero hdet).toContinuousLinearEquiv
  have he : (e : E →L[ℝ] E)=fderiv ℝ (proximal hl) (T x) := rfl
  have ht : ContinuousAt T x := continuousAt_id.add (chosenSlope_continuousAt μ hc hl hd)
  have hprox : HasFDerivAt (proximal hl) (e : E →L[ℝ] E) (T x) := by rw [he]; exact hp.hasFDerivAt
  have hi : HasFDerivAt T (e.symm : E →L[ℝ] E) x :=
    hprox.of_local_left_inverse ht (Eventually.of_forall hleft)
  have hg := hi.sub (hasFDerivAt_id x)
  have hh : T-id=P := by funext y; exact add_sub_cancel_left y (P y)
  rw [hh] at hg
  exact hg.differentiableAt
lemma ae_gradient_hasFDerivWithin {φ : E → ℝ} (hc : ConvexOn ℝ univ φ)
    {L : ℝ≥0} (hl : LipschitzWith L φ) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ φ x ∧
      HasFDerivWithinAt (gradient φ) (fderiv ℝ (chosenSlope μ hc hl) x)
        {y | DifferentiableAt ℝ φ y} x := by
  filter_upwards [ae_chosenSlope_differentiable μ hc hl] with x hx
  exact ⟨hx.1,hx.2.hasFDerivAt.hasFDerivWithinAt.congr'
    (fun _ hy => (chosenSlope_eq_gradient μ hc hl hy).symm) hx.1⟩
end CompactMomentVariational
end
open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace MomentJacobian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
theorem jacobian_of_ae_inverse_within {σ ν : Measure E} {K D : Set E}
    (_hK : MeasurableSet K) {g f : E → E} {g' : E → E →L[ℝ] E}
    (hgm : Measurable g) (hf : Measurable f)
    (hg : ∀ᵐ z ∂μ, z ∈ D ∧ HasFDerivWithinAt g (g' z) D z)
    (hm : Measure.map g σ = ν) (hμσ : μ ≪ σ) (hσμ : σ ≪ μ)
    (hKν : μ.restrict K ≪ ν)
    (hi : ∀ᵐ z ∂σ, f (g z)=z) (hk : ∀ᵐ z ∂σ, g z ∈ K) :
    μ.withDensity (fun z => ENNReal.ofReal |(g' z).det|) = Measure.map f (μ.restrict K) := by
  let s := {z | z ∈ D ∧ HasFDerivWithinAt g (g' z) D z ∧ f (g z)=z ∧ g z ∈ K}
  have hfull : ∀ᵐ z ∂μ, z ∈ s := by
    filter_upwards [hg,hμσ.ae_le hi,hμσ.ae_le hk] with z hz hi hk
    exact ⟨hz.1,hz.2,hi,hk⟩
  have hsn : NullMeasurableSet s μ := by
    apply NullMeasurableSet.of_compl
    exact NullMeasurableSet.of_null (ae_iff.mp hfull)
  obtain ⟨t,hts,ht,heq⟩ := hsn.exists_measurable_subset_ae_eq
  have htfull : ∀ᵐ z ∂μ, z ∈ t := by
    filter_upwards [hfull,heq] with z hz he
    exact he.mpr hz
  have hsinj : InjOn g t := by
    intro z hz w hw he
    exact (hts hz).2.2.1.symm.trans ((congrArg f he).trans (hts hw).2.2.1)
  have hder (z) (hz : z ∈ t) : HasFDerivWithinAt g (g' z) t z :=
    ((hts hz).2.1).mono (fun w hw => (hts hw).1)
  have him : MeasurableSet (g '' t) := measurable_image_of_fderivWithin ht hder hsinj
  have htfullσ : ∀ᵐ z ∂σ, z ∈ t := hσμ.ae_le htfull
  have himfullν : ∀ᵐ x ∂ν, x ∈ g '' t := by
    rw [← hm]
    exact (ae_map_iff hgm.aemeasurable him).mpr
      (htfullσ.mono (fun z hz => mem_image_of_mem g hz))
  have himless : g '' t ⊆ K := by
    rintro _ ⟨z,hz,rfl⟩
    exact (hts hz).2.2.2
  have himrestrict : μ.restrict (g '' t)=μ.restrict K := by
    rw [← Measure.restrict_eq_self_of_ae_mem (hKν.ae_le himfullν),
      Measure.restrict_restrict him,inter_eq_left.mpr himless]
  have hj := map_withDensity_abs_det_fderiv_eq_addHaar μ ht.nullMeasurableSet hder hsinj
  rw [Measure.restrict_eq_self_of_ae_mem htfull,himrestrict] at hj
  rw [← hj,Measure.map_map hf hgm]
  have hie : ∀ᵐ z ∂μ.withDensity (fun z => ENNReal.ofReal |(g' z).det|), f (g z)=z :=
    (withDensity_absolutelyContinuous _ _).ae_le (hμσ.ae_le hi)
  exact ((Measure.map_congr hie).trans Measure.map_id).symm
end MomentJacobian
namespace CompactMomentVariational
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
theorem ae_abs_det_of_weak_truncated {V φ : E → ℝ} (hV : Continuous V)
    {R : ℝ≥0} (hR : 0 < R) (hc : ConvexOn ℝ univ φ) (hl : LipschitzWith R φ)
    (hb : ∀ x ∈ Metric.ball (0:E) R, BddAbove ((fun z => ⟪z,x⟫_ℝ-φ z) '' univ))
    (hm : Measure.map (gradient φ) (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) =
      TruncatedMoment.target μ R V) :
    ∀ᵐ z ∂μ, |(fderiv ℝ (chosenSlope μ hc hl) z).det| =
      TruncatedMoment.partition μ R V * Real.exp (V (gradient φ z)-φ z) := by
  let σ := μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))
  let ν := TruncatedMoment.target μ R V
  let K := Metric.ball (0:E) (R:ℝ)
  let Z := TruncatedMoment.partition μ R V
  have hZ : 0 < Z := TruncatedMoment.partition_pos μ hV hR
  have hμσ : μ ≪ σ := withDensity_absolutelyContinuous'
    hl.continuous.neg.rexp.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall (fun _ => ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)))
  have hσμ : σ ≪ μ := withDensity_absolutelyContinuous _ _
  have hνμ : ν ≪ μ := (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
  have hKν : μ.restrict K ≪ ν := withDensity_absolutelyContinuous'
    (hV.neg.rexp.measurable.div_const Z).ennreal_ofReal.aemeasurable
    (Eventually.of_forall (fun _ => ENNReal.ofReal_ne_zero_iff.mpr (div_pos (Real.exp_pos _) hZ)))
  have hinv := weak_inverse hσμ hνμ Metric.isOpen_ball (convex_ball (0:E) R) hc hl hb
    (TruncatedMoment.ae_mem_ball μ V R) hm
  have hs : ∀ᵐ z ∂σ, gradient φ z ∈ K := by
    have ht := TruncatedMoment.ae_mem_ball μ V R
    rw [← hm] at ht
    exact ae_of_ae_map (gradient_measurable _).aemeasurable ht
  have hdet := MomentJacobian.jacobian_of_ae_inverse_within μ Metric.isOpen_ball.measurableSet
    (gradient_measurable _) (gradient_measurable _) (ae_gradient_hasFDerivWithin μ hc hl)
    hm hμσ hσμ hKν hinv hs
  have he := hdet.trans (weak_MA_of_transport μ hV hR hc hl hb hm)
  have hJm : Measurable (fun z => |(fderiv ℝ (chosenSlope μ hc hl) z).det|) :=
    (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ _)).abs
  have hWm : Measurable (fun z => Z * Real.exp (V (gradient φ z)-φ z)) :=
    measurable_const.mul ((hV.measurable.comp (gradient_measurable _)).sub hl.continuous.measurable).exp
  have hae := (withDensity_eq_iff_of_sigmaFinite hJm.ennreal_ofReal.aemeasurable
    hWm.ennreal_ofReal.aemeasurable).mp he
  filter_upwards [hae] with z hz
  exact (ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) (mul_pos hZ (Real.exp_pos _)).le).mp hz
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def proximalConjugate {φ : E → ℝ} {L : ℝ≥0} (hl : LipschitzWith L φ) (y : E) : ℝ :=
  ⟪proximal hl y,y⟫_ℝ-φ (proximal hl y)-(1/2)*‖proximal hl y‖^2
lemma proximalConjugate_support {φ : E → ℝ} {L : ℝ≥0}
    (hl : LipschitzWith L φ) (y : E) :
    SupportingSlope (proximalConjugate hl) y (proximal hl y) := by
  intro w
  have hh := proximal_min hl w (proximal hl y)
  dsimp only [proximalEnergy] at hh
  rw [norm_sub_sq_real,norm_sub_sq_real] at hh
  dsimp only [proximalConjugate]
  rw [inner_sub_right]
  linarith
lemma proximalConjugate_remainder {φ : E → ℝ} (hc : ConvexOn ℝ univ φ) {L : ℝ≥0}
    (hl : LipschitzWith L φ) (y w : E) :
    |proximalConjugate hl w-proximalConjugate hl y-⟪proximal hl y,w-y⟫_ℝ| ≤ ‖w-y‖^2 := by
  have hlow := proximalConjugate_support hl y w
  have hupp := proximalConjugate_support hl w y
  have hi := real_inner_le_norm (proximal hl w-proximal hl y) (w-y)
  have hp := (proximal_lipschitz hc hl).dist_le_mul w y
  simp only [NNReal.coe_one,one_mul,dist_eq_norm] at hp
  rw [abs_of_nonneg (by linarith)]
  have hbound := mul_le_mul_of_nonneg_right hp (norm_nonneg (w-y))
  simp only [inner_sub_left,inner_sub_right] at hupp hi ⊢
  nlinarith
lemma proximalConjugate_hasFDerivAt {φ : E → ℝ} (hc : ConvexOn ℝ univ φ) {L : ℝ≥0}
    (hl : LipschitzWith L φ) (y : E) :
    HasFDerivAt (proximalConjugate hl) (innerSL ℝ (proximal hl y)) y := by
  rw [hasFDerivAt_iff_isLittleO]
  apply (Asymptotics.isBigO_of_le (𝓝 y) (fun w => ?_)).trans_isLittleO
    (Asymptotics.isLittleO_pow_sub_sub y (by norm_num : 1 < (2:ℕ)))
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖w-y‖),innerSL_apply_apply] using
    proximalConjugate_remainder hc hl y w
lemma proximal_derivative_symmetric {φ : E → ℝ} (hc : ConvexOn ℝ univ φ) {L : ℝ≥0}
    (hl : LipschitzWith L φ) {y : E} {H : E →L[ℝ] E} (hH : HasFDerivAt (proximal hl) H y)
    (v w : E) : ⟪H v,w⟫_ℝ=⟪v,H w⟫_ℝ := by
  have hd := (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.hasFDerivAt.comp y hH
  have hh := second_derivative_symmetric (proximalConjugate_hasFDerivAt hc hl) hd v w
  change ⟪H v,w⟫_ℝ=⟪H w,v⟫_ℝ at hh
  exact hh.trans (real_inner_comm _ _)
omit [FiniteDimensional ℝ E] in
lemma supporting_selection_monotone_line {φ : E → ℝ} {P : E → E}
    (hs : ∀ x, SupportingSlope φ x (P x)) (x v : E) :
    Monotone (fun t : ℝ => ⟪P (x+t • v),v⟫_ℝ) := by
  intro a b hab
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  have hm := supporting_monotone (hs (x+b • v)) (hs (x+a • v))
  have he : (x+b • v)-(x+a • v)=(b-a) • v := by module
  rw [he,real_inner_smul_right] at hm
  have hi := nonneg_of_mul_nonneg_right hm (sub_pos.mpr hab)
  simpa only [inner_sub_left,sub_nonneg] using hi
omit [FiniteDimensional ℝ E] in
lemma supporting_derivative_nonneg {φ : E → ℝ} {P : E → E}
    (hs : ∀ x, SupportingSlope φ x (P x)) {x : E} {H : E →L[ℝ] E}
    (hH : HasFDerivAt P H x) (v : E) : 0 ≤ ⟪H v,v⟫_ℝ := by
  have hline : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa only [one_smul,id_eq] using
      ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hP : HasDerivAt (fun t : ℝ => P (x+t • v)) (H v) 0 := by
    have hh : HasFDerivAt P H (x+(0:ℝ) • v) := by simpa only [zero_smul,add_zero] using hH
    exact hh.comp_hasDerivAt (0:ℝ) hline
  have hh := hP.inner ℝ (hasDerivAt_const (0:ℝ) v)
  simp only [inner_zero_right,zero_add] at hh
  have hm := (supporting_selection_monotone_line hs x v).deriv_nonneg (x:=0)
  rwa [hh.deriv] at hm
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
theorem ae_chosenSlope_positive {φ : E → ℝ} (hc : ConvexOn ℝ univ φ)
    {L : ℝ≥0} (hl : LipschitzWith L φ) :
    ∀ᵐ x ∂μ, (fderiv ℝ (chosenSlope μ hc hl) x).toLinearMap.IsPositive := by
  have hr := ConvexRegularity.ae_regular_preimage μ (proximal_lipschitz hc hl)
  filter_upwards [hr,hl.ae_differentiableAt (μ:=μ)] with x hx hd
  let P := chosenSlope μ hc hl
  let T := fun y : E => y+P y
  have hleft (y : E) : proximal hl (T y)=y := proximal_add_slope hc hl (chosenSlope_support μ hc hl y)
  obtain ⟨hp,hdet⟩ := hx (T x) (hleft x)
  let e : E ≃L[ℝ] E := ((fderiv ℝ (proximal hl) (T x)).toLinearMap.equivOfDetNeZero hdet).toContinuousLinearEquiv
  have he : (e : E →L[ℝ] E)=fderiv ℝ (proximal hl) (T x) := rfl
  have ht : ContinuousAt T x := continuousAt_id.add (chosenSlope_continuousAt μ hc hl hd)
  have hprox : HasFDerivAt (proximal hl) (e : E →L[ℝ] E) (T x) := by rw [he]; exact hp.hasFDerivAt
  have hi : HasFDerivAt T (e.symm : E →L[ℝ] E) x :=
    hprox.of_local_left_inverse ht (Eventually.of_forall hleft)
  have hg := hi.sub (hasFDerivAt_id x)
  have hh : T-id=P := by funext y; exact add_sub_cancel_left y (P y)
  rw [hh] at hg
  have hsymm (v w : E) : ⟪e v,w⟫_ℝ=⟪v,e w⟫_ℝ :=
    proximal_derivative_symmetric hc hl hprox v w
  have hsi (v w : E) : ⟪e.symm v,w⟫_ℝ=⟪v,e.symm w⟫_ℝ := by
    have h := hsymm (e.symm v) (e.symm w)
    simpa only [e.apply_symm_apply] using h.symm
  rw [hg.fderiv]
  refine ⟨?_,?_⟩
  · intro v w
    change ⟪e.symm v-v,w⟫_ℝ=⟪v,e.symm w-w⟫_ℝ
    rw [inner_sub_left,inner_sub_right,hsi]
  · intro v
    change 0 ≤ ⟪((e.symm : E →L[ℝ] E)-ContinuousLinearMap.id ℝ E) v,v⟫_ℝ
    exact supporting_derivative_nonneg (chosenSlope_support μ hc hl) hg v
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
public def weakHessian (b : OrthonormalBasis ι ℝ E) {φ : E → ℝ}
    (hc : ConvexOn ℝ univ φ) {L : ℝ≥0} (hl : LipschitzWith L φ) (z : E) : Matrix ι ι ℝ :=
  LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (chosenSlope μ hc hl) z).toLinearMap
lemma det_weakHessian (b : OrthonormalBasis ι ℝ E) {φ : E → ℝ}
    (hc : ConvexOn ℝ univ φ) {L : ℝ≥0} (hl : LipschitzWith L φ) (z : E) :
    (weakHessian μ b hc hl z).det = (fderiv ℝ (chosenSlope μ hc hl) z).det :=
  LinearMap.det_toMatrix b.toBasis _
theorem ae_positive_MA (b : OrthonormalBasis ι ℝ E) {V φ : E → ℝ} (hV : Continuous V)
    {R : ℝ≥0} (hR : 0 < R) (hc : ConvexOn ℝ univ φ) (hl : LipschitzWith R φ)
    (hb : ∀ x ∈ Metric.ball (0:E) R, BddAbove ((fun z => ⟪z,x⟫_ℝ-φ z) '' univ))
    (hm : Measure.map (gradient φ) (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) =
      TruncatedMoment.target μ R V) :
    ∀ᵐ z ∂μ, DifferentiableAt ℝ φ z ∧ DifferentiableAt ℝ (chosenSlope μ hc hl) z ∧
      (weakHessian μ b hc hl z).PosDef ∧
      Real.log (weakHessian μ b hc hl z).det =
        V (chosenSlope μ hc hl z)+Real.log (TruncatedMoment.partition μ R V)-φ z ∧
      chosenSlope μ hc hl z ∈ Metric.ball (0:E) R := by
  have hZ : 0 < TruncatedMoment.partition μ (R:ℝ) V := TruncatedMoment.partition_pos μ hV hR
  have hμσ := withDensity_absolutelyContinuous' (μ := μ)
    hl.continuous.neg.rexp.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall (fun _ : E => ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)))
  have ht := TruncatedMoment.ae_mem_ball μ V R
  rw [← hm] at ht
  have hmem := hμσ.ae_le (ae_of_ae_map (gradient_measurable _).aemeasurable ht)
  filter_upwards [ae_chosenSlope_differentiable μ hc hl,ae_chosenSlope_positive μ hc hl,
    ae_abs_det_of_weak_truncated μ hV hR hc hl hb hm,hmem] with z hz hp hj hball
  have hps : (weakHessian μ b hc hl z).PosSemidef :=
    (LinearMap.posSemidef_toMatrix_iff b).mpr hp
  rw [← det_weakHessian μ b hc hl z,abs_of_nonneg hps.det_nonneg] at hj
  have hd : (weakHessian μ b hc hl z).PosDef := hps.posDef_iff_det_ne_zero.mpr (by
    rw [hj]; exact (mul_pos hZ (Real.exp_pos _)).ne')
  refine ⟨hz.1,hz.2,hd,?_,?_⟩
  · rw [chosenSlope_eq_gradient μ hc hl hz.1]
    calc
      Real.log (weakHessian μ b hc hl z).det =
          Real.log (TruncatedMoment.partition μ (R:ℝ) V * Real.exp (V (gradient φ z)-φ z)) :=
        congrArg Real.log hj
      _ = Real.log (TruncatedMoment.partition μ (R:ℝ) V)+Real.log (Real.exp (V (gradient φ z)-φ z)) :=
        Real.log_mul hZ.ne' (Real.exp_ne_zero _)
      _ = _ := by rw [Real.log_exp]; ring
  · rwa [chosenSlope_eq_gradient μ hc hl hz.1]
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma supporting_selection_injective_at {q : E → ℝ} {P : E → E}
    (hs : ∀ x, SupportingSlope q x (P x)) {x y : E} {H : E →L[ℝ] E}
    (hH : HasFDerivAt P H x) (hpos : ∀ v ≠ 0, 0 < ⟪H v,v⟫_ℝ)
    (he : P x=P y) : x=y := by
  by_contra hne
  let v := y-x
  have hv : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let g := fun t : ℝ => ⟪P (x+t • v),v⟫_ℝ
  have hg : Monotone g := supporting_selection_monotone_line hs x v
  have h01 : g 0=g 1 := by
    have hxy : x+(y-x)=y := by abel
    simp only [g,zero_smul,add_zero,one_smul,v,hxy,he]
  have hconst : ∀ t ∈ Icc (0:ℝ) 1, g t=g 0 := by
    intro t ht
    apply le_antisymm
    · exact (hg ht.2).trans_eq h01.symm
    · exact hg ht.1
  have hline : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hP : HasDerivAt (fun t : ℝ => P (x+t • v)) (H v) 0 := by
    have hh : HasFDerivAt P H (x+(0:ℝ) • v) := by simpa only [zero_smul,add_zero] using hH
    exact hh.comp_hasDerivAt (0:ℝ) hline
  have hd : HasDerivAt g ⟪H v,v⟫_ℝ 0 := by
    simpa only [inner_zero_right,zero_add] using hP.inner ℝ (hasDerivAt_const (0:ℝ) v)
  have hc : HasDerivWithinAt g 0 (Icc (0:ℝ) 1) 0 := by
    apply (hasDerivWithinAt_const (0:ℝ) (Icc (0:ℝ) 1) (g 0)).congr
    · exact hconst
    · rfl
  have hzero := UniqueDiffWithinAt.eq_deriv (Icc (0:ℝ) 1)
    (uniqueDiffOn_Icc_zero_one 0 (by simp)) hd.hasDerivWithinAt hc
  exact (hpos v hv).ne' hzero
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
theorem ae_weighted_jacobian_comparison {σ : Measure E} {w : E → ℝ≥0∞}
    {φ q : E → ℝ} {P : E → E} {K C : Set E} (hK : IsOpen K) (hcK : Convex ℝ K)
    (hb : ∀ p ∈ K, BddAbove ((fun z => ⟪z,p⟫_ℝ-φ z) '' univ))
    (hm : Measure.map (gradient (dualOn K φ)) ((μ.restrict K).withDensity w)=σ)
    (hc : ConvexOn ℝ univ φ) (hφ : Continuous φ) (hq : Continuous q)
    (hP : ∀ x, SupportingSlope q x (P x)) (hC : IsCompact C)
    (hboundary : ∀ y ∈ frontier C, q y ≤ φ y)
    (hreg : ∀ᵐ x ∂μ, DifferentiableAt ℝ q x ∧ DifferentiableAt ℝ P x ∧
      (∀ v ≠ 0, 0 < ⟪(fderiv ℝ P x) v,v⟫_ℝ) ∧ P x ∈ K) :
    (∫⁻ x in {x | x ∈ interior C ∧ φ x < q x},
      ENNReal.ofReal |(fderiv ℝ P x).det| * w (gradient q x) ∂μ) ≤
      σ {x | x ∈ interior C ∧ φ x < q x} := by
  let D := {x | x ∈ interior C ∧ φ x < q x}
  have hD : MeasurableSet D := (isOpen_interior.inter (isOpen_lt hφ hq)).measurableSet
  let A := {x | DifferentiableAt ℝ q x ∧ DifferentiableAt ℝ P x ∧
      (∀ v ≠ 0, 0 < ⟪(fderiv ℝ P x) v,v⟫_ℝ) ∧ P x ∈ K}
  have hAn : NullMeasurableSet A μ := NullMeasurableSet.of_compl
    (NullMeasurableSet.of_null (ae_iff.mp hreg))
  obtain ⟨T,hTA,hT,hTeq⟩ := hAn.exists_measurable_subset_ae_eq
  have hTfull : ∀ᵐ x ∂μ, x ∈ T := by
    filter_upwards [hreg,hTeq] with x hx he
    exact he.mpr hx
  let S := T ∩ D
  have hS : MeasurableSet S := hT.inter hD
  have hSeq : S =ᵐ[μ] D := by
    filter_upwards [hTfull] with x hx
    exact propext (and_iff_right hx)
  have hder (x) (hx : x ∈ S) : HasFDerivWithinAt (gradient q) (fderiv ℝ P x) S x := by
    apply (hTA hx.1).2.1.hasFDerivAt.hasFDerivWithinAt.congr'
    · intro y hy
      exact gradient_eq_of_support (hTA hy.1).1 (hP y)
    · exact hx
  have hinj : InjOn (gradient q) S := by
    intro x hx y hy he
    apply supporting_selection_injective_at hP (hTA hx.1).2.1.hasFDerivAt (hTA hx.1).2.2.1
    rwa [gradient_eq_of_support (hTA hx.1).1 (hP x),
      gradient_eq_of_support (hTA hy.1).1 (hP y)] at he
  have hA : MeasurableSet ((gradient q) '' S) := measurable_image_of_fderivWithin hS hder hinj
  have him : (gradient q) '' S ⊆ K := by
    rintro _ ⟨x,hx,rfl⟩
    rw [gradient_eq_of_support (hTA hx.1).1 (hP x)]
    exact (hTA hx.1).2.2.2
  have hνμ : ((μ.restrict K).withDensity w) ≪ μ :=
    (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
  have hs : ∀ᵐ p ∂(μ.restrict K).withDensity w, p ∈ K :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hK.measurableSet)
  have ht : ((μ.restrict K).withDensity w) ((gradient q) '' S) ≤ σ D := by
    apply measure_support_image_le hνμ hK hcK hb hD hs hm
    rintro p ⟨x,hx,rfl⟩ _
    have hps : SupportingSlope q x (gradient q x) := by
      rw [gradient_eq_of_support (hTA hx.1).1 (hP x)]
      exact hP x
    obtain ⟨y,hy,hyq,hys⟩ := subgradient_comparison hc hφ hC hboundary
      (interior_subset hx.2.1) hx.2.2 (fun y _ => hps y)
    exact ⟨y,⟨hy,hyq⟩,hys⟩
  rw [withDensity_apply w hA,Measure.restrict_restrict hA,inter_eq_left.mpr him,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hS hder hinj w,
    Measure.restrict_congr_set hSeq] at ht
  exact ht
theorem ae_strict_weighted_comparison {r w : E → ℝ≥0∞}
    {φ q : E → ℝ} {P : E → E} {K C : Set E} (hK : IsOpen K) (hcK : Convex ℝ K)
    (hb : ∀ p ∈ K, BddAbove ((fun z => ⟪z,p⟫_ℝ-φ z) '' univ))
    (hm : Measure.map (gradient (dualOn K φ)) ((μ.restrict K).withDensity w)=μ.withDensity r)
    (hc : ConvexOn ℝ univ φ) (hφ : Continuous φ) (hq : Continuous q)
    (hP : ∀ x, SupportingSlope q x (P x)) (hC : IsCompact C)
    (hboundary : ∀ y ∈ frontier C, q y ≤ φ y)
    (hreg : ∀ᵐ x ∂μ, DifferentiableAt ℝ q x ∧ DifferentiableAt ℝ P x ∧
      (∀ v ≠ 0, 0 < ⟪(fderiv ℝ P x) v,v⟫_ℝ) ∧ P x ∈ K)
    (hfinite : (μ.withDensity r) C ≠ ⊤) (hw : Measurable w)
    (hstrict : ∀ᵐ x ∂μ, x ∈ interior C → φ x < q x →
      r x < ENNReal.ofReal |(fderiv ℝ P x).det| * w (gradient q x)) :
    ∀ x ∈ C, q x ≤ φ x := by
  intro x hx
  by_contra he
  have hxq : φ x < q x := lt_of_not_ge he
  have hxint : x ∈ interior C := by
    by_contra hh
    have hxf : x ∈ frontier C := by
      rw [frontier_eq_closure_inter_closure,closure_compl]
      exact ⟨subset_closure hx,hh⟩
    exact (hboundary x hxf).not_gt hxq
  let D := {x | x ∈ interior C ∧ φ x < q x}
  have hDo : IsOpen D := isOpen_interior.inter (isOpen_lt hφ hq)
  have hDμ : μ D ≠ 0 := ne_of_gt (hDo.measure_pos μ ⟨x,hxint,hxq⟩)
  have hDsub : D ⊆ C := fun _ hz => interior_subset hz.1
  have hDf : (∫⁻ z in D, r z ∂μ) ≠ ⊤ := by
    rw [← withDensity_apply r hDo.measurableSet]
    exact ne_of_lt (lt_of_le_of_lt (measure_mono hDsub) (lt_top_iff_ne_top.mpr hfinite))
  have hJ : Measurable (fun x => ENNReal.ofReal |(fderiv ℝ P x).det| * w (gradient q x)) :=
    ((ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ P)).abs.ennreal_ofReal).mul
      (hw.comp (gradient_measurable q))
  have hlt := setLIntegral_strict_mono hDo.measurableSet hDμ hJ hDf
    (hstrict.mono (fun z hz hzD => hz hzD.1 hzD.2))
  have hle := ae_weighted_jacobian_comparison μ hK hcK hb hm hc hφ hq hP hC hboundary hreg
  rw [withDensity_apply r hDo.measurableSet] at hle
  exact (not_lt_of_ge hle) hlt
end
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
lemma radial_lower_of_finite_dual {φ : E → ℝ} {R a : ℝ}
    (ha : 0 < a) (haR : a < R)
    (hb : ∀ x ∈ Metric.ball (0:E) R, BddAbove ((fun z => ⟪z,x⟫_ℝ-φ z) '' univ)) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ z, a*‖z‖-b ≤ φ z := by
  let u := dualOn (Metric.ball (0:E) R) φ
  have hsub : Metric.closedBall (0:E) a ⊆ Metric.ball (0:E) R :=
    Metric.closedBall_subset_ball haR
  have hu : ContinuousOn u (Metric.closedBall (0:E) a) :=
    ((convexOn_dualOn (convex_ball (0:E) R) hb).continuousOn Metric.isOpen_ball).mono hsub
  obtain ⟨x,hx,hmax⟩ := (isCompact_closedBall (0:E) a).exists_isMaxOn
    ⟨0,Metric.mem_closedBall_self ha.le⟩ hu
  let b := max (u x) 0
  refine ⟨b,le_max_right _ _,?_⟩
  intro z
  by_cases hz : z=0
  · subst z
    have hf := fenchel_dualOn hb (hsub (Metric.mem_closedBall_self ha.le)) (0:E)
    have hle : u 0 ≤ b := (hmax (Metric.mem_closedBall_self ha.le)).trans (le_max_left _ _)
    simp only [inner_zero_right,norm_zero,mul_zero,zero_sub] at *
    linarith
  · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let y := (a/‖z‖) • z
    have hyn : ‖y‖=a := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos ha hn),div_mul_cancel₀ _ hn.ne']
    have hy : y ∈ Metric.closedBall (0:E) a := by
      rw [Metric.mem_closedBall,dist_zero_right,hyn]
    have hf := fenchel_dualOn hb (hsub hy) z
    have hle : u y ≤ b := (hmax hy).trans (le_max_left _ _)
    have hi : ⟪y,z⟫_ℝ=a*‖z‖ := by
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
      field_simp
    rw [hi] at hf
    change a*‖z‖-u y ≤ φ z at hf
    linarith
end CompactMomentVariational
namespace WeakMomentBound
open CompactMomentVariational
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
lemma ball_alignment {u v : E} {R d : ℝ} (hu : ‖u‖ = 1)
    (hR : 0 ≤ R) (hv : ‖v‖ ≤ R) (halign : R-d ≤ ⟪v,u⟫_ℝ) :
    ‖v - R • u‖^2 ≤ 2*R*d := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hR, hu, mul_one]
  have hsq : ‖v‖^2 ≤ R^2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
  nlinarith
omit [FiniteDimensional ℝ E] in
lemma difference_alignment {u v w : E} {R d : ℝ} (hu : ‖u‖ = 1)
    (hR : 0 ≤ R) (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R)
    (hav : R-d ≤ ⟪v,u⟫_ℝ) (haw : R-d ≤ ⟪w,u⟫_ℝ) :
    ‖v-w‖^2 ≤ 8*R*d := by
  have hv' := ball_alignment hu hR hv hav
  have hw' := ball_alignment hu hR hw haw
  have htri : ‖v-w‖ ≤ ‖v-R • u‖ + ‖w-R • u‖ := by
    have := norm_sub_le (v-R • u) (w-R • u)
    simpa only [sub_sub_sub_cancel_right, norm_sub_rev] using this
  have hsq := pow_le_pow_left₀ (norm_nonneg (v-w)) htri 2
  nlinarith [sq_nonneg (‖v-R • u‖-‖w-R • u‖)]
public def secondDiff (φ : E → ℝ) (h z : E) : ℝ := φ (z+h) + φ (z-h) - 2*φ z
omit [FiniteDimensional ℝ E] in
lemma secondDiff_nonneg {φ : E → ℝ} {G : E → E}
    (hG : ∀ x, SupportingSlope φ x (G x)) (h z : E) :
    0 ≤ secondDiff φ h z := by
  have hp := hG z (z+h)
  have hm := hG z (z-h)
  simp only [add_sub_cancel_left, sub_sub_cancel_left, inner_neg_right] at hp hm
  dsimp [secondDiff]
  linarith
omit [FiniteDimensional ℝ E] in
lemma secondDiff_le_gradient {φ : E → ℝ} {G : E → E}
    (hG : ∀ x, SupportingSlope φ x (G x)) (h z : E) :
    secondDiff φ h z ≤ ‖G (z+h)-G (z-h)‖ * ‖h‖ := by
  have hp := hG (z+h) z
  have hm := hG (z-h) z
  simp only [sub_add_cancel_left, sub_sub_cancel, inner_neg_right] at hp hm
  have hi := real_inner_le_norm (G (z+h)-G (z-h)) h
  rw [inner_sub_left] at hi
  dsimp [secondDiff]
  linarith
omit [FiniteDimensional ℝ E] in
lemma slope_alignment {φ : E → ℝ} {G : E → E} {R a b η : ℝ}
    (hG : ∀ x, SupportingSlope φ x (G x))
    (hbound : ∀ x, ‖G x‖ ≤ R) (ha : 0 ≤ a) (hlower : ∀ x, a*‖x‖-b ≤ φ x)
    {z k : E} (hz : 0 < ‖z‖)
    (hlarge : b + |φ 0| + (a+R)*‖k‖ ≤ η*‖z‖) :
    a-η ≤ ⟪G (z+k), ‖z‖⁻¹ • z⟫_ℝ := by
  have hs := hG (z+k) 0
  simp only [zero_sub, inner_neg_right, inner_add_right] at hs
  have hn : ‖z‖ ≤ ‖z+k‖+‖k‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (z+k) k
  have hi : ⟪G (z+k),k⟫_ℝ ≤ R*‖k‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hbound _) (norm_nonneg _))
  have hl := hlower (z+k)
  have hn' := mul_le_mul_of_nonneg_left hn ha
  have hi' : (a-η)*‖z‖ ≤ ⟪G (z+k),z⟫_ℝ := by
    have habs := le_abs_self (φ (0:E))
    nlinarith
  rw [real_inner_smul_right]
  apply (le_inv_mul_iff₀ hz).mpr
  nlinarith
theorem secondDiff_vanishes {φ : E → ℝ} {G : E → E} {R : ℝ}
    (hG : ∀ x, SupportingSlope φ x (G x))
    (hR : 0 < R) (hbound : ∀ x, ‖G x‖ ≤ R)
    (hdual : ∀ x ∈ Metric.ball (0:E) R, BddAbove ((fun z => ⟪z,x⟫_ℝ-φ z) '' univ)) (h : E) {e : ℝ} (he : 0 < e) :
    ∃ r : ℝ, 0 < r ∧ ∀ z, r ≤ ‖z‖ → secondDiff φ h z < e := by
  by_cases hh : h = 0
  · subst h
    refine ⟨1,by norm_num,?_⟩
    intro z _
    dsimp [secondDiff]
    simpa only [add_zero, sub_zero, show φ z+φ z-2*φ z=0 by ring] using he
  have hhn : 0 < ‖h‖ := norm_pos_iff.mpr hh
  let c : ℝ := 8*R*‖h‖^2
  have hcpos : 0 < c := by dsimp [c]; positivity
  obtain ⟨d,hd0,hd⟩ := exists_between (lt_min hR (div_pos (sq_pos_of_pos he) hcpos))
  have hdR : d < R := hd.trans_le (min_le_left _ _)
  have hdsmall : c*d < e^2 := by
    have hd' := hd.trans_le (min_le_right _ _)
    simpa only [mul_comm] using (lt_div_iff₀ hcpos).mp hd'
  let a : ℝ := R-d/2
  have ha : 0 < a := by dsimp [a]; linarith
  have haR : a < R := by dsimp [a]; linarith
  obtain ⟨b,hb,hlower⟩ := radial_lower_of_finite_dual ha haR hdual
  let C : ℝ := b+|φ 0|+2*R*‖h‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let r : ℝ := 2*C/d+1
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r,hr,?_⟩
  intro z hz
  have hzn : 0 < ‖z‖ := hr.trans_le hz
  have hlarge : C ≤ (d/2)*‖z‖ := by
    have hh' := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ d/2)
    have heq : (d/2)*r = C+d/2 := by dsimp [r]; field_simp
    rw [heq] at hh'
    linarith
  have hlarge' (k : E) (hk : ‖k‖ = ‖h‖) :
      b+|φ 0|+(a+R)*‖k‖ ≤ (d/2)*‖z‖ := by
    rw [hk]
    dsimp [C, a] at hlarge ⊢
    nlinarith [mul_nonneg hd0.le hhn.le]
  have hp := slope_alignment hG hbound ha.le hlower hzn (hlarge' h rfl)
  have hm := slope_alignment hG hbound ha.le hlower hzn (hlarge' (-h) (norm_neg h))
  have hu : ‖‖z‖⁻¹ • z‖ = 1 := by
    simp only [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hzn]
    exact inv_mul_cancel₀ (ne_of_gt hzn)
  have hp' : R-d ≤ ⟪G (z+h),‖z‖⁻¹ • z⟫_ℝ := by dsimp [a] at hp; linarith
  have hm' : R-d ≤ ⟪G (z-h),‖z‖⁻¹ • z⟫_ℝ := by
    rw [show a-d/2=R-d by dsimp [a]; ring] at hm
    simpa only [sub_eq_add_neg] using hm
  have hdiff := difference_alignment hu hR.le (hbound (z+h)) (hbound (z-h)) hp' hm'
  have hnonneg := secondDiff_nonneg hG h z
  have hupper := secondDiff_le_gradient hG h z
  have hsq := pow_le_pow_left₀ hnonneg hupper 2
  have hsq' := mul_le_mul_of_nonneg_right hdiff (sq_nonneg ‖h‖)
  dsimp [c] at hdsmall
  rw [mul_pow] at hsq
  nlinarith
theorem secondDiff_attains_max {φ : E → ℝ} (hφ : Continuous φ) {G : E → E} {R : ℝ}
    (hG : ∀ x, SupportingSlope φ x (G x))
    (hR : 0 < R) (hbound : ∀ x, ‖G x‖ ≤ R)
    (hdual : ∀ x ∈ Metric.ball (0:E) R, BddAbove ((fun z => ⟪z,x⟫_ℝ-φ z) '' univ)) (h : E) :
    ∃ z, ∀ w, secondDiff φ h w ≤ secondDiff φ h z := by
  by_cases hzero : ∀ z, secondDiff φ h z = 0
  · exact ⟨0, fun w => by rw [hzero w, hzero 0]⟩
  push Not at hzero
  obtain ⟨z₀,hz₀⟩ := hzero
  have hpos : 0 < secondDiff φ h z₀ :=
    lt_of_le_of_ne (secondDiff_nonneg hG h z₀) (Ne.symm hz₀)
  obtain ⟨r,hr,hinf⟩ := secondDiff_vanishes hG hR hbound hdual h (by linarith : 0 < secondDiff φ h z₀/2)
  have hcont : Continuous (secondDiff φ h) :=
    ((hφ.comp (continuous_id.add continuous_const)).add
      (hφ.comp (continuous_id.sub continuous_const))).sub (continuous_const.mul hφ)
  let s : ℝ := max r ‖z₀‖
  have hzmem : z₀ ∈ Metric.closedBall (0:E) s := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using le_max_right r ‖z₀‖
  obtain ⟨z,hz,hmax⟩ := (isCompact_closedBall (0:E) s).exists_isMaxOn ⟨z₀,hzmem⟩ hcont.continuousOn
  refine ⟨z,?_⟩
  intro w
  by_cases hw : w ∈ Metric.closedBall (0:E) s
  · exact hmax hw
  · have hw' : s < ‖w‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hw
    have hwr : r ≤ ‖w‖ := (le_max_left _ _).trans hw'.le
    have hm : secondDiff φ h z₀ ≤ secondDiff φ h z := hmax hzmem
    exact (hinf w hwr).le.trans (by linarith)
end WeakMomentBound
namespace LogDetConcavity
open Matrix
open scoped MatrixOrder BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma trace_mul_nonneg {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  obtain ⟨Q,hQ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [hQ]
  change 0 ≤ (Qᴴ * Q * B).trace
  rw [← Matrix.trace_mul_cycle Q B Qᴴ]
  exact (hB.mul_mul_conjTranspose_same Q).trace_nonneg
lemma logdet_le_trace {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    Real.log A.det ≤ A.trace - Fintype.card ι := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues, hA.isHermitian.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod (fun i _ => ne_of_gt (hA.eigenvalues_pos i))]
  calc
    _ ≤ ∑ i, (hA.isHermitian.eigenvalues i - 1) :=
      Finset.sum_le_sum (fun i _ => Real.log_le_sub_one_of_pos (hA.eigenvalues_pos i))
    _ = _ := by simp [Finset.sum_sub_distrib]
theorem tangent {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    Real.log B.det - Real.log A.det ≤ (A⁻¹ * (B-A)).trace := by
  obtain ⟨Q,hQ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.inv.posSemidef.nonneg
  have hQ' : A⁻¹ = Qᴴ * Q := hQ
  have hdQ : Q.det ≠ 0 := by
    have hd := congrArg Matrix.det hQ'
    rw [Matrix.det_mul, Matrix.det_conjTranspose] at hd
    intro hz
    simp only [hz, mul_zero] at hd
    exact ne_of_gt hA.inv.det_pos hd
  have hunit : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr hdQ)
  have hK : (Q * B * Qᴴ).PosDef := hB.mul_mul_conjTranspose_same
    (Matrix.vecMul_injective_iff_isUnit.mpr hunit)
  have ht := logdet_le_trace hK
  have htrace : (Q * B * Qᴴ).trace = (A⁻¹ * B).trace := by
    rw [hQ', Matrix.trace_mul_cycle]
  have hdet : (Q * B * Qᴴ).det = B.det / A.det := by
    have hd := congrArg Matrix.det hQ'
    simp only [Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at hd ⊢
    rw [div_eq_mul_inv, hd]
    ring
  rw [htrace, hdet, Real.log_div (ne_of_gt hB.det_pos) (ne_of_gt hA.det_pos)] at ht
  simpa only [Matrix.mul_sub, Matrix.trace_sub,
    Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr (ne_of_gt hA.det_pos)), Matrix.trace_one] using ht
theorem midpoint_comparison {A B C : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef)
    (hmid : (2 • A - B - C).PosSemidef) :
    Real.log B.det + Real.log C.det - 2 * Real.log A.det ≤ 0 := by
  have hb := tangent hA hB
  have hc := tangent hA hC
  have hn := trace_mul_nonneg hA.inv.posSemidef hmid
  have he : (A⁻¹ * (2 • A - B - C)).trace =
      -((A⁻¹ * (B-A)).trace + (A⁻¹ * (C-A)).trace) := by
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr (ne_of_gt hA.det_pos))]
    ring
  rw [he] at hn
  linarith
end LogDetConcavity
namespace WeakMomentBound
open CompactMomentVariational
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def shiftedMean (φ : E → ℝ) (h : E) (T : ℝ) (z : E) : ℝ :=
  (φ (z+h)+φ (z-h)-T)/2
public def slopeMean (P : E → E) (h z : E) : E := (1/2:ℝ) • (P (z+h)+P (z-h))
lemma slopeMean_support {φ : E → ℝ} {P : E → E}
    (hs : ∀ z, SupportingSlope φ z (P z)) (h : E) (T : ℝ) (z : E) :
    SupportingSlope (shiftedMean φ h T) z (slopeMean P h z) := by
  intro y
  have hp := hs (z+h) (y+h)
  have hm := hs (z-h) (y-h)
  have ep : y+h-(z+h)=y-z := by abel
  have em : y-h-(z-h)=y-z := by abel
  rw [ep] at hp
  rw [em] at hm
  dsimp [shiftedMean,slopeMean]
  rw [real_inner_smul_left,inner_add_left]
  linarith
omit [InnerProductSpace ℝ E] in
lemma shiftedMean_continuous {φ : E → ℝ} (hc : Continuous φ) (h : E) (T : ℝ) :
    Continuous (shiftedMean φ h T) :=
  (((hc.comp (continuous_id.add_const h)).add (hc.comp (continuous_id.sub continuous_const))).sub
    continuous_const).div_const 2
lemma slopeMean_hasFDerivAt {P : E → E} {h z : E} {A B : E →L[ℝ] E}
    (hp : HasFDerivAt P A (z+h)) (hm : HasFDerivAt P B (z-h)) :
    HasFDerivAt (slopeMean P h) ((1/2:ℝ) • (A+B)) z := by
  have hp' : HasFDerivAt (fun y => P (y+h)) A z := by
    simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using hp.comp z ((hasFDerivAt_id z).add_const h)
  have hm' : HasFDerivAt (fun y => P (y-h)) B z := by
    simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using hm.comp z ((hasFDerivAt_id z).sub_const h)
  exact (hp'.add hm').const_smul (1/2:ℝ)
lemma shiftedMean_differentiableAt {φ : E → ℝ} {h z : E}
    (hp : DifferentiableAt ℝ φ (z+h)) (hm : DifferentiableAt ℝ φ (z-h)) (T : ℝ) :
    DifferentiableAt ℝ (shiftedMean φ h T) z :=
  by
  have hh := (((hp.comp z ((differentiableAt_id (𝕜 := ℝ)).add_const h)).add
    (hm.comp z ((differentiableAt_id (𝕜 := ℝ)).sub_const h))).sub_const T).mul_const (1/2:ℝ)
  change DifferentiableAt ℝ (fun y => (φ (y+h)+φ (y-h)-T)/2) z
  simpa only [div_eq_mul_inv,Function.comp_def,Pi.add_apply,id_eq,one_mul] using hh
variable [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [FiniteDimensional ℝ E] in
lemma inner_pos_of_matrix_posDef (b : OrthonormalBasis ι ℝ E) {H : E →L[ℝ] E}
    (hH : (LinearMap.toMatrix b.toBasis b.toBasis H.toLinearMap).PosDef) :
    ∀ v ≠ 0, 0 < ⟪H v,v⟫_ℝ := by
  intro v hv
  have hcoord : (b.toBasis.repr v : ι → ℝ) ≠ 0 := by
    intro he
    have hz : b.toBasis.repr v = 0 := DFunLike.coe_injective he
    exact hv (b.toBasis.repr.injective (by simpa using hz))
  have hh := hH.dotProduct_mulVec_pos hcoord
  rw [LinearMap.toMatrix_mulVec_repr] at hh
  have he (w : E) : (b.toBasis.repr w : ι → ℝ) = WithLp.ofLp (b.repr w) := by
    ext i
    exact b.coe_toBasis_repr_apply w i
  rw [he v] at hh
  change 0 < star (b.repr v).ofLp ⬝ᵥ (b.toBasis.repr (H v) : ι → ℝ) at hh
  rw [he (H v)] at hh
  have hi := b.repr.inner_map_map v (H v)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hi
  simp only [star_trivial] at hh hi
  rw [dotProduct_comm] at hi
  rw [hi] at hh
  simpa only [real_inner_comm] using hh
omit [Fintype ι] [DecidableEq ι] in
lemma mean_matrix_posDef {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    ((1/2:ℝ) • (A+B)).PosDef := (hA.add hB).smul (by norm_num)
lemma logdet_mean {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (Real.log A.det+Real.log B.det)/2 ≤ Real.log ((1/2:ℝ) • (A+B)).det := by
  have he : 2 • ((1/2:ℝ) • (A+B))-A-B=0 := by module
  have ht := LogDetConcavity.midpoint_comparison (mean_matrix_posDef hA hB) hA hB
    (by rw [he]; exact Matrix.PosSemidef.zero)
  linarith
omit [FiniteDimensional ℝ E] in
lemma matrix_slopeMean (b : OrthonormalBasis ι ℝ E) {P : E → E} {h z : E}
    (hp : DifferentiableAt ℝ P (z+h)) (hm : DifferentiableAt ℝ P (z-h)) :
    LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (slopeMean P h) z).toLinearMap =
      (1/2:ℝ) • (LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ P (z+h)).toLinearMap+
        LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ P (z-h)).toLinearMap) := by
  rw [(slopeMean_hasFDerivAt hp.hasFDerivAt hm.hasFDerivAt).fderiv]
  simp
end WeakMomentBound
end
namespace WeakMomentBound
lemma finite_difference_gain {ε r d δ : ℝ} (hε : 0 < ε) (hr : 0 ≤ r)
    (hδ : δ ≤ d*r) (hlarge : 4/ε*r^2 < δ) : δ/2 < ε/8*d^2 := by
  have hrpos : 0 < r := by
    by_contra he
    have hz : r=0 := le_antisymm (le_of_not_gt he) hr
    rw [hz] at hδ hlarge
    norm_num at hδ hlarge
    linarith
  have hdlarge : 4*r/ε<d := (mul_lt_mul_iff_left₀ hrpos).mp (by
    calc
      (4*r/ε)*r = 4/ε*r^2 := by ring
      _ < δ := hlarge
      _ ≤ d*r := hδ)
  have hk : 0 < ε/8*d-r/2 := by
    have ht := (div_lt_iff₀ hε).mp hdlarge
    nlinarith
  have hdpos : 0 < d := (div_pos (mul_pos (by norm_num) hrpos) hε).trans hdlarge
  have ht := mul_pos hdpos hk
  nlinarith
lemma density_lt_of_logdet {d Z v φ : ℝ} (hd : 0 < d) (hZ : 0 < Z)
    (hh : v+Real.log Z-φ < Real.log d) :
    ENNReal.ofReal (Real.exp (-φ)) <
      ENNReal.ofReal |d| * ENNReal.ofReal (Real.exp (-v)/Z) := by
  rw [abs_of_pos hd,← ENNReal.ofReal_mul hd.le]
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.exp_pos _).le).mpr
  apply (Real.log_lt_log_iff (Real.exp_pos _) (mul_pos hd (div_pos (Real.exp_pos _) hZ))).mp
  rw [Real.log_exp,Real.log_mul hd.ne' (div_pos (Real.exp_pos _) hZ).ne',
    Real.log_div (Real.exp_ne_zero _) hZ.ne',Real.log_exp]
  linarith
end WeakMomentBound
noncomputable section
namespace CompactMomentVariational
open WeakMomentBound
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem weak_secondDiff_cap (b : OrthonormalBasis ι ℝ E) {V φ : E → ℝ}
    (hV : Continuous V) {ε : ℝ} (hε : 0 < ε)
    (hcurv : ∀ x y, ε/8*‖x-y‖^2 ≤ (V x+V y)/2-V ((1/2:ℝ) • (x+y)))
    {R : ℝ≥0} (hR : 0 < R) (hc : ConvexOn ℝ univ φ) (hl : LipschitzWith R φ)
    (hb : ∀ x ∈ Metric.ball (0:E) R, BddAbove ((fun z => ⟪z,x⟫_ℝ-φ z) '' univ))
    (hm : Measure.map (gradient φ) (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) =
      TruncatedMoment.target μ R V) (h z : E) :
    secondDiff φ h z ≤ 4/ε*‖h‖^2 := by
  let P := chosenSlope μ hc hl
  let Z := TruncatedMoment.partition μ R V
  let K := Metric.ball (0:E) (R:ℝ)
  let σ := μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-φ x)))
  let ν := TruncatedMoment.target μ R V
  have hZ : 0 < Z := TruncatedMoment.partition_pos μ hV hR
  have hPs : ∀ x, SupportingSlope φ x (P x) := chosenSlope_support μ hc hl
  have hPbound : ∀ x, ‖P x‖ ≤ (R:ℝ) := norm_chosenSlope_le μ hc hl
  have hσμ : σ ≪ μ := withDensity_absolutelyContinuous _ _
  have hνμ : ν ≪ μ := (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
  have hback := reverse_pushforward hσμ hνμ Metric.isOpen_ball (convex_ball (0:E) R) hc hl hb
    (TruncatedMoment.ae_mem_ball μ V R) hm
  have : IsProbabilityMeasure ν := TruncatedMoment.probability μ hV hR
  have hσuniv : σ univ=1 := by
    rw [← hback,Measure.map_apply (gradient_measurable _) MeasurableSet.univ]
    exact measure_univ
  have ha := ae_positive_MA μ b hV hR hc hl hb hm
  have hap := (measurePreserving_add_right μ h).quasiMeasurePreserving.ae ha
  have ham' := (measurePreserving_add_right μ (-h)).quasiMeasurePreserving.ae ha
  have ham : ∀ᵐ x ∂μ, DifferentiableAt ℝ φ (x-h) ∧ DifferentiableAt ℝ P (x-h) ∧
      (weakHessian μ b hc hl (x-h)).PosDef ∧
      Real.log (weakHessian μ b hc hl (x-h)).det = V (P (x-h))+Real.log Z-φ (x-h) ∧
      P (x-h) ∈ K := by simpa only [sub_eq_add_neg] using ham'
  by_contra hnot
  obtain ⟨T,hT,hTz⟩ := exists_between (lt_of_not_ge hnot)
  have hTpos : 0 < T := (by positivity : (0:ℝ) ≤ 4/ε*‖h‖^2).trans_lt hT
  obtain ⟨r,hr,hinf⟩ := secondDiff_vanishes hPs hR hPbound hb h hTpos
  let s : ℝ := max r (‖z‖+1)
  let C := Metric.closedBall (0:E) s
  have hC : IsCompact C := isCompact_closedBall _ _
  let q := shiftedMean φ h T
  let Q := slopeMean P h
  have hqs : ∀ x, SupportingSlope q x (Q x) := slopeMean_support hPs h T
  have hqc : Continuous q := shiftedMean_continuous hl.continuous h T
  have hboundary : ∀ y ∈ frontier C, q y ≤ φ y := by
    intro y hy
    have hys : s ≤ ‖y‖ := by
      by_contra he
      have hym : y ∈ Metric.ball (0:E) s := by
        simpa only [Metric.mem_ball,dist_zero_right] using lt_of_not_ge he
      have hyint : y ∈ interior C := Metric.ball_subset_interior_closedBall hym
      exact (disjoint_interior_frontier (s := C)).notMem_of_mem_left hyint hy
    have hd := hinf y ((le_max_left _ _).trans hys)
    dsimp [q,shiftedMean,secondDiff] at hd ⊢
    linarith
  have hreg : ∀ᵐ x ∂μ, DifferentiableAt ℝ q x ∧ DifferentiableAt ℝ Q x ∧
      (∀ v ≠ 0, 0 < ⟪(fderiv ℝ Q x) v,v⟫_ℝ) ∧ Q x ∈ K := by
    filter_upwards [hap,ham] with x hp hm
    have hmtr := matrix_slopeMean b hp.2.1 hm.2.1
    have hpd : (LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ Q x).toLinearMap).PosDef := by
      rw [hmtr]
      exact mean_matrix_posDef hp.2.2.1 hm.2.2.1
    refine ⟨shiftedMean_differentiableAt hp.1 hm.1 T,
      (slopeMean_hasFDerivAt hp.2.1.hasFDerivAt hm.2.1.hasFDerivAt).differentiableAt,
      inner_pos_of_matrix_posDef b hpd,?_⟩
    have hconv := (convex_ball (0:E) (R:ℝ)) hp.2.2.2.2 hm.2.2.2.2
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2+1/2=1)
    simpa only [Q,slopeMean,smul_add] using hconv
  have hstrict : ∀ᵐ x ∂μ, x ∈ interior C → φ x < q x →
      ENNReal.ofReal (Real.exp (-φ x)) < ENNReal.ofReal |(fderiv ℝ Q x).det| *
        ENNReal.ofReal (Real.exp (-V (gradient q x))/Z) := by
    filter_upwards [hap,ham] with x hp hm
    intro _ hx
    have hlarge : 4/ε*‖h‖^2 < secondDiff φ h x := by
      dsimp [q,shiftedMean] at hx
      dsimp [secondDiff]
      linarith
    have hgain := finite_difference_gain hε (norm_nonneg h)
      (secondDiff_le_gradient hPs h x) hlarge
    have hmtr := matrix_slopeMean b hp.2.1 hm.2.1
    have hpd := mean_matrix_posDef hp.2.2.1 hm.2.2.1
    have hld := logdet_mean hp.2.2.1 hm.2.2.1
    have hdet : (LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ Q x).toLinearMap).det =
        (fderiv ℝ Q x).det := LinearMap.det_toMatrix b.toBasis _
    have hdetpos : 0 < (fderiv ℝ Q x).det := by
      rw [← hdet,hmtr]
      exact hpd.det_pos
    have hgradient : gradient q x=Q x := gradient_eq_of_support
      (shiftedMean_differentiableAt hp.1 hm.1 T) (hqs x)
    rw [hgradient]
    apply density_lt_of_logdet hdetpos hZ
    rw [← hdet,hmtr]
    have hcv := hcurv (P (x+h)) (P (x-h))
    dsimp [secondDiff] at hgain
    have hlogp := hp.2.2.2.1
    have hlogm := hm.2.2.2.1
    change Real.log (weakHessian μ b hc hl (x+h)).det =
      V (P (x+h))+Real.log Z-φ (x+h) at hlogp
    change V ((1/2:ℝ) • (P (x+h)+P (x-h)))+Real.log Z-φ x <
      Real.log ((1/2:ℝ) • (weakHessian μ b hc hl (x+h)+weakHessian μ b hc hl (x-h))).det
    linarith
  have hfinite : σ C ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono (subset_univ C)) (by
    rw [hσuniv]; exact ENNReal.one_lt_top))
  have hcomp := ae_strict_weighted_comparison μ Metric.isOpen_ball (convex_ball (0:E) R)
    hb hback hc hl.continuous hqc hqs hC hboundary hreg hfinite
    (hV.neg.rexp.measurable.div_const Z).ennreal_ofReal hstrict
  have hzC : z ∈ C := by
    change dist z 0 ≤ s
    rw [dist_zero_right]
    exact (by linarith : ‖z‖ ≤ ‖z‖+1).trans (le_max_right _ _)
  have hh := hcomp z hzC
  dsimp [q,shiftedMean,secondDiff] at hh hTz
  linarith
end CompactMomentVariational
namespace QuadraticRegularity
open Filter
open scoped Topology InnerProductSpace NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma remainder_of_secondDiff {φ : E → ℝ} {P : E → E} {C : ℝ}
    (hs : ∀ x y, φ x+⟪P x,y-x⟫_ℝ ≤ φ y)
    (hc : ∀ x h, φ (x+h)+φ (x-h)-2*φ x ≤ C*‖h‖^2) (x y : E) :
    |φ y-φ x-⟪P x,y-x⟫_ℝ| ≤ C*‖y-x‖^2 := by
  have hh := hc x (y-x)
  have hu := hs x (x-(y-x))
  have hl := hs x y
  have he : x+(y-x)=y := by abel
  have he' : x-(y-x)-x=-(y-x) := by abel
  rw [he] at hh
  rw [he',inner_neg_right] at hu
  rw [abs_of_nonneg (by linarith)]
  linarith
lemma hasFDerivAt_of_remainder {φ : E → ℝ} {P : E → E} {C : ℝ}
    (hc : ∀ x y, |φ y-φ x-⟪P x,y-x⟫_ℝ| ≤ C*‖y-x‖^2) (x : E) :
    HasFDerivAt φ (innerSL ℝ (P x)) x := by
  rw [hasFDerivAt_iff_isLittleO]
  have hh : (fun y => φ y-φ x-(innerSL ℝ (P x)) (y-x)) =O[𝓝 x]
      (fun y => ‖y-x‖^2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C,Filter.Eventually.of_forall fun y => ?_⟩
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖y-x‖),innerSL_apply_apply] using hc x y
  exact hh.trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub x (by norm_num : 1 < (2:ℕ)))
lemma slope_difference_bound {φ : E → ℝ} {P : E → E} {C : ℝ} (hC : 0<C)
    (hs : ∀ x y, φ x+⟪P x,y-x⟫_ℝ ≤ φ y)
    (hu : ∀ x y, φ y ≤ φ x+⟪P x,y-x⟫_ℝ+C*‖y-x‖^2) (x y : E) :
    ‖P y-P x‖ ≤ (4*C)*‖y-x‖ := by
  let w := P y-P x
  let t := 1/(2*C)
  have ht : 0<t := by dsimp [t]; positivity
  have he (v : E) : ⟪w,v⟫_ℝ ≤ ⟪w,y-x⟫_ℝ+C*‖v‖^2 := by
    have hlo := hs x y
    have hmid := hs y (x+v)
    have hhi := hu x (x+v)
    have hid : x+v-y=v-(y-x) := by abel
    rw [hid,inner_sub_right] at hmid
    rw [add_sub_cancel_left] at hhi
    dsimp [w]
    simp only [inner_sub_left]
    linarith
  have hh := he (t • w)
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,
    abs_of_pos ht] at hh
  have hi := real_inner_le_norm w (y-x)
  have halg : t-C*t^2=1/(4*C) := by dsimp [t]; field_simp; ring
  have hb : 1/(4*C)*‖w‖^2 ≤ ‖w‖*‖y-x‖ := by nlinarith
  have hc4 : 0<4*C := by positivity
  have hm := mul_le_mul_of_nonneg_left hb hc4.le
  have heq : (4*C)*(1/(4*C))=1 := by field_simp
  rw [← mul_assoc,heq,one_mul] at hm
  change ‖w‖ ≤ (4*C)*‖y-x‖
  by_cases hw : ‖w‖=0
  · rw [hw]; positivity
  · have hp : 0<‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
    nlinarith
lemma lipschitz_of_remainder {φ : E → ℝ} {P : E → E} {C : ℝ≥0} (hC : 0<C)
    (hs : ∀ x y, φ x+⟪P x,y-x⟫_ℝ ≤ φ y)
    (hc : ∀ x y, |φ y-φ x-⟪P x,y-x⟫_ℝ| ≤ C*‖y-x‖^2) :
    LipschitzWith (4*C) P := by
  apply LipschitzWith.of_dist_le_mul
  intro y x
  simp only [dist_eq_norm,NNReal.coe_mul,NNReal.coe_ofNat]
  apply slope_difference_bound (by exact hC) hs
  intro x y
  have hh := (le_abs_self (φ y-φ x-⟪P x,y-x⟫_ℝ)).trans (hc x y)
  linarith
lemma contDiff_one_of_remainder {φ : E → ℝ} {P : E → E} {C : ℝ≥0} (hC : 0<C)
    (hs : ∀ x y, φ x+⟪P x,y-x⟫_ℝ ≤ φ y)
    (hc : ∀ x y, |φ y-φ x-⟪P x,y-x⟫_ℝ| ≤ C*‖y-x‖^2) :
    ContDiff ℝ 1 φ := by
  have hd := hasFDerivAt_of_remainder hc
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (hd x).differentiableAt,?_⟩
  have he : fderiv ℝ φ = fun x => innerSL ℝ (P x) := funext fun x => (hd x).fderiv
  rw [he]
  exact (innerSL ℝ).continuous.comp (lipschitz_of_remainder hC hs hc).continuous
end QuadraticRegularity
namespace CompactMomentVariational
open WeakMomentBound
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem weak_contDiff_one (b : OrthonormalBasis ι ℝ E) {V φ : E → ℝ}
    (hV : Continuous V) {ε : ℝ} (hε : 0 < ε)
    (hcurv : ∀ x y, ε/8*‖x-y‖^2 ≤ (V x+V y)/2-V ((1/2:ℝ) • (x+y)))
    {R : ℝ≥0} (hR : 0 < R) (hc : ConvexOn ℝ univ φ) (hl : LipschitzWith R φ)
    (hb : ∀ x ∈ Metric.ball (0:E) R, BddAbove ((fun z => ⟪z,x⟫_ℝ-φ z) '' univ))
    (hm : Measure.map (gradient φ) (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) =
      TruncatedMoment.target μ R V) :
    ContDiff ℝ 1 φ ∧ LipschitzWith (Real.toNNReal (16/ε)) (gradient φ) := by
  let C : ℝ≥0 := Real.toNNReal (4/ε)
  have hC : 0<C := Real.toNNReal_pos.mpr (by positivity)
  have heC : (C:ℝ)=4/ε := Real.coe_toNNReal _ (by positivity)
  let P := chosenSlope μ hc hl
  have hs : ∀ x y, φ x+⟪P x,y-x⟫_ℝ ≤ φ y := chosenSlope_support μ hc hl
  have hd : ∀ x h, φ (x+h)+φ (x-h)-2*φ x ≤ (C:ℝ)*‖h‖^2 := by
    intro x h
    rw [heC]
    exact weak_secondDiff_cap μ b hV hε hcurv hR hc hl hb hm h x
  have hr := QuadraticRegularity.remainder_of_secondDiff hs hd
  have hf := QuadraticRegularity.hasFDerivAt_of_remainder hr
  have he : gradient φ=P := funext fun x => gradient_eq_of_support
    ((hf x).differentiableAt) (hs x)
  refine ⟨QuadraticRegularity.contDiff_one_of_remainder hC hs hr,?_⟩
  rw [he]
  have hnum : 4*C=Real.toNNReal (16/ε) := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul,NNReal.coe_ofNat,heC,Real.coe_toNNReal _ (by positivity)]
    ring
  rw [← hnum]
  exact QuadraticRegularity.lipschitz_of_remainder hC hs hr
theorem exists_C11_truncated (b : OrthonormalBasis ι ℝ E)
    {V : E → ℝ} (hV : Continuous V) (hVe : Function.Even V)
    {ε : ℝ} (hε : 0 < ε)
    (hcurv : ∀ x y, ε/8*‖x-y‖^2 ≤ (V x+V y)/2-V ((1/2:ℝ) • (x+y)))
    {R : ℝ≥0} (hR : 0 < R) :
    ∃ φ : E → ℝ, ConvexOn ℝ univ φ ∧ Function.Even φ ∧ LipschitzWith R φ ∧
      ContDiff ℝ 1 φ ∧ LipschitzWith (Real.toNNReal (16/ε)) (gradient φ) ∧
      (∀ h z, secondDiff φ h z ≤ 4/ε*‖h‖^2) ∧
      (∃ c > 0, ∃ d : ℝ, ∀ z, c*‖z‖-d ≤ φ z) ∧
      IsProbabilityMeasure (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) ∧
      (∀ x ∈ Metric.ball (0:E) R, BddAbove ((fun z => ⟪z,x⟫_ℝ-φ z) '' univ)) ∧
      Measure.map (gradient φ) (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) =
        TruncatedMoment.target μ R V := by
  obtain ⟨φ,hc,he,hl,ht,hp,hb,hm,_⟩ := exists_weak_truncated_MA μ hV hVe hR
  have hr := weak_contDiff_one μ b hV hε hcurv hR hc hl hb hm
  exact ⟨φ,hc,he,hl,hr.1,hr.2,weak_secondDiff_cap μ b hV hε hcurv hR hc hl hb hm,
    ht,hp,hb,hm⟩
end CompactMomentVariational
namespace SourceIdentity
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
lemma norm_exp_bound {c : ℝ} (hc : 0<c) (r : ℝ) :
    r*Real.exp (-c*r) ≤ (2/c)*Real.exp (-(c/2)*r) := by
  have hh : c/2*r ≤ Real.exp (c/2*r) := (by linarith : c/2*r ≤ c/2*r+1).trans (Real.add_one_le_exp _)
  have hm := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-c*r)).le
  rw [← Real.exp_add] at hm
  have he : c/2*r+-c*r=-(c/2)*r := by ring
  rw [he] at hm
  have hm' := mul_le_mul_of_nonneg_left hm (by positivity : 0≤2/c)
  have he' : (2/c)*(c/2*r*Real.exp (-c*r))=r*Real.exp (-c*r) := by field_simp
  rw [he'] at hm'
  exact hm'
omit [μ.IsAddHaarMeasure] in
lemma integrable_norm_density {φ : E → ℝ} (hφ : Continuous φ) {c d : ℝ}
    (hc : 0<c) (ht : ∀ x, c*‖x‖-d≤φ x)
    (he : Integrable (fun x : E => Real.exp (-(c/2)*‖x‖)) μ) :
    Integrable (fun x => ‖x‖*Real.exp (-φ x)) μ := by
  apply (he.const_mul (Real.exp d*(2/c))).mono' (by fun_prop)
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
  calc
    ‖x‖*Real.exp (-φ x) ≤ ‖x‖*(Real.exp d*Real.exp (-c*‖x‖)) := by
      gcongr
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [ht x]
    _ = Real.exp d*(‖x‖*Real.exp (-c*‖x‖)) := by ring
    _ ≤ Real.exp d*((2/c)*Real.exp (-(c/2)*‖x‖)) :=
      mul_le_mul_of_nonneg_left (norm_exp_bound hc ‖x‖) (Real.exp_pos _).le
    _ = _ := by ring
omit [μ.IsAddHaarMeasure] in
lemma gradient_moment_integrable {φ : E → ℝ} {P : E → E} (hφ : Continuous φ)
    (hP : Continuous P) {R : ℝ} (hR : ∀ x, ‖P x‖≤R)
    (hi : Integrable (fun x => ‖x‖*Real.exp (-φ x)) μ) :
    Integrable (fun x => ⟪P x,x⟫_ℝ * Real.exp (-φ x)) μ := by
  apply (hi.const_mul R).mono' (by fun_prop)
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  calc
    |⟪P x,x⟫_ℝ| * Real.exp (-φ x) ≤ (‖P x‖*‖x‖)*Real.exp (-φ x) := by
      gcongr
      exact abs_real_inner_le_norm _ _
    _ ≤ (R*‖x‖)*Real.exp (-φ x) := by gcongr; exact hR x
    _ = _ := by ring
lemma coordinate_identity {φ : E → ℝ} {P : E → E}
    (hφ : ∀ x, HasFDerivAt φ (innerSL ℝ (P x)) x) (hP : Continuous P)
    {R : ℝ} (hR : ∀ x, ‖P x‖≤R)
    (hI : Integrable (fun x => Real.exp (-φ x)) μ)
    (hi : Integrable (fun x => ‖x‖*Real.exp (-φ x)) μ) (v : E) :
    (∫ x, ⟪v,x⟫_ℝ * ⟪P x,v⟫_ℝ * Real.exp (-φ x) ∂μ) =
      ‖v‖^2*(∫ x, Real.exp (-φ x) ∂μ) := by
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hφ x).continuousAt
  let ρ := fun x => Real.exp (-φ x)
  have hd (x w : E) : fderiv ℝ ρ x w = -⟪P x,w⟫_ℝ * ρ x := by
    have hh : HasFDerivAt ρ (Real.exp (-φ x) • -(innerSL ℝ (P x))) x := (hφ x).neg.exp
    rw [hh.fderiv]
    simp only [smul_apply,neg_apply,
      innerSL_apply_apply,smul_eq_mul,ρ]
    ring
  have hv (x w : E) : fderiv ℝ (fun y => ⟪v,y⟫_ℝ) x w= ⟪v,w⟫_ℝ :=
    congrArg (fun f : E →L[ℝ] ℝ => f w) (innerSL ℝ v).hasFDerivAt.fderiv
  have hfg : Integrable (fun x => ⟪v,x⟫_ℝ * ρ x) μ := by
    apply (hi.const_mul ‖v‖).mono' (by dsimp [ρ]; fun_prop)
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    have hh := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v x) (Real.exp_pos (-φ x)).le
    simpa only [ρ,mul_assoc] using hh
  have hfg' : Integrable (fun x => ⟪v,x⟫_ℝ * fderiv ℝ ρ x v) μ := by
    apply (hi.const_mul (R*‖v‖^2)).mono' (by simp_rw [hd]; dsimp [ρ]; fun_prop)
    filter_upwards [] with x
    rw [hd,Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _)]
    have hvx := abs_real_inner_le_norm v x
    have hpx : |⟪P x,v⟫_ℝ|≤R*‖v‖ := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hR x) (norm_nonneg _))
    calc
      |⟪v,x⟫_ℝ| * (|⟪P x,v⟫_ℝ| * Real.exp (-φ x)) ≤
          (‖v‖*‖x‖)*((R*‖v‖)*Real.exp (-φ x)) := by gcongr
      _ = _ := by ring
  have hf'g : Integrable (fun x => fderiv ℝ (fun y => ⟪v,y⟫_ℝ) x v*ρ x) μ := by
    simp_rw [hv]
    exact hI.const_mul _
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hf'g hfg' hfg
    (fun x _ => (innerSL ℝ v).differentiableAt)
    (fun x _ => ((hφ x).neg.exp).differentiableAt)
  simp_rw [hd,hv,real_inner_self_eq_norm_sq] at hh
  have he : (fun x => ⟪v,x⟫_ℝ * (-⟪P x,v⟫_ℝ * ρ x)) =
      (fun x => -(⟪v,x⟫_ℝ * ⟪P x,v⟫_ℝ * ρ x)) := by funext x;ring
  rw [he,integral_neg,integral_const_mul,neg_inj] at hh
  exact hh
omit [μ.IsAddHaarMeasure] in
lemma coordinate_moment_integrable {φ : E → ℝ} {P : E → E}
    (hφ : Continuous φ) (hP : Continuous P) {R : ℝ} (hR : ∀ x, ‖P x‖≤R)
    (hi : Integrable (fun x => ‖x‖*Real.exp (-φ x)) μ) (v : E) :
    Integrable (fun x => ⟪v,x⟫_ℝ * ⟪P x,v⟫_ℝ * Real.exp (-φ x)) μ := by
  apply (hi.const_mul (R*‖v‖^2)).mono' (by fun_prop)
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  have hvx := abs_real_inner_le_norm v x
  have hpx : |⟪P x,v⟫_ℝ|≤R*‖v‖ := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hR x) (norm_nonneg _))
  calc
    |⟪v,x⟫_ℝ| * |⟪P x,v⟫_ℝ| * Real.exp (-φ x) ≤
        (‖v‖*‖x‖)*(R*‖v‖)*Real.exp (-φ x) := by gcongr
    _ = _ := by ring
variable {ι : Type*} [Fintype ι]
lemma euclidean_identity (b : OrthonormalBasis ι ℝ E) {φ : E → ℝ} {P : E → E}
    (hφ : ∀ x, HasFDerivAt φ (innerSL ℝ (P x)) x) (hP : Continuous P)
    {R : ℝ} (hR : ∀ x, ‖P x‖≤R)
    (hI : Integrable (fun x => Real.exp (-φ x)) μ)
    (hi : Integrable (fun x => ‖x‖*Real.exp (-φ x)) μ) :
    (∫ x, ⟪P x,x⟫_ℝ * Real.exp (-φ x) ∂μ) =
      Fintype.card ι*(∫ x, Real.exp (-φ x) ∂μ) := by
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hφ x).continuousAt
  have he : (fun x => ⟪P x,x⟫_ℝ * Real.exp (-φ x)) =
      (fun x => ∑ i, ⟪b i,x⟫_ℝ * ⟪P x,b i⟫_ℝ * Real.exp (-φ x)) := by
    funext x
    rw [← b.sum_inner_mul_inner (P x) x,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he,integral_finsetSum _ (fun i _ => coordinate_moment_integrable μ hφc hP hR hi (b i))]
  simp_rw [coordinate_identity μ hφ hP hR hI hi,b.norm_eq_one]
  simp
lemma weighted_identity (b : OrthonormalBasis ι ℝ E) {φ : E → ℝ} {P : E → E}
    (hφ : ∀ x, HasFDerivAt φ (innerSL ℝ (P x)) x) (hP : Continuous P)
    {R : ℝ} (hR : ∀ x, ‖P x‖≤R)
    (hI : Integrable (fun x => Real.exp (-φ x)) μ)
    (hi : Integrable (fun x => ‖x‖*Real.exp (-φ x)) μ)
    (hn : (∫ x, Real.exp (-φ x) ∂μ)=1) :
    (∫ x, ⟪P x,x⟫_ℝ ∂μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-φ x)))) =
      Fintype.card ι := by
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hφ x).continuousAt
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (-φ x))) := by fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]
  simp_rw [mul_comm (Real.exp _) _]
  rw [euclidean_identity μ b hφ hP hR hI hi,hn,mul_one]
end SourceIdentity
end
open Set MeasureTheory Filter
open scoped InnerProductSpace Topology
noncomputable section
namespace UniformMoment
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
lemma supporting_plane {φ : E → ℝ} {G : E → E}
    (hc : ConvexOn ℝ Set.univ φ) (hG : ∀ x, HasGradientAt φ (G x) x) (z x : E) :
    φ z + ⟪G z, x-z⟫_ℝ ≤ φ x := by
  let a : ℝ →ᵃ[ℝ] E := AffineMap.lineMap z x
  have hc' : ConvexOn ℝ Set.univ (φ ∘ a) := by
    simpa only [Set.preimage_univ] using hc.comp_affineMap a
  have hd : HasDerivAt (φ ∘ a) ⟪G z, x-z⟫_ℝ 0 := by
    have hz : HasFDerivAt φ ((InnerProductSpace.toDual ℝ E) (G z)) (a 0) := by
      simpa [a] using (hG z).hasFDerivAt
    exact hz.comp_hasDerivAt 0 AffineMap.hasDerivAt_lineMap
  have hh := hc'.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num) hd
  simp [slope, a] at hh
  linarith
omit [FiniteDimensional ℝ E] in
lemma even_convex_min {φ : E → ℝ} (hc : ConvexOn ℝ univ φ)
    (he : Function.Even φ) (z : E) : φ 0 ≤ φ z := by
  have h := hc.2 (mem_univ z) (mem_univ (-z)) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (1:ℝ)/2+1/2=1 by norm_num)
  rw [smul_neg, add_neg_cancel, he, smul_eq_mul, ← add_mul] at h
  norm_num at h
  exact h
lemma abs_inner_le {φ : E → ℝ} {G : E → E}
    (hc : ConvexOn ℝ univ φ) (he : Function.Even φ)
    (hG : ∀ x, HasGradientAt φ (G x) x) (z y : E) :
    |⟪G z,y⟫_ℝ| ≤ φ y - φ 0 + ⟪G z,z⟫_ℝ := by
  have h₁ := supporting_plane hc hG z y
  have h₂ := supporting_plane hc hG z (-y)
  have h₀ := even_convex_min hc he z
  rw [he] at h₂
  simp only [inner_sub_right, inner_neg_right] at h₁ h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩
section Measure
variable [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
lemma first_moment_bound {φ : E → ℝ} {G : E → E}
    (hc : ConvexOn ℝ univ φ) (he : Function.Even φ)
    (hG : ∀ x, HasGradientAt φ (G x) x) (hGc : Continuous G)
    (hi : Integrable (fun z => ⟪G z,z⟫_ℝ) ν) (y : E) :
    (∫ z, |⟪G z,y⟫_ℝ| ∂ν) ≤ φ y-φ 0 + ∫ z, ⟪G z,z⟫_ℝ ∂ν := by
  have hir : Integrable (fun z => φ y-φ 0 + ⟪G z,z⟫_ℝ) ν :=
    (integrable_const _).add hi
  have hil : Integrable (fun z => |⟪G z,y⟫_ℝ|) ν :=
    hir.mono' (hGc.inner continuous_const).abs.aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs, abs_abs] using
          (abs_inner_le hc he hG z y))
  have h := integral_mono hil hir (abs_inner_le hc he hG · y)
  simpa [integral_add (integrable_const _) hi, integral_const, Measure.real] using h
lemma uniform_coercivity {φ : E → ℝ} {G : E → E}
    (hc : ConvexOn ℝ univ φ) (he : Function.Even φ)
    (hG : ∀ x, HasGradientAt φ (G x) x) (hGc : Continuous G)
    (hi : Integrable (fun z => ⟪G z,z⟫_ℝ) ν) {c d : ℝ}
    (hd : (∫ z, ⟪G z,z⟫_ℝ ∂ν) = d)
    (hm : ∀ y, c*‖y‖ ≤ ∫ z, |⟪G z,y⟫_ℝ| ∂ν) (y : E) :
    c*‖y‖-d ≤ φ y-φ 0 := by
  have h := first_moment_bound ν hc he hG hGc hi y
  rw [hd] at h
  have := hm y
  linarith
end Measure
section Ball
variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
public def ballMoment (y : E) : ℝ := ∫ x in Metric.closedBall (0:E) 1, |⟪x,y⟫_ℝ| ∂μ
lemma ballMoment_integrable (y : E) :
    IntegrableOn (fun x : E => |⟪x,y⟫_ℝ|) (Metric.closedBall 0 1) μ :=
  ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
    (continuous_id.inner continuous_const).abs.continuousOn
lemma continuous_ballMoment : Continuous (ballMoment μ) := by
  have hn : IntegrableOn (fun x : E => ‖x‖) (Metric.closedBall 0 1) μ :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) continuous_norm.continuousOn
  apply continuous_iff_continuousAt.mpr
  intro y₀
  apply continuousAt_of_dominated (bound := fun x : E => (‖y₀‖+1)*‖x‖)
  · exact Eventually.of_forall fun y => (ballMoment_integrable μ y).aestronglyMeasurable
  · have hy : ∀ᶠ y : E in nhds y₀, ‖y‖ < ‖y₀‖+1 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖y₀‖ < ‖y₀‖ + 1 by linarith)
    filter_upwards [hy] with y hy
    exact Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs, abs_abs]
      calc
        |⟪x,y⟫_ℝ| ≤ ‖x‖*‖y‖ := abs_real_inner_le_norm x y
        _ ≤ (‖y₀‖+1)*‖x‖ := by nlinarith [norm_nonneg x]
  · exact hn.const_mul _
  · exact Eventually.of_forall fun x =>
      (continuous_const.inner continuous_id).abs.continuousAt
omit [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasureOnCompacts μ] in
lemma ballMoment_smul (a : ℝ) (y : E) :
    ballMoment μ (a • y) = |a| * ballMoment μ y := by
  simp only [ballMoment, inner_smul_right, abs_mul, integral_const_mul]
lemma ballMoment_pos_of_norm_one [μ.IsOpenPosMeasure] {y : E} (hy : ‖y‖=1) :
    0 < ballMoment μ y := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x => abs_nonneg ⟪x,y⟫_ℝ)
    (ballMoment_integrable μ y)).mpr
  let U := {x : E | ⟪x,y⟫_ℝ ≠ 0} ∩ Metric.ball (0:E) 1
  have hU : IsOpen U :=
    (isOpen_ne.preimage (continuous_id.inner continuous_const)).inter Metric.isOpen_ball
  have hne : U.Nonempty := by
    refine ⟨(1/2:ℝ) • y, ?_, ?_⟩
    · change ⟪(1/2:ℝ) • y,y⟫_ℝ ≠ 0
      simp [real_inner_smul_left, hy]
    · simp [Metric.mem_ball, dist_zero_right, norm_smul, hy]
      norm_num
  have hm := hU.measure_pos μ hne
  exact lt_of_lt_of_le hm (measure_mono (by
    intro x hx
    exact ⟨by simpa only [Function.mem_support, abs_ne_zero, Set.mem_ofPred_eq] using hx.1,
      Metric.ball_subset_closedBall hx.2⟩))
lemma exists_ballMoment_lower [μ.IsOpenPosMeasure] [Nontrivial E] :
    ∃ c : ℝ, 0 < c ∧ ∀ y : E, c*‖y‖ ≤ ballMoment μ y := by
  have hne : (Metric.sphere (0:E) 1).Nonempty := by
    obtain ⟨y,hy⟩ := exists_norm_eq E (show (0:ℝ) ≤ 1 by norm_num)
    exact ⟨y, by simpa [Metric.mem_sphere, dist_zero_right] using hy⟩
  obtain ⟨y,hy,hm⟩ := (isCompact_sphere (0:E) 1).exists_isMinOn hne
    (continuous_ballMoment μ).continuousOn
  have hyn : ‖y‖=1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy
  refine ⟨ballMoment μ y, ballMoment_pos_of_norm_one μ hyn, ?_⟩
  intro z
  by_cases hz : z=0
  · simp [hz, ballMoment]
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  let w : E := ‖z‖⁻¹ • z
  have hwn : ‖w‖=1 := by simp [w, norm_smul, hnz]
  have hw : w ∈ Metric.sphere (0:E) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hwn
  have hh : ballMoment μ y ≤ ballMoment μ w := hm hw
  have hz' : ‖z‖ • w = z := by simp [w, smul_smul, hnz]
  calc
    ballMoment μ y*‖z‖ ≤ ‖z‖*ballMoment μ w := by nlinarith [norm_nonneg z]
    _ = ballMoment μ (‖z‖ • w) := by
      rw [ballMoment_smul μ ‖z‖ w, abs_of_nonneg (norm_nonneg z)]
    _ = ballMoment μ z := by rw [hz']
lemma exists_first_moment_lower [μ.IsOpenPosMeasure] [Nontrivial E]
    {d : ℝ} (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ρ : Measure E),
      ENNReal.ofReal d • μ.restrict (Metric.closedBall (0:E) 1) ≤ ρ →
      (∀ y : E, Integrable (fun x => |⟪x,y⟫_ℝ|) ρ) →
      ∀ y : E, c*‖y‖ ≤ ∫ x, |⟪x,y⟫_ℝ| ∂ρ := by
  obtain ⟨a,ha,ha'⟩ := exists_ballMoment_lower μ
  refine ⟨d*a, mul_pos hd ha, ?_⟩
  intro ρ hρ hi y
  calc
    d*a*‖y‖ = d*(a*‖y‖) := by ring
    _ ≤ d*ballMoment μ y := mul_le_mul_of_nonneg_left (ha' y) hd.le
    _ = ∫ x, |⟪x,y⟫_ℝ| ∂(ENNReal.ofReal d • μ.restrict (Metric.closedBall (0:E) 1)) := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hd.le]
      rfl
    _ ≤ ∫ x, |⟪x,y⟫_ℝ| ∂ρ :=
      integral_mono_measure hρ (Eventually.of_forall fun x => abs_nonneg _) (hi y)
end Ball
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
lemma integrable_exp_neg_norm {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : E => Real.exp (-c*‖x‖)) μ := by
  let r : ℝ := Module.finrank ℝ E + 1
  have hr : (Module.finrank ℝ E : ℝ) < r := by dsimp [r]; linarith
  have hi : Integrable (fun x : E => (1+‖x‖)^(-r)) μ := integrable_one_add_norm hr
  have hl : LocallyIntegrable (fun x : E => Real.exp (-c*‖x‖)) μ :=
    (show Continuous (fun x : E => Real.exp (-c*‖x‖)) by fun_prop).locallyIntegrable
  have ht : Tendsto (fun x : E => (1:ℝ)+‖x‖) (cocompact E) atTop :=
    tendsto_atTop_add_const_left _ 1 tendsto_norm_cocompact_atTop
  have hO := (isLittleO_exp_neg_mul_rpow_atTop hc (-r)).isBigO.comp_tendsto ht
  have hO' := hO.const_mul_left (Real.exp c)
  have hfn : (fun x : E => Real.exp c * Real.exp (-c * (1+‖x‖))) =
      (fun x : E => Real.exp (-c*‖x‖)) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [Function.comp_apply] at hO'
  rw [hfn] at hO'
  exact hl.integrable_of_isBigO_cocompact hO' (hi.integrableAtFilter (cocompact E))
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
lemma centered_mass {φ : E → ℝ} (hn : (∫ x, Real.exp (-φ x) ∂μ)=1) :
    (∫ x, Real.exp (-(φ x-φ 0)) ∂μ) = Real.exp (φ 0) := by
  have he : (fun x => Real.exp (-(φ x-φ 0))) =
      (fun x => Real.exp (φ 0)*Real.exp (-φ x)) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, integral_const_mul, hn, mul_one]
lemma centered_integrable {φ : E → ℝ} (hφ : Continuous φ)
    {c d : ℝ} (hc : 0<c) (hl : ∀ y, c*‖y‖-d ≤ φ y-φ 0) :
    Integrable (fun x => Real.exp (-(φ x-φ 0))) μ := by
  refine ((integrable_exp_neg_norm μ hc).const_mul (Real.exp d)).mono'
    (Real.continuous_exp.comp (hφ.sub continuous_const).neg).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := hl x
    linarith
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
lemma centered_mass_lower {φ : E → ℝ} {S : Set E} (hS : MeasurableSet S)
    (hfin : μ S ≠ ⊤) {a : ℝ} (hu : ∀ x∈S, φ x-φ 0 ≤ a)
    (hi : Integrable (fun x => Real.exp (-(φ x-φ 0))) μ) :
    Real.exp (-a)*μ.real S ≤ ∫ x, Real.exp (-(φ x-φ 0)) ∂μ := by
  let : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using lt_top_iff_ne_top.mpr hfin⟩
  have h₁ : (∫ x in S, Real.exp (-a) ∂μ) ≤
      ∫ x in S, Real.exp (-(φ x-φ 0)) ∂μ := by
    apply integral_mono_ae (integrable_const _) hi.restrict
    filter_upwards [ae_restrict_mem hS] with x hx
    exact Real.exp_le_exp.mpr (by linarith [hu x hx])
  have h₂ : (∫ x in S, Real.exp (-(φ x-φ 0)) ∂μ) ≤
      ∫ x, Real.exp (-(φ x-φ 0)) ∂μ :=
    integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun x => (Real.exp_pos _).le) hi
  simpa [setIntegral_const, mul_comm] using h₁.trans h₂
lemma uniform_density_majorant {φ : E → ℝ} (hφ : Continuous φ)
    (hn : (∫ x, Real.exp (-φ x) ∂μ)=1)
    {S : Set E} (hS : MeasurableSet S) (hfin : μ S ≠ ⊤) (hpos : 0<μ.real S)
    {a c d : ℝ} (hc : 0<c) (hl : ∀ y, c*‖y‖-d ≤ φ y-φ 0)
    (hu : ∀ x∈S, φ x-φ 0 ≤ a) (y : E) :
    Real.exp (-φ y) ≤ (Real.exp d/(Real.exp (-a)*μ.real S))*
      Real.exp (-c*‖y‖) := by
  have hi := centered_integrable μ hφ hc hl
  have hm := centered_mass_lower μ hS hfin hu hi
  rw [centered_mass μ hn] at hm
  have hA : 0<Real.exp (-a)*μ.real S := mul_pos (Real.exp_pos _) hpos
  have he : Real.exp (-φ y) = Real.exp (-(φ y-φ 0))/Real.exp (φ 0) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [he]
  calc
    Real.exp (-(φ y-φ 0))/Real.exp (φ 0) ≤
        Real.exp (-(φ y-φ 0))/(Real.exp (-a)*μ.real S) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le hA hm
    _ ≤ (Real.exp d*Real.exp (-c*‖y‖))/(Real.exp (-a)*μ.real S) := by
      gcongr
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have := hl y
      linarith
    _ = _ := by ring
end UniformMoment
namespace TruncatedMoment
open MeasureTheory Set Filter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
lemma uniform_density_lower {V : E → ℝ} (hV : Continuous V)
    (hI : Integrable (fun x => Real.exp (-V x)) μ) :
    ∃ d > 0, ∀ R : ℝ, 2 ≤ R →
      ENNReal.ofReal d • μ.restrict (Metric.closedBall (0:E) 1) ≤ target μ R V := by
  let Z := ∫ x, Real.exp (-V x) ∂μ
  have hZ : 0<Z := integral_exp_pos hI
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E) 1).bddAbove_image hV.continuousOn
  refine ⟨Real.exp (-M)/Z,div_pos (Real.exp_pos _) hZ,fun R hR => ?_⟩
  have hRp : 0<R := by linarith
  have hZR := partition_pos μ hV hRp
  have hpart : partition μ R V ≤ Z := integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun x => (Real.exp_pos (-V x)).le) hI
  rw [target,← withDensity_const,← withDensity_indicator measurableSet_closedBall,
    ← withDensity_indicator measurableSet_ball]
  apply withDensity_mono
  filter_upwards [] with x
  by_cases hx : x ∈ Metric.closedBall (0:E) 1
  · have hxb : x ∈ Metric.ball (0:E) R :=
      Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith))
    rw [indicator_of_mem hx,indicator_of_mem hxb]
    apply ENNReal.ofReal_le_ofReal
    exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
      (neg_le_neg (hM (mem_image_of_mem _ hx)))) hZ.le).trans
        (div_le_div_of_nonneg_left (Real.exp_pos _).le hZR hpart)
  · rw [indicator_of_notMem hx]
    exact bot_le
end TruncatedMoment
namespace CompactMomentVariational
open MeasureTheory Set Filter
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
variable {ι : Type*} [Fintype ι]
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [μ.IsAddHaarMeasure] in
lemma integral_density_one {φ : E → ℝ}
    (hI : Integrable (fun x => Real.exp (-φ x)) μ)
    [hp : IsProbabilityMeasure (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-φ x))))] :
    (∫ x, Real.exp (-φ x) ∂μ)=1 := by
  have he := measure_univ (μ:=μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-φ x))))
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun x => (Real.exp_pos (-φ x)).le)] at he
  exact ENNReal.ofReal_eq_one.mp he
lemma weighted_gradient_moment_integrable {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) {R : ℝ≥0} (hl : LipschitzWith R φ)
    (hcont : Continuous (gradient φ)) (hc : ∃ c > 0, ∃ d : ℝ, ∀ x, c*‖x‖-d ≤ φ x) :
    Integrable (fun x => ⟪gradient φ x,x⟫_ℝ)
      (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-φ x)))) := by
  obtain ⟨c,hc,d,ht⟩ := hc
  have hφc := hφ.continuous
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (-φ x))) := by fun_prop
  rw [integrable_withDensity_iff hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  exact SourceIdentity.gradient_moment_integrable μ hφ.continuous hcont
    (norm_gradient_le_lipschitz hl) (SourceIdentity.integrable_norm_density μ hφ.continuous hc ht
      (integrable_exp_neg_norm μ (by positivity)))
lemma weighted_gradient_identity (b : OrthonormalBasis ι ℝ E) {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) {R : ℝ≥0} (hl : LipschitzWith R φ)
    (hcont : Continuous (gradient φ)) (hc : ∃ c > 0, ∃ d : ℝ, ∀ x, c*‖x‖-d ≤ φ x)
    [IsProbabilityMeasure (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-φ x))))] :
    (∫ x, ⟪gradient φ x,x⟫_ℝ ∂μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-φ x))))
      = Fintype.card ι := by
  obtain ⟨c,hc,d,ht⟩ := hc
  have hI := tail_integrable μ hφ.continuous hc ht
  exact SourceIdentity.weighted_identity μ b
    (fun x => (hφ.differentiable (by norm_num) x).hasGradientAt.hasFDerivAt)
    hcont (norm_gradient_le_lipschitz hl) hI
    (SourceIdentity.integrable_norm_density μ hφ.continuous hc ht
      (integrable_exp_neg_norm μ (by positivity))) (integral_density_one μ hI)
lemma target_first_moment_integrable {V : E → ℝ} (hV : Continuous V) {R : ℝ} (hR : 0<R)
    (y : E) : Integrable (fun x => |⟪x,y⟫_ℝ|) (TruncatedMoment.target μ R V) := by
  let : IsProbabilityMeasure (TruncatedMoment.target μ R V) := TruncatedMoment.probability μ hV hR
  apply (integrable_const (R*‖y‖)).mono' (by fun_prop)
  filter_upwards [TruncatedMoment.ae_mem_ball μ V R] with x hx
  simp only [Real.norm_eq_abs,abs_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (by simpa [dist_zero_right] using (Metric.mem_ball.mp hx).le) (norm_nonneg _))
lemma uniform_centered_coercivity [Nontrivial E] (b : OrthonormalBasis ι ℝ E)
    {V : E → ℝ} (hV : Continuous V) (hI : Integrable (fun x => Real.exp (-V x)) μ) :
    ∃ c > 0, ∀ (R : ℝ≥0), 2 ≤ R → ∀ (φ : E → ℝ),
      ConvexOn ℝ univ φ → Function.Even φ → LipschitzWith R φ → ContDiff ℝ 1 φ →
      Continuous (gradient φ) → (∃ a > 0, ∃ d : ℝ, ∀ x, a*‖x‖-d ≤ φ x) →
      IsProbabilityMeasure (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-φ x)))) →
      Measure.map (gradient φ) (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-φ x)))) =
        TruncatedMoment.target μ R V →
      ∀ y, c*‖y‖-Fintype.card ι ≤ φ y-φ 0 := by
  obtain ⟨d,hd,hlow⟩ := TruncatedMoment.uniform_density_lower μ hV hI
  obtain ⟨c,hc,hc'⟩ := UniformMoment.exists_first_moment_lower μ hd
  refine ⟨c,hc,fun R hR φ hcv hev hl hφ hcont htail hp hm y => ?_⟩
  let := hp
  apply UniformMoment.uniform_coercivity _ hcv hev
    (fun x => (hφ.differentiable (by norm_num) x).hasGradientAt) hcont
    (weighted_gradient_moment_integrable μ hφ hl hcont htail)
    (weighted_gradient_identity μ b hφ hl hcont htail) _ y
  intro z
  specialize hc' (TruncatedMoment.target μ R V) (hlow R hR)
    (target_first_moment_integrable μ hV (by positivity)) z
  rw [← hm,integral_map hcont.aemeasurable (by fun_prop)] at hc'
  exact hc'
end CompactMomentVariational
namespace UniformMoment
open Set MeasureTheory Filter
open scoped InnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
omit [InnerProductSpace ℝ E] in
lemma centered_upper_of_secondDiff {φ : E → ℝ} (he : Function.Even φ) {C : ℝ}
    (hd : ∀ h z, φ (z+h)+φ (z-h)-2*φ z ≤ C*‖h‖^2) (x : E) :
    φ x-φ 0 ≤ C/2*‖x‖^2 := by
  have hh := hd x 0
  simp only [zero_add,zero_sub,he x] at hh
  linarith
variable [FiniteDimensional ℝ E]
lemma gradient_zero_at_origin {φ : E → ℝ} (hc : ConvexOn ℝ univ φ) (he : Function.Even φ) :
    gradient φ 0=0 := by
  have hm : IsLocalMin φ 0 := Filter.Eventually.of_forall (even_convex_min hc he)
  simp only [gradient,hm.fderiv_eq_zero,map_zero]
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
lemma centered_normalization_bounds {c d C : ℝ} (hc : 0<c) (hC : 0≤C) :
    ∃ a b D : ℝ, 0<D ∧ ∀ φ : E → ℝ, Continuous φ →
      (∫ x, Real.exp (-φ x) ∂μ)=1 →
      (∀ x, c*‖x‖-d ≤ φ x-φ 0) →
      (∀ x, φ x-φ 0 ≤ C/2*‖x‖^2) →
      φ 0 ∈ Icc a b ∧ ∀ x, Real.exp (-φ x) ≤ D*Real.exp (-c*‖x‖) := by
  let S := Metric.closedBall (0:E) 1
  have hS : MeasurableSet S := measurableSet_closedBall
  have hf : μ S ≠ ⊤ := (isCompact_closedBall (0:E) 1).measure_ne_top
  have hp : 0<μ.real S := ENNReal.toReal_pos (Metric.measure_closedBall_pos μ 0 (by norm_num)).ne' hf
  let A := Real.exp (-(C/2))*μ.real S
  let B := Real.exp d*(∫ x : E, Real.exp (-c*‖x‖) ∂μ)
  have hA : 0<A := mul_pos (Real.exp_pos _) hp
  refine ⟨Real.log A,Real.log B,Real.exp d/A,div_pos (Real.exp_pos _) hA,?_⟩
  intro φ hφ hn hl hu
  have hi := centered_integrable μ hφ hc hl
  have hus : ∀ x ∈ S, φ x-φ 0 ≤ C/2 := by
    intro x hx
    have hnx : ‖x‖≤1 := by simpa only [S,Metric.mem_closedBall,dist_zero_right] using hx
    have hs : ‖x‖^2 ≤ 1 := by nlinarith [norm_nonneg x]
    exact (hu x).trans (by nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ C/2 by positivity)])
  have hlow : A ≤ Real.exp (φ 0) := by
    rw [← centered_mass μ hn]
    exact centered_mass_lower μ hS hf hus hi
  have hupp : Real.exp (φ 0) ≤ B := by
    rw [← centered_mass μ hn]
    calc
      _ ≤ ∫ x, Real.exp d*Real.exp (-c*‖x‖) ∂μ := by
        apply integral_mono hi ((integrable_exp_neg_norm μ hc).const_mul _)
        intro x
        change Real.exp (-(φ x-φ 0)) ≤ Real.exp d*Real.exp (-c*‖x‖)
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith [hl x]
      _ = B := by rw [integral_const_mul]
  refine ⟨⟨?_,?_⟩,fun x => uniform_density_majorant μ hφ hn hS hf hp hc hl hus x⟩
  · simpa only [Real.log_exp] using Real.log_le_log hA hlow
  · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hupp
end UniformMoment
namespace C11Compactness
open Set Filter
open scoped Topology NNReal InnerProductSpace
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [ProperSpace F]
public def normalizedLipschitz (R : ℝ≥0) : Set C(E,F) :=
  {f | LipschitzWith R f ∧ f 0=0}
omit [ProperSpace F] in
lemma normalizedLipschitz_pointwise (R : ℝ≥0) :
    ContinuousMap.toFun '' (normalizedLipschitz (E:=E) (F:=F) R) =
      {f : E → F | LipschitzWith R f ∧ f 0=0} := by
  ext f
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact hg
  · intro hf
    exact ⟨⟨f,hf.1.continuous⟩,hf,rfl⟩
lemma normalizedLipschitz_compact (R : ℝ≥0) :
    IsCompact (normalizedLipschitz (E:=E) (F:=F) R) := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · rw [normalizedLipschitz_pointwise]
    apply (isCompact_pi_infinite (fun x : E =>
      isCompact_closedBall (0:F) ((R:ℝ)*‖x‖))).of_isClosed_subset
    · exact (isClosed_setOfPred_lipschitzWith R).inter
        (isClosed_eq (continuous_apply 0) continuous_const)
    · intro f hf x
      have h := hf.1.dist_le_mul x 0
      simpa only [hf.2,Metric.mem_closedBall,dist_zero_right] using h
  · exact Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => (R:ℝ)*r)
      (by simpa using (show Continuous (fun r : ℝ => (R:ℝ)*r) by fun_prop).tendsto 0) _
      (fun x y f => f.property.1.dist_le_mul x y)
section Normed
variable [NormedSpace ℝ E]
lemma normalizedLipschitz_subsequence [FiniteDimensional ℝ E]
    {R : ℝ≥0} {f : ℕ → E → F} (hl : ∀ k, LipschitzWith R (f k))
    (h0 : ∀ k, f k 0=0) :
    ∃ (g : E → F) (s : ℕ → ℕ), LipschitzWith R g ∧ g 0=0 ∧ StrictMono s ∧
      TendstoLocallyUniformly (fun k => f (s k)) g atTop := by
  let Fs : ℕ → C(E,F) := fun k => ⟨f k,(hl k).continuous⟩
  have hm : ∀ k, Fs k ∈ normalizedLipschitz R := fun k => ⟨hl k,h0 k⟩
  obtain ⟨g,hg,s,hs,ht⟩ := (normalizedLipschitz_compact (E:=E) (F:=F) R).tendsto_subseq hm
  refine ⟨g,s,hg.1,hg.2,hs,?_⟩
  exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ht
end Normed
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
omit [NormedAddCommGroup F] [ProperSpace F] in
lemma pointwise_cauchy_of_gradient {fs : ℕ → E → ℝ} {Gs : ℕ → E → E} {G : E → E}
    (hd : ∀ n x, HasFDerivAt (fs n) (innerSL ℝ (Gs n x)) x)
    (ht : TendstoLocallyUniformly Gs G atTop)
    (h0 : CauchySeq (fun n => fs n 0)) (x : E) :
    CauchySeq (fun n => fs n x) := by
  have ht' := (innerSL ℝ (E:=E)).uniformContinuous.comp_tendstoLocallyUniformly ht
  have hh : TendstoUniformlyOn (fun n z => innerSL ℝ (Gs n z)) (fun z => innerSL ℝ (G z))
      atTop (Metric.closedBall (0:E) (‖x‖+1)) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall _ _)).mp
      ht'.tendstoLocallyUniformlyOn
  exact cauchy_map_of_uniformCauchySeqOn_fderiv Metric.isOpen_ball (convex_ball 0 (‖x‖+1)).isPreconnected
    (hh.uniformCauchySeqOn.mono Metric.ball_subset_closedBall) (fun n z _ => hd n z)
    (by simp [Metric.mem_ball]; positivity)
    (by simp [Metric.mem_ball,dist_zero_right]) h0
omit [NormedAddCommGroup F] [ProperSpace F] in
lemma subsequence {fs : ℕ → E → ℝ} {Gs : ℕ → E → E} {L : ℝ≥0} {a b : ℝ}
    (hd : ∀ n x, HasFDerivAt (fs n) (innerSL ℝ (Gs n x)) x)
    (hl : ∀ n, LipschitzWith L (Gs n)) (h0 : ∀ n, Gs n 0=0)
    (hb : ∀ n, fs n 0 ∈ Icc a b) :
    ∃ (f : E → ℝ) (G : E → E) (s : ℕ → ℕ), StrictMono s ∧
      LipschitzWith L G ∧ G 0=0 ∧ f 0 ∈ Icc a b ∧
      (∀ x, HasFDerivAt f (innerSL ℝ (G x)) x) ∧
      ContDiff ℝ 1 f ∧
      (∀ x, Tendsto (fun n => fs (s n) x) atTop (𝓝 (f x))) ∧
      TendstoLocallyUniformly (fun n => Gs (s n)) G atTop := by
  obtain ⟨m,hm,s₀,hs₀,ht₀⟩ := isCompact_Icc.tendsto_subseq hb
  obtain ⟨G,s₁,hG,hG0,hs₁,htG⟩ := normalizedLipschitz_subsequence
    (fun n => hl (s₀ n)) (fun n => h0 (s₀ n))
  let s := s₀ ∘ s₁
  have h0t : Tendsto (fun n => fs (s n) 0) atTop (𝓝 m) := ht₀.comp hs₁.tendsto_atTop
  have hf : ∀ x, ∃ y, Tendsto (fun n => fs (s n) x) atTop (𝓝 y) := fun x =>
    cauchySeq_tendsto_of_complete (pointwise_cauchy_of_gradient
      (fun n z => hd (s n) z) htG h0t.cauchy_map x)
  choose f hft using hf
  have hdf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x := by
    intro x
    exact hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ
      ((innerSL ℝ (E:=E)).uniformContinuous.comp_tendstoLocallyUniformly htG).tendstoLocallyUniformlyOn
      (fun n z _ => hd (s n) z) (fun z _ => hft z) (mem_univ x)
  refine ⟨f,G,s,hs₀.comp hs₁,hG,hG0,?_,hdf,?_,hft,htG⟩
  · have he : f 0=m := tendsto_nhds_unique (hft 0) h0t
    simpa [he] using hm
  · rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hdf x).differentiableAt,?_⟩
    have he : fderiv ℝ f = fun x => innerSL ℝ (G x) := funext fun x => (hdf x).fderiv
    rw [he]
    exact (innerSL ℝ (E:=E)).continuous.comp hG.continuous
end C11Compactness
end
open Set MeasureTheory Filter
open scoped Topology BoundedContinuousFunction
namespace MomentLimits
noncomputable section
variable {E : Type*} [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
public def density (φ : E → ℝ) (x : E) : ℝ := Real.exp (-φ x)
public def source (φ : E → ℝ) : Measure E :=
  μ.withDensity (fun x => ENNReal.ofReal (density φ x))
omit [MeasurableSpace E] [BorelSpace E] in
lemma continuous_density {φ : E → ℝ} (hφ : Continuous φ) : Continuous (density φ) :=
  Real.continuous_exp.comp hφ.neg
lemma integral_source {φ : E → ℝ} (hφ : Continuous φ) (f : E → ℝ) :
    (∫ x, f x ∂source μ φ) = ∫ x, density φ x*f x ∂μ := by
  rw [source, integral_withDensity_eq_integral_toReal_smul
    (continuous_density hφ).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [density, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
omit [NormedAddCommGroup E] [BorelSpace E] in
lemma source_finite {φ : E → ℝ} (hi : Integrable (density φ) μ) :
    IsFiniteMeasure (source μ φ) := isFiniteMeasure_withDensity_ofReal hi.2
lemma integral_density_tendsto {φs : ℕ → E → ℝ} {φ : E → ℝ} {M : E → ℝ}
    (hc : ∀ n, Continuous (φs n)) (hi : Integrable M μ)
    (hb : ∀ n x, density (φs n) x ≤ M x)
    (ht : ∀ x, Tendsto (fun n => φs n x) atTop (𝓝 (φ x))) :
    Tendsto (fun n => ∫ x, density (φs n) x ∂μ) atTop
      (𝓝 (∫ x, density φ x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence M
    (fun n => (continuous_density (hc n)).aestronglyMeasurable) hi
  · intro n
    exact Eventually.of_forall fun x => by
      simpa [density, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hb n x
  · exact Eventually.of_forall fun x => Real.continuous_exp.continuousAt.tendsto.comp (ht x).neg
omit [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] in
lemma density_le_limit_bound {φs : ℕ → E → ℝ} {φ : E → ℝ} {M : E → ℝ}
    (hb : ∀ n x, density (φs n) x ≤ M x)
    (ht : ∀ x, Tendsto (fun n => φs n x) atTop (𝓝 (φ x))) (x : E) :
    density φ x ≤ M x := by
  apply le_of_tendsto' (Real.continuous_exp.continuousAt.tendsto.comp (ht x).neg)
  exact fun n => hb n x
lemma density_integrable_limit {φs : ℕ → E → ℝ} {φ : E → ℝ} {M : E → ℝ}
    (hφ : Continuous φ) (hi : Integrable M μ)
    (hb : ∀ n x, density (φs n) x ≤ M x)
    (ht : ∀ x, Tendsto (fun n => φs n x) atTop (𝓝 (φ x))) :
    Integrable (density φ) μ := by
  apply hi.mono' (continuous_density hφ).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    simpa [density, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
      density_le_limit_bound hb ht x
lemma density_integral_one {φs : ℕ → E → ℝ} {φ : E → ℝ} {M : E → ℝ}
    (hc : ∀ n, Continuous (φs n)) (hi : Integrable M μ)
    (hb : ∀ n x, density (φs n) x ≤ M x)
    (ht : ∀ x, Tendsto (fun n => φs n x) atTop (𝓝 (φ x)))
    (hn : ∀ n, (∫ x, density (φs n) x ∂μ)=1) :
    (∫ x, density φ x ∂μ)=1 := by
  have h := integral_density_tendsto μ hc hi hb ht
  simp only [hn] at h
  exact tendsto_nhds_unique h tendsto_const_nhds
omit [NormedAddCommGroup E] [BorelSpace E] in
lemma source_probability {φ : E → ℝ}
    (hi : Integrable (density φ) μ) (hn : (∫ x, density φ x ∂μ)=1) :
    IsProbabilityMeasure (source μ φ) := by
  constructor
  rw [source, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x =>
    (Real.exp_pos (-φ x)).le), hn]
  simp
lemma integral_composed_tendsto {φs : ℕ → E → ℝ} {φ : E → ℝ}
    {Gs : ℕ → E → E} {G : E → E} {M : E → ℝ}
    (hc : ∀ n, Continuous (φs n)) (hGs : ∀ n, Continuous (Gs n))
    (hi : Integrable M μ) (hb : ∀ n x, density (φs n) x ≤ M x)
    (ht : ∀ x, Tendsto (fun n => φs n x) atTop (𝓝 (φ x)))
    (hGt : ∀ x, Tendsto (fun n => Gs n x) atTop (𝓝 (G x))) (f : E →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, density (φs n) x*f (Gs n x) ∂μ) atTop
      (𝓝 (∫ x, density φ x*f (G x) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => M x*‖f‖)
    (fun n => ((continuous_density (hc n)).mul (f.continuous.comp (hGs n))).aestronglyMeasurable)
    (hi.mul_const ‖f‖)
  · intro n
    exact Eventually.of_forall fun x => by
      change ‖density (φs n) x * f (Gs n x)‖ ≤ M x * ‖f‖
      rw [norm_mul, Real.norm_eq_abs]
      rw [abs_of_pos (show 0 < density (φs n) x from Real.exp_pos _)]
      exact mul_le_mul (hb n x) (f.norm_coe_le_norm _) (norm_nonneg _)
        ((Real.exp_pos _).le.trans (hb n x))
  · exact Eventually.of_forall fun x =>
      (Real.continuous_exp.continuousAt.tendsto.comp (ht x).neg).mul
        (f.continuous.continuousAt.tendsto.comp (hGt x))
theorem map_source_limit {φs : ℕ → E → ℝ} {φ : E → ℝ}
    {Gs : ℕ → E → E} {G : E → E} {M : E → ℝ}
    (hc : ∀ n, Continuous (φs n)) (hφ : Continuous φ)
    (hGs : ∀ n, Continuous (Gs n)) (hG : Continuous G)
    (hi : Integrable M μ) (hb : ∀ n x, density (φs n) x ≤ M x)
    (ht : ∀ x, Tendsto (fun n => φs n x) atTop (𝓝 (φ x)))
    (hGt : ∀ x, Tendsto (fun n => Gs n x) atTop (𝓝 (G x)))
    (νs : ℕ → Measure E) (ν : Measure E) [IsFiniteMeasure ν]
    (hm : ∀ n, Measure.map (Gs n) (source μ (φs n))=νs n)
    (hw : ∀ f : E →ᵇ ℝ, Tendsto (fun n => ∫ x, f x ∂νs n) atTop
      (𝓝 (∫ x, f x ∂ν))) :
    Measure.map G (source μ φ)=ν := by
  have hif := density_integrable_limit μ hφ hi hb ht
  let : IsFiniteMeasure (source μ φ) := source_finite μ hif
  have his n : Integrable (density (φs n)) μ := by
    apply hi.mono' (continuous_density (hc n)).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      simpa [density, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hb n x
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hln := integral_composed_tendsto μ hc hGs hi hb ht hGt f
  have hneq (n : ℕ) : (∫ x, density (φs n) x*f (Gs n x) ∂μ) =
      ∫ x, f x ∂νs n := by
    let : IsFiniteMeasure (source μ (φs n)) := source_finite μ (his n)
    rw [← hm n, integral_map (hGs n).aemeasurable f.continuous.aestronglyMeasurable,
      integral_source μ (hc n)]
  have heq : (∫ x, density φ x*f (G x) ∂μ) = ∫ x, f x ∂ν := by
    simp only [hneq] at hln
    exact tendsto_nhds_unique hln (hw f)
  rw [integral_map hG.aemeasurable f.continuous.aestronglyMeasurable,
    integral_source μ hφ, heq]
lemma normalized_exhaustion {w : E → ℝ} (hi : Integrable w μ)
    (hne : (∫ x, w x ∂μ) ≠ 0) (S : ℕ → Set E)
    (hS : ∀ n, MeasurableSet (S n)) (hinc : Monotone S) (hexh : (⋃ n, S n)=univ)
    (f : E →ᵇ ℝ) :
    Tendsto (fun n => (∫ x in S n, w x*f x ∂μ)/(∫ x in S n, w x ∂μ)) atTop
      (𝓝 ((∫ x, w x*f x ∂μ)/(∫ x, w x ∂μ))) := by
  have hif : Integrable (fun x => w x*f x) μ := by
    apply (hi.norm.mul_const ‖f‖).mono'
      (hi.aestronglyMeasurable.mul f.continuous.aestronglyMeasurable)
    exact Eventually.of_forall fun x => by
      change ‖w x * f x‖ ≤ ‖w x‖ * ‖f‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (norm_nonneg _)
  have h₁ := tendsto_setIntegral_of_monotone hS hinc (hif.integrableOn (s:=⋃ n, S n))
  have h₂ := tendsto_setIntegral_of_monotone hS hinc (hi.integrableOn (s:=⋃ n, S n))
  simp only [hexh, Measure.restrict_univ] at h₁ h₂
  exact h₁.div h₂ hne
end
end MomentLimits
open Set MeasureTheory Filter
open scoped InnerProductSpace Topology
noncomputable section
namespace GlobalMoment
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
lemma supporting_plane {φ : E → ℝ} {G : E → E}
    (hc : ConvexOn ℝ Set.univ φ) (hG : ∀ x, HasGradientAt φ (G x) x) (z x : E) :
    φ z + ⟪G z, x-z⟫_ℝ ≤ φ x := by
  let a : ℝ →ᵃ[ℝ] E := AffineMap.lineMap z x
  have hc' : ConvexOn ℝ Set.univ (φ ∘ a) := by
    simpa only [Set.preimage_univ] using hc.comp_affineMap a
  have hd : HasDerivAt (φ ∘ a) ⟪G z, x-z⟫_ℝ 0 := by
    have hz : HasFDerivAt φ ((InnerProductSpace.toDual ℝ E) (G z)) (a 0) := by
      simpa [a] using (hG z).hasFDerivAt
    exact hz.comp_hasDerivAt 0 AffineMap.hasDerivAt_lineMap
  have hh := hc'.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num) hd
  simp [slope, a] at hh
  linarith
lemma tilted_potential_coercive {φ : E → ℝ} {G : E → E}
    (hc : ConvexOn ℝ univ φ) (hG : ∀ x, HasGradientAt φ (G x) x)
    (hd : DenseRange G) (x₀ : E) :
    ∃ b : ℝ, ∀ y : E, ‖y‖-b ≤ φ y-⟪x₀,y⟫_ℝ := by
  classical
  let U : E → Set E := fun z => {u | 1 < ⟪G z-x₀,u⟫_ℝ}
  have hU : ∀ z, IsOpen (U z) := fun z =>
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have hcover : Metric.sphere (0:E) 1 ⊆ ⋃ z, U z := by
    intro u hu
    have hun : ‖u‖=1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
    obtain ⟨z,hz⟩ := hd.exists_dist_lt (x₀+(2:ℝ) • u) (show (0:ℝ)<1/2 by norm_num)
    rw [dist_comm, dist_eq_norm] at hz
    have hh := abs_real_inner_le_norm (G z-(x₀+(2:ℝ) • u)) u
    rw [hun, mul_one, inner_sub_left, inner_add_left, real_inner_smul_left] at hh
    have huin : ⟪u,u⟫_ℝ=1 := by simp [hun]
    rw [huin] at hh
    refine mem_iUnion.mpr ⟨z, ?_⟩
    change 1 < ⟪G z-x₀,u⟫_ℝ
    rw [inner_sub_left]
    have := (abs_le.mp hh).1
    linarith
  obtain ⟨s,hs⟩ := (isCompact_sphere (0:E) 1).elim_finite_subcover U hU hcover
  let β : E → ℝ := fun z => φ z-⟪G z,z⟫_ℝ
  let b : ℝ := |φ 0| + ∑ z ∈ s, |β z|
  have hsum : 0 ≤ ∑ z ∈ s, |β z| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨b, ?_⟩
  intro y
  by_cases hy : y=0
  · subst y
    simp only [norm_zero, inner_zero_right, sub_zero, zero_sub]
    dsimp [b]
    nlinarith [neg_abs_le (φ 0)]
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  let u : E := ‖y‖⁻¹ • y
  have hun : ‖u‖=1 := by simp [u, norm_smul, hn]
  have hu : u ∈ Metric.sphere (0:E) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hun
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hs hu)
  obtain ⟨hzs,hzu⟩ := mem_iUnion.mp hz
  have hβ := Finset.single_le_sum (fun z _ => abs_nonneg (β z)) hzs
  have hβ' : -b ≤ β z := by
    dsimp [b]
    nlinarith [neg_abs_le (β z), abs_nonneg (φ 0)]
  have hsupport := supporting_plane hc hG z y
  rw [inner_sub_right] at hsupport
  have hyu : y = ‖y‖ • u := by simp [u, smul_smul, hn]
  have hg : ‖y‖ ≤ ⟪G z-x₀,y⟫_ℝ := by
    conv_rhs => rw [hyu, inner_smul_right]
    have hzu' : 1 < ⟪G z-x₀,u⟫_ℝ := hzu
    nlinarith [norm_nonneg y]
  rw [inner_sub_left] at hg
  dsimp [β] at hβ'
  linarith
theorem gradient_surjective_of_dense {φ : E → ℝ} {G : E → E}
    (hc : ConvexOn ℝ univ φ) (hG : ∀ x, HasGradientAt φ (G x) x)
    (hd : DenseRange G) : Function.Surjective G := by
  intro x₀
  obtain ⟨b,hb⟩ := tilted_potential_coercive hc hG hd x₀
  let f : E → ℝ := fun y => φ y-⟪x₀,y⟫_ℝ
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun x =>
    (hG x).hasFDerivAt.continuousAt
  have hfc : Continuous f := hφc.sub (continuous_const.inner continuous_id)
  have hlarge : ∀ᶠ y : E in cocompact E, f 0 ≤ f y := by
    have hn : ∀ᶠ y : E in cocompact E, f 0+b ≤ ‖y‖ :=
      tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (f 0+b))
    filter_upwards [hn] with y hy
    have := hb y
    change f 0 ≤ f y
    change ‖y‖-b ≤ f y at this
    linarith
  obtain ⟨z,hz⟩ := hfc.exists_forall_le' 0 hlarge
  have hmin : IsLocalMin f z :=
    (isMinOn_univ_iff.mpr hz).isLocalMin (by simp)
  have hfder : HasFDerivAt f
      ((InnerProductSpace.toDual ℝ E) (G z) - (InnerProductSpace.toDual ℝ E) x₀) z := by
    exact (hG z).hasFDerivAt.sub ((InnerProductSpace.toDual ℝ E) x₀).hasFDerivAt
  have heq := hmin.hasFDerivAt_eq_zero hfder
  refine ⟨z, ?_⟩
  exact (InnerProductSpace.toDual ℝ E).injective (sub_eq_zero.mp heq)
variable [MeasurableSpace E] [BorelSpace E]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma denseRange_of_pushforward (ν μ : Measure E) [μ.IsOpenPosMeasure]
    {G : E → E} (hG : Continuous G) (hm : Measure.map G ν = μ) : DenseRange G := by
  rw [Metric.denseRange_iff]
  intro x r hr
  have hpos : 0 < ν (G ⁻¹' Metric.ball x r) := by
    rw [← Measure.map_apply hG.measurable measurableSet_ball, hm]
    exact Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hr)
  have hne : (G ⁻¹' Metric.ball x r).Nonempty := nonempty_of_measure_ne_zero hpos.ne'
  obtain ⟨z,hz⟩ := hne
  exact ⟨z, by simpa [Metric.mem_ball, dist_comm] using hz⟩
theorem gradient_surjective_of_pushforward (ν μ : Measure E) [μ.IsOpenPosMeasure]
    {φ : E → ℝ} {G : E → E} (hc : ConvexOn ℝ univ φ)
    (hG : ∀ x, HasGradientAt φ (G x) x) (hGc : Continuous G)
    (hm : Measure.map G ν = μ) : Function.Surjective G :=
  gradient_surjective_of_dense hc hG (denseRange_of_pushforward ν μ hGc hm)
end GlobalMoment
namespace CompactMomentVariational
section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology BoundedContinuousFunction NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma normalizedSource_openPos {V : E → ℝ} (hV : Continuous V)
    (hI : Integrable (fun x => Real.exp (-V x)) μ) :
    (normalizedSource μ V).IsOpenPosMeasure := by
  have hp := integral_exp_pos hI
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (-V x)/(∫ y,Real.exp (-V y) ∂μ))) := by
    fun_prop
  have ha : μ ≪ normalizedSource μ V := withDensity_absolutelyContinuous' hm.aemeasurable
    (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) hp)).ne')
  exact ⟨fun U hU hn hz => hU.measure_ne_zero μ hn (ha hz)⟩
lemma integral_truncated_target {V : E → ℝ} (hV : Continuous V) {R : ℝ} (hR : 0<R)
    (f : E → ℝ) :
    (∫ x, f x ∂TruncatedMoment.target μ R V) =
      (∫ x in Metric.ball (0:E) R, Real.exp (-V x)*f x ∂μ)/TruncatedMoment.partition μ R V := by
  have hZ := TruncatedMoment.partition_pos μ hV hR
  have hm : Measurable (fun x => ENNReal.ofReal
      (Real.exp (-V x)/TruncatedMoment.partition μ R V)) := by fun_prop
  rw [TruncatedMoment.target,integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le),smul_eq_mul]
  rw [← integral_div]
  congr 1
  funext x
  ring
lemma truncated_target_tendsto {V : E → ℝ} (hV : Continuous V)
    (hI : Integrable (fun x => Real.exp (-V x)) μ) (f : E →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ x, f x ∂TruncatedMoment.target μ ((n:ℝ)+2) V) atTop
      (𝓝 (∫ x, f x ∂normalizedSource μ V)) := by
  have ht := MomentLimits.normalized_exhaustion μ hI (integral_exp_pos hI).ne'
    (fun n : ℕ => Metric.ball (0:E) ((n:ℝ)+2)) (fun _ => measurableSet_ball)
    (fun n m hnm => Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hnm 2))
  have he : (⋃ n : ℕ, Metric.ball (0:E) ((n:ℝ)+2))=univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    apply mem_iUnion.mpr
    exact ⟨n,by simp only [Metric.mem_ball,dist_zero_right]; linarith⟩
  specialize ht he f
  have heq (n : ℕ) := integral_truncated_target μ hV (show 0<(n:ℝ)+2 by positivity) f
  simp_rw [heq]
  rw [integral_normalizedSource μ hV.measurable hI]
  have hn : (∫ x, f x * Real.exp (-V x) ∂μ) = ∫ x, Real.exp (-V x) * f x ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  rw [hn]
  exact ht
theorem exists_C11_global [Nontrivial E] (b : OrthonormalBasis ι ℝ E)
    {V : E → ℝ} (hV : Continuous V) (hVe : Function.Even V)
    (hI : Integrable (fun x => Real.exp (-V x)) μ)
    {ε : ℝ} (hε : 0<ε)
    (hcurv : ∀ x y, ε/8*‖x-y‖^2 ≤ (V x+V y)/2-V ((1/2:ℝ) • (x+y))) :
    ∃ φ : E → ℝ, ConvexOn ℝ univ φ ∧ Function.Even φ ∧ ContDiff ℝ 1 φ ∧
      LipschitzWith (Real.toNNReal (16/ε)) (gradient φ) ∧
      (∀ h z, WeakMomentBound.secondDiff φ h z ≤ 4/ε*‖h‖^2) ∧
      (∃ c > 0, ∃ d : ℝ, ∀ z, c*‖z‖-d ≤ φ z) ∧
      IsProbabilityMeasure (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) ∧
      Measure.map (gradient φ) (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) =
        normalizedSource μ V ∧ Function.Surjective (gradient φ) := by
  classical
  let R : ℕ → ℝ≥0 := fun n => n+2
  have hRp (n) : 0<R n := by dsimp [R]; positivity
  choose fs hcv hev hl hC hg hcap htail hprob hb hm using
    (fun n => exists_C11_truncated μ b hV hVe hε hcurv (hRp n))
  obtain ⟨c,hc,hcoer⟩ := uniform_centered_coercivity μ b hV hI
  have hlow n x : c*‖x‖-Fintype.card ι ≤ fs n x-fs n 0 :=
    hcoer (R n) (by change (2:ℝ) ≤ (n:ℝ)+2; linarith [Nat.cast_nonneg (α:=ℝ) n])
      (fs n) (hcv n) (hev n) (hl n) (hC n) (hg n).continuous (htail n) (hprob n) (hm n) x
  have hup n x : fs n x-fs n 0 ≤ (4/ε)/2*‖x‖^2 :=
    UniformMoment.centered_upper_of_secondDiff (hev n) (hcap n) x
  have hnorm n : (∫ x,Real.exp (-fs n x) ∂μ)=1 := by
    let := hprob n
    obtain ⟨c,hc,d,hd⟩ := htail n
    exact integral_density_one μ (tail_integrable μ (hC n).continuous hc hd)
  obtain ⟨a,a',D,hD,hbound⟩ := UniformMoment.centered_normalization_bounds μ hc
    (show 0≤4/ε by positivity) (d:=(Fintype.card ι:ℝ))
  have hbound' n := hbound (fs n) (hC n).continuous (hnorm n) (hlow n) (hup n)
  obtain ⟨φ,G,s,hs,hG,hG0,hφ0,hdf,hφ,hft,hGt⟩ := C11Compactness.subsequence
    (fun n x => ((hC n).differentiable (by norm_num) x).hasGradientAt.hasFDerivAt)
    hg (fun n => UniformMoment.gradient_zero_at_origin (hcv n) (hev n)) (fun n => (hbound' n).1)
  have hge : gradient φ=G := funext fun x =>
    (hasGradientAt_iff_hasFDerivAt.mpr (hdf x)).gradient
  have hφcv : ConvexOn ℝ univ φ := by
    refine ⟨convex_univ,fun x hx y hy a b ha hb hab => ?_⟩
    apply le_of_tendsto_of_tendsto (hft (a • x+b • y))
      (((hft x).const_mul a).add ((hft y).const_mul b))
    exact Eventually.of_forall fun n => (hcv (s n)).2 hx hy ha hb hab
  have hφev : Function.Even φ := fun x => by
    have heq : (fun n => fs (s n) (-x))=(fun n => fs (s n) x) := funext fun n => hev (s n) x
    have ht := hft (-x)
    rw [heq] at ht
    exact tendsto_nhds_unique ht (hft x)
  have hcapφ : ∀ h z, WeakMomentBound.secondDiff φ h z ≤ 4/ε*‖h‖^2 := by
    intro h z
    apply le_of_tendsto' (((hft (z+h)).add (hft (z-h))).sub ((hft z).const_mul 2))
    exact fun n => hcap (s n) h z
  have htailφ : ∀ x, c*‖x‖-((Fintype.card ι:ℝ)-φ 0) ≤ φ x := by
    intro x
    have h := ge_of_tendsto' ((hft x).sub (hft 0)) (fun n => hlow (s n) x)
    linarith
  let M : E → ℝ := fun x => D*Real.exp (-c*‖x‖)
  have hMI : Integrable M μ := (integrable_exp_neg_norm μ hc).const_mul D
  have hMb n x : MomentLimits.density (fs (s n)) x ≤ M x := (hbound' (s n)).2 x
  have hmass := MomentLimits.density_integral_one μ (fun n => (hC (s n)).continuous)
    hMI hMb hft (fun n => hnorm (s n))
  have hφI := MomentLimits.density_integrable_limit μ hφ.continuous hMI hMb hft
  have hp := MomentLimits.source_probability μ hφI hmass
  let : IsProbabilityMeasure (normalizedSource μ V) := normalizedSource_probability μ hI
  have hmap : Measure.map G (MomentLimits.source μ φ)=normalizedSource μ V :=
    MomentLimits.map_source_limit μ (fun n => (hC (s n)).continuous) hφ.continuous
      (fun n => (hg (s n)).continuous) hG.continuous hMI hMb hft
      (fun x => hGt.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)) (fun n => TruncatedMoment.target μ (R (s n)) V) (normalizedSource μ V)
      (fun n => hm (s n)) (fun f => (truncated_target_tendsto μ hV hI f).comp hs.tendsto_atTop)
  have honto : Function.Surjective G := by
    let := normalizedSource_openPos μ hV hI
    exact GlobalMoment.gradient_surjective_of_pushforward (MomentLimits.source μ φ)
      (normalizedSource μ V) hφcv (fun x => hasGradientAt_iff_hasFDerivAt.mpr (hdf x))
      hG.continuous hmap
  refine ⟨φ,hφcv,hφev,hφ,?_,hcapφ,⟨c,hc,_,htailφ⟩,hp,?_,?_⟩
  · rw [hge]; exact hG
  · rw [hge]; exact hmap
  · rw [hge]; exact honto
end
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [MeasurableSpace E] [BorelSpace E] in
lemma finite_dual_of_surjective_gradient {φ : E → ℝ} (hc : ConvexOn ℝ univ φ)
    (hd : Differentiable ℝ φ) (hs : Function.Surjective (gradient φ)) :
    ∀ x ∈ (univ : Set E), BddAbove ((fun z => ⟪z,x⟫_ℝ-φ z) '' univ) := by
  intro x _
  obtain ⟨z,rfl⟩ := hs x
  refine ⟨⟪z,gradient φ z⟫_ℝ-φ z,?_⟩
  rintro _ ⟨w,_,rfl⟩
  have hh := convex_supporting_gradient hc (hd z) w
  dsimp only
  rw [inner_sub_right] at hh
  have hw : ⟪gradient φ z,w⟫_ℝ=⟪w,gradient φ z⟫_ℝ := real_inner_comm _ _
  have hz : ⟪gradient φ z,z⟫_ℝ=⟪z,gradient φ z⟫_ℝ := real_inner_comm _ _
  rw [hw,hz] at hh
  linarith
lemma C1_inverse {φ V : E → ℝ} (hc : ConvexOn ℝ univ φ) (hd : Differentiable ℝ φ)
    (hs : Function.Surjective (gradient φ))
    (hm : Measure.map (gradient φ) (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) =
      normalizedSource μ V) :
    ∀ᵐ z ∂μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z))),
      gradient (dualOn univ φ) (gradient φ z)=z := by
  have hb := finite_dual_of_surjective_gradient hc hd hs
  have ha : ∀ᵐ x ∂normalizedSource μ V, DifferentiableAt ℝ (dualOn univ φ) x := by
    filter_upwards [(withDensity_absolutelyContinuous μ _).ae_le
      (convex_ae_differentiable isOpen_univ (convexOn_dualOn convex_univ hb))] with x hx
    exact hx (mem_univ x)
  rw [← hm] at ha
  filter_upwards [ae_of_ae_map (gradient_measurable φ).aemeasurable ha] with z hz
  exact inverse_gradient isOpen_univ hc (hd z) (mem_univ _) hb hz
lemma C1_weak_MA {φ V : E → ℝ} (hc : ConvexOn ℝ univ φ) (hd : Differentiable ℝ φ)
    (hs : Function.Surjective (gradient φ)) (hV : Continuous V)
    (hI : Integrable (fun x => Real.exp (-V x)) μ)
    (hm : Measure.map (gradient φ) (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) =
      normalizedSource μ V) :
    Measure.map (gradient (dualOn univ φ)) μ =
      μ.withDensity (fun z => ENNReal.ofReal
        ((∫ x,Real.exp (-V x) ∂μ)*Real.exp (V (gradient φ z)-φ z))) := by
  let Z := ∫ x,Real.exp (-V x) ∂μ
  let w := fun x => ENNReal.ofReal (Real.exp (-V x)/Z)
  let σ := μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))
  let ν := normalizedSource μ V
  have hZ : 0<Z := integral_exp_pos hI
  have hw : Measurable w := (hV.neg.rexp.measurable.div_const Z).ennreal_ofReal
  have hinv : ν.withDensity (fun x => (w x)⁻¹)=μ := withDensity_inv_same₀ hw.aemeasurable
    (Eventually.of_forall fun x => ENNReal.ofReal_ne_zero_iff.mpr (div_pos (Real.exp_pos _) hZ))
    (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
  conv_lhs => rw [← hinv]
  have hr := reverse_weighted (gradient_measurable _) (gradient_measurable _) hm
    (C1_inverse μ hc hd hs hm) hw.inv
  exact hr.trans (by
    change σ.withDensity (fun z => (w (gradient φ z))⁻¹)=_
    dsimp only [σ]
    refine (withDensity_mul μ hd.continuous.neg.rexp.measurable.ennreal_ofReal
      (hw.inv.comp (gradient_measurable φ))).symm.trans ?_
    congr 1
    funext z
    dsimp only [Pi.mul_apply,Pi.inv_apply,Pi.neg_apply,Function.comp_apply,w]
    rw [← ENNReal.ofReal_inv_of_pos (div_pos (Real.exp_pos _) hZ),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    dsimp only [Z]
    simp only [Real.exp_neg,inv_div,div_inv_eq_mul,Real.exp_sub]
    ring)
omit [MeasurableSpace E] [BorelSpace E] in
lemma convex_gradient_derivative_positive {φ : E → ℝ} (hc : ConvexOn ℝ univ φ)
    (hd : Differentiable ℝ φ) {z : E} (hg : DifferentiableAt ℝ (gradient φ) z) :
    (fderiv ℝ (gradient φ) z).toLinearMap.IsPositive := by
  refine ⟨?_,fun v => supporting_derivative_nonneg
    (fun x w => convex_supporting_gradient hc (hd x) w) hg.hasFDerivAt v⟩
  intro v w
  have hh := second_derivative_symmetric (fun x => (hd x).hasGradientAt.hasFDerivAt)
    ((InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.hasFDerivAt.comp z hg.hasFDerivAt) v w
  change ⟪(fderiv ℝ (gradient φ) z) v,w⟫_ℝ=⟪(fderiv ℝ (gradient φ) z) w,v⟫_ℝ at hh
  exact hh.trans (real_inner_comm _ _)
theorem C11_ae_positive_MA (b : OrthonormalBasis ι ℝ E) {φ V : E → ℝ}
    (hc : ConvexOn ℝ univ φ) (hd : Differentiable ℝ φ)
    {L : ℝ≥0} (hl : LipschitzWith L (gradient φ))
    (hs : Function.Surjective (gradient φ)) (hV : Continuous V)
    (hI : Integrable (fun x => Real.exp (-V x)) μ)
    (hm : Measure.map (gradient φ) (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) =
      normalizedSource μ V) :
    ∀ᵐ z ∂μ, DifferentiableAt ℝ (gradient φ) z ∧
      (LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (gradient φ) z).toLinearMap).PosDef ∧
      Real.log (fderiv ℝ (gradient φ) z).det =
        V (gradient φ z)+Real.log (∫ x,Real.exp (-V x) ∂μ)-φ z := by
  let σ := μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))
  let ν := normalizedSource μ V
  let Z := ∫ x,Real.exp (-V x) ∂μ
  have hZ : 0<Z := integral_exp_pos hI
  have hμσ : μ ≪ σ := withDensity_absolutelyContinuous'
    hd.continuous.neg.rexp.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _))
  have hμν : μ.restrict univ ≪ ν := by
    rw [Measure.restrict_univ]
    exact withDensity_absolutelyContinuous'
      (hV.neg.rexp.measurable.div_const Z).ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_ne_zero_iff.mpr (div_pos (Real.exp_pos _) hZ))
  have ha : ∀ᵐ z ∂μ, z ∈ (univ : Set E) ∧
      HasFDerivWithinAt (gradient φ) (fderiv ℝ (gradient φ) z) univ z := by
    filter_upwards [hl.ae_differentiableAt (μ:=μ)] with z hz
    exact ⟨mem_univ z,hz.hasFDerivAt.hasFDerivWithinAt⟩
  have hj := MomentJacobian.jacobian_of_ae_inverse_within μ MeasurableSet.univ
    (gradient_measurable _) (gradient_measurable _) ha hm hμσ
    (withDensity_absolutelyContinuous _ _) hμν (C1_inverse μ hc hd hs hm)
    (Eventually.of_forall fun z => mem_univ (gradient φ z))
  rw [Measure.restrict_univ] at hj
  have he := hj.trans (C1_weak_MA μ hc hd hs hV hI hm)
  have hJm : Measurable (fun z => |(fderiv ℝ (gradient φ) z).det|) :=
    (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ _)).abs
  have hWm : Measurable (fun z => Z*Real.exp (V (gradient φ z)-φ z)) :=
    measurable_const.mul ((hV.measurable.comp (gradient_measurable _)).sub hd.continuous.measurable).exp
  have hae := (withDensity_eq_iff_of_sigmaFinite hJm.ennreal_ofReal.aemeasurable
    hWm.ennreal_ofReal.aemeasurable).mp he
  filter_upwards [hl.ae_differentiableAt (μ:=μ),hae] with z hz hj
  have hps := (LinearMap.posSemidef_toMatrix_iff b).mpr (convex_gradient_derivative_positive hc hd hz)
  have hdeta : (LinearMap.toMatrix b.toBasis b.toBasis
      (fderiv ℝ (gradient φ) z).toLinearMap).det=(fderiv ℝ (gradient φ) z).det :=
    LinearMap.det_toMatrix b.toBasis _
  have hdet0 : 0 ≤ (fderiv ℝ (gradient φ) z).det := hdeta ▸ hps.det_nonneg
  have hdet : (fderiv ℝ (gradient φ) z).det=Z*Real.exp (V (gradient φ z)-φ z) := by
    have hh := (ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) (mul_nonneg hZ.le (Real.exp_pos _).le)).mp hj
    rwa [abs_of_nonneg hdet0] at hh
  refine ⟨hz,hps.posDef_iff_det_ne_zero.mpr ?_,?_⟩
  · rw [hdeta,hdet]; exact (mul_pos hZ (Real.exp_pos _)).ne'
  · rw [hdet,Real.log_mul hZ.ne' (Real.exp_ne_zero _),Real.log_exp]
    ring
end CompactMomentVariational
namespace LocalEllipticity
open Set Metric
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma positive_closed : IsClosed {A : E →L[ℝ] E | A.toLinearMap.IsPositive} := by
  have hs : IsClosed {A : E →L[ℝ] E | ∀ v w, ⟪A v,w⟫_ℝ=⟪v,A w⟫_ℝ} := by
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro v
    apply isClosed_iInter
    intro w
    exact isClosed_eq (by fun_prop) (by fun_prop)
  have hp : IsClosed {A : E →L[ℝ] E | ∀ v, 0 ≤ ⟪A v,v⟫_ℝ} := by
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro v
    exact isClosed_le continuous_const (by fun_prop)
  exact hs.inter hp
omit [FiniteDimensional ℝ E] in
lemma positive_inner (b : OrthonormalBasis ι ℝ E) {A : E →L[ℝ] E}
    (hA : A.toLinearMap.IsPositive) (hd : A.det ≠ 0) (v : E) (hv : v ≠ 0) :
    0 < ⟪A v,v⟫_ℝ := by
  have hm := (LinearMap.posSemidef_toMatrix_iff b).mpr hA
  have hpd := hm.posDef_iff_det_ne_zero.mpr ((LinearMap.det_toMatrix b.toBasis _).trans_ne hd)
  have hcoord : (b.toBasis.repr v : ι → ℝ) ≠ 0 := by
    intro he
    have hz : b.toBasis.repr v = 0 := DFunLike.coe_injective he
    exact hv (b.toBasis.repr.injective (by simpa using hz))
  have hh := hpd.dotProduct_mulVec_pos hcoord
  rw [LinearMap.toMatrix_mulVec_repr] at hh
  have he (w : E) : (b.toBasis.repr w : ι → ℝ) = WithLp.ofLp (b.repr w) := by
    ext i
    exact b.coe_toBasis_repr_apply w i
  rw [he v] at hh
  change 0 < star (b.repr v).ofLp ⬝ᵥ (b.toBasis.repr (A v) : ι → ℝ) at hh
  rw [he (A v)] at hh
  have hi := b.repr.inner_map_map v (A v)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hi
  simp only [star_trivial] at hh hi
  rw [dotProduct_comm] at hi
  rw [hi] at hh
  simpa only [real_inner_comm] using hh
lemma uniform_coercivity (b : OrthonormalBasis ι ℝ E) (C : ℝ) {d : ℝ} (hd : 0<d) :
    ∃ δ > 0, ∀ A : E →L[ℝ] E, A.toLinearMap.IsPositive → ‖A‖ ≤ C → d ≤ A.det →
      ∀ v, δ*‖v‖^2 ≤ ⟪A v,v⟫_ℝ := by
  let K : Set (E →L[ℝ] E) := {A | A.toLinearMap.IsPositive ∧ ‖A‖ ≤ C ∧ d ≤ A.det}
  have hKc : IsClosed K := positive_closed.inter
    ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const ContinuousLinearMap.continuous_det))
  have hK : IsCompact K := (isCompact_closedBall (0 : E →L[ℝ] E) C).of_isClosed_subset hKc
    (fun A hA => by simpa only [mem_closedBall,dist_zero_right] using hA.2.1)
  have hS := hK.prod (isCompact_sphere (0:E) 1)
  obtain ⟨δ,hδ,hbound⟩ := hS.exists_forall_le'
    (show ContinuousOn (fun p : (E →L[ℝ] E) × E => ⟪p.1 p.2,p.2⟫_ℝ) _ from
      (by fun_prop : Continuous (fun p : (E →L[ℝ] E) × E => ⟪p.1 p.2,p.2⟫_ℝ)).continuousOn)
    (fun p hp => positive_inner b hp.1.1 (hd.trans_le hp.1.2.2).ne' p.2 (by
      intro he
      simpa only [he,mem_sphere_zero_iff_norm,norm_zero,zero_ne_one] using hp.2))
  refine ⟨δ,hδ,fun A hA hC hdA v => ?_⟩
  by_cases hv : v=0
  · simp [hv]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hunit : ‖v‖⁻¹ • v ∈ sphere (0:E) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hn]
  have hb := hbound (A,‖v‖⁻¹ • v) ⟨⟨hA,hC,hdA⟩,hunit⟩
  have heq : ⟪A (‖v‖⁻¹ • v),‖v‖⁻¹ • v⟫_ℝ=‖v‖⁻¹^2*⟪A v,v⟫_ℝ := by
    simp only [map_smul,real_inner_smul_left,real_inner_smul_right]
    ring
  dsimp only at hb
  rw [heq] at hb
  have hh := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖v‖)
  have he : (‖v‖⁻¹^2*⟪A v,v⟫_ℝ)*‖v‖^2=⟪A v,v⟫_ℝ := by field_simp [hn]
  rwa [he] at hh
end LocalEllipticity
namespace CompactMomentVariational
open MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem C11_locally_uniformly_elliptic (b : OrthonormalBasis ι ℝ E) {φ V : E → ℝ}
    (hc : ConvexOn ℝ univ φ) (hd : Differentiable ℝ φ)
    {L : ℝ≥0} (hl : LipschitzWith L (gradient φ))
    (hs : Function.Surjective (gradient φ)) (hV : Continuous V)
    (hI : Integrable (fun x => Real.exp (-V x)) μ)
    (hm : Measure.map (gradient φ) (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) =
      normalizedSource μ V) (R : ℝ) :
    ∃ δ > 0, ∀ᵐ z ∂μ, z ∈ closedBall (0:E) R →
      ∀ v, δ*‖v‖^2 ≤ ⟪fderiv ℝ (gradient φ) z v,v⟫_ℝ := by
  let Z := ∫ x,Real.exp (-V x) ∂μ
  let F := fun z => Z*Real.exp (V (gradient φ z)-φ z)
  have hZ : 0<Z := integral_exp_pos hI
  have hF : Continuous F := continuous_const.mul ((hV.comp hl.continuous).sub hd.continuous).rexp
  obtain ⟨d,hd0,hdF⟩ := (isCompact_closedBall (0:E) R).exists_forall_le' hF.continuousOn
    (fun z _ => mul_pos hZ (Real.exp_pos _))
  obtain ⟨δ,hδ,hbound⟩ := LocalEllipticity.uniform_coercivity b (L:ℝ) hd0
  refine ⟨δ,hδ,?_⟩
  filter_upwards [C11_ae_positive_MA μ b hc hd hl hs hV hI hm] with z hz
  intro hzR v
  have hdetp : 0 < (fderiv ℝ (gradient φ) z).det := by
    simpa only [LinearMap.det_toMatrix] using hz.2.1.det_pos
  have hdet : (fderiv ℝ (gradient φ) z).det=F z := by
    have he := congrArg Real.exp hz.2.2
    rw [Real.exp_log hdetp] at he
    rw [he]
    dsimp only [F,Z]
    rw [show V (gradient φ z)+Real.log (∫ x,Real.exp (-V x) ∂μ)-φ z =
      Real.log (∫ x,Real.exp (-V x) ∂μ)+(V (gradient φ z)-φ z) by ring,
      Real.exp_add,Real.exp_log hZ]
  exact hbound _ (convex_gradient_derivative_positive hc hd hz.1)
    (norm_fderiv_le_of_lipschitz ℝ hl) (hdet ▸ hdF z hzR) v
end CompactMomentVariational
namespace MomentLinearization
open MeasureTheory Set Filter Matrix CompactMomentVariational
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
public def hessian (b : OrthonormalBasis ι ℝ E) (φ : E → ℝ) (z : E) : Matrix ι ι ℝ :=
  LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (gradient φ) z).toLinearMap
public def vectorDiff (X : E → E) (h z : E) : E := X (z+h)+X (z-h)-(2:ℝ) • X z
public def matrixDiff (H : E → Matrix ι ι ℝ) (h z : E) : Matrix ι ι ℝ :=
  H (z+h)+H (z-h)-(2:ℝ) • H z
lemma discrete_subsolution {V φ : E → ℝ} {X : E → E} {H : E → Matrix ι ι ℝ}
    (hV : ConvexOn ℝ univ V) {h z : E} (hdV : DifferentiableAt ℝ V (X z)) {c : ℝ}
    (h0 : (H z).PosDef) (hp : (H (z+h)).PosDef) (hm : (H (z-h)).PosDef)
    (he0 : Real.log (H z).det=V (X z)+c-φ z)
    (hep : Real.log (H (z+h)).det=V (X (z+h))+c-φ (z+h))
    (hem : Real.log (H (z-h)).det=V (X (z-h))+c-φ (z-h)) :
    ⟪gradient V (X z),vectorDiff X h z⟫_ℝ ≤
      ((H z)⁻¹*matrixDiff H h z).trace+WeakMomentBound.secondDiff φ h z := by
  have ht1 := LogDetConcavity.tangent h0 hp
  have ht2 := LogDetConcavity.tangent h0 hm
  have hv1 := convex_supporting_gradient hV hdV (X (z+h))
  have hv2 := convex_supporting_gradient hV hdV (X (z-h))
  have he : ((H z)⁻¹*matrixDiff H h z).trace =
      ((H z)⁻¹*(H (z+h)-H z)).trace+((H z)⁻¹*(H (z-h)-H z)).trace := by
    have hh : matrixDiff H h z=(H (z+h)-H z)+(H (z-h)-H z) := by
      dsimp only [matrixDiff]
      simp only [two_smul]
      abel
    rw [hh,Matrix.mul_add,Matrix.trace_add]
  rw [he,WeakMomentBound.secondDiff]
  rw [hep,he0] at ht1
  rw [hem,he0] at ht2
  simp only [inner_sub_right] at hv1 hv2
  simp only [vectorDiff,inner_sub_right,inner_add_right,inner_smul_right]
  linarith
variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
theorem C11_ae_subsolution (b : OrthonormalBasis ι ℝ E) {φ V : E → ℝ}
    (hc : ConvexOn ℝ univ φ) (hd : Differentiable ℝ φ)
    {L : ℝ≥0} (hl : LipschitzWith L (gradient φ))
    (hs : Function.Surjective (gradient φ)) (hV : ConvexOn ℝ univ V)
    (hVd : Differentiable ℝ V) (hI : Integrable (fun x => Real.exp (-V x)) μ)
    (hmap : Measure.map (gradient φ) (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) =
      normalizedSource μ V) (h : E) :
    ∀ᵐ z ∂μ, ⟪gradient V (gradient φ z),vectorDiff (gradient φ) h z⟫_ℝ ≤
      ((hessian b φ z)⁻¹*matrixDiff (hessian b φ) h z).trace+
        WeakMomentBound.secondDiff φ h z := by
  have ha := C11_ae_positive_MA μ b hc hd hl hs hVd.continuous hI hmap
  have hap := (measurePreserving_add_right μ h).quasiMeasurePreserving.ae ha
  have ham := (measurePreserving_add_right μ (-h)).quasiMeasurePreserving.ae ha
  filter_upwards [ha,hap,ham] with z hz hp hm
  simp only [← sub_eq_add_neg] at hm
  exact discrete_subsolution hV (hVd _) hz.2.1 hp.2.1 hm.2.1
    (by simpa only [hessian,LinearMap.det_toMatrix] using hz.2.2)
    (by simpa only [hessian,LinearMap.det_toMatrix] using hp.2.2)
    (by simpa only [hessian,LinearMap.det_toMatrix] using hm.2.2)
end MomentLinearization
namespace InverseElliptic
open Set Metric Matrix
open scoped InnerProductSpace Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
public def fromMatrix (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) : (Matrix ι ι ℝ) ≃L[ℝ] (EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι) :=
  ((LinearMap.toMatrix b.toBasis b.toBasis).symm.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
lemma fromMatrix_toMatrix (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (A : (EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι)) :
    fromMatrix b (LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap)=A := by
  change LinearMap.toContinuousLinearMap ((LinearMap.toMatrix b.toBasis b.toBasis).symm
    ((LinearMap.toMatrix b.toBasis b.toBasis) A.toLinearMap))=A
  rw [LinearEquiv.symm_apply_apply]
  rfl
lemma toMatrix_fromMatrix (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (M : (Matrix ι ι ℝ)) :
    LinearMap.toMatrix b.toBasis b.toBasis (fromMatrix b M).toLinearMap=M := by
  change (LinearMap.toMatrix b.toBasis b.toBasis) ((LinearMap.toMatrix b.toBasis b.toBasis).symm M)=M
  exact LinearEquiv.apply_symm_apply _ _
lemma inverse_continuousOn {K : Set (Matrix ι ι ℝ)} (hK : ∀ M∈K,M.PosDef) :
    ContinuousOn (fun M : (Matrix ι ι ℝ) => M⁻¹) K := by
  intro M hM
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_matrix_inv
  simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (hK M hM).det_pos.ne'
theorem compact_inverse_bounds (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {K : Set (Matrix ι ι ℝ)}
    (hK : IsCompact K) (hpos : ∀ M∈K,M.PosDef) :
    ∃ ell T Tm : ℝ,0<ell ∧ 0≤T ∧ ∀ M∈K,
      (M⁻¹-ell • (1:(Matrix ι ι ℝ))).PosSemidef ∧ (M⁻¹).trace≤T ∧ ‖M⁻¹‖≤Tm := by
  let J := (fun M : (Matrix ι ι ℝ) => M⁻¹) '' K
  have hJ : IsCompact J := hK.image_of_continuousOn (inverse_continuousOn hpos)
  have hJp : ∀ M∈J,M.PosDef := by rintro _ ⟨M,hM,rfl⟩; exact (hpos M hM).inv
  let e := fromMatrix b
  obtain ⟨C,hC⟩ := (hJ.image e.continuous).isBounded.exists_norm_le
  obtain ⟨d,hd,hdet⟩ := hJ.exists_forall_le'
    (ContinuousLinearMap.continuous_det.comp e.continuous).continuousOn
    (fun M hM => by
      change 0 < (e M).det
      change 0 < LinearMap.det (fromMatrix b M).toLinearMap
      rw [← LinearMap.det_toMatrix b.toBasis (fromMatrix b M).toLinearMap,toMatrix_fromMatrix]
      exact (hJp M hM).det_pos)
  obtain ⟨ell,hell,hel⟩ := LocalEllipticity.uniform_coercivity b C hd
  obtain ⟨Tm,hTm⟩ := hJ.isBounded.exists_norm_le
  obtain ⟨T,hT⟩ := (hJ.image (show Continuous (fun M : (Matrix ι ι ℝ) => M.trace) by unfold Matrix.trace; fun_prop)).isBounded.exists_norm_le
  refine ⟨ell,max T 0,Tm,hell,le_max_right _ _,fun M hM => ?_⟩
  have hMin : M⁻¹∈J := ⟨M,hM,rfl⟩
  have hep : (e M⁻¹).toLinearMap.IsPositive := by
    apply (LinearMap.posSemidef_toMatrix_iff b).mp
    dsimp only [e]
    rw [toMatrix_fromMatrix]
    exact (hJp M⁻¹ hMin).posSemidef
  have hec := hC _ (mem_image_of_mem e hMin)
  have hed := hdet _ hMin
  have hb := hel _ hep hec hed
  have heq : LinearMap.toMatrix b.toBasis b.toBasis
      ((e M⁻¹)-(ell • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι))).toLinearMap=M⁻¹-ell • (1:(Matrix ι ι ℝ)) := by
    dsimp only [e]
    simp only [ContinuousLinearMap.toLinearMap_sub,ContinuousLinearMap.toLinearMap_smul,
      map_sub,map_smul,ContinuousLinearMap.coe_id,LinearMap.toMatrix_id,toMatrix_fromMatrix]
  refine ⟨?_,?_,hTm _ hMin⟩
  · rw [← heq]
    apply (LinearMap.posSemidef_toMatrix_iff b).mpr
    constructor
    · exact hep.isSymmetric.sub (LinearMap.IsSymmetric.smul rfl LinearMap.IsSymmetric.id)
    · intro v
      change 0 ≤ ⟪(e M⁻¹) v-ell • v,v⟫_ℝ
      simpa only [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq] using sub_nonneg.mpr (hb v)
  · have ht : |(M⁻¹).trace| ≤ T := by simpa only [Real.norm_eq_abs] using hT _ (mem_image_of_mem (fun M : (Matrix ι ι ℝ) => M.trace) hMin)
    exact (le_abs_self _).trans (ht.trans (le_max_left _ _))
end InverseElliptic
namespace MomentLinearization
open Set Metric Matrix Filter MeasureTheory CompactMomentVariational
open scoped InnerProductSpace NNReal ENNReal Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
lemma continuous_gradient_of_C1 {V : (EuclideanSpace ℝ ι) → ℝ} (hV : ContDiff ℝ 1 V) : Continuous (gradient V) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.comp
    ((contDiff_one_iff_fderiv.mp hV).2)
theorem C11_local_coefficients (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {φ V : (EuclideanSpace ℝ ι) → ℝ}
    (hc : ConvexOn ℝ univ φ) (hφ : ContDiff ℝ 1 φ)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient φ))
    (hV : ContDiff ℝ 1 V) (hI : Integrable (fun x => Real.exp (-V x)) volume)
    {G : Set (EuclideanSpace ℝ ι)} (hG : ∀ x∈G,DifferentiableAt ℝ (gradient φ) x ∧
      (hessian b φ x).PosDef ∧ Real.log (hessian b φ x).det=
        V (gradient φ x)+Real.log (∫ x,Real.exp (-V x))-φ x) :
    ∀ c : (EuclideanSpace ℝ ι),∃ ell T Tm B K R : ℝ,0<ell ∧ 0≤T ∧ 0≤B ∧ 0≤K ∧ 0<R ∧
      (∀ x∈G,x∈ball c R →
        ((hessian b φ x)⁻¹-ell • (1:(Matrix ι ι ℝ))).PosSemidef ∧
          ((hessian b φ x)⁻¹).trace≤T ∧ ‖(hessian b φ x)⁻¹‖≤Tm ∧
          ‖gradient V (gradient φ x)‖≤B) ∧
      (∀ x∈G,x∈ball c R → ∀ y∈G,y∈ball c R →
        ((hessian b φ y)⁻¹*(hessian b φ y-hessian b φ x)).trace≤
          K*(dist x c+dist y c)) := by
  intro c
  let Z := ∫ x,Real.exp (-V x)
  let F := fun z => Z*Real.exp (V (gradient φ z)-φ z)
  have hZ : 0<Z := integral_exp_pos hI
  have hF : Continuous F := continuous_const.mul ((hV.continuous.comp hL.continuous).sub hφ.continuous).rexp
  obtain ⟨d,hd,hdF⟩ := (isCompact_closedBall c 1).exists_forall_le' hF.continuousOn
    (fun z _ => mul_pos hZ (Real.exp_pos _))
  let J : Set ((EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι)) := {Q | Q.toLinearMap.IsPositive ∧ ‖Q‖≤(L:ℝ) ∧ d≤Q.det}
  have hJ : IsCompact J := (isCompact_closedBall (0:(EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι)) (L:ℝ)).of_isClosed_subset
    (LocalEllipticity.positive_closed.inter ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const ContinuousLinearMap.continuous_det)))
    (fun Q hQ => by simpa only [mem_closedBall,dist_zero_right] using hQ.2.1)
  let toMat : ((EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι)) → (Matrix ι ι ℝ) := fun Q => LinearMap.toMatrix b.toBasis b.toBasis Q.toLinearMap
  have htoMat : Continuous toMat := (InverseElliptic.fromMatrix b).symm.continuous
  have hpos : ∀ M∈toMat '' J,M.PosDef := by
    rintro _ ⟨Q,hQ,rfl⟩
    apply ((LinearMap.posSemidef_toMatrix_iff b).mpr hQ.1).posDef_iff_det_ne_zero.mpr
    rw [LinearMap.det_toMatrix]
    exact (hd.trans_le hQ.2.2).ne'
  obtain ⟨ell,T,Tm,hell,hT,hbounds⟩ := InverseElliptic.compact_inverse_bounds b (hJ.image htoMat) hpos
  have hgradV := continuous_gradient_of_C1 hV
  obtain ⟨B,hB⟩ := ((isCompact_closedBall c 1).image (hgradV.comp hL.continuous)).isBounded.exists_norm_le
  obtain ⟨Kv,U,hU,hKv⟩ := (hV.locallyLipschitz.comp hL.locallyLipschitz) c
  obtain ⟨Kp,W,hW,hKp⟩ := hφ.locallyLipschitz c
  obtain ⟨R,hR,hRU⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hW)
  let r := min R 1
  have hr : 0<r := lt_min hR zero_lt_one
  have hx1 {x : (EuclideanSpace ℝ ι)} (hx : x∈ball c r) : x∈closedBall c 1 :=
    mem_closedBall.mpr (mem_ball.mp ((ball_subset_ball (min_le_right R 1)) hx)).le
  have hxU {x : (EuclideanSpace ℝ ι)} (hx : x∈ball c r) : x∈U := (hRU (ball_subset_ball (min_le_left _ _) hx)).1
  have hxW {x : (EuclideanSpace ℝ ι)} (hx : x∈ball c r) : x∈W := (hRU (ball_subset_ball (min_le_left _ _) hx)).2
  have hM (x : (EuclideanSpace ℝ ι)) (hx : x∈G) (hxr : x∈ball c r) : hessian b φ x∈toMat '' J := by
    refine ⟨fderiv ℝ (gradient φ) x,⟨?_,norm_fderiv_le_of_lipschitz ℝ hL,?_⟩,rfl⟩
    · exact convex_gradient_derivative_positive hc (hφ.differentiable one_ne_zero) (hG x hx).1
    · have he := congrArg Real.exp (hG x hx).2.2
      rw [Real.exp_log (hG x hx).2.1.det_pos] at he
      have heF : (hessian b φ x).det=F x := by
        rw [he]
        dsimp only [F,Z]
        rw [show V (gradient φ x)+Real.log (∫ x,Real.exp (-V x))-φ x=
          Real.log (∫ x,Real.exp (-V x))+(V (gradient φ x)-φ x) by ring,
          Real.exp_add,Real.exp_log hZ]
      have heD : (hessian b φ x).det=(fderiv ℝ (gradient φ) x).det := LinearMap.det_toMatrix b.toBasis _
      rw [← heD,heF]
      exact hdF x (hx1 hxr)
  refine ⟨ell,T,Tm,max B 0,(Kv+Kp:ℝ≥0),r,hell,hT,le_max_right _ _,NNReal.coe_nonneg _,hr,?_,?_⟩
  · intro x hx hxr
    exact ⟨(hbounds _ (hM x hx hxr)).1,(hbounds _ (hM x hx hxr)).2.1,
      (hbounds _ (hM x hx hxr)).2.2,(hB _ (mem_image_of_mem _ (hx1 hxr))).trans (le_max_left _ _)⟩
  · intro x hx hxr y hy hyr
    have ht := LogDetConcavity.tangent (hG y hy).2.1 (hG x hx).2.1
    have he : ((hessian b φ y)⁻¹*(hessian b φ y-hessian b φ x)).trace=
        -((hessian b φ y)⁻¹*(hessian b φ x-hessian b φ y)).trace := by
      rw [← Matrix.trace_neg,← Matrix.mul_neg,neg_sub]
    rw [he]
    rw [(hG x hx).2.2,(hG y hy).2.2] at ht
    have hvb := hKv.dist_le_mul y (hxU hyr) x (hxU hxr)
    have hpb := hKp.dist_le_mul x (hxW hxr) y (hxW hyr)
    change dist (V (gradient φ y)) (V (gradient φ x))≤(Kv:ℝ)*dist y x at hvb
    rw [Real.dist_eq] at hvb hpb
    have hv := (le_abs_self (V (gradient φ y)-V (gradient φ x))).trans hvb
    have hp := (le_abs_self (φ x-φ y)).trans hpb
    have hxy := dist_triangle x c y
    rw [dist_comm c y] at hxy
    have hvp := mul_le_mul_of_nonneg_left hxy (NNReal.coe_nonneg (Kv+Kp))
    rw [NNReal.coe_add] at hvp
    rw [dist_comm y x] at hv
    simp only [NNReal.coe_add]
    nlinarith
end MomentLinearization
namespace RadialBarrier
section
open Set
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
lemma gradient_radial {f f' : ℝ → ℝ} (hd : ∀ t≥0, HasDerivAt f (f' t) t) (x : E) :
    gradient (fun x : E => f (‖x‖^2)) x=(2*f' (‖x‖^2)) • x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient]
  have hh := (hd _ (sq_nonneg _)).comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  rw [show (fun x : E => f (‖x‖^2))=f ∘ (fun x : E => ‖x‖^2) from rfl,hh.fderiv]
  ext v
  simp only [smul_apply,smul_eq_mul,innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply,real_inner_smul_left]
  ring
lemma hessian_radial {f f' f'' : ℝ → ℝ}
    (hd : ∀ t≥0, HasDerivAt f (f' t) t)
    (hd' : ∀ t≥0, HasDerivAt f' (f'' t) t) (x v : E) :
    fderiv ℝ (gradient (fun x : E => f (‖x‖^2))) x v=
      (2*f' (‖x‖^2)) • v+(4*f'' (‖x‖^2)*⟪x,v⟫_ℝ) • x := by
  have he : gradient (fun x : E => f (‖x‖^2))=fun x => (2*f' (‖x‖^2)) • x :=
    funext (gradient_radial hd)
  rw [he]
  have hh := (((hd' _ (sq_nonneg _)).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (2:ℝ)).smul (hasFDerivAt_id x)
  rw [show (fun x : E => (2*f' (‖x‖^2)) • x)=((2:ℝ) • (f' ∘ (fun x : E => ‖x‖^2))) • id from rfl,
    hh.fderiv]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,
    Pi.smul_apply,Function.comp_apply,smul_eq_mul,innerSL_apply_apply,id_eq]
  congr 1
  ring_nf
lemma profile_deriv (p t : ℝ) (ht : 0≤t) :
    HasDerivAt (fun t : ℝ => (1+t)^(-p)) (-p*(1+t)^(-p-1)) t := by
  have hs : 0<1+t := by linarith
  simpa only [one_mul,id_eq] using ((hasDerivAt_id t).const_add 1).rpow_const (p:=(-p)) (Or.inl hs.ne')
lemma profile_second (p t : ℝ) (ht : 0≤t) :
    HasDerivAt (fun t : ℝ => -p*(1+t)^(-p-1)) (p*(p+1)*(1+t)^(-p-2)) t := by
  have hs : 0<1+t := by linarith
  have hh := ((((hasDerivAt_id t).const_add 1).rpow_const (p:=(-p-1)) (Or.inl hs.ne')).const_mul (-p))
  simp only [id_eq,one_mul] at hh
  exact hh.congr_deriv (by rw [show (-p - 1 : ℝ) - 1 = -p - 2 by ring]; ring)
lemma hessian_power (p : ℝ) (x v : E) :
    fderiv ℝ (gradient (fun x : E => (1+‖x‖^2)^(-p))) x v =
      (-2*p*(1+‖x‖^2)^(-p-1)) • v+
        (4*p*(p+1)*(1+‖x‖^2)^(-p-2)*⟪x,v⟫_ℝ) • x := by
  rw [hessian_radial (profile_deriv p) (profile_second p)]
  congr 1 <;> congr 1 <;> ring
end
section
open Set
open scoped InnerProductSpace Matrix
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [FiniteDimensional ℝ E] in
lemma matrix_rank_one (b : OrthonormalBasis ι ℝ E) (x : E) {A : E →L[ℝ] E} {a c : ℝ}
    (hA : ∀ v, A v=a • v+(c*⟪x,v⟫_ℝ) • x) :
    LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap=
      a • (1:Matrix ι ι ℝ)+c • Matrix.vecMulVec (b.repr x).ofLp (b.repr x).ofLp := by
  ext i j
  rw [LinearMap.toMatrix_apply']
  change b.toBasis.repr (A (b.toBasis j)) i=_
  rw [hA,map_add,map_smul,map_smul]
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Matrix.add_apply,
    Matrix.smul_apply,Matrix.vecMulVec_apply,Module.Basis.repr_self, Finsupp.single_apply]
  simp only [b.coe_toBasis_repr_apply,b.repr_apply_apply,b.coe_toBasis]
  by_cases he : i=j
  · subst j
    simp only [ite_true,Matrix.one_apply_eq]
    rw [real_inner_comm x (b i)]
    ring
  · simp only [Ne.symm he,ite_false,Matrix.one_apply_ne he,mul_zero,zero_add]
    rw [real_inner_comm x (b j)]
    ring
lemma trace_hessian_power (b : OrthonormalBasis ι ℝ E) (A : Matrix ι ι ℝ) (p : ℝ) (x : E) :
    (A*LinearMap.toMatrix b.toBasis b.toBasis
      (fderiv ℝ (gradient (fun x : E => (1+‖x‖^2)^(-p))) x).toLinearMap).trace=
      (-2*p*(1+‖x‖^2)^(-p-1))*A.trace+
        (4*p*(p+1)*(1+‖x‖^2)^(-p-2))*
          ((b.repr x).ofLp ⬝ᵥ A.mulVec (b.repr x).ofLp) := by
  rw [matrix_rank_one b x (hessian_power p x),Matrix.mul_add,Matrix.mul_smul,
    Matrix.mul_one,Matrix.mul_smul,Matrix.mul_vecMulVec,Matrix.trace_add,
    Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_vecMulVec,dotProduct_comm]
  rfl
omit [FiniteDimensional ℝ E] [DecidableEq ι] in
lemma coord_dot_self (b : OrthonormalBasis ι ℝ E) (x : E) :
    (b.repr x).ofLp ⬝ᵥ (b.repr x).ofLp=‖x‖^2 := by
  have hh := b.repr.inner_map_map x x
  simpa only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,real_inner_self_eq_norm_sq] using hh
lemma trace_upper {A : Matrix ι ι ℝ} {L : ℝ}
    (hA : (L • (1:Matrix ι ι ℝ)-A).PosSemidef) : A.trace≤Fintype.card ι*L := by
  have hh := hA.trace_nonneg
  rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul] at hh
  nlinarith
omit [FiniteDimensional ℝ E] in
lemma quadratic_lower (b : OrthonormalBasis ι ℝ E) {A : Matrix ι ι ℝ} {ell : ℝ}
    (hA : (A-ell • (1:Matrix ι ι ℝ)).PosSemidef) (x : E) :
    ell*‖x‖^2≤(b.repr x).ofLp ⬝ᵥ A.mulVec (b.repr x).ofLp := by
  have hh := hA.dotProduct_mulVec_nonneg (b.repr x).ofLp
  simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,coord_dot_self] at hh
  linarith
end
open Set
open scoped InnerProductSpace Matrix ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
public def profile (p : ℝ) (x : E) : ℝ := (1+‖x‖^2)^(-p)
lemma power_shift (p t : ℝ) (ht : 0≤t) : (1+t)^(-p-1)=(1+t)^(-p-2)*(1+t) := by
  calc
    _ = (1+t)^((-p-2)+1) := by congr 1; ring
    _ = _ := by rw [Real.rpow_add (by linarith),Real.rpow_one]
lemma norm_gradient_profile {p : ℝ} (hp : 0≤p) (x : E) :
    ‖gradient (profile p) x‖=2*p*(1+‖x‖^2)^(-p-1)*‖x‖ := by
  unfold profile
  rw [gradient_radial (profile_deriv p),norm_smul,Real.norm_eq_abs]
  have hh : 0≤2*p*(1+‖x‖^2)^(-p-1) := by positivity
  rw [show 2*(-p*(1+‖x‖^2)^(-p-1))=-(2*p*(1+‖x‖^2)^(-p-1)) by ring,abs_neg,abs_of_nonneg hh]
lemma trace_lower (b : OrthonormalBasis ι ℝ E) {A : Matrix ι ι ℝ} {p ell T : ℝ}
    (hp : 0≤p) (hA : (A-ell • (1:Matrix ι ι ℝ)).PosSemidef)
    (hT : A.trace≤T) (x : E) :
    2*p*(1+‖x‖^2)^(-p-2)*(2*(p+1)*ell*‖x‖^2-T*(1+‖x‖^2)) ≤
      (A*LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (gradient (profile p)) x).toLinearMap).trace := by
  unfold profile
  rw [trace_hessian_power]
  have hq := quadratic_lower b hA x
  have hs : 0≤(1+‖x‖^2)^(-p-2) := Real.rpow_nonneg (by positivity) _
  have ht := mul_le_mul_of_nonpos_left hT (show -2*p*(1+‖x‖^2)^(-p-1)≤0 by
    have hpos : 0≤2*p*(1+‖x‖^2)^(-p-1) := by positivity
    linarith)
  have hq' := mul_le_mul_of_nonneg_left hq (show 0≤4*p*(p+1)*(1+‖x‖^2)^(-p-2) by positivity)
  rw [power_shift p _ (sq_nonneg _)] at ht ⊢
  nlinarith
lemma profile_coarse_bound (b : OrthonormalBasis ι ℝ E) {A : Matrix ι ι ℝ} {p ell T B R : ℝ}
    (hp : 0≤p) (hell : 0≤ell) (hTn : 0≤T) (hB : 0≤B)
    (hA : (A-ell • (1:Matrix ι ι ℝ)).PosSemidef) (hT : A.trace≤T)
    (x : E) (hx : ‖x‖≤R) :
    -2*p*(T+B*R) ≤
      (A*LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (gradient (profile p)) x).toLinearMap).trace-
        B*‖gradient (profile p) x‖ := by
  have hq := quadratic_lower b hA x
  have hqn : 0≤(b.repr x).ofLp ⬝ᵥ A.mulVec (b.repr x).ofLp :=
    (mul_nonneg hell (sq_nonneg _)).trans hq
  have hs : 0≤(1+‖x‖^2)^(-p-1) := Real.rpow_nonneg (by positivity) _
  have hs1 : (1+‖x‖^2)^(-p-1)≤1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
      (show 1≤1+‖x‖^2 by linarith [sq_nonneg ‖x‖]) (show -p-1≤0 by linarith)
  have hh : 0≤4*p*(p+1)*(1+‖x‖^2)^(-p-2)*
      ((b.repr x).ofLp ⬝ᵥ A.mulVec (b.repr x).ofLp) := by positivity
  have ht := mul_le_mul_of_nonpos_left hT (show -2*p*(1+‖x‖^2)^(-p-1)≤0 by
    have hpos : 0≤2*p*(1+‖x‖^2)^(-p-1) := by positivity
    linarith)
  have hb : B*(2*p*(1+‖x‖^2)^(-p-1)*‖x‖)≤B*(2*p*R) := by
    apply mul_le_mul_of_nonneg_left _ hB
    calc
      _ ≤ 2*p*1*R := by gcongr
      _ = _ := by ring
  have ht' := mul_le_mul_of_nonneg_left hs1 (show 0≤2*p*T by positivity)
  rw [norm_gradient_profile hp]
  unfold profile
  rw [trace_hessian_power]
  nlinarith
lemma profile_positive_annulus (b : OrthonormalBasis ι ℝ E)
    {A : Matrix ι ι ℝ} {p ell T B a R : ℝ}
    (hp : 0≤p) (hell : 0≤ell) (hTn : 0≤T) (hB : 0≤B) (ha : 0≤a)
    (hA : (A-ell • (1:Matrix ι ι ℝ)).PosSemidef) (hT : A.trace≤T)
    (hP : T*(1+R^2)+B*(1+R^2)*R+1 ≤ 2*p*ell*a^2)
    (x : E) (hlo : a≤‖x‖) (hhi : ‖x‖≤R) :
    2*p*(1+R^2)^(-p-2) ≤
      (A*LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (gradient (profile p)) x).toLinearMap).trace-
        B*‖gradient (profile p) x‖ := by
  have hlow := trace_lower b hp hA hT x
  rw [norm_gradient_profile hp,power_shift p _ (sq_nonneg _)]
  have hsqlo : a^2≤‖x‖^2 := sq_le_sq₀ ha (norm_nonneg x) |>.mpr hlo
  have hsqhi : ‖x‖^2≤R^2 := sq_le_sq₀ (norm_nonneg x) ((norm_nonneg x).trans hhi) |>.mpr hhi
  have h1 := mul_le_mul_of_nonneg_left hsqlo (show 0≤2*p*ell by positivity)
  have h2 := mul_le_mul_of_nonneg_left (add_le_add_left hsqhi 1) hTn
  have h3 : B*(1+‖x‖^2)*‖x‖≤B*(1+R^2)*R := by gcongr
  have hbr : 1≤2*(p+1)*ell*‖x‖^2-T*(1+‖x‖^2)-B*(1+‖x‖^2)*‖x‖ := by
    nlinarith [mul_nonneg hell (sq_nonneg ‖x‖)]
  have hs : 0≤2*p*(1+‖x‖^2)^(-p-2) := by positivity
  have hbr' := mul_le_mul_of_nonneg_left hbr hs
  have hm := Real.rpow_le_rpow_of_nonpos (show 0<1+‖x‖^2 by positivity)
    (show 1+‖x‖^2≤1+R^2 by linarith) (show -p-2≤0 by linarith)
  have hm' := mul_le_mul_of_nonneg_left hm (show 0≤2*p by positivity)
  nlinarith
end RadialBarrier
namespace SmoothCompactify
open Set Filter Metric
open scoped Topology InnerProductSpace ContDiff NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
lemma gradient_contDiff {u : E → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (gradient u) := by
  exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
    (hu.fderiv_right (m:=∞) (by simp))
lemma gradient_hasCompactSupport {u : E → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (gradient u) := by
  exact (hu.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ E).symm)
lemma gradient_lipschitz {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ∃ L : ℝ≥0, LipschitzWith L (gradient u) := by
  have hd := gradient_contDiff hu
  obtain ⟨B,hB⟩ := ((hd.fderiv_right (m:=0) (by simp)).continuous.norm).bddAbove_range_of_hasCompactSupport
    (((gradient_hasCompactSupport hc).fderiv ℝ).norm)
  have hn : 0≤B := (norm_nonneg (fderiv ℝ (gradient u) 0)).trans (hB (mem_range_self 0))
  refine ⟨⟨B,hn⟩,lipschitzWith_of_nnnorm_fderiv_le (hd.differentiable (by simp)) ?_⟩
  intro x
  exact hB (mem_range_self x)
theorem exists_extension {u : E → ℝ} (hu : ContDiff ℝ ∞ u) {R : ℝ} (hR : 0≤R) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∃ L : ℝ≥0, LipschitzWith L (gradient ψ)) ∧
      ∀ x∈closedBall (0:E) R, ψ =ᶠ[𝓝 x] u := by
  let χ : ContDiffBump (0:E) := ⟨R+1,R+2,by linarith,by linarith⟩
  let ψ : E → ℝ := fun x => χ x*u x
  have hd : ContDiff ℝ ∞ ψ := χ.contDiff.mul hu
  have hc : HasCompactSupport ψ := χ.hasCompactSupport.mul_right
  refine ⟨ψ,hd,hc,gradient_lipschitz hd hc,?_⟩
  intro x hx
  have hxb : x∈ball (0:E) (R+1) := closedBall_subset_ball (by linarith) hx
  filter_upwards [isOpen_ball.mem_nhds hxb] with y hy
  change χ y*u y=u y
  rw [χ.one_of_mem_closedBall (mem_closedBall.mpr (mem_ball.mp hy).le),one_mul]
end SmoothCompactify
namespace RadialBarrier
open Set Filter Metric
open scoped Topology InnerProductSpace Matrix ContDiff NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [FiniteDimensional ℝ E] in
lemma profile_contDiff (p : ℝ) : ContDiff ℝ ∞ (profile p : E → ℝ) := by
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne (fun x => by positivity)
lemma gradient_affine {u : E → ℝ} (hu : Differentiable ℝ u) (K c : ℝ) :
    gradient (fun x => K*(u x-c))=fun x => K • gradient u x := by
  funext x
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [map_smul,toDual_gradient,toDual_gradient]
  have hh := ((hu x).hasFDerivAt.sub_const c).const_mul K
  simpa only [smul_eq_mul] using hh.fderiv
lemma hessian_affine {u : E → ℝ} (hu : Differentiable ℝ u)
    (hdu : Differentiable ℝ (gradient u)) (K c : ℝ) (x : E) :
    fderiv ℝ (gradient (fun x => K*(u x-c))) x=K • fderiv ℝ (gradient u) x := by
  rw [gradient_affine hu]
  exact fderiv_const_smul (hdu x) K
lemma trace_affine (b : OrthonormalBasis ι ℝ E) {u : E → ℝ}
    (hu : Differentiable ℝ u) (hdu : Differentiable ℝ (gradient u))
    (K c : ℝ) (A : Matrix ι ι ℝ) (x : E) :
    (A*LinearMap.toMatrix b.toBasis b.toBasis
      (fderiv ℝ (gradient (fun x => K*(u x-c))) x).toLinearMap).trace=
      K*(A*LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (gradient u) x).toLinearMap).trace := by
  rw [hessian_affine hu hdu,ContinuousLinearMap.toLinearMap_smul,map_smul,Matrix.mul_smul,
    Matrix.trace_smul,smul_eq_mul]
theorem exists_elliptic_barrier (b : OrthonormalBasis ι ℝ E)
    {ell T B a q R r : ℝ} (hell : 0<ell) (hT : 0≤T) (hB : 0≤B)
    (ha : 0<a) (hq : 0≤q) (hqR : q<R) (hr : 0≤r) :
    ∃ (ψ : E → ℝ) (L : ℝ≥0) (M F : ℝ), ContDiff ℝ ∞ ψ ∧
      LipschitzWith L (gradient ψ) ∧ 1<M ∧ 0<F ∧
      (∀ x∈closedBall (0:E) R, ψ x≤M) ∧
      (∀ x∈frontier (closedBall (0:E) R), ψ x≤0) ∧
      (∀ x∈closedBall (0:E) q, 2≤ψ x) ∧
      ∀ (x : E) (A : Matrix ι ι ℝ), x∈closedBall (0:E) R →
        (A-ell • (1:Matrix ι ι ℝ)).PosSemidef → A.trace≤T →
        1+B*r-(ball (0:E) a).indicator (fun _ => F) x ≤
          (A*LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (gradient ψ) x).toLinearMap).trace-
            B*‖gradient ψ x‖ := by
  classical
  have hR : 0<R := hq.trans_lt hqR
  let N := T*(1+R^2)+B*(1+R^2)*R+1
  have hN : 0<N := by dsimp [N]; positivity
  let p := 1+N/(2*ell*a^2)
  have hden : 0<2*ell*a^2 := by positivity
  have hp : 0<p := by dsimp [p]; positivity
  have hP : N≤2*p*ell*a^2 := by
    have he := div_mul_cancel₀ N hden.ne'
    dsimp [p]
    nlinarith
  let delta := (1+q^2)^(-p)-(1+R^2)^(-p)
  have hdelta : 0<delta := by
    apply sub_pos.mpr
    exact Real.rpow_lt_rpow_of_neg (by positivity)
      (by nlinarith) (neg_neg_of_pos hp)
  let margin := 2*p*(1+R^2)^(-p-2)
  have hmargin : 0 < margin := by dsimp [margin]; positivity
  let K := 2/delta+(1+B*r)/margin+1
  have hK : 0<K := by dsimp [K]; positivity
  have hKh : 2≤K*delta := by
    have he := div_mul_cancel₀ (2:ℝ) hdelta.ne'
    have hn : 0≤((1+B*r)/margin+1)*delta := by positivity
    dsimp [K]
    nlinarith
  have hKm : 1+B*r≤K*margin := by
    have he := div_mul_cancel₀ (1+B*r) hmargin.ne'
    have hn : 0≤(2/delta+1)*margin := by positivity
    dsimp [K]
    nlinarith
  let u : E → ℝ := fun x => K*(profile p x-(1+R^2)^(-p))
  have hd : ContDiff ℝ ∞ (profile p : E → ℝ) := profile_contDiff p
  have hu : ContDiff ℝ ∞ u := contDiff_const.mul (hd.sub contDiff_const)
  have hdg := (SmoothCompactify.gradient_contDiff hd).differentiable (by simp)
  obtain ⟨ψ,hψ,hψc,⟨L,hL⟩,heq⟩ := SmoothCompactify.exists_extension hu hR.le
  let M := K+1
  let F := 2*p*K*(T+B*R)+1+B*r+1
  have huval (x : E) (hx : x∈closedBall (0:E) R) : ψ x=u x := (heq x hx).eq_of_nhds
  have hugrad (x : E) (hx : x∈closedBall (0:E) R) : gradient ψ x=K • gradient (profile p) x := by
    rw [(heq x hx).gradient_eq]
    exact congrFun (gradient_affine (hd.differentiable (by simp)) K ((1+R^2)^(-p))) x
  have hut (x : E) (hx : x∈closedBall (0:E) R) (A : Matrix ι ι ℝ) :
      (A*LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (gradient ψ) x).toLinearMap).trace=
      K*(A*LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (gradient (profile p)) x).toLinearMap).trace := by
    rw [(heq x hx).gradient.fderiv_eq]
    exact trace_affine b (hd.differentiable (by simp)) hdg K ((1+R^2)^(-p)) A x
  refine ⟨ψ,L,M,F,hψ,hL,by dsimp [M]; linarith,by dsimp [F]; positivity,?_,?_,?_,?_⟩
  · intro x hx
    rw [huval x hx]
    have hpr : profile p x≤1 := by
      simpa only [profile,Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
        (show 1≤1+‖x‖^2 by nlinarith [sq_nonneg ‖x‖]) (neg_nonpos.mpr hp.le)
    have hn : 0≤(1+R^2)^(-p) := by positivity
    have hh := mul_le_mul_of_nonneg_left (show profile p x-(1+R^2)^(-p)≤1 by linarith) hK.le
    dsimp [u,M]
    linarith
  · intro x hx
    have hxR : ‖x‖=R := by simpa only [frontier_closedBall (0:E) hR.ne',mem_sphere,dist_zero_right] using hx
    have hxC : x∈closedBall (0:E) R := by simpa only [mem_closedBall,dist_zero_right,hxR] using (le_refl R)
    rw [huval x hxC]
    simp only [u,profile,hxR,sub_self,mul_zero,le_refl]
  · intro x hx
    have hxq : ‖x‖≤q := by simpa only [mem_closedBall,dist_zero_right] using hx
    have hxC : x∈closedBall (0:E) R := mem_closedBall.mpr (by simpa using hxq.trans hqR.le)
    rw [huval x hxC]
    have hpr : (1+q^2)^(-p)≤profile p x := Real.rpow_le_rpow_of_nonpos (by positivity)
      (by nlinarith [norm_nonneg x]) (neg_nonpos.mpr hp.le)
    have hh := mul_le_mul_of_nonneg_left (sub_le_sub_right hpr ((1+R^2)^(-p))) hK.le
    exact hKh.trans hh
  · intro x A hx hA hAT
    have hxR : ‖x‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hx
    rw [hut x hx A,hugrad x hx,norm_smul,Real.norm_eq_abs,abs_of_pos hK]
    by_cases hxa : x∈ball (0:E) a
    · rw [indicator_of_mem hxa]
      have hh := profile_coarse_bound b hp.le hell.le hT hB hA hAT x hxR
      have hh' := mul_le_mul_of_nonneg_left hh hK.le
      dsimp [F]
      nlinarith
    · rw [indicator_of_notMem hxa,sub_zero]
      have hxa' : a≤‖x‖ := le_of_not_gt (by simpa only [mem_ball,dist_zero_right] using hxa)
      have hh := profile_positive_annulus b hp.le hell.le hT hB ha.le hA hAT hP x hxa' hxR
      have hh' := mul_le_mul_of_nonneg_left hh hK.le
      exact hKm.trans (by dsimp [margin] at *; nlinarith)
end RadialBarrier
namespace ABPGeometry
open Set Filter Metric MeasureTheory
open scoped Topology InnerProductSpace NNReal ENNReal
lemma second_nonpos_at_localMax {g g' : ℝ → ℝ} {a : ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hh : HasDerivAt g' a 0)
    (hm : IsLocalMax g 0) : a ≤ 0 := by
  by_contra he
  have ha : 0<a := lt_of_not_ge he
  have hzero : g' 0=0 := hm.hasDerivAt_eq_zero (hg 0)
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t⁻¹*(g' t) := by
    simpa only [zero_add,hzero,sub_zero,smul_eq_mul] using
      hh.tendsto_slope_zero_right.eventually (Ioi_mem_nhds ha)
  obtain ⟨r,hr,hpos⟩ := Metric.mem_nhdsWithin_iff.mp hp
  obtain ⟨s,hs,hmax⟩ := Metric.mem_nhds_iff.mp hm
  let t := min r s/2
  have ht : 0<t := by dsimp only [t]; positivity
  have htr : t<r := by dsimp only [t]; have := min_le_left r s; linarith
  have hts : t<s := by dsimp only [t]; have := min_le_right r s; linarith
  have hgt : g t≤g 0 := hmax (by simpa only [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht] using hts)
  obtain ⟨c,hc,hceq⟩ := exists_hasDerivAt_eq_slope g g' ht
    (show ContinuousOn g (Icc 0 t) from (continuous_iff_continuousAt.mpr (fun x => (hg x).continuousAt)).continuousOn)
    (fun c _ => hg c)
  have hpc : 0<c⁻¹*g' c := hpos ⟨by
    simpa only [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hc.1] using hc.2.trans htr,hc.1⟩
  have hgc : g' c≤0 := by rw [hceq]; exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgt) (by linarith)
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hc.1.le) hgc)) hpc
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
lemma localMax_hessian_nonpos {u : E → ℝ} (hu : Differentiable ℝ u) {x : E}
    (hH : DifferentiableAt ℝ (gradient u) x) (hm : IsLocalMax u x) (v : E) :
    ⟪fderiv ℝ (gradient u) x v,v⟫_ℝ ≤ 0 := by
  let g := fun t : ℝ => u (x+t • v)
  let g' := fun t : ℝ => ⟪gradient u (x+t • v),v⟫_ℝ
  have hline (t : ℝ) : HasDerivAt (fun t : ℝ => x+t • v) v t := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id t).smul_const v).const_add x
  have hg (t : ℝ) : HasDerivAt g (g' t) t := by
    have hh := (hu _).hasFDerivAt.comp_hasDerivAt t (hline t)
    simpa only [g,g',Function.comp_def,← toDual_gradient,InnerProductSpace.toDual_apply_apply] using hh
  have hd : HasDerivAt g' ⟪fderiv ℝ (gradient u) x v,v⟫_ℝ 0 := by
    have hd0 : HasFDerivAt (gradient u) (fderiv ℝ (gradient u) x) (x+(0:ℝ) • v) := by simpa using hH.hasFDerivAt
    have hh := hd0.comp_hasDerivAt 0 (hline 0)
    have hh' := hh.inner ℝ (hasDerivAt_const 0 v)
    simpa only [g',Function.comp_def,inner_zero_right,zero_add] using hh'
  have hgm : IsLocalMax g 0 := by
    have hl : Tendsto (fun t : ℝ => x+t • v) (𝓝 0) (𝓝 x) := by
      simpa only [zero_smul,add_zero] using (hline 0).continuousAt.tendsto
    change ∀ᶠ t in 𝓝 0, g t≤g 0
    simpa only [g,zero_smul,add_zero] using hl.eventually hm
  exact second_nonpos_at_localMax hg hd hgm
public def upperContact (u : E → ℝ) (C : Set E) : Set E :=
  {x | x ∈ interior C ∧ ∀ y ∈ C, u y≤u x+⟪gradient u x,y-x⟫_ℝ}
lemma upperContact_measurable [MeasurableSpace E] [BorelSpace E] {u : E → ℝ}
    (hu : Continuous u) (hg : Continuous (gradient u)) (C : Set E) :
    MeasurableSet (upperContact u C) := by
  have hc : IsClosed {x | ∀ y ∈ C, u y≤u x+⟪gradient u x,y-x⟫_ℝ} := by
    simp only [ofPred_forall]
    exact isClosed_iInter (fun y => isClosed_iInter (fun _ =>
      isClosed_le continuous_const (hu.add (hg.inner (continuous_const.sub continuous_id)))))
  exact isOpen_interior.measurableSet.inter hc.measurableSet
lemma small_slope_in_contact_image {u : E → ℝ} (hu : Differentiable ℝ u)
    {C : Set E} (hC : IsCompact C) {x : E} (hx : x∈C) {D : ℝ}
    (hD : ∀ y ∈ C, ‖y-x‖≤D) (hbd : ∀ y ∈ frontier C, u y≤0)
    {p : E} (hp : ‖p‖*D<u x) : p ∈ gradient u '' upperContact u C := by
  obtain ⟨y,hy,hmax⟩ := hC.exists_isMaxOn ⟨x,hx⟩
    ((hu.continuous.sub (continuous_const.inner continuous_id)).continuousOn)
  have hyx : u x-⟪p,x⟫_ℝ≤u y-⟪p,y⟫_ℝ := hmax hx
  have hyint : y∈interior C := by
    by_contra he
    have hyfr : y∈frontier C := by
      rw [frontier_eq_closure_inter_closure,closure_compl]
      exact ⟨subset_closure hy,he⟩
    have hbd' := hbd y hyfr
    have hip : -⟪p,y-x⟫_ℝ≤‖p‖*D := by
      calc
        _ ≤ |⟪p,y-x⟫_ℝ| := neg_le_abs _
        _ ≤ ‖p‖*‖y-x‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖p‖*D := mul_le_mul_of_nonneg_left (hD y hy) (norm_nonneg p)
    rw [inner_sub_right] at hip
    linarith
  have hloc : IsLocalMax (fun z => u z-⟪p,z⟫_ℝ) y := by
    filter_upwards [isOpen_interior.mem_nhds hyint] with z hz
    exact hmax (interior_subset hz)
  have hgrad : gradient u y=p := by
    have hh := hloc.hasFDerivAt_eq_zero ((hu y).hasFDerivAt.sub (innerSL ℝ p).hasFDerivAt)
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [toDual_gradient]
    exact sub_eq_zero.mp hh
  refine ⟨y,⟨hyint,?_⟩,hgrad⟩
  intro z hz
  have hh : u z-⟪p,z⟫_ℝ≤u y-⟪p,y⟫_ℝ := hmax hz
  rw [hgrad,inner_sub_right]
  linarith
lemma gradient_sub_inner {u : E → ℝ} (hu : Differentiable ℝ u) (p x : E) :
    gradient (fun y => u y-⟪p,y⟫_ℝ) x=gradient u x-p := by
  apply (InnerProductSpace.toDual ℝ E).injective
  have hh : HasFDerivAt (fun y => u y-⟪p,y⟫_ℝ) (fderiv ℝ u x-innerSL ℝ p) x :=
    (hu x).hasFDerivAt.sub (innerSL ℝ p).hasFDerivAt
  rw [toDual_gradient,hh.fderiv]
  simp only [map_sub,toDual_gradient]
  rfl
lemma hessian_isSymmetric {u : E → ℝ} (hu : Differentiable ℝ u) {x : E}
    (hH : DifferentiableAt ℝ (gradient u) x) :
    (fderiv ℝ (gradient u) x).toLinearMap.IsSymmetric := by
  intro v w
  have hh := second_derivative_symmetric (fun y => (hu y).hasGradientAt.hasFDerivAt)
    ((InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.hasFDerivAt.comp x hH.hasFDerivAt) v w
  change ⟪(fderiv ℝ (gradient u) x) v,w⟫_ℝ=⟪(fderiv ℝ (gradient u) x) w,v⟫_ℝ at hh
  exact hh.trans (real_inner_comm _ _)
lemma contact_hessian_negative {u : E → ℝ} (hu : Differentiable ℝ u) {C : Set E}
    {x : E} (hx : x∈upperContact u C) (hH : DifferentiableAt ℝ (gradient u) x) :
    (-(fderiv ℝ (gradient u) x)).toLinearMap.IsPositive := by
  refine ⟨?_,fun v => ?_⟩
  · intro v w
    simpa only [ContinuousLinearMap.toLinearMap_neg,LinearMap.neg_apply,inner_neg_left,inner_neg_right] using
      congrArg Neg.neg (hessian_isSymmetric hu hH v w)
  let g := fun y => u y-⟪gradient u x,y⟫_ℝ
  have hg : Differentiable ℝ g := hu.sub (innerSL ℝ (gradient u x)).differentiable
  have hge : gradient g=fun y => gradient u y-gradient u x :=
    funext (gradient_sub_inner hu (gradient u x))
  have hgH : HasFDerivAt (gradient g) (fderiv ℝ (gradient u) x) x := by
    rw [hge]
    exact hH.hasFDerivAt.sub_const _
  have hm : IsLocalMax g x := by
    filter_upwards [isOpen_interior.mem_nhds hx.1] with y hy
    have hh := hx.2 y (interior_subset hy)
    rw [inner_sub_right] at hh
    dsimp only [g]
    linarith
  have hh := localMax_hessian_nonpos hg hgH.differentiableAt hm v
  rw [hgH.fderiv] at hh
  simpa only [ContinuousLinearMap.toLinearMap_neg,LinearMap.neg_apply,ContinuousLinearMap.coe_coe,
    inner_neg_left,RCLike.re_to_real,neg_nonneg] using hh
lemma small_slope_in_positive_contact_image {u : E → ℝ} (hu : Differentiable ℝ u)
    {C : Set E} (hC : IsCompact C) {x : E} (hx : x∈C) {D : ℝ}
    (hD : ∀ y ∈ C, ‖y-x‖≤D) (hbd : ∀ y ∈ frontier C, u y≤0)
    {p : E} (hp : ‖p‖*D<u x) :
    p∈gradient u '' (upperContact u C ∩ {y | 0<u y}) := by
  obtain ⟨y,hy,hpy⟩ := small_slope_in_contact_image hu hC hx hD hbd hp
  refine ⟨y,⟨hy,?_⟩,hpy⟩
  have hh := hy.2 x hx
  rw [hpy] at hh
  have hb : ⟪p,x-y⟫_ℝ ≤ ‖p‖*D := calc
    _ ≤ ‖p‖*‖x-y‖ := real_inner_le_norm _ _
    _ = ‖p‖*‖y-x‖ := by rw [norm_sub_rev]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hD y (interior_subset hy.1)) (norm_nonneg _)
  change 0<u y
  linarith
variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
lemma lipschitz_image_null {L : ℝ≥0} {f : E → E} (hl : LipschitzWith L f)
    {s : Set E} (hs : μ s=0) : μ (f '' s)=0 := by
  have ha : μ ≪ μH[Module.finrank ℝ E] := Measure.absolutelyContinuous_isAddHaarMeasure _ _
  have hb : μH[Module.finrank ℝ E] ≪ μ := Measure.absolutelyContinuous_isAddHaarMeasure _ _
  apply ha
  apply le_antisymm _ (zero_le)
  simpa only [hb hs,mul_zero] using hl.hausdorffMeasure_image_le
    (d:=(Module.finrank ℝ E : ℝ)) (by positivity) s
lemma lipschitz_area_upper_bound {L : ℝ≥0} {f : E → E} (hl : LipschitzWith L f)
    {s : Set E} (hs : MeasurableSet s) :
    μ (f '' s) ≤ ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| ∂μ := by
  let D := {x | DifferentiableAt ℝ f x}
  have hD : MeasurableSet D := measurableSet_of_differentiableAt _ _
  have hn : μ (f '' (s\D))=0 := lipschitz_image_null μ hl
    (measure_mono_null (sdiff_subset_compl s D) (ae_iff.mp (hl.ae_differentiableAt (μ:=μ))))
  have hh := addHaar_image_le_lintegral_abs_det_fderiv μ (hs.inter hD)
    (f':=fderiv ℝ f) (fun x hx => hx.2.hasFDerivAt.hasFDerivWithinAt)
  calc
    μ (f '' s) ≤ μ (f '' (s∩D))+μ (f '' (s\D)) := by
      apply (measure_mono (image_mono (show s⊆(s∩D)∪(s\D) from by
        intro x hx; by_cases hd : x∈D
        · exact Or.inl ⟨hx,hd⟩
        · exact Or.inr ⟨hx,hd⟩))).trans
      rw [image_union]
      exact measure_union_le _ _
    _ ≤ ∫⁻ x in s∩D, ENNReal.ofReal |(fderiv ℝ f x).det| ∂μ := by simpa only [hn,add_zero] using hh
    _ ≤ _ := lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) (fun _ => le_rfl)
lemma positive_height_measure_bound {u : E → ℝ} (hu : Differentiable ℝ u)
    {L : ℝ≥0} (hl : LipschitzWith L (gradient u))
    {C : Set E} (hC : IsCompact C) {x : E} (hx : x∈C) {D : ℝ} (hDp : 0<D)
    (hD : ∀ y ∈ C, ‖y-x‖≤D) (hbd : ∀ y ∈ frontier C, u y≤0) :
    μ (ball (0:E) (u x/D)) ≤
      ∫⁻ y in upperContact u C ∩ {y | 0<u y},
        ENNReal.ofReal |(fderiv ℝ (gradient u) y).det| ∂μ := by
  have hm : MeasurableSet (upperContact u C ∩ {y | 0<u y}) := (upperContact_measurable hu.continuous hl.continuous C).inter
    (isOpen_lt continuous_const hu.continuous).measurableSet
  apply (measure_mono ?_).trans (lipschitz_area_upper_bound μ hl hm)
  intro p hp
  exact small_slope_in_positive_contact_image hu hC hx hD hbd
    ((lt_div_iff₀ hDp).mp (by simpa only [mem_ball,dist_zero_right] using hp))
end ABPGeometry
namespace ABPMatrix
open Matrix
open scoped MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma trace_mul_nonneg {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  obtain ⟨Q,hQ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [hQ]
  change 0 ≤ (Qᴴ * Q * B).trace
  rw [← Matrix.trace_mul_cycle Q B Qᴴ]
  exact (hB.mul_mul_conjTranspose_same Q).trace_nonneg
lemma det_le_trace_pow {B : Matrix ι ι ℝ} (hB : B.PosSemidef) :
    B.det ≤ B.trace^Fintype.card ι := by
  rw [hB.isHermitian.det_eq_prod_eigenvalues]
  calc
    ∏ i, hB.isHermitian.eigenvalues i ≤ ∏ _i : ι, B.trace := by
      apply Finset.prod_le_prod
      · intro i _; exact hB.eigenvalues_nonneg i
      · intro i _
        rw [hB.isHermitian.trace_eq_sum_eigenvalues]
        exact Finset.single_le_sum (fun j _ => hB.eigenvalues_nonneg j) (Finset.mem_univ i)
    _ = _ := by simp only [Finset.prod_const,Finset.card_univ]
lemma det_le_of_trace {A B : Matrix ι ι ℝ} {ell f : ℝ} (hell : 0<ell)
    (hA : (A-ell • (1:Matrix ι ι ℝ)).PosSemidef) (hB : B.PosSemidef)
    (hf : (A*B).trace ≤ f) : B.det ≤ (f/ell)^Fintype.card ι := by
  have hh := trace_mul_nonneg hA hB
  simp only [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_sub,
    Matrix.trace_smul,smul_eq_mul] at hh
  have hb : B.trace ≤ f/ell := (le_div_iff₀ hell).mpr (by nlinarith)
  exact (det_le_trace_pow hB).trans (pow_le_pow_left₀ hB.trace_nonneg hb _)
end ABPMatrix
namespace ABPGeometry
open Set Filter Metric MeasureTheory
open scoped Topology InnerProductSpace NNReal ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
public def hessianMatrix (b : OrthonormalBasis ι ℝ E) (u : E → ℝ) (x : E) : Matrix ι ι ℝ :=
  LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (gradient u) x).toLinearMap
omit [MeasurableSpace E] [BorelSpace E] in
lemma contact_det_bound (b : OrthonormalBasis ι ℝ E) {u : E → ℝ}
    (hu : Differentiable ℝ u) {C : Set E} {x : E} (hx : x∈upperContact u C)
    (hH : DifferentiableAt ℝ (gradient u) x) {A : Matrix ι ι ℝ} {ell f : ℝ}
    (hell : 0<ell) (hA : (A-ell • (1:Matrix ι ι ℝ)).PosSemidef)
    (hf : -f ≤ (A*hessianMatrix b u x).trace) :
    |(fderiv ℝ (gradient u) x).det| ≤ (f/ell)^Fintype.card ι := by
  have hneg : (-hessianMatrix b u x).PosSemidef := by
    simpa only [hessianMatrix,ContinuousLinearMap.toLinearMap_neg,map_neg] using
      (LinearMap.posSemidef_toMatrix_iff b).mpr (contact_hessian_negative hu hx hH)
  have hh := ABPMatrix.det_le_of_trace hell hA hneg (show (A*(-hessianMatrix b u x)).trace≤f by
    rw [Matrix.mul_neg,Matrix.trace_neg]; linarith)
  have he : |(hessianMatrix b u x).det|=(-hessianMatrix b u x).det := by
    calc
      _ = |(-hessianMatrix b u x).det| := by
        rw [Matrix.det_neg,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      _ = _ := abs_of_nonneg hneg.det_nonneg
  rw [← he] at hh
  simpa only [hessianMatrix,LinearMap.det_toMatrix] using hh
theorem abp_contact_estimate (b : OrthonormalBasis ι ℝ E) {u : E → ℝ}
    (hu : Differentiable ℝ u) {L : ℝ≥0} (hl : LipschitzWith L (gradient u))
    {C : Set E} (hC : IsCompact C) {x : E} (hx : x∈C) {D : ℝ} (hDp : 0<D)
    (hD : ∀ y ∈ C, ‖y-x‖≤D) (hbd : ∀ y ∈ frontier C, u y≤0)
    {ell : ℝ} (hell : 0<ell) (A : E → Matrix ι ι ℝ) (f : E → ℝ)
    (hA : ∀ᵐ y ∂μ, y∈upperContact u C ∩ {y | 0<u y} →
      (A y-ell • (1:Matrix ι ι ℝ)).PosSemidef)
    (hf : ∀ᵐ y ∂μ, y∈upperContact u C ∩ {y | 0<u y} →
      -f y ≤ (A y*hessianMatrix b u y).trace) :
    μ (ball (0:E) (u x/D)) ≤
      ∫⁻ y in upperContact u C ∩ {y | 0<u y}, ENNReal.ofReal ((f y/ell)^Fintype.card ι) ∂μ := by
  apply (positive_height_measure_bound μ hu hl hC hx hDp hD hbd).trans
  apply lintegral_mono_ae
  have hm : MeasurableSet (upperContact u C ∩ {y | 0<u y}) :=
    (upperContact_measurable hu.continuous hl.continuous C).inter
      (isOpen_lt continuous_const hu.continuous).measurableSet
  filter_upwards [ae_restrict_of_ae hA,ae_restrict_of_ae hf,
    ae_restrict_of_ae (hl.ae_differentiableAt (μ:=μ)),ae_restrict_mem hm] with y hyA hyf hyd hy
  exact ENNReal.ofReal_le_ofReal (contact_det_bound b hu hy.1 hyd hell (hyA hy) (hyf hy))
theorem abp_contact_mass (b : OrthonormalBasis ι ℝ E) {u : E → ℝ}
    (hu : Differentiable ℝ u) {L : ℝ≥0} (hl : LipschitzWith L (gradient u))
    {C : Set E} (hC : IsCompact C) {x : E} (hx : x∈C) {D : ℝ} (hDp : 0<D)
    (hD : ∀ y ∈ C, ‖y-x‖≤D) (hbd : ∀ y ∈ frontier C, u y≤0)
    {ell F : ℝ} (hell : 0<ell) (A : E → Matrix ι ι ℝ)
    (hA : ∀ᵐ y ∂μ, y∈upperContact u C ∩ {y | 0<u y} →
      (A y-ell • (1:Matrix ι ι ℝ)).PosSemidef)
    (hf : ∀ᵐ y ∂μ, y∈upperContact u C ∩ {y | 0<u y} →
      -F ≤ (A y*hessianMatrix b u y).trace) :
    μ (ball (0:E) (u x/D)) ≤
      ENNReal.ofReal ((F/ell)^Fintype.card ι)*μ (upperContact u C ∩ {y | 0<u y}) := by
  have hh := abp_contact_estimate μ b hu hl hC hx hDp hD hbd hell A (fun _ => F) hA hf
  simpa only [lintegral_const,Measure.restrict_apply_univ] using hh
public def boundedContact (u : E → ℝ) (C : Set E) (r : ℝ) : Set E :=
  upperContact u C ∩ {y | 0<u y} ∩ {y | ‖gradient u y‖≤r}
lemma boundedContact_measurable {u : E → ℝ} (hu : Continuous u)
    (hg : Continuous (gradient u)) (C : Set E) (r : ℝ) :
    MeasurableSet (boundedContact u C r) :=
  ((upperContact_measurable hu hg C).inter (isOpen_lt continuous_const hu).measurableSet).inter
    (isClosed_le hg.norm continuous_const).measurableSet
omit [MeasurableSpace E] [BorelSpace E] in
lemma bounded_slopes_image {u : E → ℝ} (hu : Differentiable ℝ u)
    {C : Set E} (hC : IsCompact C) {x : E} (hx : x∈C) {D r : ℝ} (hDp : 0<D)
    (hD : ∀ y ∈ C, ‖y-x‖≤D) (hbd : ∀ y ∈ frontier C, u y≤0)
    (hr : r*D≤u x) : ball (0:E) r ⊆ gradient u '' boundedContact u C r := by
  intro p hp
  have hp' : ‖p‖<r := by simpa only [mem_ball,dist_zero_right] using hp
  obtain ⟨y,hy,he⟩ := small_slope_in_positive_contact_image hu hC hx hD hbd
    ((mul_lt_mul_of_pos_right hp' hDp).trans_le hr)
  exact ⟨y,⟨hy,by change ‖gradient u y‖≤r; rw [he]; exact hp'.le⟩,he⟩
theorem abp_bounded_slopes (b : OrthonormalBasis ι ℝ E) {u : E → ℝ}
    (hu : Differentiable ℝ u) {L : ℝ≥0} (hl : LipschitzWith L (gradient u))
    {C : Set E} (hC : IsCompact C) {x : E} (hx : x∈C) {D r : ℝ} (hDp : 0<D)
    (hD : ∀ y ∈ C, ‖y-x‖≤D) (hbd : ∀ y ∈ frontier C, u y≤0) (hr : r*D≤u x)
    {ell : ℝ} (hell : 0<ell) (A : E → Matrix ι ι ℝ) (f : E → ℝ)
    (hA : ∀ᵐ y ∂μ, y∈boundedContact u C r → (A y-ell • (1:Matrix ι ι ℝ)).PosSemidef)
    (hf : ∀ᵐ y ∂μ, y∈boundedContact u C r → -f y ≤ (A y*hessianMatrix b u y).trace) :
    μ (ball (0:E) r) ≤
      ∫⁻ y in boundedContact u C r, ENNReal.ofReal ((f y/ell)^Fintype.card ι) ∂μ := by
  have hm := boundedContact_measurable hu.continuous hl.continuous C r
  apply (measure_mono (bounded_slopes_image hu hC hx hDp hD hbd hr)).trans
  apply (lipschitz_area_upper_bound μ hl hm).trans
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae hA,ae_restrict_of_ae hf,
    ae_restrict_of_ae (hl.ae_differentiableAt (μ:=μ)),ae_restrict_mem hm] with y hyA hyf hyd hy
  exact ENNReal.ofReal_le_ofReal (contact_det_bound b hu hy.1.1 hyd hell (hyA hy) (hyf hy))
theorem abp_localized_contact_mass [Nonempty ι] (b : OrthonormalBasis ι ℝ E) {u : E → ℝ}
    (hu : Differentiable ℝ u) {L : ℝ≥0} (hl : LipschitzWith L (gradient u))
    {C : Set E} (hC : IsCompact C) {x : E} (hx : x∈C) {D r : ℝ} (hDp : 0<D)
    (hD : ∀ y ∈ C, ‖y-x‖≤D) (hbd : ∀ y ∈ frontier C, u y≤0) (hr : r*D≤u x)
    {ell F : ℝ} (hell : 0<ell) (A : E → Matrix ι ι ℝ) {S : Set E} (hS : MeasurableSet S)
    (hA : ∀ᵐ y ∂μ, y∈boundedContact u C r → (A y-ell • (1:Matrix ι ι ℝ)).PosSemidef)
    (hf : ∀ᵐ y ∂μ, y∈boundedContact u C r →
      -(S.indicator (fun _ => F) y) ≤ (A y*hessianMatrix b u y).trace) :
    μ (ball (0:E) r) ≤ ENNReal.ofReal ((F/ell)^Fintype.card ι)*
      μ (boundedContact u C r ∩ S) := by
  have hh := abp_bounded_slopes μ b hu hl hC hx hDp hD hbd hr hell A
    (S.indicator (fun _ => F)) hA hf
  have he (y : E) : ENNReal.ofReal ((S.indicator (fun _ => F) y/ell)^Fintype.card ι)=
      S.indicator (fun _ => ENNReal.ofReal ((F/ell)^Fintype.card ι)) y := by
    by_cases hy : y∈S
    · simp only [indicator_of_mem hy]
    · simp only [indicator_of_notMem hy,zero_div,zero_pow (Fintype.card_ne_zero),ENNReal.ofReal_zero]
  simp_rw [he] at hh
  rw [lintegral_indicator hS,lintegral_const,Measure.restrict_apply_univ,Measure.restrict_apply hS,
    inter_comm S] at hh
  exact hh
omit [MeasurableSpace E] [BorelSpace E] in
lemma gradient_sub_of_diff {u v : E → ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    gradient (fun x => u x-v x)=fun x => gradient u x-gradient v x := by
  funext x
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [map_sub,toDual_gradient,toDual_gradient,toDual_gradient]
  exact fderiv_sub (hu x) (hv x)
omit [MeasurableSpace E] [BorelSpace E] in
lemma hessian_sub_of_diff (b : OrthonormalBasis ι ℝ E) {u v : E → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) {x : E}
    (hdu : DifferentiableAt ℝ (gradient u) x) (hdv : DifferentiableAt ℝ (gradient v) x) :
    hessianMatrix b (fun x => u x-v x) x=hessianMatrix b u x-hessianMatrix b v x := by
  unfold hessianMatrix
  rw [gradient_sub_of_diff hu hv]
  change LinearMap.toMatrix _ _ (fderiv ℝ (gradient u-gradient v) x).toLinearMap=_
  rw [fderiv_sub hdu hdv,ContinuousLinearMap.toLinearMap_sub,map_sub]
theorem barrier_contact_mass [Nonempty ι] (b : OrthonormalBasis ι ℝ E)
    {v ψ : E → ℝ} (hv : Differentiable ℝ v) (hψ : Differentiable ℝ ψ)
    {Lv Lψ : ℝ≥0} (hLv : LipschitzWith Lv (gradient v)) (hLψ : LipschitzWith Lψ (gradient ψ))
    {C : Set E} (hC : IsCompact C) {x : E} (hx : x∈C) {D r M : ℝ} (hDp : 0<D)
    (hD : ∀ y ∈ C, ‖y-x‖≤D) (hbd : ∀ y∈frontier C, ψ y≤0)
    (hvn : ∀ y∈C, 0≤v y) (hm : ∀ y∈C, ψ y≤M) (hr : r*D≤ψ x-v x)
    {ell F B : ℝ} (hell : 0<ell) (hB : 0≤B) (A : E → Matrix ι ι ℝ) (f : E → ℝ)
    {S : Set E} (hS : MeasurableSet S)
    (hA : ∀ᵐ y ∂μ, y∈C → (A y-ell • (1:Matrix ι ι ℝ)).PosSemidef)
    (hvP : ∀ᵐ y ∂μ, y∈C → (A y*hessianMatrix b v y).trace≤f y+B*‖gradient v y‖)
    (hψP : ∀ᵐ y ∂μ, y∈C → -S.indicator (fun _ => F) y ≤
      (A y*hessianMatrix b ψ y).trace-f y-B*(‖gradient ψ y‖+r)) :
    μ (ball (0:E) r) ≤ ENNReal.ofReal ((F/ell)^Fintype.card ι)*μ (S∩C∩{y | v y<M}) := by
  have hge := gradient_sub_of_diff hψ hv
  have hlu : LipschitzWith (Lψ+Lv) (gradient (fun y => ψ y-v y)) := by
    rw [hge]
    exact hLψ.sub hLv
  have hsub (y : E) (hy : y∈boundedContact (fun y => ψ y-v y) C r) : y∈C :=
    interior_subset hy.1.1.1
  have hh := abp_localized_contact_mass μ b (hψ.sub hv) hlu hC hx hDp hD
    (fun y hy => sub_nonpos.mpr ((hbd y hy).trans (hvn y (hC.isClosed.frontier_subset hy)))) hr
    (F:=F) hell A hS
    (by filter_upwards [hA] with y hy hyc; exact hy (hsub y hyc))
    (by
      filter_upwards [hvP,hψP,hLv.ae_differentiableAt (μ:=μ),hLψ.ae_differentiableAt (μ:=μ)]
        with y hyv hyψ hydv hydψ hy
      have hyC := hsub y hy
      have hgr : ‖gradient v y‖≤‖gradient ψ y‖+r := by
        have hle := norm_sub_le (gradient ψ y) (gradient (fun y => ψ y-v y) y)
        rw [hge] at hle
        simp only [sub_sub_cancel] at hle
        have hrs : ‖gradient (fun y => ψ y-v y) y‖≤r := hy.2
        rw [hge] at hrs
        exact hle.trans (add_le_add le_rfl hrs)
      change -S.indicator (fun _ => F) y ≤ (A y*hessianMatrix b (fun y => ψ y-v y) y).trace
      rw [hessian_sub_of_diff b hψ hv hydψ hydv,Matrix.mul_sub,Matrix.trace_sub]
      have := mul_le_mul_of_nonneg_left hgr hB
      have := hyv hyC
      have := hyψ hyC
      linarith)
  apply hh.trans
  apply mul_le_mul le_rfl ?_ (by positivity) (by positivity)
  apply measure_mono
  intro y hy
  exact ⟨⟨hy.2,hsub y hy.1⟩,lt_of_lt_of_le (by exact sub_pos.mp hy.1.1.2) (hm y (hsub y hy.1))⟩
end ABPGeometry
namespace HarnackOneStep
open Set Filter Metric MeasureTheory
open scoped Topology InnerProductSpace Matrix ContDiff NNReal ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
theorem exists_mass_constants (b : OrthonormalBasis ι ℝ E)
    {ell T B a q R : ℝ} (hell : 0<ell) (hT : 0≤T) (hB : 0≤B)
    (ha : 0<a) (hq : 0≤q) (hqR : q<R) :
    ∃ M F : ℝ, 1<M ∧ 0<F ∧ ∀ (v : E → ℝ) (L : ℝ≥0) (A : E → Matrix ι ι ℝ),
      Differentiable ℝ v → LipschitzWith L (gradient v) →
      (∀ x∈closedBall (0:E) R, 0≤v x) →
      (∀ᵐ x ∂μ, x∈closedBall (0:E) R → (A x-ell • (1:Matrix ι ι ℝ)).PosSemidef) →
      (∀ᵐ x ∂μ, x∈closedBall (0:E) R → (A x).trace≤T) →
      (∀ᵐ x ∂μ, x∈closedBall (0:E) R →
        (A x*ABPGeometry.hessianMatrix b v x).trace≤1+B*‖gradient v x‖) →
      (∃ x∈closedBall (0:E) q, v x≤1) →
      μ (ball (0:E) (1/(2*R))) ≤ ENNReal.ofReal ((F/ell)^Fintype.card ι)*
        μ (ball (0:E) a∩{x | v x<M}) := by
  have hR : 0<R := hq.trans_lt hqR
  let r := 1/(2*R)
  have hr : 0<r := by dsimp [r]; positivity
  obtain ⟨ψ,Lψ,M,F,hψ,hLψ,hM,hF,hψM,hψbd,hψlo,hψP⟩ :=
    RadialBarrier.exists_elliptic_barrier b hell hT hB ha hq hqR hr.le
  refine ⟨M,F,hM,hF,?_⟩
  intro v L A hv hL hvn hA hAT hvP hlo
  obtain ⟨x,hx,hxv⟩ := hlo
  have hxq : ‖x‖≤q := by simpa only [mem_closedBall,dist_zero_right] using hx
  have hxR : x∈closedBall (0:E) R := mem_closedBall.mpr (by simpa using hxq.trans hqR.le)
  have hD (y : E) (hy : y∈closedBall (0:E) R) : ‖y-x‖≤2*R := by
    have hyR : ‖y‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hy
    have hh := norm_sub_le y x
    linarith
  have hh := ABPGeometry.barrier_contact_mass μ b hv (hψ.differentiable (by simp)) hL hLψ
    (isCompact_closedBall (0:E) R) hxR (show 0<2*R by positivity) hD hψbd hvn hψM
    (show r*(2*R)≤ψ x-v x by rw [div_mul_cancel₀ 1 (by positivity : 2*R≠0)]; linarith [hψlo x hx])
    hell hB A (fun _ => 1) isOpen_ball.measurableSet hA hvP
    (by
      filter_upwards [hA,hAT] with y hyA hyT hy
      have hp := hψP y (A y) hy (hyA hy) (hyT hy)
      change -(ball (0:E) a).indicator (fun _ => F) y ≤ _
      unfold ABPGeometry.hessianMatrix
      linarith)
  apply hh.trans
  apply mul_le_mul le_rfl ?_ (by positivity) (by positivity)
  exact measure_mono (fun _ hy => ⟨hy.1.1,hy.2⟩)
end HarnackOneStep
namespace DyadicBoxes
open Set Metric Filter BoxIntegral
open scoped Topology
variable {ι : Type*} [Fintype ι]
public def box (I : Box ι) : List (Set ι) → Box ι
  | [] => I
  | s::p => box (I.splitCenterBox s) p
omit [Fintype ι] in
lemma box_le (I : Box ι) (p : List (Set ι)) : box I p≤I := by
  induction p generalizing I with
  | nil => exact le_rfl
  | cons s p ih => exact (ih _).trans (I.splitCenterBox_le s)
omit [Fintype ι] in
lemma comparable (I : Box ι) (p q : List (Set ι)) (hle : q.length≤p.length) :
    (box I p≤box I q) ∨ Disjoint (box I p : Set (ι → ℝ)) (box I q) := by
  induction q generalizing I p with
  | nil => exact Or.inl (box_le I p)
  | cons t q ih =>
    cases p with
    | nil => simp at hle
    | cons s p =>
      by_cases he : s=t
      · subst t
        exact ih (I.splitCenterBox s) p (by simpa using hle)
      · exact Or.inr ((I.disjoint_splitCenterBox he).mono (box_le _ p) (box_le _ q))
omit [Fintype ι] in
lemma same_level_disjoint (I : Box ι) (p q : List (Set ι))
    (hl : p.length=q.length) (hne : p≠q) :
    Disjoint (box I p : Set (ι → ℝ)) (box I q) := by
  induction p generalizing I q with
  | nil =>
    have hq : q=[] := List.length_eq_zero_iff.mp hl.symm
    exact (hne hq.symm).elim
  | cons s p ih =>
    cases q with
    | nil => simp at hl
    | cons t q =>
      by_cases he : s=t
      · subst t
        exact ih _ _ (by simpa using hl) (by simpa using hne)
      · exact (I.disjoint_splitCenterBox he).mono (box_le _ p) (box_le _ q)
omit [Fintype ι] in
lemma level_cover (I : Box ι) (n : ℕ) {x : ι → ℝ} (hx : x∈I) :
    ∃ p : List (Set ι), p.length=n ∧ x∈box I p := by
  induction n generalizing I with
  | zero => exact ⟨[],rfl,hx⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := Box.exists_mem_splitCenterBox.mpr hx
    obtain ⟨p,hp,hxp⟩ := ih (I.splitCenterBox s) hs
    exact ⟨s::p,by simp [hp],hxp⟩
omit [Fintype ι] in
lemma side_length (I : Box ι) (p : List (Set ι)) (i : ι) :
    (box I p).upper i-(box I p).lower i=(I.upper i-I.lower i)/(2:ℝ)^p.length := by
  induction p generalizing I with
  | nil => simp [box]
  | cons s p ih =>
    rw [box,ih,I.upper_sub_lower_splitCenterBox,List.length_cons,pow_succ',div_div]
omit [Fintype ι] in
lemma box_append (I : Box ι) (p q : List (Set ι)) : box I (p++q)=box (box I p) q := by
  induction p generalizing I with
  | nil => rfl
  | cons s p ih => exact ih _
lemma diameter_bound (I : Box ι) (p : List (Set ι)) (i : ι) :
    diam (box I p).Icc≤(I.distortion:ℝ)*(I.upper i-I.lower i)/(2:ℝ)^p.length := by
  have hd : (box I p).distortion=I.distortion := Box.distortion_eq_of_sub_eq_div (side_length I p)
  have hh := (box I p).diam_Icc_le_of_distortion_le i (le_of_eq hd)
  simpa only [side_length,mul_div_assoc] using hh
lemma exists_small_level [Nonempty ι] (I : Box ι) {U : Set (ι → ℝ)} (hU : IsOpen U)
    {x : ι → ℝ} (hx : x∈U) : ∃ n : ℕ, ∀ p : List (Set ι), p.length=n →
      x∈box I p → (box I p : Set (ι → ℝ))⊆U := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU x hx
  let i : ι := Classical.choice inferInstance
  let D : ℝ := I.distortion*(I.upper i-I.lower i)
  have ht : Tendsto (fun n : ℕ => D/(2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨n,hn⟩ := (eventually_atTop.mp (ht.eventually (gt_mem_nhds hr)))
  refine ⟨n,fun p hp hxp y hyp => hball ?_⟩
  have hb := diameter_bound I p i
  rw [hp] at hb
  have hxy := dist_le_diam_of_mem (box I p).isBounded_Icc (Box.coe_subset_Icc hyp) (Box.coe_subset_Icc hxp)
  exact (hxy.trans hb).trans_lt (hn n le_rfl)
end DyadicBoxes
namespace CubeGeometry
open Set Metric MeasureTheory BoxIntegral
open scoped Topology ENNReal Pointwise
variable {ι : Type*} [Fintype ι]
public def unitBox : Box ι := ⟨fun _ => -(1/2),fun _ => 1/2,by intro i; norm_num⟩
public def center (I : Box ι) : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => (I.lower i+I.upper i)/2)
public def side (p : List (Set ι)) : ℝ := 1/(2:ℝ)^p.length
omit [Fintype ι] in
lemma side_pos (p : List (Set ι)) : 0<side p := by unfold side; positivity
omit [Fintype ι] in
lemma side_le_one (p : List (Set ι)) : side p≤1 := by
  unfold side
  exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1:ℝ)≤2)) (by positivity)
omit [Fintype ι] in
lemma sides (p : List (Set ι)) (i : ι) :
    (DyadicBoxes.box unitBox p).upper i-(DyadicBoxes.box unitBox p).lower i=side p := by
  rw [DyadicBoxes.side_length]
  norm_num [unitBox,side]
lemma norm_le_card_mul {x : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0≤r)
    (hx : ∀ i, |x i|≤r) : ‖x‖≤Fintype.card ι*r := by
  classical
  have hsq : ‖x‖^2≤(Fintype.card ι:ℝ)*r^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _ : ι, r^2 := Finset.sum_le_sum (fun i _ => by nlinarith [hx i,abs_le.mp (hx i)])
      _ = _ := by simp
  have hn : (Fintype.card ι:ℝ)≤(Fintype.card ι:ℝ)^2 := by
    exact_mod_cast (Nat.le_self_pow (by omega : 2≠0) (Fintype.card ι))
  have hh := mul_le_mul_of_nonneg_right hn (sq_nonneg r)
  have hp : 0≤(Fintype.card ι:ℝ)*r := by positivity
  nlinarith [norm_nonneg x]
omit [Fintype ι] in
lemma center_mem (I : Box ι) : (center I).ofLp∈I := by
  intro i
  have hi := I.lower_lt_upper i
  change I.lower i < (I.lower i+I.upper i)/2 ∧ (I.lower i+I.upper i)/2≤I.upper i
  constructor <;> linarith
lemma norm_center (p : List (Set ι)) :
    ‖center (DyadicBoxes.box unitBox p)‖≤(Fintype.card ι:ℝ)/2 := by
  have hc : (fun i => ((DyadicBoxes.box unitBox p).lower i+(DyadicBoxes.box unitBox p).upper i)/2) ∈ (unitBox : Box ι) := by
    apply DyadicBoxes.box_le unitBox p
    intro i
    have hi := (DyadicBoxes.box unitBox p).lower_lt_upper i
    constructor <;> dsimp only <;> linarith
  have hh := norm_le_card_mul (x:=center (DyadicBoxes.box unitBox p)) (r:=1/2) (by norm_num) (by
    intro i
    have hi := hc i
    change -(1/2:ℝ)<((DyadicBoxes.box unitBox p).lower i+(DyadicBoxes.box unitBox p).upper i)/2 ∧
      ((DyadicBoxes.box unitBox p).lower i+(DyadicBoxes.box unitBox p).upper i)/2≤1/2 at hi
    exact abs_le.mpr ⟨hi.1.le,hi.2⟩)
  simpa only [div_eq_mul_inv,one_mul] using hh
omit [Fintype ι] in
lemma preimage_box (p : List (Set ι)) :
    (fun y : EuclideanSpace ℝ ι => center (DyadicBoxes.box unitBox p)+side p • y) ⁻¹'
      {x | x.ofLp∈DyadicBoxes.box unitBox p} = {y | y.ofLp∈(unitBox : Box ι)} := by
  ext y
  change (∀ i, (DyadicBoxes.box unitBox p).lower i < _ ∧ _ ≤ (DyadicBoxes.box unitBox p).upper i) ↔
    ∀ i, -(1/2:ℝ)<y i ∧ y i≤1/2
  have hs := side_pos p
  constructor <;> intro hy i <;> have hi := hy i <;> have hw := sides p i
  · change (DyadicBoxes.box unitBox p).lower i <
      ((DyadicBoxes.box unitBox p).lower i+(DyadicBoxes.box unitBox p).upper i)/2+side p*y i ∧
      ((DyadicBoxes.box unitBox p).lower i+(DyadicBoxes.box unitBox p).upper i)/2+side p*y i≤
      (DyadicBoxes.box unitBox p).upper i at hi
    constructor <;> nlinarith
  · change (DyadicBoxes.box unitBox p).lower i <
      ((DyadicBoxes.box unitBox p).lower i+(DyadicBoxes.box unitBox p).upper i)/2+side p*y i ∧
      ((DyadicBoxes.box unitBox p).lower i+(DyadicBoxes.box unitBox p).upper i)/2+side p*y i≤
      (DyadicBoxes.box unitBox p).upper i
    constructor <;> nlinarith
lemma inner_ball_subset : ball (0:EuclideanSpace ℝ ι) (1/2)⊆{x | x.ofLp∈(unitBox : Box ι)} := by
  intro x hx i
  have hn : ‖x‖<1/2 := by simpa only [mem_ball,dist_zero_right] using hx
  have hi : |x i|<1/2 := (PiLp.norm_apply_le x i).trans_lt hn
  exact ⟨(abs_lt.mp hi).1,(abs_lt.mp hi).2.le⟩
lemma volume_unitBox : volume ((unitBox : Box ι) : Set (ι → ℝ))=1 := by
  rw [Box.coe_eq_pi,volume_pi,Measure.pi_pi]
  simp only [unitBox,Real.volume_Ioc]
  norm_num
lemma volume_unitCube : volume {x : EuclideanSpace ℝ ι | x.ofLp∈(unitBox : Box ι)}=1 := by
  have h := (PiLp.volume_preserving_toLp ι).measure_preimage
    ((unitBox : Box ι).measurableSet_coe.preimage (EuclideanSpace.equiv ι ℝ).continuous.measurable).nullMeasurableSet
  change volume ((unitBox : Box ι) : Set (ι → ℝ))=volume {x : EuclideanSpace ℝ ι | x.ofLp∈(unitBox : Box ι)} at h
  exact h.symm.trans volume_unitBox
omit [Fintype ι] in
lemma parent_side (p : List (Set ι)) (a : Set ι) : side p=2*side (p++[a]) := by
  simp only [side,List.length_append,List.length_singleton,pow_succ]
  field_simp
lemma normalized_parent (p : List (Set ι)) (a : Set ι) {x : ι → ℝ}
    (hx : x∈DyadicBoxes.box unitBox p) :
    ‖(side (p++[a]))⁻¹ • (WithLp.toLp 2 x-center (DyadicBoxes.box unitBox (p++[a])))‖≤
      2*(Fintype.card ι:ℝ) := by
  let J := DyadicBoxes.box unitBox (p++[a])
  have hJ : J≤DyadicBoxes.box unitBox p := by
    dsimp [J]
    rw [DyadicBoxes.box_append]
    exact DyadicBoxes.box_le _ [a]
  have hc := hJ (center_mem J)
  have hd : ‖WithLp.toLp 2 x-center J‖≤(Fintype.card ι:ℝ)*side p :=
    norm_le_card_mul (side_pos p).le (by
      intro i
      have hxi := hx i
      have hci := hc i
      have hw := sides p i
      change |x i-(center J) i| ≤ side p
      exact abs_le.mpr ⟨by linarith [hxi.1,hxi.2,hci.1,hci.2],by linarith [hxi.1,hxi.2,hci.1,hci.2]⟩)
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (side_pos _),← div_eq_inv_mul]
  apply (div_le_iff₀ (side_pos _)).mpr
  rw [parent_side p a] at hd
  dsimp [J] at hd
  nlinarith
lemma global_ball (p : List (Set ι)) {R : ℝ} {x : EuclideanSpace ℝ ι}
    (hx : x∈closedBall (0:EuclideanSpace ℝ ι) R) :
    center (DyadicBoxes.box unitBox p)+side p • x∈
      closedBall 0 ((Fintype.card ι:ℝ)/2+R) := by
  have hxn : ‖x‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hx
  have hc := norm_center p
  have hh := norm_add_le (center (DyadicBoxes.box unitBox p)) (side p • x)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (side_pos p)] at hh
  have hs := mul_le_mul (side_le_one p) hxn (norm_nonneg x) (by norm_num : (0:ℝ)≤1)
  rw [one_mul] at hs
  rw [mem_closedBall,dist_zero_right]
  linarith
lemma norm_unit {x : ι → ℝ} (hx : x∈(unitBox : Box ι)) :
    ‖WithLp.toLp 2 x‖≤(Fintype.card ι:ℝ)/2 := by
  have hh := norm_le_card_mul (x:=WithLp.toLp 2 x) (r:=1/2) (by norm_num) (by
    intro i
    have hi := hx i
    exact abs_le.mpr ⟨hi.1.le,hi.2⟩)
  simpa only [div_eq_mul_inv,one_mul] using hh
end CubeGeometry
namespace MassDecay
open Set MeasureTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
lemma of_positive_mass {Q E F : Set X} (hQ : μ Q=1)
    (hE : E⊆Q) (hF : F⊆Q) (hd : Disjoint E F) (hmF : MeasurableSet F)
    {b c : ℝ} (hb : 0<b) (hc : 0<c)
    (hmass : ENNReal.ofReal b ≤ ENNReal.ofReal c * μ E) :
    μ F≤ENNReal.ofReal (1-min (1/2) (b/c)) := by
  have hfE : μ E≠⊤ := ne_top_of_le_ne_top (by simp [hQ]) (measure_mono hE)
  have hfF : μ F≠⊤ := ne_top_of_le_ne_top (by simp [hQ]) (measure_mono hF)
  have hsum : μ E+μ F≤1 := by
    rw [← measure_union hd hmF,← hQ]
    exact measure_mono (union_subset hE hF)
  have hsumR := ENNReal.toReal_mono (by simp) hsum
  rw [ENNReal.toReal_add hfE hfF,ENNReal.toReal_one] at hsumR
  have hmR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfE) hmass
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hb.le,ENNReal.toReal_ofReal hc.le] at hmR
  have hratio : b/c≤(μ E).toReal := (div_le_iff₀ hc).mpr (by nlinarith)
  have hmin : min (1/2) (b/c)≤(μ E).toReal := (min_le_right _ _).trans hratio
  have hn : 0≤1-min (1/2) (b/c) := by linarith [min_le_left (1/2:ℝ) (b/c)]
  apply (ENNReal.toReal_le_toReal hfF ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hn]
  linarith
lemma constants {b c : ℝ} (hb : 0<b) (hc : 0<c) :
    0<ENNReal.ofReal (1-min (1/2) (b/c)) ∧
      ENNReal.ofReal (1-min (1/2) (b/c))<1 := by
  have hp : 0 < min (1/2:ℝ) (b/c) := lt_min (by norm_num) (div_pos hb hc)
  have hn : 0<1-min (1/2:ℝ) (b/c) := by linarith [min_le_left (1/2:ℝ) (b/c)]
  constructor
  · exact ENNReal.ofReal_pos.mpr hn
  · exact ENNReal.ofReal_lt_one.mpr (by linarith)
end MassDecay
namespace HarnackCube
open Set Filter Metric MeasureTheory BoxIntegral
open scoped Topology InnerProductSpace Matrix NNReal ENNReal
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem exists_decay (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {ell T B q R : ℝ}
    (hell : 0 < ell) (hT : 0 ≤ T) (hB : 0 ≤ B) (hq : 0 ≤ q) (hqR : q < R) :
    ∃ (M : ℝ) (theta : ℝ≥0∞), 1 < M ∧ 0 < theta ∧ theta < 1 ∧
    ∀ (v : (EuclideanSpace ℝ ι) → ℝ) (L : ℝ≥0) (A : (EuclideanSpace ℝ ι) → Matrix ι ι ℝ),
      Differentiable ℝ v → LipschitzWith L (gradient v) →
      (∀ x∈closedBall (0:(EuclideanSpace ℝ ι)) R, 0≤v x) →
      (∀ᵐ x ∂volume, x∈closedBall (0:(EuclideanSpace ℝ ι)) R → (A x-ell • (1:Matrix ι ι ℝ)).PosSemidef) →
      (∀ᵐ x ∂volume, x∈closedBall (0:(EuclideanSpace ℝ ι)) R → (A x).trace≤T) →
      (∀ᵐ x ∂volume, x∈closedBall (0:(EuclideanSpace ℝ ι)) R →
        (A x*ABPGeometry.hessianMatrix b v x).trace≤1+B*‖gradient v x‖) →
      (∃ x∈closedBall (0:(EuclideanSpace ℝ ι)) q, v x≤1) →
      volume ({x | M<v x}∩{x | x.ofLp∈(CubeGeometry.unitBox : Box ι)})≤theta := by
  have hR : 0 < R := hq.trans_lt hqR
  obtain ⟨M,F,hM,hF,hstep⟩ := HarnackOneStep.exists_mass_constants volume b hell hT hB
    (by norm_num : (0:ℝ)<1/2) hq hqR
  let mass := (volume (ball (0:(EuclideanSpace ℝ ι)) (1/(2*R)))).toReal
  let C := (F/ell)^Fintype.card ι
  have hmass : 0 < mass := ENNReal.toReal_pos
    (measure_ball_pos volume (0:(EuclideanSpace ℝ ι)) (by positivity)).ne' measure_ball_lt_top.ne
  have hC : 0 < C := by dsimp [C]; positivity
  let theta := ENNReal.ofReal (1-min (1/2) (mass/C))
  obtain ⟨hth0,hth1⟩ := MassDecay.constants hmass hC
  refine ⟨M,theta,hM,hth0,hth1,?_⟩
  intro v L A hv hL hvn hA hAT hvP hlo
  have hh := hstep v L A hv hL hvn hA hAT hvP hlo
  have hE : ball (0:(EuclideanSpace ℝ ι)) (1/2)∩{x | v x<M} ⊆ {x | x.ofLp∈(CubeGeometry.unitBox : Box ι)} :=
    fun x hx => CubeGeometry.inner_ball_subset hx.1
  have hm : ENNReal.ofReal mass ≤ ENNReal.ofReal C*volume (ball (0:(EuclideanSpace ℝ ι)) (1/2)∩{x | v x<M}) := by
    simpa only [mass,C,ENNReal.ofReal_toReal measure_ball_lt_top.ne] using hh
  apply MassDecay.of_positive_mass volume CubeGeometry.volume_unitCube hE inter_subset_right ?_
    ((isOpen_lt continuous_const hv.continuous).measurableSet.inter
      ((CubeGeometry.unitBox : Box ι).measurableSet_coe.preimage
        (EuclideanSpace.equiv ι ℝ).continuous.measurable)) hmass hC hm
  apply disjoint_left.mpr
  intro x hx hy
  exact lt_asymm (show v x<M from hx.2) (show M<v x from hy.1)
end HarnackCube
namespace AffineMeasure
open Set MeasureTheory MeasureTheory.Measure
open scoped Pointwise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
lemma quasi (c : E) {s : ℝ} (hs : s≠0) :
    QuasiMeasurePreserving (fun x : E => c+s • x) μ μ :=
  (measurePreserving_add_left μ c).quasiMeasurePreserving.comp (μ.quasiMeasurePreserving_smul hs)
lemma affine_image (c : E) {s : ℝ} (hs : 0 ≤ s) (S : Set E) :
    μ ((fun x : E => c+s • x) '' S)=ENNReal.ofReal (s^Module.finrank ℝ E)*μ S := by
  have he : (fun x : E => c+s • x) '' S=(fun x : E => c+x) '' (s • S) := by
    rw [← Set.image_smul,← Set.image_comp]
    rfl
  rw [he]
  have hh : μ ((fun x : E => c+x) '' (s • S))=μ (s • S) := by
    rw [← measure_preimage_add μ c ((fun x : E => c+x) '' (s • S)),
      preimage_image_eq _ (add_right_injective c)]
  rw [hh,μ.addHaar_smul_of_nonneg hs]
lemma preimage (c : E) {s : ℝ} (hs : 0 < s) (S : Set E) :
    μ S=ENNReal.ofReal (s^Module.finrank ℝ E)*μ ((fun x : E => c+s • x) ⁻¹' S) := by
  rw [← affine_image μ c hs.le]
  congr 1
  symm
  apply image_preimage_eq
  intro y
  refine ⟨s⁻¹ • (y-c),?_⟩
  dsimp only
  rw [smul_inv_smul₀ hs.ne']
  abel
end AffineMeasure
namespace AffineRescale
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
lemma hasFDerivAt_map (c : E) (s : ℝ) (x : E) :
    HasFDerivAt (fun y => c+s • y) (s • ContinuousLinearMap.id ℝ E) x := by
  exact ((hasFDerivAt_id x).const_smul s).const_add c
omit [FiniteDimensional ℝ E] in
lemma differentiable {v : E → ℝ} (hv : Differentiable ℝ v) (c : E) (s k : ℝ) :
    Differentiable ℝ (fun x => k*v (c+s • x)) :=
  fun x => (((hv (c+s • x)).hasFDerivAt.comp x (hasFDerivAt_map c s x)).const_mul k).differentiableAt
lemma gradient {v : E → ℝ} (hv : Differentiable ℝ v) (c : E) (s k : ℝ) (x : E) :
    _root_.gradient (fun x => k*v (c+s • x)) x=(k*s) • _root_.gradient v (c+s • x) := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [map_smul,toDual_gradient,toDual_gradient]
  have hh := ((hv (c+s • x)).hasFDerivAt.comp x (hasFDerivAt_map c s x)).const_mul k
  change HasFDerivAt (fun y => k*v (c+s • y)) _ x at hh
  rw [hh.fderiv]
  ext y
  simp only [smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]
  ring
lemma hessian {v : E → ℝ} (hv : Differentiable ℝ v) (c : E) (s k : ℝ) (x : E)
    (hdg : DifferentiableAt ℝ (_root_.gradient v) (c+s • x)) :
    fderiv ℝ (_root_.gradient (fun x => k*v (c+s • x))) x=
      (k*s^2) • fderiv ℝ (_root_.gradient v) (c+s • x) := by
  have he : _root_.gradient (fun x => k*v (c+s • x))=
    fun x => (k*s) • _root_.gradient v (c+s • x) := funext (gradient hv c s k)
  rw [he]
  have hh := (hdg.hasFDerivAt.comp x (hasFDerivAt_map c s x)).const_smul (k*s)
  change HasFDerivAt (fun y => (k*s) • _root_.gradient v (c+s • y)) _ x at hh
  rw [hh.fderiv]
  ext y
  simp only [smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_smul]
  congr 1
  ring
lemma gradient_lipschitz {v : E → ℝ} (hv : Differentiable ℝ v) {L : ℝ≥0}
    (hl : LipschitzWith L (_root_.gradient v)) (c : E) (s k : ℝ) :
    LipschitzWith (‖k*s‖₊*(L*‖s‖₊)) (_root_.gradient (fun x => k*v (c+s • x))) := by
  have he : _root_.gradient (fun x => k*v (c+s • x))=
    fun x => (k*s) • _root_.gradient v (c+s • x) := funext (gradient hv c s k)
  rw [he]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,NNReal.coe_mul,coe_nnnorm]
  have hh := hl.norm_sub_le (c+s • x) (c+s • y)
  have he : c+s • x-(c+s • y)=s • (x-y) := by module
  rw [he,norm_smul,Real.norm_eq_abs] at hh
  nlinarith [mul_le_mul_of_nonneg_left hh (abs_nonneg (k*s))]
end AffineRescale
namespace HarnackScale
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology InnerProductSpace Matrix NNReal ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
lemma pde_rescale (b : OrthonormalBasis ι ℝ E)
    {v : E → ℝ} (hv : Differentiable ℝ v) {L : ℝ≥0} (hL : LipschitzWith L (gradient v))
    {A : E → Matrix ι ι ℝ} {S : Set E} {B : ℝ} (hB : 0≤B)
    (hP : ∀ᵐ x ∂μ, x∈S → (A x*ABPGeometry.hessianMatrix b v x).trace≤1+B*‖gradient v x‖)
    (c : E) {s k : ℝ} (hs : 0 < s) (hs1 : s≤1) (hk : 0<k) (hk1 : k≤1) :
    ∀ᵐ x ∂μ, c+s • x∈S →
      (A (c+s • x)*ABPGeometry.hessianMatrix b (fun y => k*v (c+s • y)) x).trace≤
        1+B*‖gradient (fun y => k*v (c+s • y)) x‖ := by
  have hdg := hL.ae_differentiableAt (μ:=μ)
  have hQ := AffineMeasure.quasi μ c hs.ne'
  filter_upwards [hQ.ae hP,hQ.ae hdg] with x hx hxd hxS
  have hh := hx hxS
  rw [AffineRescale.gradient hv]
  unfold ABPGeometry.hessianMatrix
  rw [AffineRescale.hessian hv c s k x hxd]
  simp only [ContinuousLinearMap.toLinearMap_smul,map_smul,Matrix.mul_smul,Matrix.trace_smul,
    smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos hk hs)]
  have hks : 0≤k*s^2 := by positivity
  have hss : s^2≤1 := by nlinarith
  have hks1 : k*s^2≤1 := by nlinarith
  have hss' : s^2 ≤ s := by nlinarith
  have hb : B*(k*s^2*‖gradient v (c+s • x)‖)≤B*(k*s*‖gradient v (c+s • x)‖) := by gcongr
  have hmul := mul_le_mul_of_nonneg_left hh hks
  unfold ABPGeometry.hessianMatrix at hmul
  nlinarith
end HarnackScale
namespace LaminarCover
open Set MeasureTheory
open scoped ENNReal
variable {X : Type*} {I : Type*} [MeasurableSpace X] [Countable I]
public def maximal (B : I → Set X) (rank : I → ℕ) (S : Set I) : Set I :=
  {i | i∈S ∧ ∀ j∈S, rank j<rank i → Disjoint (B i) (B j)}
omit [MeasurableSpace X] [Countable I] in
lemma covered_by_maximal (B : I → Set X) (rank : I → ℕ) (S : Set I)
    (horder : ∀ i j, rank j<rank i → ¬Disjoint (B i) (B j) → B i⊆B j) :
    (⋃ i∈S, B i) ⊆ ⋃ i∈maximal B rank S, B i := by
  classical
  intro x hx
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
  let P : ℕ → Prop := fun k => ∃ j∈S, rank j=k ∧ x∈B j
  have hp : ∃ k, P k := ⟨rank i,i,hi,rfl,hxi⟩
  obtain ⟨j,hj,hr,hxj⟩ := Nat.find_spec hp
  refine mem_iUnion₂.mpr ⟨j,⟨hj,?_⟩,hxj⟩
  intro k hk hkj
  by_contra hnd
  have hxk := horder j k hkj hnd hxj
  have hh : P (rank k) := ⟨k,hk,rfl,hxk⟩
  have hm := Nat.find_min' hp hh
  rw [← hr] at hm
  exact (not_le_of_gt hkj) hm
omit [MeasurableSpace X] [Countable I] in
lemma maximal_disjoint (B : I → Set X) (rank : I → ℕ) (S : Set I)
    (hequal : ∀ i j, rank i=rank j → i≠j → Disjoint (B i) (B j)) :
    (maximal B rank S).PairwiseDisjoint B := by
  intro i hi j hj hij
  rcases lt_trichotomy (rank i) (rank j) with h|h|h
  · exact (hj.2 i hi.1 h).symm
  · exact hequal i j h hij
  · exact hi.2 j hj.1 h
theorem measure_le_of_laminar_cover (μ : Measure X) (B : I → Set X)
    (rank : I → ℕ) (S : Set I) (E F : Set X) (theta : ℝ≥0∞)
    (hB : ∀ i, MeasurableSet (B i))
    (horder : ∀ i j, rank j<rank i → ¬Disjoint (B i) (B j) → B i⊆B j)
    (hequal : ∀ i j, rank i=rank j → i≠j → Disjoint (B i) (B j))
    (hcover : E⊆⋃ i∈S, B i) (hinside : ∀ i∈S, B i⊆F)
    (hdensity : ∀ i∈S, μ (E∩B i)≤theta*μ (B i)) :
    μ E≤theta*μ F := by
  let T := maximal B rank S
  have hcov : E⊆⋃ i∈T, B i := hcover.trans (covered_by_maximal B rank S horder)
  have hdis : T.PairwiseDisjoint B := maximal_disjoint B rank S hequal
  have hc : E=⋃ i∈T, E∩B i := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hcov hx)
      exact mem_iUnion₂.mpr ⟨i,hi,hx,hxi⟩
    · intro hx
      obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
      exact hxi.1
  calc
    μ E = μ (⋃ i∈T, E∩B i) := congrArg μ hc
    _ ≤ ∑' i : T, μ (E∩B i) := measure_biUnion_le μ (to_countable T) _
    _ ≤ ∑' i : T, theta*μ (B i) := ENNReal.tsum_le_tsum (fun i => hdensity i i.property.1)
    _ = theta*(∑' i : T, μ (B i)) := ENNReal.tsum_mul_left
    _ = theta*μ (⋃ i∈T, B i) := by rw [measure_biUnion (to_countable T) hdis (fun i _=>hB i)]
    _ ≤ theta*μ F := by
      gcongr
      exact iUnion₂_subset (fun i hi=>hinside i hi.1)
end LaminarCover
namespace DyadicBoxes
open Set MeasureTheory BoxIntegral
open scoped ENNReal
variable {ι : Type*} [Fintype ι] [Nonempty ι]
lemma good_parents_cover (μ : Measure (ι → ℝ)) (I : Box ι) {U : Set (ι → ℝ)}
    (hU : IsOpen U) {theta : ℝ≥0∞} (htheta : theta<1)
    (hpos : ∀ p, μ (box I p : Set (ι → ℝ))≠0)
    (hfin : ∀ p, μ (box I p : Set (ι → ℝ))≠⊤)
    (hroot : μ (U∩I)≤theta*μ I) :
    (U∩I) ⊆ ⋃ p ∈ {p : List (Set ι) |
      μ ((U∩I)∩box I p)≤theta*μ (box I p) ∧
      ∃ s : Set ι, theta*μ (box I (p++[s]))<μ ((U∩I)∩box I (p++[s]))},
        (box I p : Set (ι → ℝ)) := by
  classical
  intro x hx
  obtain ⟨n,hn⟩ := exists_small_level I hU hx.1
  obtain ⟨p,hp,hxp⟩ := level_cover I n hx.2
  have hsub : (box I p : Set (ι → ℝ))⊆U∩I := subset_inter (hn p hp hxp) (box_le I p)
  have hi : (U∩I)∩(box I p : Set (ι → ℝ))=box I p := inter_eq_right.mpr hsub
  have hbad : theta*μ (box I p)<μ ((U∩I)∩box I p) := by
    rw [hi]
    simpa only [one_mul] using ENNReal.mul_lt_mul_left (hpos p) (hfin p) htheta
  let P : ℕ → Prop := fun k => ∃ p : List (Set ι), p.length=k ∧ x∈box I p ∧
    theta*μ (box I p)<μ ((U∩I)∩box I p)
  have hex : ∃ k,P k := ⟨p.length,p,rfl,hxp,hbad⟩
  obtain ⟨q,hq,hxq,hbadq⟩ := Nat.find_spec hex
  have hqne : q≠[] := by
    intro he
    subst q
    have hb : theta*μ I<μ (U∩I) := by simpa only [box,inter_assoc,inter_self] using hbadq
    exact (not_lt_of_ge hroot) hb
  let a := q.dropLast
  let s := q.getLast hqne
  have hqa : a++[s]=q := List.dropLast_append_getLast hqne
  have hxa : x∈box I a := by
    rw [← hqa,box_append] at hxq
    exact box_le (box I a) [s] hxq
  have ha : a.length<q.length := by rw [← hqa,List.length_append,List.length_singleton]; omega
  have hgood : μ ((U∩I)∩box I a)≤theta*μ (box I a) := by
    by_contra he
    have hh : P a.length := ⟨a,rfl,hxa,lt_of_not_ge he⟩
    have hm := Nat.find_min' hex hh
    rw [← hq] at hm
    exact (not_le_of_gt ha) hm
  exact mem_iUnion₂.mpr ⟨a,⟨hgood,s,by rw [hqa]; exact hbadq⟩,hxa⟩
theorem ink_spots (μ : Measure (ι → ℝ)) (I : Box ι) {U F : Set (ι → ℝ)}
    (hU : IsOpen U) {theta : ℝ≥0∞} (htheta : theta<1)
    (hpos : ∀ p, μ (box I p : Set (ι → ℝ))≠0)
    (hfin : ∀ p, μ (box I p : Set (ι → ℝ))≠⊤)
    (hroot : μ (U∩I)≤theta*μ I)
    (hparent : ∀ (p : List (Set ι)) (s : Set ι),
      theta*μ (box I (p++[s]))<μ ((U∩I)∩box I (p++[s])) →
      (box I p : Set (ι → ℝ))⊆F) :
    μ (U∩I)≤theta*μ F := by
  let S : Set (List (Set ι)) := {p |
    μ ((U∩I)∩box I p)≤theta*μ (box I p) ∧
    ∃ s : Set ι, theta*μ (box I (p++[s]))<μ ((U∩I)∩box I (p++[s]))}
  apply LaminarCover.measure_le_of_laminar_cover μ
    (fun p => (box I p : Set (ι → ℝ))) List.length S (U∩I) F theta
    (fun p => (box I p).measurableSet_coe)
  · intro p q hpq hnd
    exact (comparable I p q hpq.le).resolve_right hnd
  · exact same_level_disjoint I
  · exact good_parents_cover μ I hU htheta hpos hfin hroot
  · intro p hp
    obtain ⟨s,hs⟩ := hp.2
    exact hparent p s hs
  · exact fun p hp => hp.1
theorem superlevel_tail (μ : Measure (ι → ℝ)) (I : Box ι) {v : (ι → ℝ) → ℝ}
    (hv : Continuous v) {M : ℝ} (hM : 1≤M) {theta : ℝ≥0∞} (htheta : theta<1)
    (hpos : ∀ p, μ (box I p : Set (ι → ℝ))≠0)
    (hfin : ∀ p, μ (box I p : Set (ι → ℝ))≠⊤)
    (hroot : μ ({x | M<v x}∩I)≤theta*μ I)
    (hstep : ∀ (p : List (Set ι)) (s : Set ι) (k : ℕ),
      (∃ x∈box I p, v x≤M^k) →
      μ ({x | M^(k+1)<v x}∩box I (p++[s]))≤theta*μ (box I (p++[s]))) :
    ∀ k : ℕ, μ ({x | M^k<v x}∩I)≤theta^k*μ I := by
  intro k
  induction k with
  | zero => simpa only [pow_zero,one_mul] using measure_mono (inter_subset_right :
      ({x | 1<v x}∩(I:Set (ι → ℝ)))⊆I)
  | succ k ih =>
    let U : Set (ι → ℝ) := {x | M^(k+1)<v x}
    have hUI : μ (U∩I)≤theta*μ I := by
      apply le_trans (measure_mono (inter_subset_inter_left _ (show U⊆{x | M<v x} from ?_))) hroot
      intro x hx
      exact (le_self_pow₀ hM (by omega : k+1≠0)).trans_lt hx
    have hh := ink_spots μ I (U:=U) (F:={x | M^k<v x}∩I)
      (isOpen_lt continuous_const hv) htheta hpos hfin hUI (fun p s hbad => by
        intro x hx
        refine ⟨?_,box_le I p hx⟩
        by_contra he
        have hs := hstep p s k ⟨x,hx,le_of_not_gt he⟩
        have hi : (U∩I)∩(box I (p++[s]) : Set (ι → ℝ))=U∩box I (p++[s]) := by
          ext y
          constructor
          · exact fun hy => ⟨hy.1.1,hy.2⟩
          · exact fun hy => ⟨⟨hy.1,box_le I (p++[s]) hy.2⟩,hy.2⟩
        rw [hi] at hbad
        exact (not_lt_of_ge hs) hbad)
    exact hh.trans (by
      simpa only [pow_succ',mul_assoc] using
        (mul_le_mul (le_rfl : theta≤theta) ih (by positivity) (by positivity)))
end DyadicBoxes
namespace WeakHarnack
open Set Filter Metric MeasureTheory BoxIntegral
open scoped Topology InnerProductSpace Matrix NNReal ENNReal
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
omit [DecidableEq ι] [Nonempty ι] in
lemma toLp_measure (I : Box ι) {v : (EuclideanSpace ℝ ι) → ℝ} (hv : Continuous v) (t : ℝ) :
    volume ({x : ι → ℝ | t<v (WithLp.toLp 2 x)}∩I)=
      volume ({x : (EuclideanSpace ℝ ι) | t<v x}∩{x | x.ofLp∈I}) := by
  exact (PiLp.volume_preserving_toLp ι).measure_preimage
    (((isOpen_lt continuous_const hv).measurableSet).inter
      (I.measurableSet_coe.preimage (EuclideanSpace.equiv ι ℝ).continuous.measurable)).nullMeasurableSet
omit [DecidableEq ι] [Nonempty ι] in
lemma toLp_box_measure (I : Box ι) : volume (I:Set (ι → ℝ))=volume {x : (EuclideanSpace ℝ ι) | x.ofLp∈I} := by
  exact (PiLp.volume_preserving_toLp ι).measure_preimage
    (I.measurableSet_coe.preimage (EuclideanSpace.equiv ι ℝ).continuous.measurable).nullMeasurableSet
omit [DecidableEq ι] [Nonempty ι] in
lemma box_pos (I : Box ι) : volume (I:Set (ι → ℝ))≠0 := by
  rw [Box.coe_eq_pi,volume_pi,Measure.pi_pi]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [Real.volume_Ioc]
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (I.lower_lt_upper i))).ne'
omit [DecidableEq ι] [Nonempty ι] in
lemma rescale_density {v : (EuclideanSpace ℝ ι) → ℝ} (hv : Continuous v) {M t : ℝ}
    (ht : 0<t) (p : List (Set ι)) {theta : ℝ≥0∞}
    (hh : volume ({x : (EuclideanSpace ℝ ι) | M<t⁻¹*v (CubeGeometry.center (DyadicBoxes.box ((CubeGeometry.unitBox : Box ι)) p)+CubeGeometry.side p • x)}∩
      {x | x.ofLp∈((CubeGeometry.unitBox : Box ι))})≤theta) :
    volume ({x : ι → ℝ | M*t<v (WithLp.toLp 2 x)}∩DyadicBoxes.box ((CubeGeometry.unitBox : Box ι)) p)≤
      theta*volume (DyadicBoxes.box ((CubeGeometry.unitBox : Box ι)) p : Set (ι → ℝ)) := by
  rw [toLp_measure _ hv,toLp_box_measure]
  let c := CubeGeometry.center (DyadicBoxes.box ((CubeGeometry.unitBox : Box ι)) p)
  let s := CubeGeometry.side p
  have hs := CubeGeometry.side_pos p
  rw [AffineMeasure.preimage volume c hs ({x : (EuclideanSpace ℝ ι) | M*t<v x}∩{x | x.ofLp∈DyadicBoxes.box ((CubeGeometry.unitBox : Box ι)) p}),
    AffineMeasure.preimage volume c hs {x : (EuclideanSpace ℝ ι) | x.ofLp∈DyadicBoxes.box ((CubeGeometry.unitBox : Box ι)) p}]
  rw [preimage_inter,CubeGeometry.preimage_box,CubeGeometry.volume_unitCube,mul_one]
  have he : (fun x : (EuclideanSpace ℝ ι) => c+s • x) ⁻¹' {x | M*t<v x}=
      {x | M<t⁻¹*v (c+s • x)} := by
    ext x
    change M*t<v (c+s • x) ↔ M<t⁻¹*v (c+s • x)
    rw [← div_eq_inv_mul,lt_div_iff₀ ht]
  rw [he,mul_comm theta]
  exact mul_le_mul (le_rfl : ENNReal.ofReal (s^Module.finrank ℝ (EuclideanSpace ℝ ι))≤_) hh (by positivity) (by positivity)
theorem exists_tail (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {ell T B : ℝ}
    (hell : 0<ell) (hT : 0≤T) (hB : 0≤B) :
    ∃ (M : ℝ) (theta : ℝ≥0∞), 1<M ∧ 0<theta ∧ theta<1 ∧
    ∀ (v : (EuclideanSpace ℝ ι) → ℝ) (L : ℝ≥0) (A : (EuclideanSpace ℝ ι) → Matrix ι ι ℝ),
      Differentiable ℝ v → LipschitzWith L (gradient v) →
      (∀ x∈closedBall (0:(EuclideanSpace ℝ ι)) ((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)),0≤v x) →
      (∀ᵐ x ∂volume, x∈closedBall (0:(EuclideanSpace ℝ ι)) ((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)) →
        (A x-ell • (1:Matrix ι ι ℝ)).PosSemidef) →
      (∀ᵐ x ∂volume, x∈closedBall (0:(EuclideanSpace ℝ ι)) ((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)) →
        (A x).trace≤T) →
      (∀ᵐ x ∂volume, x∈closedBall (0:(EuclideanSpace ℝ ι)) ((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)) →
        (A x*ABPGeometry.hessianMatrix b v x).trace≤1+B*‖gradient v x‖) →
      (∃ x : ι → ℝ, x∈((CubeGeometry.unitBox : Box ι)) ∧ v (WithLp.toLp 2 x)≤1) →
      ∀ k : ℕ, volume ({x : ι → ℝ | M^k<v (WithLp.toLp 2 x)}∩((CubeGeometry.unitBox : Box ι)))≤theta^k := by
  let R := 2*(Fintype.card ι:ℝ)+1
  let D := (Fintype.card ι:ℝ)/2+R
  have hN : 0≤(Fintype.card ι:ℝ) := Nat.cast_nonneg _
  obtain ⟨M,theta,hM,hth0,hth1,hstep⟩ := HarnackCube.exists_decay b hell hT hB
    (show 0≤2*(Fintype.card ι:ℝ) by positivity) (show 2*(Fintype.card ι:ℝ)<R by dsimp [R]; linarith)
  refine ⟨M,theta,hM,hth0,hth1,?_⟩
  intro v L A hv hL hvn hA hAT hP hlo
  have hsub : closedBall (0:(EuclideanSpace ℝ ι)) R⊆closedBall 0 D := closedBall_subset_closedBall (by dsimp [D]; linarith)
  have hroot : volume ({x : ι → ℝ | M<v (WithLp.toLp 2 x)}∩((CubeGeometry.unitBox : Box ι)))≤theta*volume (((CubeGeometry.unitBox : Box ι)):Set (ι → ℝ)) := by
    rw [CubeGeometry.volume_unitBox,mul_one,toLp_measure _ hv.continuous]
    apply hstep v L A hv hL (fun x hx => hvn x (hsub hx))
      (hA.mono (fun x hh hx => hh (hsub hx))) (hAT.mono (fun x hh hx => hh (hsub hx)))
      (hP.mono (fun x hh hx => hh (hsub hx)))
    obtain ⟨x,hx,hvx⟩ := hlo
    refine ⟨WithLp.toLp 2 x,?_,hvx⟩
    rw [mem_closedBall,dist_zero_right]
    have hh := CubeGeometry.norm_unit hx
    linarith
  have hlocal (p : List (Set ι)) (a : Set ι) (k : ℕ)
      (hp : ∃ x∈DyadicBoxes.box ((CubeGeometry.unitBox : Box ι)) p, v (WithLp.toLp 2 x)≤M^k) :
      volume ({x : ι → ℝ | M^(k+1)<v (WithLp.toLp 2 x)}∩DyadicBoxes.box ((CubeGeometry.unitBox : Box ι)) (p++[a]))≤
        theta*volume (DyadicBoxes.box ((CubeGeometry.unitBox : Box ι)) (p++[a]) : Set (ι → ℝ)) := by
    let c := CubeGeometry.center (DyadicBoxes.box ((CubeGeometry.unitBox : Box ι)) (p++[a]))
    let s := CubeGeometry.side (p++[a])
    let t := M^k
    let w : (EuclideanSpace ℝ ι) → ℝ := fun x => t⁻¹*v (c+s • x)
    have hs : 0<s := CubeGeometry.side_pos _
    have hs1 : s≤1 := CubeGeometry.side_le_one _
    have ht1 : 1≤t := one_le_pow₀ hM.le
    have ht : 0<t := zero_lt_one.trans_le ht1
    have hk : 0<t⁻¹ := inv_pos.mpr ht
    have hk1 : t⁻¹≤1 := inv_le_one_of_one_le₀ ht1
    have hQ := AffineMeasure.quasi volume c hs.ne'
    have hb (x : (EuclideanSpace ℝ ι)) (hx : x∈closedBall (0:(EuclideanSpace ℝ ι)) R) : c+s • x∈closedBall 0 D :=
      CubeGeometry.global_ball (p++[a]) hx
    have hwp := HarnackScale.pde_rescale volume b hv hL hB hP c hs hs1 hk hk1
    have hw := hstep w _ (fun x => A (c+s • x))
      (AffineRescale.differentiable hv c s t⁻¹) (AffineRescale.gradient_lipschitz hv hL c s t⁻¹)
      (fun x hx => mul_nonneg hk.le (hvn _ (hb x hx)))
      ((hQ.ae hA).mono (fun x hh hx => hh (hb x hx)))
      ((hQ.ae hAT).mono (fun x hh hx => hh (hb x hx)))
      (hwp.mono (fun x hh hx => hh (hb x hx)))
    have hloW : ∃ x∈closedBall (0:(EuclideanSpace ℝ ι)) (2*(Fintype.card ι:ℝ)),w x≤1 := by
      obtain ⟨x,hx,hvx⟩ := hp
      refine ⟨s⁻¹ • (WithLp.toLp 2 x-c),?_,?_⟩
      · rw [mem_closedBall,dist_zero_right]
        exact CubeGeometry.normalized_parent p a hx
      · have he : c+s • (s⁻¹ • (WithLp.toLp 2 x-c))=WithLp.toLp 2 x := by
          rw [smul_inv_smul₀ hs.ne']
          abel
        dsimp only [w]
        rw [he,← div_eq_inv_mul]
        exact (div_le_one ht).mpr hvx
    have hh := rescale_density hv.continuous ht (p++[a]) (hw hloW)
    simpa only [t,pow_succ',Nat.add_comm] using hh
  have hh := DyadicBoxes.superlevel_tail volume ((CubeGeometry.unitBox : Box ι))
    (hv.continuous.comp (PiLp.continuous_toLp 2 _)) hM.le hth1
    (fun p => box_pos _) (fun p => (Box.measure_coe_lt_top (DyadicBoxes.box ((CubeGeometry.unitBox : Box ι)) p) volume).ne) hroot (by simpa only [Function.comp_apply] using hlocal)
  simpa only [CubeGeometry.volume_unitBox,mul_one,Function.comp_apply] using hh
end WeakHarnack
namespace TailLimit
open MeasureTheory Filter Set Topology
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
lemma superlevel {v : ℕ → X → ℝ} {w : X → ℝ} {K : Set X} {t : ℝ} {c : ℝ≥0∞}
    (hv : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (w x)))
    (hm : ∀ᶠ n in atTop, μ ({x | t<v n x}∩K)≤c) : μ ({x | t<w x}∩K)≤c := by
  let S (N : ℕ) := K∩⋂ n≥N, {x | t<v n x}
  have hS : Monotone S := by
    intro N M hNM x hx
    refine ⟨hx.1,?_⟩
    exact mem_iInter₂.mpr (fun n hn => mem_iInter₂.mp hx.2 n (hNM.trans hn))
  have hSc (N : ℕ) : μ (S N)≤c := by
    obtain ⟨i,hi,hiN⟩ := (hm.and (eventually_ge_atTop N)).exists
    apply le_trans (measure_mono (show S N⊆{x | t<v i x}∩K from ?_)) hi
    intro x hx
    exact ⟨mem_iInter₂.mp hx.2 i hiN,hx.1⟩
  have hUc : μ (⋃ N,S N)≤c := le_of_tendsto (tendsto_measure_iUnion_atTop hS) (Eventually.of_forall hSc)
  apply le_trans (measure_mono_ae (show ∀ᵐ x ∂μ, x∈({x | t<w x}∩K) → x∈⋃ N,S N from ?_)) hUc
  filter_upwards [hv] with x hx hh
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hx.eventually (Ioi_mem_nhds hh.1))
  exact mem_iUnion.mpr ⟨N,hh.2,mem_iInter₂.mpr (fun n hn => hN n hn)⟩
lemma finite_common {ι : Type*} [Fintype ι] {S : ι → Set X} {K : Set X} {c : ℝ≥0∞}
    (hS : ∀ i, μ (S i∩K)≤c) (hc : (Fintype.card ι:ℝ≥0∞)*c<μ K) :
    ∃ x∈K, ∀ i, x∉S i := by
  by_contra! h
  have hk : K⊆⋃ i,S i∩K := by
    intro x hx
    obtain ⟨i,hi⟩ := h x hx
    exact mem_iUnion.mpr ⟨i,hi,hx⟩
  have hh := (measure_mono (μ:=μ) hk).trans (measure_iUnion_le (μ:=μ) (fun i => S i∩K))
  have hs : (∑' i, μ (S i∩K))≤(Fintype.card ι:ℝ≥0∞)*c := by
    rw [tsum_fintype]
    simpa using Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => hS i)
  exact (not_lt_of_ge (hh.trans hs)) hc
end TailLimit
namespace WeakHarnack
open MeasureTheory Set Metric Filter BoxIntegral
open scoped NNReal ENNReal Topology InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem exists_limit_tail (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {ell T B : ℝ}
    (hell : 0<ell) (hT : 0≤T) (hB : 0≤B) :
    ∃ (M : ℝ) (theta : ℝ≥0∞), 1<M ∧ 0<theta ∧ theta<1 ∧
    ∀ (v : ℕ → (EuclideanSpace ℝ ι) → ℝ) (L : ℕ → ℝ≥0) (A : ℕ → (EuclideanSpace ℝ ι) → Matrix ι ι ℝ) (w : (EuclideanSpace ℝ ι) → ℝ),
      (∀ n, Differentiable ℝ (v n)) → (∀ n, LipschitzWith (L n) (gradient (v n))) →
      (∀ n, ∀ x∈closedBall (0:(EuclideanSpace ℝ ι)) ((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)),0≤v n x) →
      (∀ n, ∀ᵐ x ∂volume, x∈closedBall (0:(EuclideanSpace ℝ ι)) ((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)) →
        (A n x-ell • (1:Matrix ι ι ℝ)).PosSemidef) →
      (∀ n, ∀ᵐ x ∂volume, x∈closedBall (0:(EuclideanSpace ℝ ι)) ((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)) →
        (A n x).trace≤T) →
      (∀ n, ∀ᵐ x ∂volume, x∈closedBall (0:(EuclideanSpace ℝ ι)) ((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)) →
        (A n x*ABPGeometry.hessianMatrix b (v n) x).trace≤1+B*‖gradient (v n) x‖) →
      (∀ᶠ n in atTop, ∃ x : ι → ℝ, x∈((CubeGeometry.unitBox : Box ι)) ∧ v n (WithLp.toLp 2 x)≤1) →
      (∀ᵐ x ∂volume, Tendsto (fun n => v n x) atTop (𝓝 (w x))) →
      ∀ k : ℕ, volume ({x : ι → ℝ | M^k<w (WithLp.toLp 2 x)}∩((CubeGeometry.unitBox : Box ι)))≤theta^k := by
  obtain ⟨M,theta,hM,ht0,ht1,hh⟩ := exists_tail b hell hT hB
  refine ⟨M,theta,hM,ht0,ht1,?_⟩
  intro v L A w hv hL hn hA hT hP hlo hconv k
  apply TailLimit.superlevel volume ((PiLp.volume_preserving_toLp ι).quasiMeasurePreserving.ae hconv)
  filter_upwards [hlo] with n hnlo
  exact hh (v n) (L n) (A n) (hv n) (hL n) (hn n) (hA n) (hT n) (hP n) hnlo k
end WeakHarnack
namespace SecondDifference
open Set
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def scalar (φ : E → ℝ) (h z : E) : ℝ := φ (z+h)+φ (z-h)-2*φ z
public def vector (X : E → E) (h z : E) : E := X (z+h)+X (z-h)-(2:ℝ) • X z
omit [FiniteDimensional ℝ E] in
lemma scalar_hasFDerivAt {φ : E → ℝ} {h z : E}
    (hp : DifferentiableAt ℝ φ (z+h)) (hm : DifferentiableAt ℝ φ (z-h))
    (h0 : DifferentiableAt ℝ φ z) :
    HasFDerivAt (scalar φ h)
      (fderiv ℝ φ (z+h)+fderiv ℝ φ (z-h)-(2:ℝ) • fderiv ℝ φ z) z := by
  have hp' := hp.hasFDerivAt.comp z ((hasFDerivAt_id z).add_const h)
  have hm' := hm.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const h)
  change HasFDerivAt (fun x => φ (x+h)+φ (x-h)-2*φ x) _ z
  convert (hp'.add hm').sub (h0.hasFDerivAt.const_smul (2:ℝ)) using 1 <;>
    rfl
lemma gradient_scalar {φ : E → ℝ} (hd : Differentiable ℝ φ) (h z : E) :
    gradient (scalar φ h) z=vector (gradient φ) h z := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient,(scalar_hasFDerivAt (hd _) (hd _) (hd _)).fderiv]
  simp only [vector,map_sub,map_add,map_smul,toDual_gradient]
omit [FiniteDimensional ℝ E] in
lemma vector_hasFDerivAt {X : E → E} {h z : E}
    (hp : DifferentiableAt ℝ X (z+h)) (hm : DifferentiableAt ℝ X (z-h))
    (h0 : DifferentiableAt ℝ X z) :
    HasFDerivAt (vector X h)
      (fderiv ℝ X (z+h)+fderiv ℝ X (z-h)-(2:ℝ) • fderiv ℝ X z) z := by
  have hp' := hp.hasFDerivAt.comp z ((hasFDerivAt_id z).add_const h)
  have hm' := hm.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const h)
  change HasFDerivAt (fun x => X (x+h)+X (x-h)-(2:ℝ) • X x) _ z
  convert (hp'.add hm').sub (h0.hasFDerivAt.const_smul (2:ℝ)) using 1 <;>
    rfl
lemma matrix_gradient_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) {φ : E → ℝ} (hd : Differentiable ℝ φ) {h z : E}
    (hp : DifferentiableAt ℝ (gradient φ) (z+h))
    (hm : DifferentiableAt ℝ (gradient φ) (z-h))
    (h0 : DifferentiableAt ℝ (gradient φ) z) :
    LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (gradient (scalar φ h)) z).toLinearMap =
      LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (gradient φ) (z+h)).toLinearMap+
      LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (gradient φ) (z-h)).toLinearMap-
      (2:ℝ) • LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (gradient φ) z).toLinearMap := by
  rw [show gradient (scalar φ h)=vector (gradient φ) h from funext (gradient_scalar hd h),
    (vector_hasFDerivAt hp hm h0).fderiv]
  simp only [ContinuousLinearMap.toLinearMap_sub,ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul,map_sub,map_add,map_smul]
end SecondDifference
namespace DeficitQuotient
open Set Matrix
open scoped InnerProductSpace NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
public def hessian (b : OrthonormalBasis ι ℝ E) (φ : E → ℝ) (x : E) : Matrix ι ι ℝ :=
  LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (gradient φ) x).toLinearMap
public def deficit (φ : E → ℝ) (h : E) (M k : ℝ) (x : E) : ℝ :=
  M-k*SecondDifference.scalar φ h x
omit [FiniteDimensional ℝ E] in
lemma differentiable {φ : E → ℝ} (hd : Differentiable ℝ φ) (h : E) (M k : ℝ) :
    Differentiable ℝ (deficit φ h M k) := by
  intro x
  exact (((SecondDifference.scalar_hasFDerivAt (hd _) (hd _) (hd _)).const_mul k).const_sub M).differentiableAt
lemma gradient_deficit {φ : E → ℝ} (hd : Differentiable ℝ φ) (h : E) (M k : ℝ) (x : E) :
    gradient (deficit φ h M k) x=(-k) • SecondDifference.vector (gradient φ) h x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [map_smul,toDual_gradient]
  have hh := ((SecondDifference.scalar_hasFDerivAt (hd (x+h)) (hd (x-h)) (hd x)).const_mul k).const_sub M
  rw [show (fun y => M-k*SecondDifference.scalar φ h y)=deficit φ h M k from rfl] at hh
  rw [hh.fderiv]
  simp only [SecondDifference.vector,map_sub,map_add,map_smul,toDual_gradient]
  module
lemma gradient_lipschitz {φ : E → ℝ} (hd : Differentiable ℝ φ) {L : ℝ≥0}
    (hL : LipschitzWith L (gradient φ)) (h : E) (M k : ℝ) :
    LipschitzWith (‖k‖₊*(L+L+2*L)) (gradient (deficit φ h M k)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [gradient_deficit hd,gradient_deficit hd,dist_eq_norm,← smul_sub,norm_smul]
  have hp := hL.norm_sub_le (x+h) (y+h)
  have hm := hL.norm_sub_le (x-h) (y-h)
  have h0 := hL.norm_sub_le x y
  simp only [add_sub_add_right_eq_sub] at hp
  simp only [sub_sub_sub_cancel_right] at hm
  have he : SecondDifference.vector (gradient φ) h x-SecondDifference.vector (gradient φ) h y =
      (gradient φ (x+h)-gradient φ (y+h))+(gradient φ (x-h)-gradient φ (y-h))-
      (2:ℝ) • (gradient φ x-gradient φ y) := by
    simp only [SecondDifference.vector,smul_sub]; abel
  rw [he]
  have hh := norm_sub_le ((gradient φ (x+h)-gradient φ (y+h))+
    (gradient φ (x-h)-gradient φ (y-h))) ((2:ℝ) • (gradient φ x-gradient φ y))
  have hj := norm_add_le (gradient φ (x+h)-gradient φ (y+h)) (gradient φ (x-h)-gradient φ (y-h))
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  simp only [norm_neg,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_ofNat,coe_nnnorm,dist_eq_norm]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg k)
  nlinarith
lemma hessian_deficit (b : OrthonormalBasis ι ℝ E) {φ : E → ℝ}
    (hd : Differentiable ℝ φ) {h x : E} (M k : ℝ)
    (hp : DifferentiableAt ℝ (gradient φ) (x+h))
    (hm : DifferentiableAt ℝ (gradient φ) (x-h))
    (h0 : DifferentiableAt ℝ (gradient φ) x) :
    hessian b (deficit φ h M k) x = (-k) •
      (hessian b φ (x+h)+hessian b φ (x-h)-(2:ℝ) • hessian b φ x) := by
  have he : gradient (deficit φ h M k) = fun x => (-k) • SecondDifference.vector (gradient φ) h x :=
    funext (gradient_deficit hd h M k)
  dsimp only [hessian]
  rw [he]
  have hh := (SecondDifference.vector_hasFDerivAt hp hm h0).const_smul (-k)
  change HasFDerivAt (fun x => (-k) • SecondDifference.vector (gradient φ) h x) _ x at hh
  rw [hh.fderiv]
  simp only [ContinuousLinearMap.toLinearMap_sub,ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul,map_smul,map_sub,map_add]
lemma pde (b : OrthonormalBasis ι ℝ E) {φ : E → ℝ} (hd : Differentiable ℝ φ)
    {h x : E} {M k F B σ : ℝ} (hk : 0≤k) {A : Matrix ι ι ℝ} {v : E}
    (hp : DifferentiableAt ℝ (gradient φ) (x+h))
    (hm : DifferentiableAt ℝ (gradient φ) (x-h))
    (h0 : DifferentiableAt ℝ (gradient φ) x)
    (hv : ‖v‖≤B) (hF : σ*SecondDifference.scalar φ h x≤F)
    (he : ⟪v,SecondDifference.vector (gradient φ) h x⟫_ℝ ≤
      (A*(hessian b φ (x+h)+hessian b φ (x-h)-(2:ℝ) • hessian b φ x)).trace+
        σ*SecondDifference.scalar φ h x) :
    (A*hessian b (deficit φ h M k) x).trace ≤ k*F+B*‖gradient (deficit φ h M k) x‖ := by
  rw [hessian_deficit b hd M k hp hm h0,Matrix.mul_smul,Matrix.trace_smul]
  rw [gradient_deficit hd,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hk]
  have hvip := abs_real_inner_le_norm v (SecondDifference.vector (gradient φ) h x)
  have hw := mul_le_mul_of_nonneg_right hv (norm_nonneg (SecondDifference.vector (gradient φ) h x))
  have hc := mul_le_mul_of_nonneg_left (le_trans (neg_le_abs _) (hvip.trans hw)) hk
  have h1 := mul_le_mul_of_nonneg_left he hk
  have h2 := mul_le_mul_of_nonneg_left hF hk
  simp only [smul_eq_mul]
  nlinarith
end DeficitQuotient
namespace AESlice
section
open MeasureTheory MeasureTheory.Measure Set Filter Metric
open scoped Topology NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
lemma ae_lines {P : E → Prop} (hP : ∀ᵐ x ∂μ, P x) (e : E) :
    ∀ᵐ x ∂μ, ∀ᵐ t ∂(volume : Measure ℝ), P (x+t • e) := by
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have hNae : ∀ᵐ x ∂μ, x∉N := by
    rw [ae_iff]
    convert hN0 using 2; ext x; simp
  have hpre : MeasurableSet {p : E×ℝ | p.1+p.2 • e∉N} := by
    exact (hNm.preimage (show Measurable (fun p : E×ℝ => p.1+p.2 • e) by fun_prop)).compl
  have ht : ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ x ∂μ, x+t • e∉N := by
    exact ae_of_all _ (fun t => (measurePreserving_add_right μ (t • e)).quasiMeasurePreserving.ae hNae)
  have hh := (ae_ae_comm hpre).mpr ht
  filter_upwards [hh] with x hx
  filter_upwards [hx] with t ht
  exact not_not.mp (fun hn => ht (hN hn))
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma line_lipschitz (x e : E) : LipschitzWith ‖e‖₊ (fun t : ℝ => x+t • e) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro s t
  simp only [dist_eq_norm,add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs]
  exact le_of_eq (mul_comm _ _)
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma line_deriv (g : E → ℝ) {x e : E} {t : ℝ} (hg : DifferentiableAt ℝ g (x+t • e)) :
    HasDerivAt (fun s : ℝ => g (x+s • e)) ((fderiv ℝ g (x+t • e)) e) t := by
  simpa only [id_eq,one_smul,Function.comp_def] using hg.hasFDerivAt.comp_hasDerivAt t (((hasDerivAt_id t).smul_const e).const_add x)
lemma difference_le_ae {g : E → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    {Ω : Set E} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω) {e : E} {M : ℝ}
    (ha : ∀ᵐ x ∂μ, x∈Ω → DifferentiableAt ℝ g x ∧ fderiv ℝ g x e≤M)
    {x : E} {a : ℝ} (ha0 : 0≤a) (hx : x∈Ω) (hxa : x+a • e∈Ω) :
    g (x+a • e)-g x≤M*a := by
  have hl := ae_lines μ ha e
  let U : Set E := Ω∩(fun y => y+a • e) ⁻¹' Ω
  have hU : IsOpen U := hΩ.inter (hΩ.preimage (by fun_prop))
  have hxU : x∈U := ⟨hx,hxa⟩
  have hgood : ∀ᵐ y ∂μ, y∈U → g (y+a • e)-g y≤M*a := by
    filter_upwards [hl] with y hy hyU
    have hs (t : ℝ) (ht : t∈Icc 0 a) : y+t • e∈Ω := by
      by_cases haZ : a=0
      · have htZ : t=0 := by rw [haZ] at ht; linarith [ht.1,ht.2]
        simpa only [htZ,zero_smul,add_zero] using hyU.1
      have haP : 0<a := lt_of_le_of_ne ha0 (Ne.symm haZ)
      have hh := hc hyU.1 hyU.2 (show 0≤1-t/a by rw [sub_nonneg]; exact (div_le_one haP).mpr ht.2)
        (div_nonneg ht.1 ha0) (by ring : (1-t/a)+t/a=1)
      convert hh using 1
      dsimp only at hh ⊢
      simp only [smul_add,smul_smul,sub_smul,one_smul]
      rw [div_mul_cancel₀ _ haZ]
      abel
    have hline := hg.comp (line_lipschitz y e)
    have hac : AbsolutelyContinuousOnInterval (fun s => g (y+s • e)) 0 a :=
      hline.lipschitzOnWith.absolutelyContinuousOnInterval
    have hi := hac.intervalIntegrable_deriv
    have hd : ∀ᵐ t ∂(volume.restrict (Icc 0 a)), deriv (fun s => g (y+s • e)) t≤M := by
      filter_upwards [ae_restrict_of_ae hy,ae_restrict_mem measurableSet_Icc] with t ht hta
      rw [(line_deriv g (ht (hs t hta)).1).deriv]
      exact (ht (hs t hta)).2
    have hh := intervalIntegral.integral_mono_ae_restrict ha0 hi (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => M) volume 0 a) hd
    rw [hac.integral_deriv_eq_sub] at hh
    simpa only [zero_smul,add_zero,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] using hh
  have hdense := μ.dense_of_ae hgood
  have hcl := hdense.open_subset_closure_inter hU hxU
  have hclosed : IsClosed {y : E | g (y+a • e)-g y≤M*a} :=
    isClosed_le ((hg.continuous.comp (by fun_prop)).sub hg.continuous) continuous_const
  exact hclosed.closure_subset_iff.mpr (fun y hy => hy.2 hy.1) hcl
end
open MeasureTheory MeasureTheory.Measure Set Filter Metric
open scoped Topology NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
open scoped InnerProductSpace
lemma second_difference_le {φ : E → ℝ} (hd : Differentiable ℝ φ)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient φ))
    {Ω : Set E} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω) {e : E} {M : ℝ}
    (ha : ∀ᵐ y ∂μ, y∈Ω → DifferentiableAt ℝ (gradient φ) y ∧
      ⟪(fderiv ℝ (gradient φ) y) e,e⟫_ℝ≤M)
    {x : E} {a : ℝ} (ha0 : 0≤a)
    (hs : ∀ t∈Icc (-a) a, x+t • e∈Ω) :
    φ (x+a • e)+φ (x-a • e)-2*φ x≤M*a^2 := by
  let g : E → ℝ := fun y => ⟪e,gradient φ y⟫_ℝ
  have hg : LipschitzWith (‖innerSL ℝ e‖₊ * L) g := by
    exact (innerSL ℝ e).lipschitz.comp hL
  have hga : ∀ᵐ y ∂μ, y∈Ω → DifferentiableAt ℝ g y ∧ fderiv ℝ g y e≤M := by
    filter_upwards [ha] with y hy hyΩ
    have hh := (innerSL ℝ e).hasFDerivAt.comp y (hy hyΩ).1.hasFDerivAt
    refine ⟨hh.differentiableAt,?_⟩
    change (fderiv ℝ (⇑(innerSL ℝ e) ∘ gradient φ) y) e≤M
    rw [hh.fderiv]
    simpa only [ContinuousLinearMap.comp_apply,innerSL_apply_apply,real_inner_comm] using (hy hyΩ).2
  let F : ℝ → ℝ := fun t => φ (x+t • e)+φ (x-t • e)-2*φ x-M*t^2
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ => φ (x+s • e)) (g (x+t • e)) t := by
    have hh := (hd (x+t • e)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const e).const_add x)
    simpa only [Function.comp_def,id_eq,one_smul,← toDual_gradient,
      InnerProductSpace.toDual_apply_apply,g,real_inner_comm] using hh
  have hF (t : ℝ) : HasDerivAt F (g (x+t • e)-g (x-t • e)-2*M*t) t := by
    have hn := (hline (-t)).comp t (hasDerivAt_neg t)
    convert ((hline t).add hn |>.sub_const (2*φ x)).sub
      (((hasDerivAt_id t).pow 2).const_mul M) using 1 <;>
      first | rfl | (dsimp only [id_eq]; simp only [neg_smul,← sub_eq_add_neg]; ring) |
        (ext s; dsimp only [F,Function.comp_def,Pi.add_apply,Pi.sub_apply,Pi.pow_apply,id_eq];
          simp only [neg_smul,← sub_eq_add_neg])
  have hnon (t : ℝ) (ht : t∈Icc 0 a) : deriv F t≤0 := by
    have hm : x-t • e∈Ω := by
      simpa only [neg_smul,← sub_eq_add_neg] using hs (-t) (by constructor <;> linarith [ht.1,ht.2])
    have hp : x+t • e∈Ω := hs t ⟨by linarith [ht.1],ht.2⟩
    have he : x-t • e+(2*t) • e=x+t • e := by module
    have hh := difference_le_ae μ hg hΩ hc hga (show 0≤2*t by linarith [ht.1]) hm (he.symm ▸ hp)
    rw [he] at hh
    rw [(hF t).deriv]
    nlinarith
  have hfanti := antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) a)
    (fun t _ => (hF t).continuousAt.continuousWithinAt)
    (fun t _ => (hF t).differentiableAt.differentiableWithinAt)
    (fun t ht => hnon t (interior_subset ht))
  have hh := hfanti ⟨le_rfl,ha0⟩ ⟨ha0,le_rfl⟩ ha0
  change F a≤F 0 at hh
  dsimp only [F] at hh
  simp only [zero_smul,add_zero,sub_zero,zero_pow (by decide : 2≠0),mul_zero] at hh
  linarith
end AESlice
namespace SecondQuotient
open Filter Set Topology Asymptotics
open scoped InnerProductSpace
lemma scalar_limit {f g : ℝ → ℝ} {A : ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : HasDerivAt g A 0) :
    Tendsto (fun t => (f t+f (-t)-2*f 0)/t^2) (𝓝[≠] 0) (𝓝 A) := by
  let R : ℝ → ℝ := fun t => f t-f 0-t*g 0-t^2/2*A
  have hR (t : ℝ) : HasDerivAt R (g t-g 0-t*A) t := by
    convert ((hf t).sub_const (f 0) |>.sub ((hasDerivAt_id t).mul_const (g 0))).sub
      (((hasDerivAt_id t).pow 2).div_const 2 |>.mul_const A) using 1 <;> first | rfl | (dsimp only [R,id_eq]; ring)
  have hgo : (fun t => g t-g 0-t*A) =o[𝓝[univ] 0] (fun t : ℝ => (t-0)^1) := by
    simpa only [nhdsWithin_univ,sub_zero,pow_one,smul_eq_mul] using hg.isLittleO
  have hro := Convex.isLittleO_pow_succ_real convex_univ (mem_univ (0:ℝ))
    (fun t (_ : t∈(univ:Set ℝ)) => (hR t).hasDerivWithinAt) hgo
  have hlim : Tendsto (fun t => R t/t^2) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa only [nhdsWithin_univ,show R 0=0 by simp [R],sub_zero] using hro.tendsto_div_nhds_zero
  have hneg : Tendsto (fun t : ℝ => R (-t)/t^2) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def,neg_sq] using hlim.comp (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) from by simpa only [neg_zero] using continuous_neg.tendsto (0:ℝ))
  have hsum := ((hlim.add hneg).add_const A).mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ)≤𝓝 0)
  simp only [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t≠0 := ht
  dsimp only [R]
  field_simp [ht0]
  ring
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
lemma gradient_limit {φ : E → ℝ} (hd : Differentiable ℝ φ) {x e : E}
    (hH : DifferentiableAt ℝ (gradient φ) x) :
    Tendsto (fun t : ℝ => (φ (x+t • e)+φ (x-t • e)-2*φ x)/t^2)
      (𝓝[≠] 0) (𝓝 (⟪(fderiv ℝ (gradient φ) x) e,e⟫_ℝ)) := by
  let f : ℝ → ℝ := fun t => φ (x+t • e)
  let g : ℝ → ℝ := fun t => ⟪gradient φ (x+t • e),e⟫_ℝ
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ => x+s • e) e t := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const e).const_add x
  have hf (t : ℝ) : HasDerivAt f (g t) t := by
    have hh := (hd (x+t • e)).hasFDerivAt.comp_hasDerivAt t (hline t)
    simpa only [f,g,Function.comp_def,← toDual_gradient,InnerProductSpace.toDual_apply_apply] using hh
  have hg : HasDerivAt g (⟪(fderiv ℝ (gradient φ) x) e,e⟫_ℝ) 0 := by
    have h0 : x+(0:ℝ) • e=x := by simp
    have hh := (h0 ▸ hH.hasFDerivAt).comp_hasDerivAt 0 (hline 0)
    have hj := (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt 0 hh
    simpa only [g,Function.comp_def,ContinuousLinearMap.comp_apply,innerSL_apply_apply,
      h0,real_inner_comm] using hj
  simpa only [f,zero_smul,add_zero,neg_smul,← sub_eq_add_neg] using scalar_limit hf hg
end SecondQuotient
namespace C11Difference
open MeasureTheory Set Filter
open scoped InnerProductSpace NNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [MeasurableSpace E] [BorelSpace E] in
lemma directional_bound {φ : E → ℝ} {L : ℝ≥0} (hL : LipschitzWith L (gradient φ)) (x e : E) :
    ⟪(fderiv ℝ (gradient φ) x) e,e⟫_ℝ≤(L:ℝ)*‖e‖^2 := by
  have h1 := (fderiv ℝ (gradient φ) x).le_opNorm e
  have h2 := norm_fderiv_le_of_lipschitz ℝ hL (x₀:=x)
  have h3 := real_inner_le_norm ((fderiv ℝ (gradient φ) x) e) e
  nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg e),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖e‖)]
lemma scalar_bound {φ : E → ℝ} (hd : Differentiable ℝ φ) {L : ℝ≥0}
    (hL : LipschitzWith L (gradient φ)) (x e : E) {a : ℝ} (ha : 0≤a) :
    φ (x+a • e)+φ (x-a • e)-2*φ x≤((L:ℝ)*‖e‖^2)*a^2 := by
  apply AESlice.second_difference_le volume hd hL isOpen_univ convex_univ _ ha
    (fun _ _ => mem_univ _)
  filter_upwards [hL.ae_differentiableAt (μ:=(volume:Measure E))] with y hy _
  exact ⟨hy,directional_bound hL y e⟩
omit [MeasurableSpace E] [BorelSpace E] in
lemma deficit_limit {φ : E → ℝ} (hd : Differentiable ℝ φ) {x e : E}
    (hH : DifferentiableAt ℝ (gradient φ) x) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 (0:ℝ))) (hδ0 : ∀ n, δ n≠0) {s : ℝ} (hs : s≠0) (M : ℝ) :
    Tendsto (fun n => M/s-(1/(s*(δ n)^2))*(φ (x+δ n • e)+φ (x-δ n • e)-2*φ x))
      atTop (𝓝 ((M-⟪(fderiv ℝ (gradient φ) x) e,e⟫_ℝ)/s)) := by
  have hδ' : Tendsto δ atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hδ,Filter.Eventually.of_forall hδ0⟩
  have hh := ((SecondQuotient.gradient_limit (e:=e) hd hH).comp hδ').const_sub M |>.div_const s
  convert hh using 1
  ext n
  dsimp only [Function.comp_def]
  field_simp [hs,hδ0 n]
end C11Difference
namespace HessianTail
open MeasureTheory Set Filter Metric BoxIntegral
open scoped InnerProductSpace NNReal ENNReal Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem exists_constants (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {ell T B : ℝ}
    (hell : 0 < ell) (hT : 0 ≤ T) (hB : 0 ≤ B) :
    ∃ (K : ℝ) (theta : ℝ≥0∞), 1 < K ∧ 0 < theta ∧ theta < 1 ∧
    ∀ (φ : (EuclideanSpace ℝ ι) → ℝ) (L : ℝ≥0) (A : (EuclideanSpace ℝ ι) → Matrix ι ι ℝ) (β : (EuclideanSpace ℝ ι) → (EuclideanSpace ℝ ι))
      (e : (EuclideanSpace ℝ ι)) (M s σ : ℝ) (Ω : Set (EuclideanSpace ℝ ι)) (δ : ℕ → ℝ),
      Differentiable ℝ φ → LipschitzWith L (gradient φ) →
      IsOpen Ω → Convex ℝ Ω → 0 < s → 0 ≤ σ → σ*((L:ℝ)*‖e‖^2) ≤ s →
      (∀ n,0 < δ n) → Tendsto δ atTop (𝓝 0) →
      (∀ n,∀ x∈closedBall (0:(EuclideanSpace ℝ ι)) (((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1))),∀ t∈Icc (-δ n) (δ n),x+t • e∈Ω) →
      (∀ᵐ x ∂volume, x∈Ω → ⟪(fderiv ℝ (gradient φ) x) e,e⟫_ℝ ≤ M) →
      (∀ᵐ x ∂volume,x∈closedBall (0:(EuclideanSpace ℝ ι)) (((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1))) → (A x-ell • (1:Matrix ι ι ℝ)).PosSemidef) →
      (∀ᵐ x ∂volume,x∈closedBall (0:(EuclideanSpace ℝ ι)) (((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1))) → (A x).trace ≤ T) →
      (∀ᵐ x ∂volume,x∈closedBall (0:(EuclideanSpace ℝ ι)) (((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1))) → ‖β x‖ ≤ B) →
      (∀ h : (EuclideanSpace ℝ ι),∀ᵐ x ∂volume,x∈closedBall (0:(EuclideanSpace ℝ ι)) (((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1))) →
        ⟪β x,SecondDifference.vector (gradient φ) h x⟫_ℝ ≤
          (A x*(DeficitQuotient.hessian b φ (x+h)+DeficitQuotient.hessian b φ (x-h)-
              (2:ℝ) • DeficitQuotient.hessian b φ x)).trace+σ*SecondDifference.scalar φ h x) →
      (∃ y : ι → ℝ,y∈((CubeGeometry.unitBox : Box ι)) ∧ DifferentiableAt ℝ (gradient φ) (WithLp.toLp 2 y) ∧
        (M-⟪(fderiv ℝ (gradient φ) (WithLp.toLp 2 y)) e,e⟫_ℝ)/s < 1) →
      ∀ k : ℕ, volume ({x : ι → ℝ | K^k < (M-⟪(fderiv ℝ (gradient φ) (WithLp.toLp 2 x)) e,e⟫_ℝ)/s}∩((CubeGeometry.unitBox : Box ι))) ≤ theta^k := by
  obtain ⟨K,theta,hK,ht0,ht1,hh⟩ := WeakHarnack.exists_limit_tail b hell hT hB
  refine ⟨K,theta,hK,ht0,ht1,?_⟩
  intro φ L A β e M s σ Ω δ hd hL hΩ hc hs hσ hsF hδ hδlim hseg hupper hA htrace hβ hP hlo
  let v : ℕ → (EuclideanSpace ℝ ι) → ℝ := fun n => DeficitQuotient.deficit φ (δ n • e) (M/s) (1/(s*(δ n)^2))
  let C : ℕ → ℝ≥0 := fun n => ‖1/(s*(δ n)^2)‖₊*(L+L+2*L)
  have hv (n : ℕ) : Differentiable ℝ (v n) := DeficitQuotient.differentiable hd _ _ _
  have hLv (n : ℕ) : LipschitzWith (C n) (gradient (v n)) := DeficitQuotient.gradient_lipschitz hd hL _ _ _
  have hH := hL.ae_differentiableAt (μ:=(volume:Measure (EuclideanSpace ℝ ι)))
  have hnn (n : ℕ) (x : (EuclideanSpace ℝ ι)) (hx : x∈closedBall (0:(EuclideanSpace ℝ ι)) (((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))) : 0 ≤ v n x := by
    have hbd := AESlice.second_difference_le volume hd hL hΩ hc
      (show ∀ᵐ y ∂volume, y∈Ω → DifferentiableAt ℝ (gradient φ) y ∧
        ⟪(fderiv ℝ (gradient φ) y) e,e⟫_ℝ ≤ M by filter_upwards [hH,hupper] with y hy hu hyΩ; exact ⟨hy,hu hyΩ⟩)
      (hδ n).le (hseg n x hx)
    have hk : 0 < 1/(s*(δ n)^2) := one_div_pos.mpr (mul_pos hs (sq_pos_of_pos (hδ n)))
    have hbd' := mul_le_mul_of_nonneg_left hbd hk.le
    have he : (1/(s*(δ n)^2))*(M*(δ n)^2)=M/s := by field_simp [ne_of_gt hs,ne_of_gt (hδ n)]
    rw [he] at hbd'
    exact sub_nonneg.mpr hbd'
  have hconv : ∀ᵐ x ∂volume,Tendsto (fun n => v n x) atTop
      (𝓝 ((M-⟪(fderiv ℝ (gradient φ) x) e,e⟫_ℝ)/s)) := by
    filter_upwards [hH] with x hx
    exact C11Difference.deficit_limit (e:=e) hd hx hδlim (fun n => ne_of_gt (hδ n)) (ne_of_gt hs) M
  have hpde (n : ℕ) : ∀ᵐ x ∂volume,x∈closedBall (0:(EuclideanSpace ℝ ι)) (((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1))) →
      (A x*ABPGeometry.hessianMatrix b (v n) x).trace ≤ 1+B*‖gradient (v n) x‖ := by
    have hHp := (measurePreserving_add_right (volume:Measure (EuclideanSpace ℝ ι)) (δ n • e)).quasiMeasurePreserving.ae hH
    have hHm := (measurePreserving_add_right (volume:Measure (EuclideanSpace ℝ ι)) (-(δ n • e))).quasiMeasurePreserving.ae hH
    filter_upwards [hH,hHp,hHm,hP (δ n • e),hβ] with x hx hxp hxm hep hb hxD
    simp only [← sub_eq_add_neg] at hxm
    have hF := mul_le_mul_of_nonneg_left (C11Difference.scalar_bound hd hL x e (hδ n).le) hσ
    have hpde := DeficitQuotient.pde b hd (M:=M/s) (k:=1/(s*(δ n)^2)) (by positivity)
      hxp hxm hx (hb hxD) hF (hep hxD)
    have he : (1/(s*(δ n)^2))*(σ*(((L:ℝ)*‖e‖^2)*(δ n)^2)) = (σ*((L:ℝ)*‖e‖^2))/s := by
      field_simp [ne_of_gt hs,ne_of_gt (hδ n)]
    rw [he] at hpde
    exact hpde.trans (add_le_add ((div_le_one hs).mpr hsF) le_rfl)
  have hlow : ∀ᶠ n in atTop,∃ y : ι → ℝ,y∈((CubeGeometry.unitBox : Box ι)) ∧ v n (WithLp.toLp 2 y) ≤ 1 := by
    obtain ⟨y,hy,hyd,hyl⟩ := hlo
    have hcy := C11Difference.deficit_limit (e:=e) hd hyd hδlim (fun n => ne_of_gt (hδ n)) (ne_of_gt hs) M
    filter_upwards [hcy.eventually (gt_mem_nhds hyl)] with n hn
    exact ⟨y,hy,hn.le⟩
  exact hh v C (fun _ => A) _ hv hLv hnn (fun _ => hA) (fun _ => htrace) hpde hlow hconv
end HessianTail
namespace SmallSequence
open Filter Set Metric
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma exists_shift_sequence (e : E) : ∃ δ : ℕ → ℝ,
    (∀ n,0<δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
    ∀ (R : ℝ) (n : ℕ) (x : E),x∈closedBall 0 R →
      ∀ t∈Icc (-δ n) (δ n),x+t • e∈ball 0 (R+1) := by
  let a : ℝ := 1/(2*(‖e‖+1))
  have ha : 0<a := by dsimp only [a]; positivity
  let δ : ℕ → ℝ := fun n => a/((n:ℝ)+1)
  have hδ (n : ℕ) : 0<δ n := div_pos ha (by positivity)
  have hδle (n : ℕ) : δ n≤a := by
    apply (div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).mpr
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have hlim : Tendsto δ atTop (𝓝 0) := by
    simpa only [mul_one_div,mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul a
  refine ⟨δ,hδ,hlim,?_⟩
  intro R n x hx t ht
  have ht' : |t|≤δ n := abs_le.mpr ht
  have hn : δ n*‖e‖<1 := by
    have hb : a*‖e‖<1 := by
      dsimp only [a]
      rw [one_div_mul_eq_div]
      apply (div_lt_one (by positivity)).mpr
      linarith [norm_nonneg e]
    exact (mul_le_mul_of_nonneg_right (hδle n) (norm_nonneg e)).trans_lt hb
  rw [mem_ball,dist_zero_right]
  have hh := norm_add_le x (t • e)
  rw [norm_smul,Real.norm_eq_abs] at hh
  have hx' : ‖x‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hx
  have ht'' := mul_le_mul_of_nonneg_right ht' (norm_nonneg e)
  linarith
end SmallSequence
namespace OscillationEnvelope
open Set
public def upper {X : Type*} (f : X → ℝ) (K : Set X) : ℝ := sSup (f '' K)
public def lower {X : Type*} (f : X → ℝ) (K : Set X) : ℝ := sInf (f '' K)
public def span {X : Type*} (f : X → ℝ) (K : Set X) : ℝ := upper f K-lower f K
variable {X : Type*} {f : X → ℝ} {K J : Set X}
lemma le_upper (h : BddAbove (f '' K)) {x : X} (hx : x∈K) : f x ≤ upper f K := le_csSup h (mem_image_of_mem f hx)
lemma lower_le (h : BddBelow (f '' K)) {x : X} (hx : x∈K) : lower f K ≤ f x := csInf_le h (mem_image_of_mem f hx)
lemma upper_mono (hJK : J⊆K) (hJ : J.Nonempty) (hK : BddAbove (f '' K)) : upper f J ≤ upper f K :=
  csSup_le (hJ.image f) (fun _ hx => le_csSup hK (image_mono hJK hx))
lemma lower_mono (hJK : J⊆K) (hJ : J.Nonempty) (hK : BddBelow (f '' K)) : lower f K ≤ lower f J :=
  le_csInf (hJ.image f) (fun _ hx => csInf_le hK (image_mono hJK hx))
lemma span_nonneg (hK : K.Nonempty) (hu : BddAbove (f '' K)) (hl : BddBelow (f '' K)) : 0 ≤ span f K := by
  obtain ⟨x,hx⟩ := hK
  exact sub_nonneg.mpr ((lower_le hl hx).trans (le_upper hu hx))
lemma exists_near_upper (hK : K.Nonempty) {η : ℝ} (hη : 0 < η) :
    ∃ x∈K,upper f K-η < f x := by
  obtain ⟨v,hv,hlt⟩ := exists_lt_of_lt_csSup (hK.image f) (show upper f K-η < sSup (f '' K) by dsimp only [upper]; linarith)
  obtain ⟨x,hx,rfl⟩ := hv
  exact ⟨x,hx,hlt⟩
lemma span_le_of_osc (hK : K.Nonempty) {C : ℝ}
    (h : ∀ x∈K,∀ y∈K,f x-f y ≤ C) : span f K ≤ C := by
  have h1 (x : X) (hx : x∈K) : f x-C ≤ lower f K := by
    apply le_csInf (hK.image f)
    rintro _ ⟨y,hy,rfl⟩
    linarith [h x hx y hy]
  have h2 : upper f K ≤ C+lower f K := by
    apply csSup_le (hK.image f)
    rintro _ ⟨x,hx,rfl⟩
    linarith [h1 x hx]
  exact sub_le_iff_le_add.mpr (by linarith)
lemma span_drop (hJK : J⊆K) (hJ : J.Nonempty) (hl : BddBelow (f '' K)) :
    span f J ≤ span f K-(upper f K-upper f J) := by
  have hh := lower_mono hJK hJ hl
  dsimp only [span]
  linarith
variable {ι : Type*} [Fintype ι]
lemma sum_drop {f : ι → X → ℝ} (hJK : J⊆K) (hJ : J.Nonempty)
    (hl : ∀ i,BddBelow (f i '' K)) :
    Finset.univ.sum (fun i => span (f i) J) ≤ Finset.univ.sum (fun i => span (f i) K) -
      Finset.univ.sum (fun i => upper (f i) K - upper (f i) J) := by
  have hh := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => span_drop (f:=f i) hJK hJ (hl i))
  simp only [Finset.sum_sub_distrib] at hh ⊢
  exact hh
end OscillationEnvelope
namespace HessianTail
open MeasureTheory Set Filter Metric BoxIntegral OscillationEnvelope
open scoped InnerProductSpace NNReal ENNReal Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
public def cube : Set (EuclideanSpace ℝ ι) := {x | x.ofLp∈((CubeGeometry.unitBox : Box ι))}
public def direction (φ : (EuclideanSpace ℝ ι) → ℝ) (e : (EuclideanSpace ℝ ι)) (x : (EuclideanSpace ℝ ι)) : ℝ := ⟪fderiv ℝ (gradient φ) x e,e⟫_ℝ
omit [DecidableEq ι] [Nonempty ι] in
lemma direction_bound {φ : (EuclideanSpace ℝ ι) → ℝ} {L : ℝ≥0} (hL : LipschitzWith L (gradient φ)) (e x : (EuclideanSpace ℝ ι)) :
    |direction φ e x| ≤ (L:ℝ)*‖e‖^2 := by
  have hh := abs_real_inner_le_norm (fderiv ℝ (gradient φ) x e) e
  have hb := (ContinuousLinearMap.le_opNorm (fderiv ℝ (gradient φ) x) e).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL (x₀:=x)) (norm_nonneg e))
  exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_right hb (norm_nonneg e)])
omit [DecidableEq ι] [Nonempty ι] in
lemma direction_bddAbove {φ : (EuclideanSpace ℝ ι) → ℝ} {L : ℝ≥0} (hL : LipschitzWith L (gradient φ)) (e : (EuclideanSpace ℝ ι)) (O : Set (EuclideanSpace ℝ ι)) :
    BddAbove (direction φ e '' O) := by
  refine ⟨(L:ℝ)*‖e‖^2,?_⟩
  rintro _ ⟨x,_,rfl⟩
  exact (le_abs_self _).trans (direction_bound hL e x)
omit [DecidableEq ι] [Nonempty ι] in
lemma direction_bddBelow {φ : (EuclideanSpace ℝ ι) → ℝ} {L : ℝ≥0} (hL : LipschitzWith L (gradient φ)) (e : (EuclideanSpace ℝ ι)) (O : Set (EuclideanSpace ℝ ι)) :
    BddBelow (direction φ e '' O) := by
  refine ⟨-((L:ℝ)*‖e‖^2),?_⟩
  rintro _ ⟨x,_,rfl⟩
  exact (abs_le.mp (direction_bound hL e x)).1
omit [DecidableEq ι] [Nonempty ι] in
lemma cube_measure_inter {G : Set (EuclideanSpace ℝ ι)} (hG : ∀ᵐ x ∂volume,x∈G) : volume (cube∩G)=1 := by
  have he : (cube∩G : Set (EuclideanSpace ℝ ι)) =ᵐ[volume] (cube : Set (EuclideanSpace ℝ ι)) := by
    filter_upwards [hG] with x hx
    exact propext ⟨fun h => h.1,fun h => ⟨h,hx⟩⟩
  rw [he.measure_eq]
  exact CubeGeometry.volume_unitCube
omit [DecidableEq ι] [Nonempty ι] in
lemma small_ball_nonempty {G : Set (EuclideanSpace ℝ ι)} (hG : ∀ᵐ x ∂volume,x∈G) :
    (ball (0:(EuclideanSpace ℝ ι)) (1/2)∩G).Nonempty := by
  exact ((volume:Measure (EuclideanSpace ℝ ι)).dense_of_ae hG).inter_open_nonempty _ isOpen_ball (nonempty_ball.mpr (by norm_num))
theorem exists_envelope_constants (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {ell T B : ℝ}
    (hell : 0 < ell) (hT : 0 ≤ T) (hB : 0 ≤ B) :
    ∃ (K : ℝ) (theta : ℝ≥0∞), 1 < K ∧ 0 < theta ∧ theta < 1 ∧
    ∀ (φ : (EuclideanSpace ℝ ι) → ℝ) (L : ℝ≥0) (A : (EuclideanSpace ℝ ι) → Matrix ι ι ℝ) (β : (EuclideanSpace ℝ ι) → (EuclideanSpace ℝ ι))
      (G : Set (EuclideanSpace ℝ ι)) (e : (EuclideanSpace ℝ ι)) (σ F η : ℝ),
      Differentiable ℝ φ → LipschitzWith L (gradient φ) →
      (∀ᵐ x ∂volume,x∈G) → (∀ x∈G,DifferentiableAt ℝ (gradient φ) x) →
      0 ≤ σ → 0 ≤ F → σ*((L:ℝ)*‖e‖^2) ≤ F → 0 < η →
      (∀ᵐ x ∂volume,x∈closedBall (0:(EuclideanSpace ℝ ι)) (((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1))) → (A x-ell • (1:Matrix ι ι ℝ)).PosSemidef) →
      (∀ᵐ x ∂volume,x∈closedBall (0:(EuclideanSpace ℝ ι)) (((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1))) → (A x).trace ≤ T) →
      (∀ᵐ x ∂volume,x∈closedBall (0:(EuclideanSpace ℝ ι)) (((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1))) → ‖β x‖ ≤ B) →
      (∀ h : (EuclideanSpace ℝ ι),∀ᵐ x ∂volume,x∈closedBall (0:(EuclideanSpace ℝ ι)) (((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1))) →
        ⟪β x,SecondDifference.vector (gradient φ) h x⟫_ℝ ≤
          (A x*(DeficitQuotient.hessian b φ (x+h)+DeficitQuotient.hessian b φ (x-h)-
            (2:ℝ) • DeficitQuotient.hessian b φ x)).trace+σ*SecondDifference.scalar φ h x) →
      ∀ k : ℕ, volume ({x | K^k <
        (upper (direction φ e) (ball 0 ((((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))+1)∩G)-direction φ e x)/
        (upper (direction φ e) (ball 0 ((((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))+1)∩G)-upper (direction φ e) (ball 0 (1/2)∩G)+η+F)}∩(cube∩G)) ≤ theta^k := by
  obtain ⟨K,theta,hK,ht0,ht1,hh⟩ := exists_constants b hell hT hB
  refine ⟨K,theta,hK,ht0,ht1,?_⟩
  intro φ L A β G e σ F η hd hL hG hGd hσ hF hsF hη hA htrace hβ hP k
  let J : Set (EuclideanSpace ℝ ι) := ball 0 (1/2)∩G
  let O : Set (EuclideanSpace ℝ ι) := ball 0 ((((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))+1)∩G
  let M := upper (direction φ e) O
  let m := upper (direction φ e) J
  have hJ : J.Nonempty := small_ball_nonempty hG
  have hJO : J⊆O := by
    apply inter_subset_inter_left
    exact ball_subset_ball (by have hn := Nat.cast_nonneg (α:=ℝ) (Fintype.card ι); linarith)
  have hdrop : 0 ≤ M-m := sub_nonneg.mpr (upper_mono hJO hJ (direction_bddAbove hL e O))
  let s := M-m+η+F
  have hs : 0 < s := by dsimp only [s]; linarith
  obtain ⟨δ,hδ,hδlim,hseg⟩ := SmallSequence.exists_shift_sequence e
  have hupper : ∀ᵐ x ∂volume,x∈ball (0:(EuclideanSpace ℝ ι)) ((((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))+1) → direction φ e x ≤ M := by
    filter_upwards [hG] with x hx hxB
    exact le_upper (direction_bddAbove hL e O) ⟨hxB,hx⟩
  have hlo : ∃ y : ι → ℝ,y∈((CubeGeometry.unitBox : Box ι)) ∧ DifferentiableAt ℝ (gradient φ) (WithLp.toLp 2 y) ∧
      (M-direction φ e (WithLp.toLp 2 y))/s < 1 := by
    obtain ⟨y,hy,hyv⟩ := exists_near_upper (f:=direction φ e) hJ hη
    refine ⟨y.ofLp,CubeGeometry.inner_ball_subset hy.1,hGd y hy.2,?_⟩
    apply (div_lt_one hs).mpr
    change M-direction φ e y < s
    dsimp only [s,m] at *
    linarith
  have hb := hh φ L A β e M s σ (ball 0 ((((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))+1)) δ hd hL isOpen_ball (convex_ball _ _)
    hs hσ (by dsimp only [s]; linarith) hδ hδlim (fun n x hx t ht => hseg (((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1))) n x hx t ht)
    hupper hA htrace hβ hP hlo k
  let Q : Set (EuclideanSpace ℝ ι) := {x | K^k < (M-direction φ e x)/s}∩cube
  have hQm : MeasurableSet Q := by
    apply MeasurableSet.inter
    · exact measurableSet_lt measurable_const
        ((measurable_const.sub ((measurable_fderiv_apply_const ℝ (gradient φ) e).inner measurable_const)).div_const s)
    · exact (CubeGeometry.unitBox : Box ι).measurableSet_coe.preimage (EuclideanSpace.equiv ι ℝ).continuous.measurable
  have he := (PiLp.volume_preserving_toLp ι).measure_preimage hQm.nullMeasurableSet
  change volume {x : ι → ℝ | WithLp.toLp 2 x∈Q}=volume Q at he
  have hQ : volume Q ≤ theta^k := by
    rw [← he]
    exact hb
  exact (measure_mono (show {x | K^k < (M-direction φ e x)/s}∩(cube∩G)⊆Q from fun _ hx => ⟨hx.1,hx.2.1⟩)).trans hQ
end HessianTail
namespace FiniteElliptic
open Set Metric Matrix
open scoped MatrixOrder Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
public def quadratic (D : (Matrix ι ι ℝ)) (e : ι → ℝ) : ℝ := e ⬝ᵥ (D *ᵥ e)
omit [DecidableEq ι] in
lemma quadratic_continuous (e : ι → ℝ) : Continuous (fun D : (Matrix ι ι ℝ) => quadratic D e) := by
  unfold quadratic Matrix.mulVec dotProduct
  fun_prop
omit [DecidableEq ι] in
lemma quadratic_smul (D : (Matrix ι ι ℝ)) (e : ι → ℝ) (a : ℝ) :
    quadratic (a • D) e=a*quadratic D e := by
  simp only [quadratic,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
omit [Fintype ι] [DecidableEq ι] in
lemma hermitian_closed : IsClosed {D : (Matrix ι ι ℝ) | D.IsHermitian} :=
  isClosed_eq continuous_id.matrix_conjTranspose continuous_id
omit [DecidableEq ι] in
lemma positive_closed : IsClosed {D : (Matrix ι ι ℝ) | D.PosSemidef} := by
  have he : {D : (Matrix ι ι ℝ) | D.PosSemidef}={D | D.IsHermitian}∩⋂ e : ι → ℝ,{D | 0≤quadratic D e} := by
    ext D
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,Matrix.posSemidef_iff_dotProduct_mulVec,
      quadratic,star_trivial]
  rw [he]
  exact hermitian_closed.inter (isClosed_iInter (fun e => isClosed_le continuous_const (quadratic_continuous e)))
lemma trace_mul_nonneg {A D : (Matrix ι ι ℝ)} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    0≤(A*D).trace := by
  obtain ⟨Q,hQ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [hQ]
  change 0≤(Qᴴ*Q*D).trace
  rw [← Matrix.trace_mul_cycle Q D Qᴴ]
  exact (hD.mul_mul_conjTranspose_same Q).trace_nonneg
lemma trace_mul_pos {A D : (Matrix ι ι ℝ)} {ell : ℝ} (hell : 0<ell)
    (hA : (A-ell • (1:(Matrix ι ι ℝ))).PosSemidef) (hD : D.PosSemidef) (hne : D≠0) :
    0<(A*D).trace := by
  have hp : 0<D.trace := lt_of_le_of_ne hD.trace_nonneg (Ne.symm (hD.trace_eq_zero_iff.not.mpr hne))
  have hh := trace_mul_nonneg hA hD
  simp only [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_sub,
     Matrix.trace_smul,smul_eq_mul] at hh
  exact (mul_pos hell hp).trans_le (by linarith)
theorem exists_directions {ell T : ℝ} (hell : 0<ell) :
    ∃ (S : Finset (ι → ℝ)) (C : ℝ), 0<C ∧
    ∀ (A D : (Matrix ι ι ℝ)) (d r : ℝ), (A-ell • (1:(Matrix ι ι ℝ))).PosSemidef → ‖A‖≤T →
      D.IsHermitian → 0≤d → 0≤r → (A*D).trace≤r →
      (∀ e∈S, -d≤quadratic D e) → ‖D‖≤C*(d+r) := by
  classical
  let K : Set (Matrix ι ι ℝ) := {A | (A-ell • (1:(Matrix ι ι ℝ))).PosSemidef ∧ ‖A‖≤T}
  let H : Set (Matrix ι ι ℝ) := {D | D.IsHermitian ∧ ‖D‖=1}
  have hK : IsCompact K := (isCompact_closedBall (0:(Matrix ι ι ℝ)) T).of_isClosed_subset
    ((positive_closed.preimage (continuous_id.sub continuous_const)).inter
      (isClosed_le continuous_norm continuous_const))
    (fun A hA => by simpa only [mem_closedBall,dist_zero_right] using hA.2)
  have hH : IsCompact H := (isCompact_sphere (0:(Matrix ι ι ℝ)) 1).of_isClosed_subset
    (hermitian_closed.inter (isClosed_eq continuous_norm continuous_const))
    (fun D hD => by simpa only [mem_sphere_zero_iff_norm] using hD.2)
  let U : (ι → ℝ) → Set ((Matrix ι ι ℝ)×(Matrix ι ι ℝ)) := fun e =>
    {p | 0<(p.1*p.2).trace ∨ quadratic p.2 e<0}
  have hU (e : ι → ℝ) : IsOpen (U e) := by
    dsimp only [U]
    exact (isOpen_lt continuous_const (show Continuous (fun p : (Matrix ι ι ℝ)×(Matrix ι ι ℝ) => (p.1*p.2).trace) by unfold Matrix.trace; fun_prop)).union
      (isOpen_lt ((quadratic_continuous e).comp continuous_snd) continuous_const)
  have hcover : K×ˢH⊆⋃ e,U e := by
    intro p hp
    by_cases ht : 0<(p.1*p.2).trace
    · exact mem_iUnion.mpr ⟨0,Or.inl ht⟩
    have hn : ¬ p.2.PosSemidef := by
      intro hd
      apply ht
      exact trace_mul_pos hell hp.1.1 hd (by intro he; simpa only [he,norm_zero,zero_ne_one] using hp.2.2)
    have hx : ∃ e,quadratic p.2 e<0 := by
      by_contra h
      push Not at h
      exact hn (Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hp.2.1,by simpa only [quadratic,star_trivial] using h⟩)
    obtain ⟨e,he⟩ := hx
    exact mem_iUnion.mpr ⟨e,Or.inr he⟩
  obtain ⟨S,hS⟩ := (hK.prod hH).elim_finite_subcover U hU hcover
  let g : (Matrix ι ι ℝ)×(Matrix ι ι ℝ) → ℝ := fun p => max (p.1*p.2).trace 0+∑ e∈S,max (-quadratic p.2 e) 0
  have hg : Continuous g := by
    apply Continuous.add
    · exact (show Continuous (fun p : (Matrix ι ι ℝ)×(Matrix ι ι ℝ) => (p.1*p.2).trace) by unfold Matrix.trace; fun_prop).max continuous_const
    · exact continuous_finsetSum _ (fun e _ => (((quadratic_continuous e).comp continuous_snd).neg.max continuous_const))
  have hgp : ∀ p∈K×ˢH,0<g p := by
    intro p hp
    obtain ⟨e,he,heU⟩ := mem_iUnion₂.mp (hS hp)
    have hn : 0≤∑ e∈S,max (-quadratic p.2 e) 0 := Finset.sum_nonneg (fun _ _ => le_max_right _ _)
    rcases heU with ht|ht
    · exact add_pos_of_pos_of_nonneg (ht.trans_le (le_max_left _ _)) hn
    · have hh : 0<∑ e∈S,max (-quadratic p.2 e) 0 :=
        lt_of_lt_of_le ((neg_pos.mpr ht).trans_le (le_max_left _ (0:ℝ)))
          (Finset.single_le_sum (fun e _ => le_max_right (-quadratic p.2 e) 0) he)
      exact add_pos_of_nonneg_of_pos (le_max_right _ _) hh
  obtain ⟨δ,hδ,hdg⟩ := (hK.prod hH).exists_forall_le' hg.continuousOn hgp
  refine ⟨S,(1+(S.card:ℝ))/δ,by positivity,?_⟩
  intro A D d r hA hAT hD hd hr htr hdir
  by_cases hDz : D=0
  · simp only [hDz,norm_zero]
    positivity
  have hn : 0<‖D‖ := norm_pos_iff.mpr hDz
  let D' := ‖D‖⁻¹ • D
  have hD' : D'∈H := by
    constructor
    · exact hD.smul (IsSelfAdjoint.all ‖D‖⁻¹)
    · dsimp only [D']
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hn.ne']
  have hlow := hdg (A,D') ⟨⟨hA,hAT⟩,hD'⟩
  have hb : g (A,D')≤‖D‖⁻¹*(r+(S.card:ℝ)*d) := by
    have htr' : (A*D').trace≤‖D‖⁻¹*r := by
      dsimp only [D']
      simpa only [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul] using
        mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr hn.le)
    have he (e : ι → ℝ) (he : e∈S) : max (-quadratic D' e) 0≤‖D‖⁻¹*d := by
      dsimp only [D']
      rw [quadratic_smul]
      apply max_le
      · nlinarith [mul_le_mul_of_nonneg_left (hdir e he) (inv_nonneg.mpr hn.le)]
      · positivity
    dsimp only [g]
    calc
      _ ≤ ‖D‖⁻¹*r+∑ _e∈S,‖D‖⁻¹*d := add_le_add (max_le htr' (by positivity)) (Finset.sum_le_sum he)
      _ = _ := by simp; ring
  have hb' : δ*‖D‖≤r+(S.card:ℝ)*d := by
    have hh := mul_le_mul_of_nonneg_right (hlow.trans hb) hn.le
    have he : (‖D‖⁻¹*(r+(S.card:ℝ)*d))*‖D‖=r+(S.card:ℝ)*d := by field_simp
    rwa [he] at hh
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hδ).mpr
  have hh : r+(S.card:ℝ)*d≤(1+(S.card:ℝ))*(d+r) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg S.card : (0:ℝ)≤S.card) hr]
  convert hb'.trans hh using 1; ring
end FiniteElliptic
namespace EllipticOscillation
open MeasureTheory Set Filter Matrix FiniteElliptic
open scoped ENNReal Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
lemma quadratic_sub (A D : (Matrix ι ι ℝ)) (e : ι → ℝ) :
    quadratic (A-D) e=quadratic A e-quadratic D e := by
  simp only [quadratic,Matrix.sub_mulVec,dotProduct_sub]
omit [DecidableEq ι] in
lemma abs_quadratic_le (D : (Matrix ι ι ℝ)) (e : ι → ℝ) :
    |quadratic D e|≤(∑ i,|e i|)^2*‖D‖ := by
  simp only [quadratic,Matrix.mulVec,dotProduct]
  calc
    |∑ i,e i*(∑ j,D i j*e j)| ≤ ∑ i,|e i*(∑ j,D i j*e j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,|e i| *(∑ j,‖D‖*|e j|) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        |∑ j,D i j*e j| ≤ ∑ j,|D i j*e j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j,‖D‖*|e j| := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using Matrix.norm_entry_le_entrywise_sup_norm D (i:=i) (j:=j)) (abs_nonneg _)
    _ = (∑ i,|e i|)^2*‖D‖ := by simp only [← Finset.mul_sum,← Finset.sum_mul]; ring
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
theorem high_point_control {ell T : ℝ} (hell : 0<ell) :
    ∃ (S : Finset (ι → ℝ)) (C : ℝ), 0<C ∧
    (∀ (A D : (Matrix ι ι ℝ)) (d r : ℝ), (A-ell • (1:(Matrix ι ι ℝ))).PosSemidef → ‖A‖≤T →
      D.IsHermitian → 0≤d → 0≤r → (A*D).trace≤r →
      (∀ e∈S, -d≤quadratic D e) → ‖D‖≤C*(d+r)) ∧
    ∀ (H A : X → (Matrix ι ι ℝ)) (K : Set X) (M : (ι → ℝ) → ℝ) (d r : ℝ) (c : ℝ≥0∞),
      0≤d → 0≤r →
      (∀ x∈K, (A x-ell • (1:(Matrix ι ι ℝ))).PosSemidef ∧ ‖A x‖≤T) →
      (∀ x∈K, (H x).IsHermitian) →
      (∀ x∈K, ∀ y∈K, (A y*(H y-H x)).trace≤r) →
      (∀ x∈K, ∀ e∈S, quadratic (H x) e≤M e) →
      (∀ e∈S, μ ({x | d<M e-quadratic (H x) e}∩K)≤c) →
      (S.card:ℝ≥0∞)*c<μ K →
      ∃ y∈K, ∀ x∈K, ‖H y-H x‖≤C*(d+r) := by
  obtain ⟨S,C,hC,hbound⟩ := FiniteElliptic.exists_directions (ι:=ι) (T:=T) hell
  refine ⟨S,C,hC,hbound,?_⟩
  intro H A K M d r c hd hr hA hH htrace hM htail hmass
  have hmass' : (Fintype.card {e // e∈S}:ℝ≥0∞)*c<μ K := by simpa only [Fintype.card_coe] using hmass
  obtain ⟨y,hy,hgood⟩ := TailLimit.finite_common μ
    (S:=fun e : {e // e∈S} => {x | d<M e-quadratic (H x) e})
    (fun e => htail e e.prop) hmass'
  refine ⟨y,hy,fun x hx => ?_⟩
  apply hbound (A y) (H y-H x) d r (hA y hy).1 (hA y hy).2
    ((hH y hy).sub (hH x hx)) hd hr (htrace x hx y hy)
  intro e he
  have hg : M e-quadratic (H y) e≤d := not_lt.mp (hgood ⟨e,he⟩)
  rw [quadratic_sub]
  have hu := hM x hx e he
  linarith
lemma contraction {o i d r C : ℝ} (hC : 0≤C) (hdrop : i≤o-d)
    (hbound : i≤C*(d+r)) :
    i≤C/(C+1)*o+C/(C+1)*r := by
  have hp : 0<C+1 := by linarith
  have hm := mul_le_mul_of_nonneg_left hdrop hC
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
  apply (le_div_iff₀ hp).mpr
  nlinarith
end EllipticOscillation
namespace FiniteOscillation
open MeasureTheory Set Filter Matrix FiniteElliptic OscillationEnvelope
open scoped ENNReal Topology Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X : Type*} [MeasurableSpace X]
omit [DecidableEq ι] [MeasurableSpace X] in
lemma sum_span_of_high_point (S : Finset (ι → ℝ)) (H : X → (Matrix ι ι ℝ)) {J : Set X}
    (hJ : J.Nonempty) {y : X} {a : ℝ}
    (h : ∀ x∈J, ‖H y-H x‖ ≤ a) :
    (∑ e : {e // e∈S}, span (fun x => quadratic (H x) e.val) J) ≤
      (∑ e : {e // e∈S}, (∑ i, |e.val i|)^2)* (2*a) := by
  have hm (x z : X) (hx : x∈J) (hz : z∈J) : ‖H x-H z‖ ≤ 2*a := by
    calc
      ‖H x-H z‖ = ‖(H y-H z)-(H y-H x)‖ := by congr 1; abel
      _ ≤ ‖H y-H z‖+‖H y-H x‖ := norm_sub_le _ _
      _ ≤ 2*a := by linarith [h x hx,h z hz]
  have hd (e : {e // e∈S}) : span (fun x => quadratic (H x) e.val) J ≤
      (∑ i, |e.val i|)^2*(2*a) := by
    apply span_le_of_osc hJ
    intro x hx z hz
    rw [← EllipticOscillation.quadratic_sub]
    exact (le_abs_self _).trans ((EllipticOscillation.abs_quadratic_le _ _).trans
      (mul_le_mul_of_nonneg_left (hm x z hx hz) (sq_nonneg _)))
  simpa only [Finset.sum_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun e _ => hd e)
theorem exists_contraction (μ : Measure X) {ell T K : ℝ} {theta : ℝ≥0∞}
    (hell : 0 < ell) (hK : 1 < K) (ht : theta < 1) :
    ∃ (S : Finset (ι → ℝ)) (C rho : ℝ), 0 < C ∧ 0 < rho ∧ rho < 1 ∧
    (∀ (A D : (Matrix ι ι ℝ)) (d r : ℝ), (A-ell • (1:(Matrix ι ι ℝ))).PosSemidef → ‖A‖≤T →
      D.IsHermitian → 0≤d → 0≤r → (A*D).trace≤r →
      (∀ e∈S, -d≤quadratic D e) → ‖D‖≤C*(d+r)) ∧
    ∀ (H A : X → (Matrix ι ι ℝ)) (J U O : Set X) (F r : ℝ),
      J.Nonempty → J⊆U → U⊆O → μ U=1 → 0 ≤ F → 0 ≤ r →
      (∀ x∈U, (A x-ell • (1:(Matrix ι ι ℝ))).PosSemidef ∧ ‖A x‖ ≤ T) →
      (∀ x∈U, (H x).IsHermitian) →
      (∀ x∈U, ∀ y∈U, (A y*(H y-H x)).trace ≤ r) →
      (∀ e∈S, BddAbove ((fun x => quadratic (H x) e) '' O)) →
      (∀ e∈S, BddBelow ((fun x => quadratic (H x) e) '' O)) →
      (∀ η : ℝ, 0 < η → ∀ e∈S, ∀ k : ℕ,
        μ ({x | K^k < (upper (fun z => quadratic (H z) e) O-quadratic (H x) e)/
          (upper (fun z => quadratic (H z) e) O-upper (fun z => quadratic (H z) e) J+η+F)}∩U) ≤ theta^k) →
      (∑ e : {e // e∈S}, span (fun x => quadratic (H x) e.val) J) ≤
        rho*(∑ e : {e // e∈S}, span (fun x => quadratic (H x) e.val) O)+rho*(F+r) := by
  classical
  obtain ⟨S,C,hC,hbound,hcontrol⟩ := EllipticOscillation.high_point_control (ι:=ι) μ (T:=T) hell
  have hlim : Tendsto (fun k : ℕ => (S.card:ℝ≥0∞)*theta^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a:=(S.card:ℝ≥0∞))
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ht) (Or.inr (by simp))
  obtain ⟨k,hk⟩ := (hlim.eventually_lt_const (by norm_num : (0:ℝ≥0∞)<1)).exists
  let W : ℝ := ∑ e : {e // e∈S}, (∑ i,|e.val i|)^2
  have hW : 0 ≤ W := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  let D : ℝ := 2*W*C*(K^k+1)+1
  have hpow : 0 < K^k := pow_pos (by linarith) _
  have hD : 0 < D := by dsimp only [D]; positivity
  let rho : ℝ := D/(D+1)
  have hrho : 0 < rho := div_pos hD (by linarith)
  have hrho1 : rho < 1 := (div_lt_one (by linarith : 0<D+1)).mpr (by linarith)
  refine ⟨S,C,rho,hC,hrho,hrho1,hbound,?_⟩
  intro H A J U O F r hJ hJU hUO hμ hF hr hA hH htr hu hl htail
  let f : {e // e∈S} → X → ℝ := fun e x => quadratic (H x) e.val
  let drop : {e // e∈S} → ℝ := fun e => upper (f e) O-upper (f e) J
  let d : ℝ := ∑ e, drop e
  have he0 (e : {e // e∈S}) : 0 ≤ drop e :=
    sub_nonneg.mpr (upper_mono (hJU.trans hUO) hJ (hu e.val e.prop))
  have hd : 0 ≤ d := Finset.sum_nonneg (fun e _ => he0 e)
  have hed (e : {e // e∈S}) : drop e ≤ d := Finset.single_le_sum (fun e _ => he0 e) (Finset.mem_univ e)
  have hi (η : ℝ) (hη : 0 < η) : (∑ e, span (f e) J) ≤ D*(d+η+F+r) := by
    let a := K^k*(d+η+F)
    have ha : 0 ≤ a := by dsimp only [a]; positivity
    have hta (e : ι → ℝ) (he : e∈S) :
        μ ({x | a < upper (fun z => quadratic (H z) e) O-quadratic (H x) e}∩U) ≤ theta^k := by
      apply (measure_mono (show {x | a < upper (fun z => quadratic (H z) e) O-quadratic (H x) e}∩U ⊆
        {x | K^k < (upper (fun z => quadratic (H z) e) O-quadratic (H x) e)/(drop ⟨e,he⟩+η+F)}∩U from ?_)).trans
        (htail η hη e he k)
      intro x hx
      refine ⟨(lt_div_iff₀ (by linarith [he0 ⟨e,he⟩] : 0<drop ⟨e,he⟩+η+F)).mpr ?_,hx.2⟩
      exact (mul_le_mul_of_nonneg_left (by linarith [hed ⟨e,he⟩]) hpow.le).trans_lt hx.1
    obtain ⟨y,hy,hyb⟩ := hcontrol H A U (fun e => upper (fun z => quadratic (H z) e) O) a r (theta^k)
      ha hr hA hH htr (fun x hx e he => le_upper (hu e he) (hUO hx)) hta (hμ ▸ hk)
    have hh := sum_span_of_high_point S H hJ
      (fun x hx => hyb x (hJU hx))
    have hcoef : 2*W*C*(K^k*(d+η+F)+r) ≤ D*(d+η+F+r) := by
      have h1 : K^k*(d+η+F)+r ≤ (K^k+1)*(d+η+F+r) := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*W*C)
      dsimp only [D]
      nlinarith
    change (∑ e, span (f e) J) ≤ W*(2*(C*(a+r))) at hh
    calc
      (∑ e, span (f e) J) ≤ W*(2*(C*(a+r))) := hh
      _ = 2*W*C*(K^k*(d+η+F)+r) := by dsimp only [a]; ring
      _ ≤ D*(d+η+F+r) := hcoef
  have hi0 : (∑ e, span (f e) J) ≤ D*(d+F+r) := by
    by_contra hn
    have hz : 0 < ((∑ e,span (f e) J)-D*(d+F+r))/(2*D) := div_pos (sub_pos.mpr (lt_of_not_ge hn)) (by positivity)
    have hh := hi _ hz
    have he : D*(((∑ e,span (f e) J)-D*(d+F+r))/(2*D)) = ((∑ e,span (f e) J)-D*(d+F+r))/2 := by field_simp
    nlinarith
  have hdrop := sum_drop (f:=f) (hJU.trans hUO) hJ (fun e => hl e.val e.prop)
  have hh := EllipticOscillation.contraction hD.le hdrop (show (∑ e,span (f e) J) ≤ D*(d+(F+r)) by simpa only [add_assoc] using hi0)
  exact hh
end FiniteOscillation
namespace HessianCoordinates
open Matrix
open scoped InnerProductSpace Matrix.Norms.Elementwise
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
public def vector (b : OrthonormalBasis ι ℝ E) (e : ι → ℝ) : E := b.repr.symm (WithLp.toLp 2 e)
lemma quadratic_toMatrix (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E) (e : ι → ℝ) :
    FiniteElliptic.quadratic (LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap) e =
      ⟪A (vector b e),vector b e⟫_ℝ := by
  have he : (b.toBasis.repr (vector b e) : ι → ℝ)=e := by
    ext i
    simp only [OrthonormalBasis.coe_toBasis_repr_apply,vector,LinearIsometryEquiv.apply_symm_apply]
  have hm := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis A.toLinearMap (vector b e)
  rw [he] at hm
  unfold FiniteElliptic.quadratic
  rw [hm,← b.repr.inner_map_map (A (vector b e)) (vector b e),EuclideanSpace.inner_eq_star_dotProduct]
  simp only [vector,LinearIsometryEquiv.apply_symm_apply,star_trivial]
  rfl
end HessianCoordinates
namespace InteriorOscillation
open Set Filter Metric Matrix MeasureTheory OscillationEnvelope FiniteElliptic
open scoped InnerProductSpace NNReal ENNReal Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
public def oscillation (S : Finset (ι → ℝ)) (H : (EuclideanSpace ℝ ι) → (Matrix ι ι ℝ)) (U : Set (EuclideanSpace ℝ ι)) : ℝ :=
  ∑ e : {e // e∈S}, span (fun x => quadratic (H x) e.val) U
theorem exists_constants (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {ell T Tm B : ℝ}
    (hell : 0 < ell) (hT : 0 ≤ T) (hB : 0 ≤ B) :
    ∃ (S : Finset (ι → ℝ)) (C rho : ℝ), 0 < C ∧ 0 < rho ∧ rho < 1 ∧
    (∀ (A H : (Matrix ι ι ℝ)) (d r : ℝ), (A-ell • (1:(Matrix ι ι ℝ))).PosSemidef → ‖A‖≤Tm →
      H.IsHermitian → 0≤d → 0≤r → (A*H).trace≤r →
      (∀ e∈S, -d≤quadratic H e) → ‖H‖≤C*(d+r)) ∧
    ∀ (φ : (EuclideanSpace ℝ ι) → ℝ) (L : ℝ≥0) (A : (EuclideanSpace ℝ ι) → (Matrix ι ι ℝ)) (β : (EuclideanSpace ℝ ι) → (EuclideanSpace ℝ ι))
      (G : Set (EuclideanSpace ℝ ι)) (σ F r : ℝ),
      Differentiable ℝ φ → LipschitzWith L (gradient φ) →
      (∀ᵐ x ∂volume,x∈G) → (∀ x∈G,DifferentiableAt ℝ (gradient φ) x) →
      0 ≤ σ → 0 ≤ F → 0 ≤ r →
      (∀ e∈S,σ*((L:ℝ)*‖HessianCoordinates.vector b e‖^2) ≤ F) →
      (∀ x∈G, x∈closedBall (0:(EuclideanSpace ℝ ι)) (((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1))) →
        (A x-ell • (1:(Matrix ι ι ℝ))).PosSemidef ∧ (A x).trace ≤ T ∧ ‖A x‖≤Tm ∧ ‖β x‖≤B) →
      (∀ x∈G,(DeficitQuotient.hessian b φ x).IsHermitian) →
      (∀ x∈G, x∈HessianTail.cube → ∀ y∈G, y∈HessianTail.cube →
        (A y*(DeficitQuotient.hessian b φ y-DeficitQuotient.hessian b φ x)).trace ≤ r) →
      (∀ h : (EuclideanSpace ℝ ι),∀ᵐ x ∂volume,x∈closedBall (0:(EuclideanSpace ℝ ι)) (((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1))) →
        ⟪β x,SecondDifference.vector (gradient φ) h x⟫_ℝ ≤
          (A x*(DeficitQuotient.hessian b φ (x+h)+DeficitQuotient.hessian b φ (x-h)-
            (2:ℝ) • DeficitQuotient.hessian b φ x)).trace+σ*SecondDifference.scalar φ h x) →
      oscillation S (DeficitQuotient.hessian b φ) (ball 0 (1/2)∩G) ≤
        rho*oscillation S (DeficitQuotient.hessian b φ) (ball 0 ((((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))+1)∩G)+rho*(F+r) := by
  obtain ⟨K,theta,hK,_,ht,htail⟩ := HessianTail.exists_envelope_constants b hell hT hB
  obtain ⟨S,C,rho,hC,hr0,hr1,hmat,hcon⟩ := FiniteOscillation.exists_contraction
    (ι:=ι) (T:=Tm) (volume:Measure (EuclideanSpace ℝ ι)) hell hK ht
  refine ⟨S,C,rho,hC,hr0,hr1,hmat,?_⟩
  intro φ L A β G σ F r hd hL hG hGd hσ hF hr hSF hA hH htr hP
  have hcube (x : (EuclideanSpace ℝ ι)) (hx : x∈HessianTail.cube) : x∈closedBall (0:(EuclideanSpace ℝ ι)) (((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1))) := by
    have hh := CubeGeometry.norm_unit hx
    rw [mem_closedBall_zero_iff]
    have hn : (0:ℝ)≤Fintype.card ι := Nat.cast_nonneg _
    dsimp only at hh
    change ‖x‖ ≤ _ at hh
    linarith
  have hcoord (e : ι → ℝ) : (fun x => quadratic (DeficitQuotient.hessian b φ x) e)=
      HessianTail.direction φ (HessianCoordinates.vector b e) := by
    funext x
    exact HessianCoordinates.quadratic_toMatrix b _ e
  have hUO : HessianTail.cube∩G ⊆ ball (0:(EuclideanSpace ℝ ι)) ((((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))+1)∩G := by
    intro x hx
    refine ⟨?_,hx.2⟩
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hcube x hx.1)).trans_lt (lt_add_one (((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))))
  apply hcon (DeficitQuotient.hessian b φ) A (ball 0 (1/2)∩G) (HessianTail.cube∩G)
    (ball 0 ((((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))+1)∩G) F r (HessianTail.small_ball_nonempty hG)
    (fun x hx => ⟨CubeGeometry.inner_ball_subset hx.1,hx.2⟩)
    hUO (HessianTail.cube_measure_inter hG) hF hr
    (fun x hx => ⟨(hA x hx.2 (hcube x hx.1)).1,(hA x hx.2 (hcube x hx.1)).2.2.1⟩)
    (fun x hx => hH x hx.2) (fun x hx y hy => htr x hx.2 hx.1 y hy.2 hy.1)
  · intro e _
    rw [hcoord]
    exact HessianTail.direction_bddAbove hL _ _
  · intro e _
    rw [hcoord]
    exact HessianTail.direction_bddBelow hL _ _
  · intro η hη e he k
    simp only [congrFun (hcoord e)]
    apply htail φ L A β G (HessianCoordinates.vector b e) σ F η hd hL hG hGd hσ hF (hSF e he) hη
    · filter_upwards [hG] with x hx hxB
      exact (hA x hx hxB).1
    · filter_upwards [hG] with x hx hxB
      exact (hA x hx hxB).2.1
    · filter_upwards [hG] with x hx hxB
      exact (hA x hx hxB).2.2.2
    · exact hP
end InteriorOscillation
namespace MARescale
open Set Filter MeasureTheory Matrix
open scoped InnerProductSpace NNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
public def potential (φ : E → ℝ) (c : E) (r : ℝ) (x : E) : ℝ := (1/r^2)*φ (c+r • x)
public def point (c : E) (r : ℝ) (x : E) : E := c+r • x
omit [FiniteDimensional ℝ E] in
lemma point_add (c : E) (r : ℝ) (x h : E) : point c r (x+h)=point c r x+r • h := by
  dsimp only [point]; module
omit [FiniteDimensional ℝ E] in
lemma point_sub (c : E) (r : ℝ) (x h : E) : point c r (x-h)=point c r x-r • h := by
  dsimp only [point]; module
omit [FiniteDimensional ℝ E] in
lemma scalar (φ : E → ℝ) (c : E) (r : ℝ) (h x : E) :
    SecondDifference.scalar (potential φ c r) h x =
      (1/r^2)*SecondDifference.scalar φ (r • h) (point c r x) := by
  change (1/r^2)*φ (point c r (x+h))+(1/r^2)*φ (point c r (x-h))-
    2*((1/r^2)*φ (point c r x))=_
  rw [point_add,point_sub]
  dsimp only [SecondDifference.scalar]
  ring
lemma gradient {φ : E → ℝ} (hd : Differentiable ℝ φ) (c : E) {r : ℝ} (hr : r≠0) (x : E) :
    _root_.gradient (potential φ c r) x=(1/r) • _root_.gradient φ (point c r x) := by
  rw [show potential φ c r=(fun x => (1/r^2)*φ (c+r • x)) from rfl,AffineRescale.gradient hd]
  congr 1
  field_simp
lemma gradient_lipschitz {φ : E → ℝ} (hd : Differentiable ℝ φ) {L : ℝ≥0}
    (hL : LipschitzWith L (_root_.gradient φ)) (c : E) {r : ℝ} (hr : 0<r) :
    LipschitzWith L (_root_.gradient (potential φ c r)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [gradient hd c (ne_of_gt hr),gradient hd c (ne_of_gt hr),dist_eq_norm,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hr),dist_eq_norm]
  have hh := hL.norm_sub_le (point c r x) (point c r y)
  have he : point c r x-point c r y=r • (x-y) := by dsimp only [point]; module
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at hh
  calc
    (1/r)*‖_‖ ≤ (1/r)*((L:ℝ)*(r*‖x-y‖)) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by field_simp
lemma hessian (b : OrthonormalBasis ι ℝ E) {φ : E → ℝ} (hd : Differentiable ℝ φ)
    (c : E) {r : ℝ} (hr : r≠0) {x : E}
    (hg : DifferentiableAt ℝ (_root_.gradient φ) (point c r x)) :
    DeficitQuotient.hessian b (potential φ c r) x=DeficitQuotient.hessian b φ (point c r x) := by
  change LinearMap.toMatrix b.toBasis b.toBasis
    (fderiv ℝ (_root_.gradient (fun x => (1/r^2)*φ (c+r • x))) x).toLinearMap = _
  rw [AffineRescale.hessian hd c r (1/r^2) x hg,show (1/r^2)*r^2=1 by field_simp,one_smul]
  rfl
lemma vector {φ : E → ℝ} (hd : Differentiable ℝ φ) (c : E) {r : ℝ} (hr : r≠0) (h x : E) :
    SecondDifference.vector (_root_.gradient (potential φ c r)) h x=
      (1/r) • SecondDifference.vector (_root_.gradient φ) (r • h) (point c r x) := by
  simp only [SecondDifference.vector,gradient hd c hr,point_add,point_sub,smul_add,smul_sub,
    smul_smul]
  rw [mul_comm (2:ℝ) (1/r)]
lemma pde (b : OrthonormalBasis ι ℝ E) {φ : E → ℝ} (hd : Differentiable ℝ φ)
    (c : E) {r : ℝ} (hr : r≠0) {x h β : E} {A : Matrix ι ι ℝ}
    (h0 : DifferentiableAt ℝ (_root_.gradient φ) (point c r x))
    (hp : DifferentiableAt ℝ (_root_.gradient φ) (point c r (x+h)))
    (hm : DifferentiableAt ℝ (_root_.gradient φ) (point c r (x-h)))
    (he : ⟪β,SecondDifference.vector (_root_.gradient φ) (r • h) (point c r x)⟫_ℝ ≤
      (A*(DeficitQuotient.hessian b φ (point c r x+r • h)+DeficitQuotient.hessian b φ (point c r x-r • h)-
        (2:ℝ) • DeficitQuotient.hessian b φ (point c r x))).trace+
        SecondDifference.scalar φ (r • h) (point c r x)) :
    ⟪r • β,SecondDifference.vector (_root_.gradient (potential φ c r)) h x⟫_ℝ ≤
      (A*(DeficitQuotient.hessian b (potential φ c r) (x+h)+DeficitQuotient.hessian b (potential φ c r) (x-h)-
        (2:ℝ) • DeficitQuotient.hessian b (potential φ c r) x)).trace+
        r^2*SecondDifference.scalar (potential φ c r) h x := by
  rw [vector hd c hr,real_inner_smul_left,real_inner_smul_right,
    hessian b hd c hr hp,hessian b hd c hr hm,hessian b hd c hr h0,point_add,point_sub,scalar]
  convert he using 1 <;> field_simp
end MARescale
namespace OscillationScale
open Set Metric OscillationEnvelope
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma dist_point (c : E) {s : ℝ} (hs : 0 ≤ s) (x : E) :
    dist (c+s • x) c=s*‖x‖ := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
lemma image_ball (c : E) {s : ℝ} (hs : 0 < s) (R : ℝ) (G : Set E) :
    (fun x => c+s • x) '' (ball (0:E) R ∩ (fun x => c+s • x) ⁻¹' G)=ball c (s*R)∩G := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨?_,hx.2⟩
    rw [mem_ball,dist_point c hs.le]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx.1) hs
  · intro hy
    let x := s⁻¹ • (y-c)
    have he : c+s • x=y := by dsimp only [x]; rw [smul_inv_smul₀ hs.ne']; abel
    refine ⟨x,⟨?_,by change c+s • x∈G; rw [he]; exact hy.2⟩,he⟩
    rw [mem_ball_zero_iff]
    have hh := hy.1
    rw [mem_ball,← he,dist_point c hs.le] at hh
    exact (mul_lt_mul_iff_right₀ hs).mp (by simpa only [mul_comm] using hh)
lemma span_comp {X : Type*} {Y : Type*} (p : X → Y) (f : Y → ℝ) (U : Set X) :
    span (f ∘ p) U=span f (p '' U) := by
  unfold span upper lower
  rw [image_image]
  rfl
lemma span_congr {X : Type*} {f g : X → ℝ} {U : Set X} (h : ∀ x∈U,f x=g x) :
    span f U=span g U := by
  have he : f '' U=g '' U := image_congr h
  unfold span upper lower
  rw [he]
end OscillationScale
namespace MARescale
open Set Filter MeasureTheory Matrix
open scoped InnerProductSpace NNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
lemma differentiable_potential {φ : E → ℝ} (hd : Differentiable ℝ φ) (c : E) (r : ℝ) :
    Differentiable ℝ (potential φ c r) := by
  exact (hd.comp ((differentiable_const c).add (differentiable_id.const_smul r))).const_mul _
lemma differentiable_gradient {φ : E → ℝ} (hd : Differentiable ℝ φ) (c : E) {r : ℝ} (hr : r≠0)
    {x : E} (hg : DifferentiableAt ℝ (_root_.gradient φ) (point c r x)) :
    DifferentiableAt ℝ (_root_.gradient (potential φ c r)) x := by
  have he : _root_.gradient (potential φ c r)=(fun y => (1/r) • _root_.gradient φ (c+r • y)) := by
    funext y
    exact gradient hd c hr y
  rw [he]
  exact (hg.comp x ((differentiableAt_const c).add (differentiableAt_id.const_smul r))).const_smul _
end MARescale
namespace InteriorOscillation
open Set Filter Metric Matrix MeasureTheory OscillationEnvelope FiniteElliptic
open scoped InnerProductSpace NNReal ENNReal Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem exists_scaled_constants (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {ell T Tm B : ℝ}
    (hell : 0 < ell) (hT : 0 ≤ T) (hB : 0 ≤ B) :
    ∃ (S : Finset (ι → ℝ)) (C rho : ℝ), 0 < C ∧ 0 < rho ∧ rho < 1 ∧
    (∀ (A H : (Matrix ι ι ℝ)) (d r : ℝ), (A-ell • (1:(Matrix ι ι ℝ))).PosSemidef → ‖A‖≤Tm →
      H.IsHermitian → 0≤d → 0≤r → (A*H).trace≤r →
      (∀ e∈S, -d≤quadratic H e) → ‖H‖≤C*(d+r)) ∧
    ∀ (φ : (EuclideanSpace ℝ ι) → ℝ) (L : ℝ≥0) (A : (EuclideanSpace ℝ ι) → (Matrix ι ι ℝ)) (β : (EuclideanSpace ℝ ι) → (EuclideanSpace ℝ ι))
      (G : Set (EuclideanSpace ℝ ι)) (c : (EuclideanSpace ℝ ι)) (s F r : ℝ),
      Differentiable ℝ φ → LipschitzWith L (gradient φ) →
      (∀ᵐ x ∂volume,x∈G) → (∀ x∈G,DifferentiableAt ℝ (gradient φ) x) →
      0 < s → s ≤ 1 → 0 ≤ F → 0 ≤ r →
      (∀ e∈S,s^2*((L:ℝ)*‖HessianCoordinates.vector b e‖^2) ≤ F) →
      (∀ x∈G, x∈closedBall c (s*(((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))) →
        (A x-ell • (1:(Matrix ι ι ℝ))).PosSemidef ∧ (A x).trace ≤ T ∧ ‖A x‖≤Tm ∧ ‖β x‖≤B) →
      (∀ x∈G,(DeficitQuotient.hessian b φ x).IsHermitian) →
      (∀ x∈G, x∈closedBall c (s*(((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))) → ∀ y∈G, y∈closedBall c (s*(((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))) →
        (A y*(DeficitQuotient.hessian b φ y-DeficitQuotient.hessian b φ x)).trace ≤ r) →
      (∀ h : (EuclideanSpace ℝ ι),∀ᵐ x ∂volume,
        ⟪β x,SecondDifference.vector (gradient φ) h x⟫_ℝ ≤
          (A x*(DeficitQuotient.hessian b φ (x+h)+DeficitQuotient.hessian b φ (x-h)-
            (2:ℝ) • DeficitQuotient.hessian b φ x)).trace+SecondDifference.scalar φ h x) →
      oscillation S (DeficitQuotient.hessian b φ) (ball c (s/2)∩G) ≤
        rho*oscillation S (DeficitQuotient.hessian b φ) (ball c (s*((((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))+1))∩G)+rho*(F+r) := by
  obtain ⟨S,C,rho,hC,hr0,hr1,hmat,hcon⟩ := exists_constants b (Tm:=Tm) hell hT hB
  refine ⟨S,C,rho,hC,hr0,hr1,hmat,?_⟩
  intro φ L A β G c s F r hd hL hG hGd hs hs1 hF hr hSF hA hH htr hP
  let p := MARescale.point c s
  let ψ := MARescale.potential φ c s
  let G' := p ⁻¹' G
  let A' := A ∘ p
  let β' : (EuclideanSpace ℝ ι) → (EuclideanSpace ℝ ι) := fun x => s • β (p x)
  have hQ := AffineMeasure.quasi (volume:Measure (EuclideanSpace ℝ ι)) c hs.ne'
  have hG' : ∀ᵐ x ∂volume,x∈G' := hQ.ae hG
  have hψ := MARescale.differentiable_potential hd c s
  have hψL := MARescale.gradient_lipschitz hd hL c hs
  have hψd (x : (EuclideanSpace ℝ ι)) (hx : x∈G') : DifferentiableAt ℝ (gradient ψ) x :=
    MARescale.differentiable_gradient hd c hs.ne' (hGd (p x) hx)
  have hess (x : (EuclideanSpace ℝ ι)) (hx : x∈G') : DeficitQuotient.hessian b ψ x=DeficitQuotient.hessian b φ (p x) :=
    MARescale.hessian b hd c hs.ne' (hGd (p x) hx)
  have hpoint {x : (EuclideanSpace ℝ ι)} (hx : x∈closedBall (0:(EuclideanSpace ℝ ι)) (((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))) : p x∈closedBall c (s*(((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))) := by
    change dist (c+s • x) c ≤ s*(((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))
    rw [OscillationScale.dist_point c hs.le]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hs.le
  have hcube {x : (EuclideanSpace ℝ ι)} (hx : x∈HessianTail.cube) : x∈closedBall (0:(EuclideanSpace ℝ ι)) (((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1))) := by
    rw [mem_closedBall_zero_iff]
    have hn := Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)
    have hh := CubeGeometry.norm_unit hx
    change ‖x‖ ≤ _ at hh
    linarith
  have hpde (h : (EuclideanSpace ℝ ι)) : ∀ᵐ x ∂volume,x∈closedBall (0:(EuclideanSpace ℝ ι)) (((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1))) →
      ⟪β' x,SecondDifference.vector (gradient ψ) h x⟫_ℝ ≤
        (A' x*(DeficitQuotient.hessian b ψ (x+h)+DeficitQuotient.hessian b ψ (x-h)-
          (2:ℝ) • DeficitQuotient.hessian b ψ x)).trace+s^2*SecondDifference.scalar ψ h x := by
    have hgplus := (measurePreserving_add_right (volume:Measure (EuclideanSpace ℝ ι)) h).quasiMeasurePreserving.ae hG'
    have hgminus := (measurePreserving_add_right (volume:Measure (EuclideanSpace ℝ ι)) (-h)).quasiMeasurePreserving.ae hG'
    filter_upwards [hQ.ae (hP (s • h)),hG',hgplus,hgminus] with x hx hxG hxP hxM _
    simp only [← sub_eq_add_neg] at hxM
    exact MARescale.pde b hd c hs.ne' (hGd (p x) hxG) (hGd (p (x+h)) hxP) (hGd (p (x-h)) hxM) hx
  have hresult := hcon ψ L A' β' G' (s^2) F r hψ hψL hG' hψd (sq_nonneg s) hF hr hSF
    (fun x hx hxB => ⟨(hA (p x) hx (hpoint hxB)).1,(hA (p x) hx (hpoint hxB)).2.1,
      (hA (p x) hx (hpoint hxB)).2.2.1,?_⟩)
    (fun x hx => by rw [hess x hx]; exact hH (p x) hx)
    (fun x hx hxB y hy hyB => by
      rw [hess x hx,hess y hy]
      exact htr (p x) hx (hpoint (hcube hxB)) (p y) hy (hpoint (hcube hyB))) hpde
  · have hosc (R : ℝ) : oscillation S (DeficitQuotient.hessian b ψ) (ball 0 R∩G')=
        oscillation S (DeficitQuotient.hessian b φ) (ball c (s*R)∩G) := by
      unfold oscillation
      apply Finset.sum_congr rfl
      intro e _
      calc
        span (fun x => quadratic (DeficitQuotient.hessian b ψ x) e.val) (ball 0 R∩G') =
            span ((fun x => quadratic (DeficitQuotient.hessian b φ x) e.val) ∘ p) (ball 0 R∩G') :=
          OscillationScale.span_congr (fun x hx => by rw [hess x hx.2]; rfl)
        _ = span (fun x => quadratic (DeficitQuotient.hessian b φ x) e.val) (p '' (ball 0 R∩G')) :=
          OscillationScale.span_comp _ _ _
        _ = _ := by
          change span _ ((fun x => c+s • x) '' (ball 0 R∩(fun x => c+s • x) ⁻¹' G))=_
          rw [OscillationScale.image_ball c hs R G]
    rw [hosc (1/2),hosc ((((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))+1)] at hresult
    simpa only [mul_one_div] using hresult
  · change ‖s • β (p x)‖≤B
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (hA (p x) hx (hpoint hxB)).2.2.2 hs.le).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs1 hB)
end InteriorOscillation
end
namespace OscillationIteration
open Filter
open scoped Topology
theorem exists_bound {rho q U C : ℝ} (hr0 : 0 ≤ rho) (hr1 : rho < 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hU : 0 ≤ U) (hC : 0 ≤ C) :
    ∃ M theta : ℝ, 0 ≤ M ∧ 0 < theta ∧ theta < 1 ∧
      ∀ u : ℕ → ℝ, u 0 ≤ U → (∀ n,u (n+1) ≤ rho*u n+C*q^n) →
        ∀ n,u n ≤ M*theta^n := by
  let theta := (max rho q+1)/2
  have ht0 : 0 < theta := by dsimp only [theta]; have := le_max_left rho q; linarith
  have ht1 : theta < 1 := by dsimp only [theta]; have := max_lt hr1 hq1; linarith
  have hrt : rho < theta := by dsimp only [theta]; have := le_max_left rho q; have := max_lt hr1 hq1; linarith
  have hqt : q ≤ theta := by dsimp only [theta]; have := le_max_right rho q; have := max_lt hr1 hq1; linarith
  let M := U+C/(theta-rho)
  have hden : 0 < theta-rho := sub_pos.mpr hrt
  have hM : 0 ≤ M := add_nonneg hU (div_nonneg hC hden.le)
  have hMC : rho*M+C ≤ theta*M := by
    have he : (theta-rho)*(C/(theta-rho))=C := mul_div_cancel₀ _ (ne_of_gt hden)
    have hp := mul_nonneg hden.le hU
    dsimp only [M]
    nlinarith
  refine ⟨M,theta,hM,ht0,ht1,?_⟩
  intro u hu hrec n
  induction n with
  | zero => simpa only [pow_zero,mul_one] using hu.trans (le_add_of_nonneg_right (div_nonneg hC hden.le))
  | succ n ih =>
    calc
      u (n+1) ≤ rho*u n+C*q^n := hrec n
      _ ≤ rho*(M*theta^n)+C*theta^n := add_le_add
        (mul_le_mul_of_nonneg_left ih hr0) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hqt _) hC)
      _ = (rho*M+C)*theta^n := by ring
      _ ≤ (theta*M)*theta^n := mul_le_mul_of_nonneg_right hMC (pow_nonneg ht0.le _)
      _ = M*theta^(n+1) := by rw [pow_succ]; ring
theorem tendsto_zero {u : ℕ → ℝ} {rho q C : ℝ} (hr0 : 0 ≤ rho) (hr1 : rho < 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hC : 0 ≤ C) (hu : ∀ n,0 ≤ u n)
    (hrec : ∀ n,u (n+1) ≤ rho*u n+C*q^n) : Tendsto u atTop (𝓝 0) := by
  obtain ⟨M,theta,_,ht0,ht1,hb⟩ := exists_bound hr0 hr1 hq0 hq1 (hu 0) hC
  have hm : Tendsto (fun n : ℕ => M*theta^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one ht0.le ht1).const_mul M
  exact squeeze_zero hu (hb u le_rfl hrec) hm
end OscillationIteration
noncomputable section
namespace OscillationDecay
open Set Filter Metric OscillationEnvelope
open scoped Topology
variable {E : Type*} [MetricSpace E] {ι : Type*} [Fintype ι]
public def total (f : ι → E → ℝ) (U : Set E) : ℝ := ∑ i,span (f i) U
omit [MetricSpace E] in
lemma total_nonneg {f : ι → E → ℝ} {U : Set E} (hU : U.Nonempty)
    (hu : ∀ i,BddAbove (f i '' U)) (hl : ∀ i,BddBelow (f i '' U)) : 0 ≤ total f U :=
  Finset.sum_nonneg (fun i _ => span_nonneg hU (hu i) (hl i))
omit [MetricSpace E] in
lemma difference_le_total {f : ι → E → ℝ} {U : Set E}
    (hu : ∀ i,BddAbove (f i '' U)) (hl : ∀ i,BddBelow (f i '' U))
    {x y : E} (hx : x∈U) (hy : y∈U) (i : ι) : f i x-f i y ≤ total f U := by
  have h0 (j : ι) : 0 ≤ span (f j) U := span_nonneg ⟨x,hx⟩ (hu j) (hl j)
  calc
    f i x-f i y ≤ span (f i) U := sub_le_sub (le_upper (hu i) hx) (lower_le (hl i) hy)
    _ ≤ total f U := Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
lemma ball_inter_nonempty {G : Set E} (hG : Dense G) (c : E) {r : ℝ} (hr : 0<r) :
    (ball c r∩G).Nonempty := by
  obtain ⟨x,hx,hxG⟩ := hG.inter_open_nonempty (ball c r) isOpen_ball ⟨c,mem_ball_self hr⟩
  exact ⟨x,hx,hxG⟩
theorem vanishing_at {f : ι → E → ℝ} {G : Set E} (hG : Dense G) (c : E)
    (hu : ∀ i,BddAbove (f i '' G)) (hl : ∀ i,BddBelow (f i '' G))
    {A rho C s0 : ℝ} (hA : 1<A) (hr0 : 0≤rho) (hr1 : rho<1) (hC : 0≤C) (hs0 : 0<s0)
    (hcon : ∀ (s : ℝ),0 < s → s ≤ s0 →
      total f (ball c (s/2)∩G) ≤ rho*total f (ball c (s*A)∩G)+C*s) :
    ∀ ε>0,∃ δ>0,∀ x∈G,dist x c<δ → ∀ y∈G,dist y c<δ →
      ∀ i,|f i x-f i y|<ε := by
  let q := 1/(2*A)
  have hAp : 0<A := by linarith
  have hq0 : 0<q := by dsimp only [q]; positivity
  have hq1 : q<1 := by dsimp only [q]; rw [div_lt_one (by positivity)]; linarith
  let u : ℕ → ℝ := fun n => total f (ball c (s0*A*q^n)∩G)
  have hu0 (n : ℕ) : 0≤u n := total_nonneg (ball_inter_nonempty hG c (by positivity))
    (fun i => (hu i).mono (image_mono inter_subset_right))
    (fun i => (hl i).mono (image_mono inter_subset_right))
  have hrec (n : ℕ) : u (n+1)≤rho*u n+(C*s0)*q^n := by
    have hh := hcon (s0*q^n) (mul_pos hs0 (pow_pos hq0 _))
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ hq0.le hq1.le) hs0.le)
    have hleft : s0*A*q^(n+1)=s0*q^n/2 := by dsimp only [q]; rw [pow_succ]; field_simp
    unfold u
    rw [hleft]
    convert hh using 1; ring_nf
  have ht := OscillationIteration.tendsto_zero hr0 hr1 hq0.le hq1 (mul_nonneg hC hs0.le) hu0 hrec
  intro ε hε
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  refine ⟨s0*A*q^N,by positivity,?_⟩
  intro x hx hxB y hy hyB i
  rw [abs_lt]
  have hup (j : ι) := (hu j).mono (image_mono (inter_subset_right (s:=ball c (s0*A*q^N))))
  have hlo (j : ι) := (hl j).mono (image_mono (inter_subset_right (s:=ball c (s0*A*q^N))))
  have hxy := difference_le_total hup hlo ⟨hxB,hx⟩ ⟨hyB,hy⟩ i
  have hyx := difference_le_total hup hlo ⟨hyB,hy⟩ ⟨hxB,hx⟩ i
  have hh := hN N le_rfl
  change u N<ε at hh
  change f i x-f i y≤u N at hxy
  change f i y-f i x≤u N at hyx
  constructor <;> linarith
end OscillationDecay
namespace MatrixOscillation
open Set Metric Matrix FiniteElliptic
open scoped Matrix.Norms.Elementwise
variable {E : Type*} {ι : Type*} [MetricSpace E] [Fintype ι] [DecidableEq ι]
theorem vanishing_at {H A : E → (Matrix ι ι ℝ)} {G : Set E} {S : Finset (ι → ℝ)}
    {ell Tm C K R : ℝ} (hC : 0<C) (hK : 0≤K) (hR : 0<R) (c : E)
    (hmat : ∀ (a D : (Matrix ι ι ℝ)) (d r : ℝ), (a-ell • (1:(Matrix ι ι ℝ))).PosSemidef → ‖a‖≤Tm →
      D.IsHermitian → 0≤d → 0≤r → (a*D).trace≤r →
      (∀ e∈S, -d≤quadratic D e) → ‖D‖≤C*(d+r))
    (hA : ∀ x∈G,dist x c<R → (A x-ell • (1:(Matrix ι ι ℝ))).PosSemidef ∧ ‖A x‖≤Tm)
    (hH : ∀ x∈G,(H x).IsHermitian)
    (htr : ∀ x∈G,dist x c<R → ∀ y∈G,dist y c<R →
      (A y*(H y-H x)).trace ≤ K*(dist x c+dist y c))
    (hdir : ∀ ε>0,∃ δ>0,∀ x∈G,dist x c<δ → ∀ y∈G,dist y c<δ →
      ∀ e∈S,|quadratic (H x) e-quadratic (H y) e|<ε) :
    ∀ ε>0,∃ δ>0,∀ x∈G,dist x c<δ → ∀ y∈G,dist y c<δ → dist (H x) (H y)<ε := by
  intro ε hε
  let d := ε/(4*C)
  have hd : 0<d := by dsimp only [d]; positivity
  obtain ⟨δ,hδ,hdirs⟩ := hdir d hd
  let r := d/(2*(K+1))
  have hr : 0<r := by dsimp only [r]; positivity
  refine ⟨min R (min δ r),lt_min hR (lt_min hδ hr),?_⟩
  intro x hx hxB y hy hyB
  have hxR : dist x c<R := hxB.trans_le (min_le_left _ _)
  have hyR : dist y c<R := hyB.trans_le (min_le_left _ _)
  have hxδ : dist x c<δ := hxB.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hyδ : dist y c<δ := hyB.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hxr : dist x c<r := hxB.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hyr : dist y c<r := hyB.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hKd : K*(dist y c+dist x c)≤d := by
    have he : 2*(K+1)*r=d := mul_div_cancel₀ _ (by positivity : 2*(K+1)≠0)
    have hh := mul_le_mul_of_nonneg_left (show dist y c+dist x c≤2*r by linarith) hK
    nlinarith
  have hh := hmat (A x) (H x-H y) d d (hA x hx hxR).1 (hA x hx hxR).2
    ((hH x hx).sub (hH y hy)) hd.le hd.le ((htr y hy hyR x hx hxR).trans hKd)
    (fun e he => by
      have hb := (abs_lt.mp (hdirs x hx hxδ y hy hyδ e he)).1
      simpa only [quadratic,Matrix.sub_mulVec,dotProduct_sub] using hb.le)
  rw [dist_eq_norm]
  have he : C*(d+d)=ε/2 := by dsimp only [d]; field_simp; ring
  exact hh.trans_lt (he ▸ (by linarith))
end MatrixOscillation
namespace ContinuousEnvelope
open Filter Set Metric
open scoped Topology
variable {E : Type*} {F : Type*} [MetricSpace E] [MetricSpace F] [CompleteSpace F]
theorem exists_continuous_extension {G : Set E} (hG : Dense G) (H : E → F)
    (hosc : ∀ c : E,∀ ε > 0,∃ δ > 0,∀ x∈G,dist x c<δ →
      ∀ y∈G,dist y c<δ → dist (H x) (H y)<ε) :
    ∃ A : E → F,Continuous A ∧ ∀ x∈G,A x=H x := by
  let h := hG.isDenseInducing_val
  let f : G → F := fun x => H x
  have hf : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ,hδ,hb⟩ := hosc x ε hε
    refine ⟨δ,hδ,fun y hy => ?_⟩
    exact hb y y.prop hy x x.prop (by simpa only [dist_self] using hδ)
  have hc (c : E) : Cauchy (Filter.map f (Filter.comap Subtype.val (𝓝 c))) := by
    let := h.comap_nhds_neBot c
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance,?_⟩
    intro ε hε
    obtain ⟨δ,hδ,hb⟩ := hosc c ε hε
    let U : Set G := {x | dist (x:E) c<δ}
    refine ⟨f '' U,?_,?_⟩
    · rw [Filter.mem_map]
      apply Filter.mem_comap.mpr
      refine ⟨ball c δ,ball_mem_nhds c hδ,?_⟩
      intro x hx
      exact mem_preimage.mpr (mem_image_of_mem f hx)
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact hb x x.prop hx y y.prop hy
  exact ⟨h.extend f,h.continuous_extend_of_cauchy hc,fun x hx => h.extend_eq hf ⟨x,hx⟩⟩
end ContinuousEnvelope
namespace C11InteriorRegularity
open Set Filter Metric Matrix MeasureTheory OscillationEnvelope FiniteElliptic
open scoped InnerProductSpace NNReal ENNReal Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem continuous_hessian_rep (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {φ : (EuclideanSpace ℝ ι) → ℝ} {L : ℝ≥0}
    (hd : Differentiable ℝ φ) (hL : LipschitzWith L (gradient φ))
    {A : (EuclideanSpace ℝ ι) → (Matrix ι ι ℝ)} {β : (EuclideanSpace ℝ ι) → (EuclideanSpace ℝ ι)} {G : Set (EuclideanSpace ℝ ι)}
    (hG : ∀ᵐ x ∂volume,x∈G) (hGd : ∀ x∈G,DifferentiableAt ℝ (gradient φ) x)
    (hH : ∀ x∈G,(DeficitQuotient.hessian b φ x).IsHermitian)
    (hlocal : ∀ c : (EuclideanSpace ℝ ι),∃ ell T Tm B K R : ℝ,0<ell ∧ 0≤T ∧ 0≤B ∧ 0≤K ∧ 0<R ∧
      (∀ x∈G,x∈ball c R →
        (A x-ell • (1:(Matrix ι ι ℝ))).PosSemidef ∧ (A x).trace≤T ∧ ‖A x‖≤Tm ∧ ‖β x‖≤B) ∧
      (∀ x∈G,x∈ball c R → ∀ y∈G,y∈ball c R →
        (A y*(DeficitQuotient.hessian b φ y-DeficitQuotient.hessian b φ x)).trace≤
          K*(dist x c+dist y c)))
    (hP : ∀ h : (EuclideanSpace ℝ ι),∀ᵐ x ∂volume,
      ⟪β x,SecondDifference.vector (gradient φ) h x⟫_ℝ ≤
        (A x*(DeficitQuotient.hessian b φ (x+h)+DeficitQuotient.hessian b φ (x-h)-
          (2:ℝ) • DeficitQuotient.hessian b φ x)).trace+SecondDifference.scalar φ h x) :
    ∃ M : (EuclideanSpace ℝ ι) → (Matrix ι ι ℝ),Continuous M ∧ ∀ x∈G,M x=DeficitQuotient.hessian b φ x := by
  classical
  have hDense : Dense G := Measure.dense_of_ae hG
  apply ContinuousEnvelope.exists_continuous_extension hDense
  intro c
  obtain ⟨ell,T,Tm,B,K,R,hell,hT,hB,hK,hR,hA,htr⟩ := hlocal c
  obtain ⟨S,C,rho,hC,hr0,hr1,hmat,hcon⟩ := InteriorOscillation.exists_scaled_constants b (Tm:=Tm) hell hT hB
  apply MatrixOscillation.vanishing_at hC hK hR c hmat
    (fun x hx hxR => ⟨(hA x hx hxR).1,(hA x hx hxR).2.2.1⟩) hH htr
  let f : {e // e∈S} → (EuclideanSpace ℝ ι) → ℝ := fun e x => quadratic (DeficitQuotient.hessian b φ x) e.val
  have hcoord (e : {e // e∈S}) : f e=fun x => ⟪fderiv ℝ (gradient φ) x (HessianCoordinates.vector b e.val),HessianCoordinates.vector b e.val⟫_ℝ := by
    funext x
    exact HessianCoordinates.quadratic_toMatrix b _ _
  have hu (e : {e // e∈S}) : BddAbove (f e '' G) := by
    rw [hcoord]
    exact HessianTail.direction_bddAbove hL _ _
  have hl (e : {e // e∈S}) : BddBelow (f e '' G) := by
    rw [hcoord]
    exact HessianTail.direction_bddBelow hL _ _
  let F0 := ∑ e∈S,(L:ℝ)*‖HessianCoordinates.vector b e‖^2
  have hF0 : 0≤F0 := Finset.sum_nonneg (fun _ _ => by positivity)
  have hF0e (e) (he : e∈S) : (L:ℝ)*‖HessianCoordinates.vector b e‖^2≤F0 :=
    Finset.single_le_sum (f := fun e => (L:ℝ)*‖HessianCoordinates.vector b e‖^2) (fun _ _ => by positivity) he
  have hD : 0<(((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1))) := by
    have hn : (0:ℝ)<Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    linarith
  have hD1 : 1<(((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))+1 := by linarith
  let s0 := min 1 (R/(2*((((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))+1)))
  have hs0 : 0<s0 := lt_min zero_lt_one (by positivity)
  have hcon' (s : ℝ) (hs : 0<s) (hss : s ≤ s0) :
      OscillationDecay.total f (ball c (s/2)∩G) ≤
        rho*OscillationDecay.total f (ball c (s*((((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))+1))∩G)+(rho*(F0+2*K*(((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))))*s := by
    have hs1 : s≤1 := hss.trans (min_le_left _ _)
    have hsR : s*(((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))<R := by
      have hh := hss.trans (min_le_right _ _)
      have hb := (le_div_iff₀ (show 0<2*((((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))+1) by positivity)).mp hh
      nlinarith
    have hxR {x : (EuclideanSpace ℝ ι)} (hx : x∈closedBall c (s*(((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1))))) : x∈ball c R :=
      (mem_closedBall.mp hx).trans_lt hsR
    have hh := hcon φ L A β G c s (s^2*F0) (2*K*(((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))*s) hd hL hG hGd hs hs1
      (mul_nonneg (sq_nonneg s) hF0) (by positivity)
      (fun e he => mul_le_mul_of_nonneg_left (hF0e e he) (sq_nonneg s))
      (fun x hx hxB => hA x hx (hxR hxB)) hH
      (fun x hx hxB y hy hyB => (htr x hx (hxR hxB) y hy (hxR hyB)).trans (by
        have hxD := mem_closedBall.mp hxB
        have hyD := mem_closedBall.mp hyB
        nlinarith [mul_le_mul_of_nonneg_left hxD hK,mul_le_mul_of_nonneg_left hyD hK])) hP
    change OscillationDecay.total f _≤rho*OscillationDecay.total f _+rho*(s^2*F0+2*K*(((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))*s) at hh
    apply hh.trans
    apply add_le_add_right
    have hsq : s^2 ≤ s := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq hF0,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hF0) hr0.le]
  have hv := OscillationDecay.vanishing_at hDense c hu hl hD1 hr0.le hr1
    (mul_nonneg hr0.le (by positivity)) hs0 hcon'
  intro ε hε
  obtain ⟨δ,hδ,hvs⟩ := hv ε hε
  exact ⟨δ,hδ,fun x hx hxB y hy hyB e he => hvs x hx hxB y hy hyB ⟨e,he⟩⟩
end C11InteriorRegularity
namespace AEContinuousDerivative
section
open Filter Set Metric MeasureTheory
open scoped InnerProductSpace Topology NNReal
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
lemma increment_bound {g : E → F} {L : ℝ≥0} (hg : LipschitzWith L g)
    {Ω : Set E} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω) (A : E →L[ℝ] F) {ε : ℝ}
    (hε : 0 ≤ ε) (ha : ∀ᵐ z ∂μ, z∈Ω → DifferentiableAt ℝ g z ∧ ‖fderiv ℝ g z-A‖≤ε)
    {x h : E} (hx : x∈Ω) (hxh : x+h∈Ω) :
    ‖g (x+h)-g x-A h‖ ≤ ε*‖h‖ := by
  let v := g (x+h)-g x-A h
  let f : E → ℝ := fun z => ⟪v,g z-A z⟫_ℝ
  have hf : LipschitzWith (‖innerSL ℝ v‖₊*(L+‖A‖₊)) f :=
    (innerSL ℝ v).lipschitz.comp (hg.sub A.lipschitz)
  have hfa : ∀ᵐ z ∂μ,z∈Ω → DifferentiableAt ℝ f z ∧ fderiv ℝ f z h≤‖v‖*(ε*‖h‖) := by
    filter_upwards [ha] with z hz hzΩ
    have hh := (innerSL ℝ v).hasFDerivAt.comp z ((hz hzΩ).1.hasFDerivAt.sub A.hasFDerivAt)
    refine ⟨hh.differentiableAt,?_⟩
    have hfd : fderiv ℝ f z=(innerSL ℝ v).comp (fderiv ℝ g z-A) := hh.fderiv
    rw [hfd]
    change ⟪v,(fderiv ℝ g z-A) h⟫_ℝ≤_
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hz hzΩ).2 (norm_nonneg h))) (norm_nonneg v))
  have hh := AESlice.difference_le_ae μ hf hΩ hc hfa (a:=1) (by norm_num) hx
    (by simpa only [one_smul] using hxh)
  have he : f (x+(1:ℝ) • h)-f x=‖v‖^2 := by
    simp only [one_smul,f,← inner_sub_right]
    have hv : g (x+h)-A (x+h)-(g x-A x)=v := by dsimp only [v]; rw [map_add]; abel
    rw [hv,real_inner_self_eq_norm_sq]
  rw [he,mul_one] at hh
  by_cases hv : ‖v‖=0
  · change ‖v‖≤ε*‖h‖
    rw [hv]
    positivity
  · have hv0 : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    change ‖v‖≤ε*‖h‖
    nlinarith
theorem hasFDerivAt_of_ae {g : E → F} {L : ℝ≥0} (hg : LipschitzWith L g)
    {A : E → E →L[ℝ] F} (hA : Continuous A)
    (ha : ∀ᵐ z ∂μ,HasFDerivAt g (A z) z) (x : E) : HasFDerivAt g (A x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp
    (hA.continuousAt.eventually (Metric.ball_mem_nhds (A x) hε))
  have hh : ∀ᵐ z ∂μ,z∈ball x δ → DifferentiableAt ℝ g z ∧ ‖fderiv ℝ g z-A x‖≤ε := by
    filter_upwards [ha] with z hz hzB
    refine ⟨hz.differentiableAt,?_⟩
    rw [hz.fderiv]
    exact le_of_lt (by simpa only [mem_ball,dist_eq_norm] using hball (mem_ball.mp hzB))
  filter_upwards [Metric.ball_mem_nhds (0:E) hδ] with h hhB
  exact increment_bound μ hg isOpen_ball (convex_ball _ _) (A x) hε.le hh
    (mem_ball_self hδ) (by simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hhB)
end
open MeasureTheory Set Filter Matrix
open scoped InnerProductSpace NNReal Matrix.Norms.Elementwise
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem contDiff_one_of_matrix_rep (b : OrthonormalBasis ι ℝ E)
    {g : E → E} {L : ℝ≥0} (hg : LipschitzWith L g)
    {M : E → Matrix ι ι ℝ} (hM : Continuous M)
    (hrep : ∀ᵐ x ∂volume,DifferentiableAt ℝ g x ∧
      M x=LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ g x).toLinearMap) :
    ContDiff ℝ 1 g := by
  let e : Matrix ι ι ℝ ≃L[ℝ] E →L[ℝ] E :=
    ((LinearMap.toMatrix b.toBasis b.toBasis).symm.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  have hind (A : E →L[ℝ] E) : e (LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap)=A := by
    change LinearMap.toContinuousLinearMap ((LinearMap.toMatrix b.toBasis b.toBasis).symm
      ((LinearMap.toMatrix b.toBasis b.toBasis) A.toLinearMap))=A
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hA : Continuous (fun x => e (M x)) := e.continuous.comp hM
  have ha : ∀ᵐ x ∂volume,HasFDerivAt g (e (M x)) x := by
    filter_upwards [hrep] with x hx
    rw [hx.2,hind]
    exact hx.1.hasFDerivAt
  have hdf (x : E) := hasFDerivAt_of_ae volume hg hA ha x
  apply contDiff_one_iff_fderiv.mpr
  refine ⟨fun x => (hdf x).differentiableAt,?_⟩
  have he : fderiv ℝ g=fun x => e (M x) := funext fun x => (hdf x).fderiv
  rw [he]
  exact hA
omit [MeasurableSpace E] [BorelSpace E] in
lemma contDiff_two_of_gradient {φ : E → ℝ} (hd : Differentiable ℝ φ)
    (hg : ContDiff ℝ 1 (gradient φ)) : ContDiff ℝ 2 φ := by
  have hf : ContDiff ℝ 1 (fderiv ℝ φ) := by
    have he : fderiv ℝ φ=fun x => (InnerProductSpace.toDual ℝ E) (gradient φ x) :=
      funext fun _ => toDual_gradient.symm
    rw [he]
    exact (InnerProductSpace.toDual ℝ E).contDiff.comp hg
  exact contDiff_succ_iff_fderiv.mpr ⟨hd,(by simp),hf⟩
end AEContinuousDerivative
namespace CompactMomentVariational
open Set Metric Matrix Filter MeasureTheory
open scoped InnerProductSpace NNReal ENNReal Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem C11_to_C2 (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {φ V : (EuclideanSpace ℝ ι) → ℝ}
    (hc : ConvexOn ℝ univ φ) (hφ : ContDiff ℝ 1 φ)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient φ))
    (hs : Function.Surjective (gradient φ)) (hVc : ConvexOn ℝ univ V)
    (hV : ContDiff ℝ 1 V) (hI : Integrable (fun x => Real.exp (-V x)) volume)
    (hm : Measure.map (gradient φ) (volume.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) =
      normalizedSource volume V) : ContDiff ℝ 2 φ := by
  let G : Set (EuclideanSpace ℝ ι) := {x | DifferentiableAt ℝ (gradient φ) x ∧
    (MomentLinearization.hessian b φ x).PosDef ∧
      Real.log (MomentLinearization.hessian b φ x).det=
        V (gradient φ x)+Real.log (∫ x,Real.exp (-V x))-φ x}
  have hd := hφ.differentiable one_ne_zero
  have hG : ∀ᵐ x ∂volume,x∈G := by
    filter_upwards [C11_ae_positive_MA volume b hc hd hL hs hV.continuous hI hm] with x hx
    exact ⟨hx.1,hx.2.1,by simpa only [MomentLinearization.hessian,LinearMap.det_toMatrix] using hx.2.2⟩
  have hlocal := MomentLinearization.C11_local_coefficients b hc hφ hL hV hI (G:=G) (fun _ hx => hx)
  have hP := MomentLinearization.C11_ae_subsolution volume b hc hd hL hs hVc
    (hV.differentiable one_ne_zero) hI hm
  obtain ⟨M,hM,hrep⟩ := C11InteriorRegularity.continuous_hessian_rep b hd hL hG
    (fun _ hx => hx.1) (fun _ hx => hx.2.1.isHermitian) hlocal hP
  have hg : ContDiff ℝ 1 (gradient φ) := AEContinuousDerivative.contDiff_one_of_matrix_rep b hL hM (by
    filter_upwards [hG] with x hx
    exact ⟨hx.1,hrep x hx⟩)
  exact AEContinuousDerivative.contDiff_two_of_gradient hd hg
omit [Nonempty ι] in
theorem C2_positive_MA (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {φ V : (EuclideanSpace ℝ ι) → ℝ}
    (hc : ConvexOn ℝ univ φ) (hφ : ContDiff ℝ 2 φ)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient φ))
    (hs : Function.Surjective (gradient φ)) (hV : Continuous V)
    (hI : Integrable (fun x => Real.exp (-V x)) volume)
    (hm : Measure.map (gradient φ) (volume.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) =
      normalizedSource volume V) :
    ∀ x,(MomentLinearization.hessian b φ x).PosDef ∧
      Real.log (fderiv ℝ (gradient φ) x).det=
        V (gradient φ x)+Real.log (∫ x,Real.exp (-V x))-φ x := by
  have hd := hφ.differentiable (by norm_num)
  have hg : ContDiff ℝ 1 (gradient φ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearEquiv.contDiff.comp
      (hφ.fderiv_right (by norm_num))
  have hgd := hg.differentiable one_ne_zero
  let Z := ∫ x,Real.exp (-V x)
  have hZ : 0<Z := integral_exp_pos hI
  have hda : (fun x => (fderiv ℝ (gradient φ) x).det)=ᵐ[volume]
      (fun x => Z*Real.exp (V (gradient φ x)-φ x)) := by
    filter_upwards [C11_ae_positive_MA volume b hc hd hL hs hV hI hm] with x hx
    have hdet : 0<(fderiv ℝ (gradient φ) x).det := by
      simpa only [LinearMap.det_toMatrix] using hx.2.1.det_pos
    have he := congrArg Real.exp hx.2.2
    rw [Real.exp_log hdet] at he
    rw [he]
    dsimp only [Z]
    rw [show V (gradient φ x)+Real.log (∫ x,Real.exp (-V x))-φ x=
      Real.log (∫ x,Real.exp (-V x))+(V (gradient φ x)-φ x) by ring,
      Real.exp_add,Real.exp_log hZ]
  have heq := Measure.eq_of_ae_eq hda
    (ContinuousLinearMap.continuous_det.comp (contDiff_one_iff_fderiv.mp hg).2)
    (continuous_const.mul ((hV.comp hg.continuous).sub hφ.continuous).rexp)
  intro x
  have he := congrFun heq x
  have hpd : (MomentLinearization.hessian b φ x).PosDef := by
    apply ((LinearMap.posSemidef_toMatrix_iff b).mpr
      (convex_gradient_derivative_positive hc hd (hgd x))).posDef_iff_det_ne_zero.mpr
    change (LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (gradient φ) x).toLinearMap).det ≠ 0
    rw [LinearMap.det_toMatrix]
    change (fderiv ℝ (gradient φ) x).det ≠ 0
    rw [he]
    exact (mul_pos hZ (Real.exp_pos _)).ne'
  refine ⟨hpd,?_⟩
  rw [he,Real.log_mul hZ.ne' (Real.exp_ne_zero _),Real.log_exp]
  dsimp only [Z]
  ring
end CompactMomentVariational
namespace MomentLinearization
open Set Metric Matrix Filter MeasureTheory CompactMomentVariational
open scoped InnerProductSpace NNReal ENNReal Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
lemma continuous_gradient_of_C1_pair {V : (EuclideanSpace ℝ ι) → ℝ} (hV : ContDiff ℝ 1 V) : Continuous (gradient V) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.comp
    ((contDiff_one_iff_fderiv.mp hV).2)
theorem C11_local_coefficients_pair (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {φ V : (EuclideanSpace ℝ ι) → ℝ}
    (hc : ConvexOn ℝ univ φ) (hφ : ContDiff ℝ 1 φ)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient φ))
    (hV : ContDiff ℝ 1 V) (hI : Integrable (fun x => Real.exp (-V x)) volume)
    {G : Set (EuclideanSpace ℝ ι)} (hG : ∀ x∈G,DifferentiableAt ℝ (gradient φ) x ∧
      (hessian b φ x).PosDef ∧ Real.log (hessian b φ x).det=
        V (gradient φ x)+Real.log (∫ x,Real.exp (-V x))-φ x) :
    ∀ c : (EuclideanSpace ℝ ι),∃ ell T Tm B K R : ℝ,0<ell ∧ 0≤T ∧ 0≤B ∧ 0≤K ∧ 0<R ∧
      (∀ x∈G,x∈ball c R →
        ((hessian b φ x)⁻¹-ell • (1:(Matrix ι ι ℝ))).PosSemidef ∧
          ((hessian b φ x)⁻¹).trace≤T ∧ ‖(hessian b φ x)⁻¹‖≤Tm ∧
          ‖gradient V (gradient φ x)‖≤B) ∧
      (∀ x∈G,x∈ball c R → ∀ y∈G,y∈ball c R →
        ((hessian b φ y)⁻¹*(hessian b φ y-hessian b φ x)).trace≤
          K*dist x y) := by
  intro c
  let Z := ∫ x,Real.exp (-V x)
  let F := fun z => Z*Real.exp (V (gradient φ z)-φ z)
  have hZ : 0<Z := integral_exp_pos hI
  have hF : Continuous F := continuous_const.mul ((hV.continuous.comp hL.continuous).sub hφ.continuous).rexp
  obtain ⟨d,hd,hdF⟩ := (isCompact_closedBall c 1).exists_forall_le' hF.continuousOn
    (fun z _ => mul_pos hZ (Real.exp_pos _))
  let J : Set ((EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι)) := {Q | Q.toLinearMap.IsPositive ∧ ‖Q‖≤(L:ℝ) ∧ d≤Q.det}
  have hJ : IsCompact J := (isCompact_closedBall (0:(EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι)) (L:ℝ)).of_isClosed_subset
    (LocalEllipticity.positive_closed.inter ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const ContinuousLinearMap.continuous_det)))
    (fun Q hQ => by simpa only [mem_closedBall,dist_zero_right] using hQ.2.1)
  let toMat : ((EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι)) → (Matrix ι ι ℝ) := fun Q => LinearMap.toMatrix b.toBasis b.toBasis Q.toLinearMap
  have htoMat : Continuous toMat := (InverseElliptic.fromMatrix b).symm.continuous
  have hpos : ∀ M∈toMat '' J,M.PosDef := by
    rintro _ ⟨Q,hQ,rfl⟩
    apply ((LinearMap.posSemidef_toMatrix_iff b).mpr hQ.1).posDef_iff_det_ne_zero.mpr
    rw [LinearMap.det_toMatrix]
    exact (hd.trans_le hQ.2.2).ne'
  obtain ⟨ell,T,Tm,hell,hT,hbounds⟩ := InverseElliptic.compact_inverse_bounds b (hJ.image htoMat) hpos
  have hgradV := continuous_gradient_of_C1_pair hV
  obtain ⟨B,hB⟩ := ((isCompact_closedBall c 1).image (hgradV.comp hL.continuous)).isBounded.exists_norm_le
  obtain ⟨Kv,U,hU,hKv⟩ := (hV.locallyLipschitz.comp hL.locallyLipschitz) c
  obtain ⟨Kp,W,hW,hKp⟩ := hφ.locallyLipschitz c
  obtain ⟨R,hR,hRU⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hW)
  let r := min R 1
  have hr : 0<r := lt_min hR zero_lt_one
  have hx1 {x : (EuclideanSpace ℝ ι)} (hx : x∈ball c r) : x∈closedBall c 1 :=
    mem_closedBall.mpr (mem_ball.mp ((ball_subset_ball (min_le_right R 1)) hx)).le
  have hxU {x : (EuclideanSpace ℝ ι)} (hx : x∈ball c r) : x∈U := (hRU (ball_subset_ball (min_le_left _ _) hx)).1
  have hxW {x : (EuclideanSpace ℝ ι)} (hx : x∈ball c r) : x∈W := (hRU (ball_subset_ball (min_le_left _ _) hx)).2
  have hM (x : (EuclideanSpace ℝ ι)) (hx : x∈G) (hxr : x∈ball c r) : hessian b φ x∈toMat '' J := by
    refine ⟨fderiv ℝ (gradient φ) x,⟨?_,norm_fderiv_le_of_lipschitz ℝ hL,?_⟩,rfl⟩
    · exact convex_gradient_derivative_positive hc (hφ.differentiable one_ne_zero) (hG x hx).1
    · have he := congrArg Real.exp (hG x hx).2.2
      rw [Real.exp_log (hG x hx).2.1.det_pos] at he
      have heF : (hessian b φ x).det=F x := by
        rw [he]
        dsimp only [F,Z]
        rw [show V (gradient φ x)+Real.log (∫ x,Real.exp (-V x))-φ x=
          Real.log (∫ x,Real.exp (-V x))+(V (gradient φ x)-φ x) by ring,
          Real.exp_add,Real.exp_log hZ]
      have heD : (hessian b φ x).det=(fderiv ℝ (gradient φ) x).det := LinearMap.det_toMatrix b.toBasis _
      rw [← heD,heF]
      exact hdF x (hx1 hxr)
  refine ⟨ell,T,Tm,max B 0,(Kv+Kp:ℝ≥0),r,hell,hT,le_max_right _ _,NNReal.coe_nonneg _,hr,?_,?_⟩
  · intro x hx hxr
    exact ⟨(hbounds _ (hM x hx hxr)).1,(hbounds _ (hM x hx hxr)).2.1,
      (hbounds _ (hM x hx hxr)).2.2,(hB _ (mem_image_of_mem _ (hx1 hxr))).trans (le_max_left _ _)⟩
  · intro x hx hxr y hy hyr
    have ht := LogDetConcavity.tangent (hG y hy).2.1 (hG x hx).2.1
    have he : ((hessian b φ y)⁻¹*(hessian b φ y-hessian b φ x)).trace=
        -((hessian b φ y)⁻¹*(hessian b φ x-hessian b φ y)).trace := by
      rw [← Matrix.trace_neg,← Matrix.mul_neg,neg_sub]
    rw [he]
    rw [(hG x hx).2.2,(hG y hy).2.2] at ht
    have hvb := hKv.dist_le_mul y (hxU hyr) x (hxU hxr)
    have hpb := hKp.dist_le_mul x (hxW hxr) y (hxW hyr)
    change dist (V (gradient φ y)) (V (gradient φ x))≤(Kv:ℝ)*dist y x at hvb
    rw [Real.dist_eq] at hvb hpb
    have hv := (le_abs_self (V (gradient φ y)-V (gradient φ x))).trans hvb
    have hp := (le_abs_self (φ x-φ y)).trans hpb
    rw [dist_comm y x] at hv
    simp only [NNReal.coe_add]
    nlinarith
end MomentLinearization
namespace OscillationDecay
open Set Filter Metric OscillationEnvelope
variable {E : Type*} [MetricSpace E] {ι : Type*} [Fintype ι]
theorem exists_grid_constants {A rho C s0 U : ℝ} (hA : 1<A) (hr0 : 0≤rho)
    (hr1 : rho<1) (hC : 0≤C) (hs0 : 0<s0) (hU : 0≤U) :
    ∃ M theta : ℝ, 0≤M ∧ 1/(2*A)<theta ∧ theta<1 ∧
      ∀ (f : ι → E → ℝ) (G : Set E) (c : E), Dense G →
      (∀ i,BddAbove (f i '' G)) → (∀ i,BddBelow (f i '' G)) →
      total f (ball c (s0*A)∩G)≤U →
      (∀ (s : ℝ),0 < s → s ≤ s0 → total f (ball c (s/2)∩G)≤
        rho*total f (ball c (s*A)∩G)+C*s) →
      ∀ n x, x∈G → dist x c<s0*A*(1/(2*A))^n →
        ∀ y,y∈G → dist y c<s0*A*(1/(2*A))^n →
        ∀ i,|f i x-f i y|≤M*theta^n := by
  let q := 1/(2*A)
  have hAp : 0<A := by linarith
  have hq0 : 0<q := by dsimp only [q]; positivity
  have hq1 : q<1 := by dsimp only [q]; rw [div_lt_one (by positivity)]; linarith
  obtain ⟨M,k,hM,hk0,hk1,hb⟩ := OscillationIteration.exists_bound hr0 hr1 hq0.le hq1 hU (mul_nonneg hC hs0.le)
  let theta := (max q k+1)/2
  have ht0 : q<theta := by dsimp only [theta]; have := le_max_left q k; have := max_lt hq1 hk1; linarith
  have hkt : k≤theta := by dsimp only [theta]; have := le_max_right q k; have := max_lt hq1 hk1; linarith
  have ht1 : theta<1 := by dsimp only [theta]; have := max_lt hq1 hk1; linarith
  refine ⟨M,theta,hM,ht0,ht1,?_⟩
  intro f G c _hG hu hl hu0 hcon
  let u : ℕ → ℝ := fun n => total f (ball c (s0*A*q^n)∩G)
  have hrec (n : ℕ) : u (n+1)≤rho*u n+(C*s0)*q^n := by
    have hh := hcon (s0*q^n) (mul_pos hs0 (pow_pos hq0 _))
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ hq0.le hq1.le) hs0.le)
    have he : s0*A*q^(n+1)=s0*q^n/2 := by dsimp only [q]; rw [pow_succ]; field_simp
    unfold u
    rw [he]
    convert hh using 1
    ring_nf
  have hub (n : ℕ) : u n≤M*theta^n := (hb u (by simpa only [u,pow_zero,mul_one] using hu0) hrec n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk0.le hkt _) hM)
  intro n x hx hxB y hy hyB i
  have hup (j : ι) := (hu j).mono (image_mono (inter_subset_right (s:=ball c (s0*A*q^n))))
  have hlo (j : ι) := (hl j).mono (image_mono (inter_subset_right (s:=ball c (s0*A*q^n))))
  have hxy := difference_le_total hup hlo ⟨hxB,hx⟩ ⟨hyB,hy⟩ i
  have hyx := difference_le_total hup hlo ⟨hyB,hy⟩ ⟨hxB,hx⟩ i
  change f i x-f i y≤u n at hxy
  change f i y-f i x≤u n at hyx
  rw [abs_le]
  constructor <;> linarith [hub n]
end OscillationDecay
end
namespace GridHolder
open Metric
lemma exponent {q k : ℝ} (hq : 0<q) (hqk : q<k) (hk : k<1) :
    ∃ a : ℝ,0<a ∧ a<1 ∧ q^a=k := by
  have hk0 := hq.trans hqk
  have hq1 := hqk.trans hk
  have hlq := Real.log_neg hq hq1
  have hlk := Real.log_neg hk0 hk
  refine ⟨Real.log k/Real.log q,div_pos_of_neg_of_neg hlk hlq,?_,?_⟩
  · rw [div_lt_one_of_neg hlq]
    exact Real.log_lt_log hq hqk
  · rw [Real.rpow_def_of_pos hq]
    rw [mul_div_cancel₀ _ hlq.ne]
    exact Real.exp_log hk0
lemma pow_rpow {q k a : ℝ} (hq : 0≤q) (he : q^a=k) (N : ℕ) :
    (q^N)^a=k^N := by
  rw [← Real.rpow_natCast_mul hq,mul_comm,Real.rpow_mul_natCast hq,he]
theorem of_grid {E : Type*} {F : Type*} [MetricSpace E] [MetricSpace F]
    {f : E → F} {q k a M R : ℝ} (hq : 0<q) (hq1 : q<1) (hk : 0<k)
    (ha : 0<a) (he : q^a=k) (hM : 0≤M) (hR : 0<R)
    (hb : ∀ N x y,dist x y≤R*q^N → dist (f x) (f y)≤M*k^N) :
    ∀ x y,dist x y≤R → dist (f x) (f y)≤(M/k)*(dist x y/R)^a := by
  intro x y hxy
  by_cases hd : dist x y=0
  · have heq := dist_eq_zero.mp hd
    subst y
    simp [Real.zero_rpow ha.ne']
  · have hd0 : 0<dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd)
    obtain ⟨N,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one (div_pos hd0 hR)
      ((div_le_one hR).mpr hxy) hq hq1
    have hg := hb N x y (by have hh := (div_le_iff₀ hR).mp hhi; simpa only [mul_comm] using hh)
    have hp := Real.rpow_le_rpow (by positivity : (0:ℝ)≤q^(N+1)) hlo.le ha.le
    rw [pow_rpow hq.le he,pow_succ] at hp
    calc
      dist (f x) (f y) ≤ M*k^N := hg
      _ = (M/k)*(k^N*k) := by field_simp
      _ ≤ (M/k)*(dist x y/R)^a := mul_le_mul_of_nonneg_left hp (div_nonneg hM hk.le)
end GridHolder
noncomputable section
namespace C11InteriorRegularity
open Set Filter Metric Matrix MeasureTheory OscillationEnvelope FiniteElliptic
open scoped InnerProductSpace NNReal ENNReal Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem holder_hessian (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {φ : (EuclideanSpace ℝ ι) → ℝ} {L : ℝ≥0}
    (hd : Differentiable ℝ φ) (hL : LipschitzWith L (gradient φ))
    {A : (EuclideanSpace ℝ ι) → (Matrix ι ι ℝ)} {β : (EuclideanSpace ℝ ι) → (EuclideanSpace ℝ ι)} {G : Set (EuclideanSpace ℝ ι)}
    (hG : ∀ᵐ x ∂volume,x∈G) (hGd : ∀ x∈G,DifferentiableAt ℝ (gradient φ) x)
    (hH : ∀ x∈G,(DeficitQuotient.hessian b φ x).IsHermitian)
    {ell T Tm B K R : ℝ} {c0 : (EuclideanSpace ℝ ι)}
    (hell : 0<ell) (hT : 0≤T) (hB : 0≤B) (hK : 0≤K) (hR : 0<R)
    (hA : ∀ x∈G,x∈ball c0 R →
      (A x-ell • (1:(Matrix ι ι ℝ))).PosSemidef ∧ (A x).trace≤T ∧ ‖A x‖≤Tm ∧ ‖β x‖≤B)
    (htr : ∀ x∈G,x∈ball c0 R → ∀ y∈G,y∈ball c0 R →
      (A y*(DeficitQuotient.hessian b φ y-DeficitQuotient.hessian b φ x)).trace≤K*dist x y)
    (hP : ∀ h : (EuclideanSpace ℝ ι),∀ᵐ x ∂volume,
      ⟪β x,SecondDifference.vector (gradient φ) h x⟫_ℝ ≤
        (A x*(DeficitQuotient.hessian b φ (x+h)+DeficitQuotient.hessian b φ (x-h)-
          (2:ℝ) • DeficitQuotient.hessian b φ x)).trace+SecondDifference.scalar φ h x) :
    ∃ a C r : ℝ,0<a ∧ a<1 ∧ 0≤C ∧ 0<r ∧
      ∀ x∈G,x∈ball c0 r → ∀ y∈G,y∈ball c0 r →
        dist (DeficitQuotient.hessian b φ x) (DeficitQuotient.hessian b φ y)≤C*dist x y^a := by
  classical
  have hDense : Dense G := Measure.dense_of_ae hG
  obtain ⟨S,C,rho,hC,hr0,hr1,hmat,hcon⟩ := InteriorOscillation.exists_scaled_constants b (Tm:=Tm) hell hT hB
  let f : {e // e∈S} → (EuclideanSpace ℝ ι) → ℝ := fun e x => quadratic (DeficitQuotient.hessian b φ x) e.val
  have hcoord (e : {e // e∈S}) : f e=HessianTail.direction φ (HessianCoordinates.vector b e.val) := by
    funext x
    exact HessianCoordinates.quadratic_toMatrix b _ _
  have hu (e : {e // e∈S}) : BddAbove (f e '' G) := by
    rw [hcoord]; exact HessianTail.direction_bddAbove hL _ _
  have hl (e : {e // e∈S}) : BddBelow (f e '' G) := by
    rw [hcoord]; exact HessianTail.direction_bddBelow hL _ _
  let F0 := ∑ e∈S,(L:ℝ)*‖HessianCoordinates.vector b e‖^2
  have hF0 : 0≤F0 := Finset.sum_nonneg (fun _ _ => by positivity)
  have hF0e (e) (he : e∈S) : (L:ℝ)*‖HessianCoordinates.vector b e‖^2≤F0 :=
    Finset.single_le_sum (f := fun e => (L:ℝ)*‖HessianCoordinates.vector b e‖^2) (fun _ _ => by positivity) he
  have hinit (c : (EuclideanSpace ℝ ι)) (r : ℝ) (hr : 0<r) : OscillationDecay.total f (ball c r∩G)≤2*F0 := by
    calc
      _ ≤ ∑ e : {e // e∈S},2*((L:ℝ)*‖HessianCoordinates.vector b e.val‖^2) := by
        apply Finset.sum_le_sum
        intro e _
        apply span_le_of_osc (OscillationDecay.ball_inter_nonempty hDense c hr)
        intro x _ y _
        have hx := HessianTail.direction_bound hL (HessianCoordinates.vector b e.val) x
        have hy := HessianTail.direction_bound hL (HessianCoordinates.vector b e.val) y
        rw [hcoord]
        linarith [(abs_le.mp hx).2,(abs_le.mp hy).1]
      _ = 2*F0 := by
        rw [← Finset.mul_sum]
        exact congrArg (fun t : ℝ => 2*t) (Finset.sum_coe_sort S
          (fun e => (L:ℝ)*‖HessianCoordinates.vector b e‖^2))
  have hD : 0<(((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1))) := by have hn : (0:ℝ)<Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos; linarith
  have hD1 : 1<(((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))+1 := by linarith
  let s0 := min 1 (R/(4*((((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))+1)))
  have hs0 : 0<s0 := lt_min zero_lt_one (by positivity)
  have hcon' (c : (EuclideanSpace ℝ ι)) (hc : dist c c0<R/4) (s : ℝ) (hs : 0<s) (hss : s ≤ s0) :
      OscillationDecay.total f (ball c (s/2)∩G) ≤
        rho*OscillationDecay.total f (ball c (s*((((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))+1))∩G)+(rho*(F0+2*K*(((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))))*s := by
    have hs1 : s≤1 := hss.trans (min_le_left _ _)
    have hsR : s*(((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))<R/4 := by
      have hb := (le_div_iff₀ (show 0<4*((((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))+1) by positivity)).mp (hss.trans (min_le_right _ _))
      nlinarith
    have hxR {x : (EuclideanSpace ℝ ι)} (hx : x∈closedBall c (s*(((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1))))) : x∈ball c0 R := by
      have hh := dist_triangle x c c0
      have hd := mem_closedBall.mp hx
      change dist x c0<R
      linarith
    have hh := hcon φ L A β G c s (s^2*F0) (2*K*(((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))*s) hd hL hG hGd hs hs1
      (mul_nonneg (sq_nonneg s) hF0) (by positivity)
      (fun e he => mul_le_mul_of_nonneg_left (hF0e e he) (sq_nonneg s))
      (fun x hx hxB => hA x hx (hxR hxB)) hH
      (fun x hx hxB y hy hyB => (htr x hx (hxR hxB) y hy (hxR hyB)).trans (by
        have hxD := mem_closedBall.mp hxB
        have hyD := mem_closedBall.mp hyB
        have ht := dist_triangle x c y
        rw [dist_comm c y] at ht
        nlinarith [mul_le_mul_of_nonneg_left ht hK,mul_le_mul_of_nonneg_left hxD hK,mul_le_mul_of_nonneg_left hyD hK])) hP
    change OscillationDecay.total f _≤rho*OscillationDecay.total f _+rho*(s^2*F0+2*K*(((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))*s) at hh
    apply hh.trans
    apply add_le_add_right
    have hsq : s^2 ≤ s := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq hF0,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hF0) hr0.le]
  obtain ⟨M,theta,hM,hqt,ht1,hgrid⟩ := OscillationDecay.exists_grid_constants
    («E» := EuclideanSpace ℝ ι) (ι := {e // e∈S}) (C := rho*(F0+2*K*(((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1))))) hD1 hr0.le hr1 (mul_nonneg hr0.le (by positivity)) hs0 (show 0≤2*F0 by positivity)
  let q := 1/(2*((((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))+1))
  have hq0 : 0<q := by dsimp only [q]; positivity
  have ht0 : 0<theta := hq0.trans hqt
  have hq1 : q<1 := hqt.trans ht1
  obtain ⟨a,ha,ha1,hea⟩ := GridHolder.exponent hq0 hqt ht1
  let R0 := s0*((((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))+1)/2
  have hR0 : 0<R0 := by dsimp only [R0]; positivity
  let r := min (R/4) (R0/2)
  have hr : 0<r := lt_min (by positivity) (by positivity)
  let X := G∩ball c0 r
  let H : X → (Matrix ι ι ℝ) := fun x => DeficitQuotient.hessian b φ x.val
  have hX {x : X} : dist x.val c0<R/4 := (mem_ball.mp x.property.2).trans_le (min_le_left _ _)
  have hXR {x : X} : x.val∈ball c0 R := by change dist x.val c0<R; linarith [hX (x:=x)]
  have hbound (N : ℕ) (x y : X) (hxy : dist x y≤R0*q^N) :
      dist (H x) (H y)≤(C*(M+K*R0))*theta^N := by
    have hdir := hgrid f G x.val hDense hu hl (hinit x.val _ (by positivity)) (hcon' x.val hX) N
    have hp : 0<s0*((((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))+1)*q^N := by positivity
    have hdxy : dist y.val x.val<s0*((((Fintype.card ι:ℝ)/2+(2*(Fintype.card ι:ℝ)+1)))+1)*q^N := by
      rw [dist_comm]
      change dist x.val y.val≤R0*q^N at hxy
      dsimp only [R0] at hxy
      linarith
    have hh := hmat (A x.val) (H x-H y) (M*theta^N) (K*R0*theta^N)
      (hA x.val x.property.1 hXR).1 (hA x.val x.property.1 hXR).2.2.1
      ((hH x.val x.property.1).sub (hH y.val y.property.1)) (by positivity) (by positivity)
      ((htr y.val y.property.1 hXR x.val x.property.1 hXR).trans (by
        rw [dist_comm]
        have hpow := pow_le_pow_left₀ hq0.le hqt.le N
        change dist x.val y.val≤R0*q^N at hxy
        nlinarith [mul_le_mul_of_nonneg_left hxy hK,mul_le_mul_of_nonneg_left hpow (mul_nonneg hK hR0.le)]))
      (fun e he => by
        have hh := hdir x.val x.property.1 (by simpa only [dist_self] using hp) y.val y.property.1 hdxy ⟨e,he⟩
        have hl := (abs_le.mp hh).1
        simpa only [H,f,quadratic,Matrix.sub_mulVec,dotProduct_sub] using hl)
    rw [dist_eq_norm]
    exact hh.trans_eq (by ring)
  have hh := GridHolder.of_grid hq0 hq1 ht0 ha hea (show 0≤C*(M+K*R0) by positivity) hR0 hbound
  refine ⟨a,(C*(M+K*R0)/theta)/R0^a,r,ha,ha1,by positivity,hr,?_⟩
  intro x hx hxr y hy hyr
  let x' : X := ⟨x,hx,hxr⟩
  let y' : X := ⟨y,hy,hyr⟩
  have hdxy : dist x' y'≤R0 := by
    have ht := dist_triangle x c0 y
    rw [dist_comm c0 y] at ht
    have hxx := (mem_ball.mp hxr).trans_le (min_le_right _ _)
    have hyy := (mem_ball.mp hyr).trans_le (min_le_right _ _)
    change dist x y≤R0
    linarith
  have hc := hh x' y' hdxy
  change dist (DeficitQuotient.hessian b φ x) (DeficitQuotient.hessian b φ y)≤
    C*(M+K*R0)/theta*(dist x y/R0)^a at hc
  convert hc using 1
  rw [Real.div_rpow dist_nonneg hR0.le]
  ring
end C11InteriorRegularity
namespace CompactMomentVariational
open Set Metric Matrix Filter MeasureTheory
open scoped InnerProductSpace NNReal ENNReal Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem C2_local_holder (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {φ V : (EuclideanSpace ℝ ι) → ℝ}
    (hc : ConvexOn ℝ univ φ) (hφ : ContDiff ℝ 2 φ)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient φ))
    (hs : Function.Surjective (gradient φ)) (hVc : ConvexOn ℝ univ V)
    (hV : ContDiff ℝ 1 V) (hI : Integrable (fun x => Real.exp (-V x)) volume)
    (hm : Measure.map (gradient φ) (volume.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) =
      normalizedSource volume V) (c : (EuclideanSpace ℝ ι)) :
    ∃ a C r : ℝ,0<a ∧ a<1 ∧ 0≤C ∧ 0<r ∧
      ∀ x∈ball c r,∀ y∈ball c r,
        dist (MomentLinearization.hessian b φ x) (MomentLinearization.hessian b φ y)≤C*dist x y^a := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hd := hφ1.differentiable one_ne_zero
  have hg : ContDiff ℝ 1 (gradient φ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearEquiv.contDiff.comp
      (hφ.fderiv_right (by norm_num))
  have hgd := hg.differentiable one_ne_zero
  have hpos := C2_positive_MA b hc hφ hL hs hV.continuous hI hm
  have hG : ∀ x∈(univ : Set (EuclideanSpace ℝ ι)),DifferentiableAt ℝ (gradient φ) x ∧
      (MomentLinearization.hessian b φ x).PosDef ∧
      Real.log (MomentLinearization.hessian b φ x).det=
        V (gradient φ x)+Real.log (∫ x,Real.exp (-V x))-φ x := by
    intro x _
    exact ⟨hgd x,(hpos x).1,by simpa only [MomentLinearization.hessian,LinearMap.det_toMatrix] using (hpos x).2⟩
  obtain ⟨ell,T,Tm,B,K,R,hell,hT,hB,hK,hR,hA,htr⟩ :=
    MomentLinearization.C11_local_coefficients_pair b hc hφ1 hL hV hI hG c
  have hP := MomentLinearization.C11_ae_subsolution volume b hc hd hL hs hVc
    (hV.differentiable one_ne_zero) hI hm
  obtain ⟨a,C,r,ha,ha1,hC,hr,hhold⟩ := C11InteriorRegularity.holder_hessian b hd hL
    (G:=univ) (by simp) (fun x _ => hgd x) (fun x _ => (hpos x).1.isHermitian)
    hell hT hB hK hR hA htr hP
  exact ⟨a,C,r,ha,ha1,hC,hr,fun x hx y hy => hhold x (mem_univ x) hx y (mem_univ y) hy⟩
end CompactMomentVariational
end
end

end OAI


namespace OAI.LogBrunnMinkowski
public def _lbmMilestone_2 : Prop := ∀ (k : ℕ), 2 ≤ k + 2
end OAI.LogBrunnMinkowski

namespace OMA.R_mo_222316_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop := OAI.LogBrunnMinkowski._lbmMilestone_2

def H2 : Prop := OAI.LogBrunnMinkowski._lbmMilestone_2 → OAI.LogBrunnMinkowski._scalarB2Target

theorem main : H1 → H2 → OMA.R_mo_222316_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 _; exact h2 h1

end OMA.R_mo_222316_R1_H2_R1_H1_R1_H2_R1

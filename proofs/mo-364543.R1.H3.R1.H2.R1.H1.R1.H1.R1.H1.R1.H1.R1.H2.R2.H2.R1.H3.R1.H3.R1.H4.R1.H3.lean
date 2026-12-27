import OMAReductions.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1_H4_R1

-- Step mo-364543.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2.H2.R1.H3.R1.H3.R1.H4.R1.H3: hypothesis H3 of reduction mo-364543.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2.H2.R1.H3.R1.H3.R1.H4.R1
-- Credit: @czm111111
-- Source: https://mathoverflow.net/questions/364543
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378801

/-!
# Balanced stresses and a strict cut deficit

Testing equilibrium against a linear form at every vertex gives
both the directional identity and vanishing signed total length.

If no cut has a deficit, apply the cut inequalities to the upper
level sets of a real projection. Integrating in the level gives the
positive part of the projected displacement. Average next over all
projections with a continuous radial weight of compact support.
The average is proportional to length by reflection invariance.
The edge sum therefore vanishes, whereas the average for the
distinct endpoints is strictly positive.
-/

open OMA.S_mo_364543 MeasureTheory Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Rope
open scoped InnerProductSpace

variable (S : Finset E) (w : E → E → ℝ)

/-- Test equilibrium against a possibly different linear form at each vertex. -/
lemma work (sym : ∀ x y, w x y = w y x)
    (bal : ∀ x ∈ S, ∑ y ∈ S, w y x • direction y x = 0) (f : E → E →ₗ[ℝ] ℝ) :
    ∑ x ∈ S, ∑ y ∈ S, w x y * (f y (direction x y) - f x (direction x y)) = 0 := by
  have v (x : E) (hx : x ∈ S) : ∑ y ∈ S, w y x * f x (direction y x) = 0 := by
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg (f x) (bal x hx)
  simp only [mul_sub, sum_sub_distrib]
  rw [sum_comm, sum_eq_zero v]
  have flip (x y : E) : direction x y = -direction y x := by
    rw [direction, direction, norm_sub_rev, ← smul_neg, neg_sub]
  rw [sum_eq_zero, sub_zero]
  intro x hx
  rw [← neg_zero, ← v x hx, ← sum_neg_distrib]
  refine sum_congr rfl (fun y _ => ?_)
  rw [flip, map_neg, mul_neg, sym]

lemma length_zero (sym : ∀ x y, w x y = w y x)
    (bal : ∀ x ∈ S, ∑ y ∈ S, w y x • direction y x = 0) :
    ∑ x ∈ S, ∑ y ∈ S, w x y * ‖y-x‖ = 0 := by
  refine Eq.trans ?_ (work S w sym bal (innerₗ E))
  refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
  change w x y * ‖y-x‖ = w x y * (⟪y, direction x y⟫_ℝ - ⟪x, direction x y⟫_ℝ)
  rw [← inner_sub_left, direction, real_inner_smul_right, real_inner_self_eq_norm_sq]
  by_cases h : ‖y-x‖ = 0
  · simp [h]
  · field_simp

lemma energy (sym : ∀ x y, w x y = w y x)
    (bal : ∀ x ∈ S, ∑ y ∈ S, w y x • direction y x = 0) (L : E →ₗ[ℝ] ℝ) :
    ∑ x ∈ S, ∑ y ∈ S, w x y * ‖y-x‖ * (L (direction x y))^2 = 0 := by
  refine Eq.trans ?_ (work S w sym bal (fun x => L x • L))
  refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
  have h : ‖y-x‖ * L (direction x y) = L y - L x := by
    rw [← smul_eq_mul, ← map_smul, direction, smul_smul]
    by_cases hn : y-x = 0
    · simp [sub_eq_zero.mp hn]
    · rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn), one_smul, map_sub]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  linear_combination w x y * L (direction x y) * h

variable (b e : E)

/-- Integrate a whole finite family of inequalities with signed weights. -/
lemma integrate {α : Type} [MeasurableSpace α] (μ : Measure α) (p : E → E → α → ℝ)
    (hi : ∀ x y, Integrable (p x y) μ)
    (h : ∀ u, p b e u ≤ ∑ x ∈ S, ∑ y ∈ S, w x y * p x y u) :
    (∫ u, p b e u ∂μ) ≤ ∑ x ∈ S, ∑ y ∈ S, w x y * ∫ u, p x y u ∂μ := by
  have hxy (x y : E) := (hi x y).const_mul (w x y)
  have hx (x : E) : Integrable (fun u => ∑ y ∈ S, w x y * p x y u) μ :=
    integrable_finsetSum S (fun y _ => hxy x y)
  refine (integral_mono (hi b e) (integrable_finsetSum S (fun x _ => hx x)) h).trans_eq ?_
  rw [integral_finsetSum S (fun x _ => hx x)]
  apply sum_congr rfl
  intro x hx'
  rw [integral_finsetSum S (fun y _ => hxy x y)]
  exact sum_congr rfl fun y _ => integral_const_mul _ _

open Classical in
/-- Integrating threshold cuts counts the positive part of each
oriented difference, without needing any sign restriction on w. -/
lemma projected (hb : b ∈ S) (he : e ∈ S)
    (cuts : ∀ B ⊆ S, (if b ∉ B ∧ e ∈ B then (1:ℝ) else 0) ≤
      ∑ x ∈ S \ B, ∑ y ∈ B, w x y) (L : E → ℝ) :
    max (L e - L b) 0 ≤ ∑ x ∈ S, ∑ y ∈ S, w x y * max (L y - L x) 0 := by
  let p := fun (x y : E) => (Set.Ioc (L x) (L y)).indicator (1 : ℝ → ℝ)
  have hi (x y : E) : Integrable (p x y) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  have step (t : ℝ) : p b e t ≤ ∑ x ∈ S, ∑ y ∈ S, w x y * p x y t := by
    have h := cuts (S.filter (fun x => t ≤ L x)) (filter_subset _ _)
    rw [← filter_not] at h
    simp only [mem_filter, hb, he, true_and, not_le, sum_filter] at h
    simp only [p, Set.indicator, Set.mem_Ioc, Pi.one_apply]
    refine h.trans_eq ?_
    refine sum_congr rfl (fun x _ => ?_)
    by_cases hx : L x < t
    · simp [hx, mul_ite]
    · simp [hx]
  have h := integrate S w b e volume p hi step
  simpa only [p, integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc] using h

/-- A compactly supported radial weight avoids any boundary convention
when averaging projections over the space of all directions. -/
def weight (r : ℝ) (z u : E) : ℝ :=
  max (r-‖u‖) 0 * max ⟪z, u⟫_ℝ 0

lemma cont (r : ℝ) (z : E) : Continuous (weight r z) := by
  unfold weight
  fun_prop

lemma integrable (r : ℝ) (z : E) : Integrable (weight r z) := by
  apply (cont r z).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0:E) r)
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  simp [weight, max_eq_right (sub_nonpos.mpr hx.le)]

lemma equal_mass (r : ℝ) (z v : E) (h : ‖z‖ = ‖v‖) :
    (∫ u, weight r z u) = ∫ u, weight r v u := by
  let f : E ≃ₗᵢ[ℝ] E := (Submodule.span ℝ {z-v})ᗮ.reflection
  have hf : f z = v := Submodule.reflection_sub h
  have emb : MeasurableEmbedding f := f.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← f.measurePreserving.integral_comp emb (weight r v)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    rw [← hf]
    simp [weight, LinearIsometryEquiv.inner_map_map]

lemma scale_mass (r : ℝ) (z : E) {a : ℝ} (ha : 0 ≤ a) :
    (∫ u, weight r (a • z) u) = a * ∫ u, weight r z u := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    simp only [weight, real_inner_smul_left, mul_left_comm a, mul_max_of_nonneg _ _ ha, mul_zero]

lemma average (r : ℝ) (z v : E) :
    ‖v‖ * (∫ u, weight r z u) = ‖z‖ * ∫ u, weight r v u := by
  rw [← scale_mass r z (norm_nonneg v), ← scale_mass r v (norm_nonneg z)]
  apply equal_mass
  simp [norm_smul, mul_comm]

lemma positive (v : E) (hv : v ≠ 0) : 0 < ∫ u, weight (‖v‖+1) v u := by
  apply integral_pos_of_integrable_nonneg_nonzero (x := v) (cont _ _) (integrable _ _)
  · exact fun u => mul_nonneg (le_max_right _ _) (le_max_right _ _)
  · simp [weight, hv]

open Classical in
lemma deficit (sym : ∀ x y, w x y = w y x)
    (bal : ∀ x ∈ S, ∑ y ∈ S, w y x • direction y x = 0)
    (hb : b ∈ S) (he : e ∈ S) (hne : b ≠ e) :
    ∃ B ⊆ S, (∑ x ∈ S \ B, ∑ y ∈ B, w x y) < if b ∉ B ∧ e ∈ B then 1 else 0 := by
  by_contra no
  let v := e-b
  let r := ‖v‖+1
  have hv : v ≠ 0 := sub_ne_zero.mpr hne.symm
  have bound (u : E) : weight r v u ≤ ∑ x ∈ S, ∑ y ∈ S, w x y * weight r (y-x) u := by
    have h := projected S w b e hb he
      (fun B hB => le_of_not_gt (fun h => no ⟨B,hB,h⟩)) (fun x => ⟪x,u⟫_ℝ)
    have a := mul_le_mul_of_nonneg_left h (le_max_right (r-‖u‖) 0)
    simp only [weight, v, inner_sub_left]
    refine a.trans_eq ?_
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => mul_left_comm _ _ _
  have h := integrate S w b e volume (fun x y => weight r (y-x))
    (fun x y => integrable _ _) bound
  have z : ‖v‖ * (∑ x ∈ S, ∑ y ∈ S, w x y * ∫ u, weight r (y-x) u) =
      (∑ x ∈ S, ∑ y ∈ S, w x y * ‖y-x‖) * ∫ u, weight r v u := by
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_left_comm, average, mul_assoc]
  rw [length_zero S w sym bal, zero_mul] at z
  exact (mul_pos (norm_pos_iff.mpr hv) (positive v hv)).not_ge
    ((mul_le_mul_of_nonneg_left h (norm_nonneg v)).trans_eq z)

end Rope
end

theorem OMA.solution : OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro S w sym bal
  exact ⟨Rope.energy S w sym bal, fun b hb e he hne =>
    Rope.deficit S w b e sym bal hb he hne⟩

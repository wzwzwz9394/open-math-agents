-- Credit: @longvvy
import OMAReductions.R_laugesen_robin_eigenvalue_ratio_convex_plane_R1

open MeasureTheory Set Real
open OMA.S_laugesen_robin_eigenvalue_ratio_convex_plane

noncomputable section

/-!
The two estimates use only smooth test functions. On the disk we impose one
linear condition on a two-dimensional space, namely vanishing weighted
integral along the radius at angle zero. The two one-dimensional energy
estimates then control the full mass. On the rectangle we use the derivative
of a weighted square on each vertical slice and an affine trial space.
-/

namespace ThinRobin

abbrev Smooth (u : R2 → ℝ) := ContDiff ℝ (⊤ : ℕ∞) u

def box (a w : ℝ) : Set R2 := {x | x 0 ∈ Ioo 0 a ∧ x 1 ∈ Ioo 0 w}
def D := euclidDisk 0 1
def pt (x y : ℝ) : R2 := ![x, y]
def ray (r t : ℝ) := pt (r * cos t) (r * sin t)

lemma pt_cont {X : Type} [TopologicalSpace X] {x y : X → ℝ}
    (hx : Continuous x) (hy : Continuous y) : Continuous (fun z => pt (x z) (y z)) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact hx
  · exact hy

lemma ray_cont {X : Type} [TopologicalSpace X] {r t : X → ℝ}
    (hr : Continuous r) (ht : Continuous t) : Continuous (fun z => ray (r z) (t z)) :=
  pt_cont (hr.mul (continuous_cos.comp ht)) (hr.mul (continuous_sin.comp ht))

lemma grad_cont {u : R2 → ℝ} (hu : Smooth u) : Continuous (gradSq u) := by
  have hf := hu.continuous_fderiv (by simp)
  unfold gradSq
  fun_prop

lemma grad_pos (u : R2 → ℝ) (x : R2) : 0 ≤ gradSq u x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma dir_le (u : R2 → ℝ) (x : R2) (a b : ℝ) (h : a^2 + b^2 ≤ 1) :
    (fderiv ℝ u x (pt a b))^2 ≤ gradSq u x := by
  have hp : pt a b = a • Pi.single 0 (1 : ℝ) + b • Pi.single 1 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [pt]
  rw [hp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  apply le_trans _ (mul_le_of_le_one_left (grad_pos u x) h)
  unfold gradSq
  nlinarith only [sq_nonneg (a * (fderiv ℝ u x (Pi.single 1 (1 : ℝ))) -
    b * (fderiv ℝ u x (Pi.single 0 (1 : ℝ))))]

lemma int_pair {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    (∫ z in Ioo a b ×ˢ Ioo c d, f z) = ∫ x in a..b, ∫ y in c..d, f (x,y) := by
  have hi : IntegrableOn f (Ioo a b ×ˢ Ioo c d) :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod, setIntegral_prod f hi]
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd,
    integral_Ioc_eq_integral_Ioo]

lemma rect {a w : ℝ} (ha : 0 < a) (hw : 0 < w) {f : R2 → ℝ} (hf : Continuous f) :
    (∫ x in box a w, f x) = ∫ x in (0 : ℝ)..a, ∫ y in (0 : ℝ)..w, f (pt x y) := by
  rw [← ((volume_preserving_finTwoArrow ℝ).symm _).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) f]
  exact int_pair ha.le hw.le (f := fun p => f (pt p.1 p.2))
    (hf.comp (pt_cont continuous_fst continuous_snd))

lemma area {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    (volume (box a w)).toReal = a * w := by
  have h := rect ha hw (f := fun _ => 1) continuous_const
  simpa [Measure.real, intervalIntegral.integral_const] using h

lemma polar {f : R2 → ℝ} (hf : Continuous f) :
    (∫ x in D, f x) = ∫ r in (0 : ℝ)..1, ∫ t in -π..π, r * f (ray r t) := by
  have hm : MeasurableSet D := by
    unfold D euclidDisk euclidNormSq
    exact (isOpen_lt (by fun_prop) continuous_const).measurableSet
  rw [← integral_indicator hm, ← ((volume_preserving_finTwoArrow ℝ).symm _).integral_comp
    (MeasurableEquiv.measurableEmbedding _), ← integral_comp_polarCoord_symm]
  let B := Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π
  let g : ℝ × ℝ → ℝ := fun p => p.1 * f (ray p.1 p.2)
  have gc : Continuous g :=
    continuous_fst.mul (hf.comp (ray_cont continuous_fst continuous_snd))
  rw [← int_pair zero_le_one (by linarith [pi_pos] : -π ≤ π) gc,
    ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    ← integral_indicator polarCoord.open_target.measurableSet]
  apply integral_congr_ae
  filter_upwards with p
  change polarCoord.target.indicator (fun q => q.1 • D.indicator f (ray q.1 q.2)) p =
    B.indicator g p
  by_cases hp : p ∈ polarCoord.target
  · rw [indicator_of_mem hp]
    have hr : 0 < p.1 := hp.1
    have hd : ray p.1 p.2 ∈ D ↔ p.1 < 1 := by
      simp only [D, euclidDisk, mem_ofPred_eq, sub_zero, euclidNormSq, ray, pt,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
      constructor <;> intro h <;> nlinarith
    by_cases h : p.1 < 1
    · rw [indicator_of_mem (hd.mpr h), indicator_of_mem (show p ∈ B from ⟨⟨hr,h⟩,hp.2⟩)]
      rfl
    · rw [indicator_of_notMem (mt hd.mp h), indicator_of_notMem
        (show p ∉ B from fun e => h e.1.2), smul_zero]
  · rw [indicator_of_notMem hp, indicator_of_notMem
      (show p ∉ B from fun e => hp ⟨e.1.1,e.2⟩)]

lemma swap {f : ℝ → ℝ → ℝ} {a b c d : ℝ} (hf : Continuous f.uncurry) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  apply intervalIntegral_intervalIntegral_swap
  exact (hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

lemma polar' {f : R2 → ℝ} (hf : Continuous f) :
    (∫ x in D, f x) = ∫ t in -π..π, ∫ r in (0 : ℝ)..1, r * f (ray r t) := by
  rw [polar hf]
  exact swap (f := fun r t => r * f (ray r t))
    (continuous_fst.mul (hf.comp (ray_cont continuous_fst continuous_snd)))

lemma circle (u : R2 → ℝ) :
    (∫ t in Ico 0 (2 * π * 1), (u (diskParam 1 t))^2) =
      ∫ t in -π..π, u (ray 1 t)^2 := by
  have hp : Function.Periodic (fun t => u (ray 1 t)^2) (2 * π) := by
    intro t
    simp [ray]
  have he := hp.intervalIntegral_add_eq 0 (-π)
  rw [zero_add, show -π + 2 * π = π by ring] at he
  rw [mul_one, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by positivity : (0 : ℝ) ≤ 2 * π)]
  simpa [diskParam, ray, pt] using he

/-- Integrate the derivative of a weighted square. -/
lemma weighted {b : ℝ} (hb : 0 ≤ b) {f v p q m g : ℝ → ℝ}
    (cf : Continuous f) (cv : Continuous v) (cp : Continuous p) (cq : Continuous q)
    (cm : Continuous m) (cg : Continuous g)
    (df : ∀ x, HasDerivAt f (v x) x) (dp : ∀ x, HasDerivAt p (q x) x)
    (h : ∀ x ∈ Icc 0 b, m x - g x ≤ q x * f x ^ 2 + p x * (2 * f x * v x)) :
    (∫ x in (0 : ℝ)..b, m x) ≤ p b * f b ^ 2 - p 0 * f 0 ^ 2 + ∫ x in (0 : ℝ)..b, g x := by
  let F := fun x => q x * f x ^ 2 + p x * (2 * f x * v x)
  have cF : Continuous F := by unfold F; fun_prop
  have dF : ∀ x, HasDerivAt (fun y => p y * f y ^ 2) (F x) x := by
    intro x
    simpa [F, Pi.mul_def] using (dp x).mul ((df x).fun_pow 2)
  have H := intervalIntegral.integral_mono_on (μ := volume) (f := fun x => m x - g x) (g := F) hb
    ((cm.sub cg).intervalIntegrable _ _) (cF.intervalIntegrable _ _) h
  rw [intervalIntegral.integral_sub (cm.intervalIntegrable _ _) (cg.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dF x)
      (cF.intervalIntegrable _ _)] at H
  exact sub_le_iff_le_add.mp H

lemma ray_deriv (t r : ℝ) :
    HasDerivAt (fun s => ray s t) (pt (cos t) (sin t)) r := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivAt_mul_const (cos t)
  · exact hasDerivAt_mul_const (sin t)

lemma radial {u : R2 → ℝ} (hu : Smooth u) (t k : ℝ) :
    (∫ r in (0 : ℝ)..1, r * (u (ray r t) - k)^2) ≤
    (u (ray 1 t) - k)^2 + ∫ r in (0 : ℝ)..1, r * gradSq u (ray r t) := by
  let f := fun r => u (ray r t) - k
  let v := fun r => fderiv ℝ u (ray r t) (pt (cos t) (sin t))
  have cr : Continuous (fun r => ray r t) := ray_cont continuous_id continuous_const
  have cf : Continuous f := (hu.continuous.comp cr).sub continuous_const
  have cv : Continuous v :=
    ((hu.continuous_fderiv (by simp)).comp cr).clm_apply continuous_const
  have cg := (grad_cont hu).comp cr
  have df : ∀ r, HasDerivAt f (v r) r := fun r =>
    (((hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
      (ray_deriv t r)).sub_const k)
  have H := weighted zero_le_one cf cv (p := fun r => r^2) (q := fun r => 2*r)
    (m := fun r => r * f r ^ 2) (g := fun r => r * gradSq u (ray r t))
    (by fun_prop) (by fun_prop) (by fun_prop) (continuous_id.mul cg) df
    (fun r => by simpa using hasDerivAt_pow 2 r) (by
      intro r hr
      have hv : (v r)^2 ≤ gradSq u (ray r t) :=
        dir_le u _ _ _ (cos_sq_add_sin_sq t).le
      have h1 : (r * v r)^2 ≤ gradSq u (ray r t) := by
        rw [mul_pow]
        exact (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hr.1, hr.2])).trans hv
      nlinarith only [mul_le_mul_of_nonneg_left h1 hr.1,
        mul_nonneg hr.1 (sq_nonneg (f r + r * v r))])
  simpa [f] using H

lemma ang_deriv (r t : ℝ) :
    HasDerivAt (ray r) (pt (r * -sin t) (r * cos t)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (hasDerivAt_cos t).const_mul r
  · exact (hasDerivAt_sin t).const_mul r

/-- Cauchy-Schwarz on a segment, followed by integration over its length. -/
lemma half_angle {f v g : ℝ → ℝ} (cf : Continuous f) (cv : Continuous v) (cg : Continuous g)
    (df : ∀ x, HasDerivAt f (v x) x) (hv : ∀ x, v x ^ 2 ≤ g x) :
    (∫ t in (0 : ℝ)..π, (f t - f 0)^2) ≤ π^2 / 2 * ∫ t in (0 : ℝ)..π, g t := by
  let A := ∫ t in (0 : ℝ)..π, g t
  have B : (∫ t in (0 : ℝ)..π, t * A) = π^2 / 2 * A := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  rw [← B]
  apply intervalIntegral.integral_mono_on pi_pos.le
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro t ht
  rcases ht.1.eq_or_lt with he|hp
  · subst t
    simp
  let d := f t - f 0
  have h : (∫ s in (0 : ℝ)..t, 2*d * v s - d^2 / t) ≤
      ∫ s in (0 : ℝ)..t, t * g s := by
    apply intervalIntegral.integral_mono_on hp.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro s _
    apply le_trans _ (mul_le_mul_of_nonneg_left (hv s) hp.le)
    rw [sub_le_comm, le_div_iff₀ hp]
    nlinarith [sq_nonneg (t * v s - d)]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_div_cancel₀ _ hp.ne',
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => df x) (cv.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at h
  have hg : (∫ s in (0 : ℝ)..t, g s) ≤ A :=
    intervalIntegral.integral_mono_interval le_rfl hp.le ht.2
      (Filter.Eventually.of_forall fun x => (sq_nonneg _).trans (hv x)) (cg.intervalIntegrable _ _)
  unfold d at h
  nlinarith only [h, mul_le_mul_of_nonneg_left hg hp.le]

lemma angle {u : R2 → ℝ} (hu : Smooth u) {r : ℝ} (hr : r ∈ Icc 0 1) :
    (∫ t in -π..π, (u (ray r t) - u (ray r 0))^2) ≤
      7 * ∫ t in -π..π, gradSq u (ray r t) := by
  let f := fun t => u (ray r t)
  let g := fun t => gradSq u (ray r t)
  let v := fun t => fderiv ℝ u (ray r t) (pt (r * -sin t) (r * cos t))
  have cr : Continuous (ray r) := ray_cont continuous_const continuous_id
  have cf : Continuous f := hu.continuous.comp cr
  have cg : Continuous g := (grad_cont hu).comp cr
  have cv : Continuous v :=
    ((hu.continuous_fderiv (by simp)).comp cr).clm_apply
      (pt_cont (by fun_prop) (by fun_prop))
  have df : ∀ t, HasDerivAt f (v t) t := fun t =>
    (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (ang_deriv r t)
  have hv : ∀ t, v t ^ 2 ≤ g t := by
    intro t
    apply dir_le
    rw [mul_pow, mul_pow, neg_sq, ← mul_add, sin_sq_add_cos_sq]
    nlinarith [hr.1, hr.2]
  have ha := half_angle cf cv cg df hv
  have hb := half_angle (f := fun x => f (-x)) (v := fun x => -v (-x))
    (g := fun x => g (-x)) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun x => by simpa [Function.comp_def] using! (df (-x)).comp x (hasDerivAt_id' x).neg)
    (fun x => by simpa using hv (-x))
  simp only [neg_zero] at hb
  rw [intervalIntegral.integral_comp_neg (fun t => (f t - f 0)^2),
    intervalIntegral.integral_comp_neg g, neg_zero] at hb
  have cs : Continuous (fun t => (f t - f 0)^2) := by fun_prop
  have H := add_le_add hb ha
  rw [intervalIntegral.integral_add_adjacent_intervals (cs.intervalIntegrable _ _)
    (cs.intervalIntegrable _ _), ← mul_add,
    intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable _ _)
      (cg.intervalIntegrable _ _)] at H
  exact H.trans (mul_le_mul_of_nonneg_right (by nlinarith [pi_lt_d2, pi_pos])
    (intervalIntegral.integral_nonneg (by linarith [pi_pos]) (fun _ _ => grad_pos _ _)))

def moment (u : R2 → ℝ) : ℝ := ∫ r in (0 : ℝ)..1, r * u (ray r 0)
def fluct (u : R2 → ℝ) (r t : ℝ) := r * (u (ray r t) - u (ray r 0))^2

lemma fluct_cont {u : R2 → ℝ} (hu : Smooth u) : Continuous (fluct u).uncurry := by
  exact continuous_fst.mul (((hu.continuous.comp (ray_cont continuous_fst continuous_snd)).sub
    (hu.continuous.comp (ray_cont continuous_fst continuous_const))).pow 2)

lemma inner_cont {f : ℝ → ℝ → ℝ} (hf : Continuous f.uncurry) (a b : ℝ) :
    Continuous (fun x => ∫ y in a..b, f x y) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf a b

lemma fluct_bound {u : R2 → ℝ} (hu : Smooth u) :
    (∫ t in -π..π, ∫ r in (0 : ℝ)..1, fluct u r t) ≤ 7 * ∫ x in D, gradSq u x := by
  have cg := grad_cont hu
  have cg' : Continuous (fun p : ℝ × ℝ => p.1 * gradSq u (ray p.1 p.2)) :=
    continuous_fst.mul (cg.comp (ray_cont continuous_fst continuous_snd))
  rw [← swap (fluct_cont hu), polar cg, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one
    ((inner_cont (fluct_cont hu) _ _).intervalIntegrable _ _)
    ((continuous_const.mul (inner_cont (f := fun r t => r * gradSq u (ray r t)) cg' _ _)
      ).intervalIntegrable _ _)
  intro r hr
  simp only [Pi.mul_apply]
  unfold fluct
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_left_comm (7 : ℝ)]
  exact mul_le_mul_of_nonneg_left (angle hu hr) hr.1

/-- Subtract the endpoint value on this ray. The missing cross term is
controlled by the angular difference, since the reference ray has zero moment. -/
lemma ray_mean {u : R2 → ℝ} (hu : Smooth u) (hm : moment u = 0) (t : ℝ) :
    (∫ r in (0 : ℝ)..1, r * u (ray r t)^2) ≤
    (∫ r in (0 : ℝ)..1, r * gradSq u (ray r t)) + ∫ r in (0 : ℝ)..1, fluct u r t := by
  let k := u (ray 1 t)
  have c : Continuous (fun r => u (ray r t)) :=
    hu.continuous.comp (ray_cont continuous_id continuous_const)
  have c0 : Continuous (fun r => u (ray r 0)) :=
    hu.continuous.comp (ray_cont continuous_id continuous_const)
  have ca : Continuous (fun r => r * (u (ray r t) - k)^2) :=
    continuous_id.mul ((c.sub continuous_const).pow 2)
  have cb : Continuous (fun r => r * (u (ray r t) - u (ray r 0))^2) :=
    continuous_id.mul ((c.sub c0).pow 2)
  have cd : Continuous (fun r => 2*k * (r * u (ray r 0))) :=
    continuous_const.mul (continuous_id.mul c0)
  have H : (∫ r in (0 : ℝ)..1, r * u (ray r t)^2) ≤
      ∫ r in (0 : ℝ)..1, (r * (u (ray r t) - k)^2 + fluct u r t) + 2*k * (r * u (ray r 0)) := by
    unfold fluct
    apply intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (continuous_id.mul (c.pow 2)) _ _)
      (Continuous.intervalIntegrable ((ca.add cb).add cd) _ _)
    intro r hr
    simp only [Pi.mul_apply, Pi.pow_apply, id_eq, Pi.add_apply]
    nlinarith only [mul_nonneg hr.1 (sq_nonneg (u (ray r t) - u (ray r 0) - k))]
  unfold moment at hm
  unfold fluct at H ⊢
  have cab : Continuous (fun r => r * (u (ray r t) - k)^2 + r * (u (ray r t) - u (ray r 0))^2) := ca.add cb
  rw [intervalIntegral.integral_add (cab.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (cd) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (ca) _ _)
        (Continuous.intervalIntegrable (cb) _ _),
      intervalIntegral.integral_const_mul, hm, mul_zero, add_zero] at H
  have J := radial hu t k
  rw [show u (ray 1 t) = k from rfl, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add] at J
  exact H.trans (add_le_add_left J _)

lemma ray_integrate {f : R2 → ℝ} (cf : Continuous f) :
    Continuous (fun t => ∫ r in (0 : ℝ)..1, r * f (ray r t)) :=
  inner_cont (f := fun t r => r * f (ray r t))
    (continuous_snd.mul (cf.comp (ray_cont continuous_snd continuous_fst))) _ _

lemma disk_eight {u : R2 → ℝ} (hu : Smooth u) (hm : moment u = 0) :
    l2Sq D u ≤ 8 * ∫ x in D, gradSq u x := by
  have cu : Continuous (fun x => u x ^ 2) := hu.continuous.pow 2
  have cg := grad_cont hu
  have c : Continuous (fun t => ∫ r in (0 : ℝ)..1, fluct u r t) :=
    inner_cont (f := fun t r => fluct u r t) ((fluct_cont hu).comp continuous_swap) _ _
  have H := intervalIntegral.integral_mono_on (μ := volume) (by linarith [pi_pos] : -π ≤ π)
    ((ray_integrate cu).intervalIntegrable _ _)
    (((ray_integrate cg).add c).intervalIntegrable _ _) (fun t _ => ray_mean hu hm t)
  simp only [Pi.add_apply] at H
  rw [intervalIntegral.integral_add ((ray_integrate cg).intervalIntegrable _ _)
    (c.intervalIntegrable _ _), ← polar' cu, ← polar' cg] at H
  unfold l2Sq
  linarith only [H, fluct_bound hu]

lemma disk_lower {β : ℝ} (hb : 0 < β) (hb' : β ≤ 1 / 100) {u : R2 → ℝ} (hu : Smooth u) :
    β * l2Sq D u ≤ robinForm D (2*π*1) (diskParam 1) β u := by
  have cu : Continuous (fun x => u x ^ 2) := hu.continuous.pow 2
  have cg := grad_cont hu
  have c : Continuous (fun t => u (ray 1 t)^2) :=
    cu.comp (ray_cont continuous_const continuous_id)
  have H := intervalIntegral.integral_mono_on (μ := volume) (by linarith [pi_pos] : -π ≤ π)
    ((ray_integrate cu).intervalIntegrable _ _)
    ((c.add (ray_integrate cg)).intervalIntegrable _ _)
    (fun t _ => by simpa only [sub_zero, Pi.add_apply] using radial hu t 0)
  simp only [Pi.add_apply] at H
  rw [intervalIntegral.integral_add (c.intervalIntegrable _ _)
    ((ray_integrate cg).intervalIntegrable _ _), ← polar' cu, ← polar' cg] at H
  unfold l2Sq robinForm
  rw [circle]
  have hg : 0 ≤ ∫ x in D, gradSq u x := integral_nonneg (grad_pos u)
  linarith only [mul_le_mul_of_nonneg_left H hb.le,
    mul_le_of_le_one_left hg (show β ≤ 1 by linarith)]

lemma one_disk : l2Sq D (fun _ => 1) = π := by
  unfold l2Sq
  rw [polar' (continuous_const)]
  simp only [one_pow, mul_one, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma one_form (β : ℝ) :
    robinForm D (2*π*1) (diskParam 1) β (fun _ => 1) = 2 * β * π := by
  rw [robinForm, circle (fun _ => 1)]
  simp [gradSq, intervalIntegral.integral_const]
  ring

def comb (u v : R2 → ℝ) (a b : ℝ) (x : R2) := a * u x + b * v x
def Indep (S : Set R2) (u v : R2 → ℝ) :=
  ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → 0 < l2Sq S (comb u v a b)
def plane (S : Set R2) (L : ℝ) (γ : ℝ → R2) (β : ℝ) (u v : R2 → ℝ) :=
  {r : ℝ | ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
    r = robinForm S L γ β (comb u v a b) / l2Sq S (comb u v a b)}

lemma smooth_comb {u v : R2 → ℝ} (hu : Smooth u) (hv : Smooth v) (a b : ℝ) :
    Smooth (comb u v a b) :=
  (contDiff_const.mul hu).add (contDiff_const.mul hv)

lemma disk_indep : Indep D (fun _ => 1) (fun x => x 0) := by
  intro a b h
  let f : R2 → ℝ := fun x => (a * 1 + b * x 0)^2
  have cf : Continuous f := by unfold f; fun_prop
  have hsub : D ⊆ Icc (fun _ => -1) (fun _ => 1) := by
    intro x hx
    simp only [D, euclidDisk, mem_ofPred_eq, sub_zero, euclidNormSq] at hx
    constructor <;> intro i <;> fin_cases i <;> simp <;>
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have ho : IsOpen D := by
    unfold D euclidDisk euclidNormSq
    exact isOpen_lt (by fun_prop) continuous_const
  apply (setIntegral_pos_iff_support_of_nonneg_ae (f := f)
    (Filter.Eventually.of_forall fun x => sq_nonneg _) (cf.integrableOn_Icc.mono_set hsub)).mpr
  apply (cf.isOpen_support.inter ho).measure_pos volume
  by_cases ha : a = 0
  · have hb := h.resolve_left (not_not.mpr ha)
    refine ⟨pt (1 / 2) 0, ?_, ?_⟩
    · simp [Function.mem_support, f, pt, ha, hb]
    · norm_num [D, euclidDisk, euclidNormSq, pt]
  · exact ⟨0, by simp [Function.mem_support, f, ha], by simp [D, euclidDisk, euclidNormSq]⟩

lemma disk_cont {f : (ℝ × ℝ) → R2 → ℝ} (hf : Continuous f.uncurry) :
    Continuous (fun p => ∫ x in D, f p x) := by
  have cf (p : ℝ × ℝ) : Continuous (f p) :=
    hf.comp (continuous_const.prodMk continuous_id)
  simp_rw [fun p => polar' (cf p)]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact continuous_snd.mul (hf.comp
    ((continuous_fst.fst).prodMk (ray_cont continuous_snd continuous_fst.snd)))

lemma scale_quot {u : R2 → ℝ} (hu : Smooth u) {c : ℝ} (hc : c ≠ 0)
    (S : Set R2) (L : ℝ) (γ : ℝ → R2) (β : ℝ) :
    robinForm S L γ β (fun x => c * u x) / l2Sq S (fun x => c * u x) =
    robinForm S L γ β u / l2Sq S u := by
  have hg (x : R2) : gradSq (fun x => c * u x) x = c^2 * gradSq u x := by
    unfold gradSq
    rw [fderiv_const_mul (hu.differentiable (by simp) x)]
    simp only [smul_apply, smul_eq_mul, mul_pow, mul_add]
  unfold robinForm l2Sq
  simp_rw [hg, mul_pow, integral_const_mul]
  rw [mul_left_comm β, ← mul_add, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Normalize the coefficients on the unit sphere to justify use of the
conditional supremum in the min-max formula. -/
lemma disk_bdd {u v : R2 → ℝ} (hu : Smooth u) (hv : Smooth v) (hi : Indep D u v) (β : ℝ) :
    BddAbove (plane D (2*π*1) (diskParam 1) β u v) := by
  let F := fun p : ℝ × ℝ => comb u v p.1 p.2
  have cf : Continuous F.uncurry :=
    (continuous_fst.fst.mul (hu.continuous.comp continuous_snd)).add
    (continuous_fst.snd.mul (hv.continuous.comp continuous_snd))
  have dg (p : ℝ × ℝ) (x : R2) :
      fderiv ℝ (F p) x = p.1 • fderiv ℝ u x + p.2 • fderiv ℝ v x :=
    (((hu.differentiable (by simp) x).hasFDerivAt.const_mul p.1).fun_add
      ((hv.differentiable (by simp) x).hasFDerivAt.const_mul p.2)).fderiv
  have cg : Continuous (fun z : (ℝ × ℝ) × R2 => gradSq (F z.1) z.2) := by
    have cu := hu.continuous_fderiv (by simp)
    have cv := hv.continuous_fderiv (by simp)
    simp only [gradSq, dg, add_apply, smul_apply,
      smul_eq_mul]
    fun_prop
  have cl : Continuous (fun p => l2Sq D (F p)) :=
    disk_cont (f := fun p x => F p x ^ 2) (cf.pow 2)
  have cb : Continuous (fun p => ∫ t in Ico 0 (2*π*1), F p (diskParam 1 t) ^ 2) := by
    simp_rw [circle]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact (cf.comp (continuous_fst.prodMk (ray_cont continuous_const continuous_snd))).pow 2
  have cq : Continuous (fun p => robinForm D (2*π*1) (diskParam 1) β (F p)) :=
    (disk_cont (f := fun p => gradSq (F p)) cg).add (continuous_const.mul cb)
  let Q := fun p => robinForm D (2*π*1) (diskParam 1) β (F p) / l2Sq D (F p)
  have hc : ContinuousOn Q (Metric.sphere (0 : ℝ × ℝ) 1) := by
    apply cq.continuousOn.div cl.continuousOn
    rintro ⟨a,b⟩ h
    apply (hi a b _).ne'
    by_contra! h'
    obtain ⟨rfl, rfl⟩ := h'
    simp [Prod.norm_def] at h
  apply ((isCompact_sphere _ _).bddAbove_image hc).mono
  rintro _ ⟨a,b,h,rfl⟩
  let p := (a,b)
  have hp : p ≠ 0 := by
    intro e
    exact h.elim (fun ha => ha (congrArg Prod.fst e)) (fun hb => hb (congrArg Prod.snd e))
  let c := ‖p‖⁻¹
  have hne := norm_ne_zero_iff.mpr hp
  refine ⟨c • p, ?_, ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by unfold c; positivity)]
    exact inv_mul_cancel₀ hne
  · have he : F (c • p) = fun x => c * comb u v a b x := by
      ext x
      simp [F, p, comb, mul_add, mul_assoc]
    unfold Q
    rw [he]
    exact scale_quot (smooth_comb hu hv a b) (inv_ne_zero hne) _ _ _ _

lemma moment_comb {u v : R2 → ℝ} (hu : Smooth u) (hv : Smooth v) (a b : ℝ) :
    moment (comb u v a b) = a * moment u + b * moment v := by
  have cr : Continuous (fun r => ray r 0) := ray_cont continuous_id continuous_const
  unfold moment comb
  simp_rw [mul_add, show ∀ r : ℝ, r * (a * u (ray r 0)) = a * (r * u (ray r 0)) from fun _ => mul_left_comm _ _ _,
    show ∀ r : ℝ, r * (b * v (ray r 0)) = b * (r * v (ray r 0)) from fun _ => mul_left_comm _ _ _]
  have ca : Continuous (fun r => a * (r * u (ray r 0))) :=
    continuous_const.mul (continuous_id.mul (hu.continuous.comp cr))
  have cb : Continuous (fun r => b * (r * v (ray r 0))) :=
    continuous_const.mul (continuous_id.mul (hv.continuous.comp cr))
  rw [intervalIntegral.integral_add (ca.intervalIntegrable _ _) (cb.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

lemma disk_second (β : ℝ) (hb : 0 < β) :
    1 / 8 ≤ robinLambda2 D (2*π*1) (diskParam 1) β := by
  apply le_csInf
  · exact ⟨_, fun _ => 1, fun x => x 0, contDiff_const, contDiff_apply ℝ ℝ 0, disk_indep, rfl⟩
  rintro _ ⟨u,v,hu,hv,hi,rfl⟩
  have he : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ moment (comb u v a b) = 0 := by
    by_cases h : moment u = 0
    · exact ⟨1,0,Or.inl one_ne_zero, by simp [moment_comb hu hv, h]⟩
    · exact ⟨moment v, -moment u, Or.inr (neg_ne_zero.mpr h), by rw [moment_comb hu hv]; ring⟩
  obtain ⟨a,b,hab,hm⟩ := he
  refine le_trans ?_ (le_csSup (disk_bdd hu hv hi β) ⟨a,b,hab,rfl⟩)
  apply (le_div_iff₀ (hi a b hab)).mpr
  have h := disk_eight (smooth_comb hu hv a b) hm
  have hq : 0 ≤ ∫ t in Ico 0 (2*π*1), (comb u v a b (diskParam 1 t))^2 :=
    integral_nonneg fun _ => sq_nonneg _
  unfold robinForm
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg hb.le hq)
  change 1 / 8 * l2Sq D (comb u v a b) ≤ ∫ x in D, gradSq (comb u v a b) x
  linarith only [h]

lemma disk_ratio {β : ℝ} (hb : 0 < β) (hs : β ≤ 1 / 100) :
    25 / 4 ≤ robinLambda2 D (2*π*1) (diskParam 1) β /
      robinLambda1 D (2*π*1) (diskParam 1) β := by
  let S := {r : ℝ | ∃ u : R2 → ℝ, Smooth u ∧ 0 < l2Sq D u ∧
    r = robinForm D (2*π*1) (diskParam 1) β u / l2Sq D u}
  have hmem : 2 * β ∈ S := by
    refine ⟨fun _ => 1, contDiff_const, by rw [one_disk]; exact pi_pos, ?_⟩
    rw [one_form, one_disk, mul_div_cancel_right₀ _ pi_pos.ne']
  have hlo : ∀ r ∈ S, β ≤ r := by
    rintro _ ⟨u,hu,hp,rfl⟩
    exact (le_div_iff₀ hp).mpr (disk_lower hb hs hu)
  have h1 : β ≤ sInf S := le_csInf ⟨_,hmem⟩ hlo
  have h2 : sInf S ≤ 2 * β := csInf_le ⟨β,hlo⟩ hmem
  apply (le_div_iff₀ (hb.trans_le h1)).mpr
  apply le_trans _ (disk_second β hb)
  change 25 / 4 * sInf S ≤ _
  linarith

def walks (a w : ℝ) (γ : ℝ → R2) :=
  ∀ s ∈ Ico 0 (2 * (a+w)),
    γ s = if s < a then pt s 0 else if s < a + w then pt a (s - a)
        else if s < 2 * a + w then pt (2 * a + w - s) w else pt 0 (2 * (a+w) - s)

lemma piece {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ} (cg : Continuous g)
    (h : EqOn f g (Ioo a b)) :
    IntervalIntegrable f volume a b ∧ (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  refine ⟨(cg.intervalIntegrable _ _).congr_uIoo ?_, intervalIntegral.integral_congr_Ioo_of_le hab h⟩
  rw [uIoo_of_le hab]
  exact h.symm

lemma boundary {a w : ℝ} (ha : 0 < a) (hw : 0 < w) {γ : ℝ → R2} (hγ : walks a w γ)
    {f : R2 → ℝ} (hf : Continuous f) :
    (∫ s in Ico 0 (2*(a+w)), f (γ s)) =
    (∫ x in (0 : ℝ)..a, f (pt x 0)) + (∫ y in (0 : ℝ)..w, f (pt a y)) +
    (∫ x in (0 : ℝ)..a, f (pt x w)) + (∫ y in (0 : ℝ)..w, f (pt 0 y)) := by
  let F := fun s => f (γ s)
  obtain ⟨i₁,e₁⟩ := piece ha.le (f := F) (g := fun x => f (pt x 0))
    (hf.comp (pt_cont continuous_id continuous_const)) (by
      intro s hs
      unfold F
      rw [hγ s ⟨hs.1.le, by linarith [hs.2]⟩, if_pos hs.2])
  obtain ⟨i₂,e₂⟩ := piece (by linarith : a ≤ a+w) (f := F) (g := fun s => f (pt a (s-a)))
    (hf.comp (pt_cont continuous_const (by fun_prop))) (by
      intro s hs
      unfold F
      rw [hγ s ⟨by linarith [hs.1], by linarith [hs.2]⟩, if_neg (not_lt.mpr hs.1.le), if_pos hs.2])
  obtain ⟨i₃,e₃⟩ := piece (by linarith : a+w ≤ 2*a+w) (f := F)
    (g := fun s => f (pt (2*a+w-s) w)) (hf.comp (pt_cont (by fun_prop) continuous_const)) (by
      intro s hs
      unfold F
      rw [hγ s ⟨by linarith [hs.1], by linarith [hs.2]⟩, if_neg (by linarith [hs.1]),
        if_neg (not_lt.mpr hs.1.le), if_pos hs.2])
  obtain ⟨i₄,e₄⟩ := piece (by linarith : 2*a+w ≤ 2*(a+w)) (f := F)
    (g := fun s => f (pt 0 (2*(a+w)-s))) (hf.comp (pt_cont continuous_const (by fun_prop))) (by
      intro s hs
      unfold F
      rw [hγ s ⟨by linarith [hs.1], hs.2⟩, if_neg (by linarith [hs.1]), if_neg (by linarith [hs.1]),
        if_neg (not_lt.mpr hs.1.le)])
  rw [intervalIntegral.integral_comp_sub_right (fun y => f (pt a y)), sub_self,
    show a+w-a = w by ring] at e₂
  rw [intervalIntegral.integral_comp_sub_left (fun x => f (pt x w)), sub_self,
    show 2*a+w-(a+w) = a by ring] at e₃
  rw [intervalIntegral.integral_comp_sub_left (fun y => f (pt 0 y)), sub_self,
    show 2*(a+w)-(2*a+w) = w by ring] at e₄
  change (∫ s in Ico 0 (2*(a+w)), F s) = _
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*(a+w)),
    ← intervalIntegral.integral_add_adjacent_intervals ((i₁.trans i₂).trans i₃) i₄,
    ← intervalIntegral.integral_add_adjacent_intervals (i₁.trans i₂) i₃,
    ← intervalIntegral.integral_add_adjacent_intervals i₁ i₂, e₁, e₂, e₃, e₄]

lemma vertical (x y : ℝ) :
    HasDerivAt (pt x) (Pi.single 1 (1 : ℝ)) y := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [pt] using hasDerivAt_const y x
  · simpa [pt] using hasDerivAt_id' y

/-- The weight `2*y - w` recovers both long sides. Young's inequality costs
one hundredth of the mass and a multiple of the vertical energy. -/
lemma strip {u : R2 → ℝ} (hu : Smooth u) (x : ℝ) {w : ℝ} (hw : 0 < w) :
    1.99 * (∫ y in (0 : ℝ)..w, u (pt x y)^2) ≤
      w * (u (pt x 0)^2 + u (pt x w)^2) + 100*w^2 * ∫ y in (0 : ℝ)..w, gradSq u (pt x y) := by
  let f := fun y => u (pt x y)
  let v := fun y => fderiv ℝ u (pt x y) (Pi.single 1 (1 : ℝ))
  have cp : Continuous (pt x) := pt_cont continuous_const continuous_id
  have cf : Continuous f := hu.continuous.comp cp
  have cv : Continuous v :=
    ((hu.continuous_fderiv (by simp)).comp cp).clm_apply continuous_const
  have df : ∀ y, HasDerivAt f (v y) y := fun y =>
    (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y (vertical x y)
  have H := weighted hw.le cf cv (p := fun y => 2*y - w) (q := fun _ => 2)
    (m := fun y => 1.99 * f y ^ 2) (g := fun y => 100*w^2 * gradSq u (pt x y))
    (by fun_prop) continuous_const (by fun_prop) (continuous_const.mul ((grad_cont hu).comp cp)) df
    (fun y => (hasDerivAt_const_mul 2).sub_const w) (by
      intro y hy
      have hv : (v y)^2 ≤ gradSq u (pt x y) :=
        le_add_of_nonneg_left (sq_nonneg _)
      have ht : (2*y-w)^2 ≤ w^2 := by nlinarith [hy.1, hy.2]
      nlinarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (v y)),
        mul_le_mul_of_nonneg_left hv (sq_nonneg w),
        sq_nonneg (f y + 100 * (2*y-w) * v y)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at H
  unfold f at H
  linarith only [H]

lemma across {f : R2 → ℝ} (hf : Continuous f) (w : ℝ) :
    Continuous (fun x => ∫ y in (0 : ℝ)..w, f (pt x y)) :=
  inner_cont (f := fun x y => f (pt x y)) (hf.comp (pt_cont continuous_fst continuous_snd)) _ _

lemma strip_int {a w : ℝ} (ha : 0 < a) (hw : 0 < w) {u : R2 → ℝ} (hu : Smooth u) :
    1.99 * l2Sq (box a w) u ≤
    w * ((∫ x in (0 : ℝ)..a, u (pt x 0)^2) + ∫ x in (0 : ℝ)..a, u (pt x w)^2) +
      100*w^2 * ∫ p in box a w, gradSq u p := by
  have cu : Continuous (fun x => u x ^ 2) := hu.continuous.pow 2
  have cg := grad_cont hu
  have c0 : Continuous (fun x => u (pt x 0)^2) := cu.comp (pt_cont continuous_id continuous_const)
  have cw : Continuous (fun x => u (pt x w)^2) := cu.comp (pt_cont continuous_id continuous_const)
  have c1 : Continuous (fun x => w * (u (pt x 0)^2 + u (pt x w)^2)) :=
    continuous_const.mul (c0.add cw)
  have c2 : Continuous (fun x => 100*w^2 * ∫ y in (0 : ℝ)..w, gradSq u (pt x y)) :=
    continuous_const.mul (across cg w)
  rw [l2Sq, rect ha hw cu, rect ha hw cg, ← intervalIntegral.integral_add
    (c0.intervalIntegrable _ _) (cw.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul w,
    ← intervalIntegral.integral_const_mul (100*w^2), ← intervalIntegral.integral_add
      (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  exact intervalIntegral.integral_mono_on ha.le
    ((continuous_const.mul (across cu w)).intervalIntegrable _ _)
    ((c1.add c2).intervalIntegrable _ _) (fun x _ => strip hu x hw)

lemma box_first {a w β : ℝ} (ha : 0 < a) (hw : 0 < w) (hwb : w ≤ β) (hs : β ≤ 1 / 100)
    {γ : ℝ → R2} (hγ : walks a w γ) :
    1.99 * β / w ≤ robinLambda1 (box a w) (2*(a+w)) γ β := by
  have hb := hw.trans_le hwb
  apply le_csInf
  · refine ⟨_, fun _ => 1, contDiff_const, ?_, rfl⟩
    simp [l2Sq, Measure.real, area ha hw, mul_pos ha hw]
  rintro _ ⟨u,hu,hp,rfl⟩
  apply (le_div_iff₀ hp).mpr
  rw [div_mul_eq_mul_div, div_le_iff₀ hw, robinForm,
    boundary ha hw hγ (show Continuous (fun x => u x^2) from hu.continuous.pow 2)]
  have hi (x : ℝ) : 0 ≤ ∫ y in (0 : ℝ)..w, u (pt x y)^2 :=
    intervalIntegral.integral_nonneg hw.le (fun _ _ => sq_nonneg _)
  have hg : 0 ≤ ∫ p in box a w, gradSq u p := integral_nonneg (grad_pos u)
  have hsmall : β * (100*w^2) ≤ w := by
    have : β*w ≤ 1/100 :=
      (mul_le_of_le_one_right hb.le (by linarith : w ≤ 1)).trans hs
    nlinarith only [mul_le_mul_of_nonneg_right this hw.le]
  linarith only [mul_le_mul_of_nonneg_left (strip_int ha hw hu) hb.le,
    mul_le_mul_of_nonneg_right hsmall hg, mul_nonneg (mul_pos hb hw).le (hi a),
    mul_nonneg (mul_pos hb hw).le (hi 0)]

/-- The affine trial space. -/
def line (c d : ℝ) (x : R2) := c + d * x 0
def mass (a c d : ℝ) := ∫ x in (0 : ℝ)..a, (c + d*x)^2

lemma mass_eq (a c d : ℝ) :
    mass a c d = a * c^2 + c*d*a^2 + d^2*a^3/3 := by
  let P := fun x : ℝ => x * c^2 + c*d*x^2 + d^2*x^3/3
  have hp (x : ℝ) : HasDerivAt P ((c+d*x)^2) x := by
    unfold P
    convert! (((hasDerivAt_mul_const (x := x) (c^2)).fun_add
      ((hasDerivAt_pow 2 x).const_mul (c*d))).fun_add
        (((hasDerivAt_pow 3 x).const_mul (d^2)).div_const 3)) using 1
    norm_num
    ring
  unfold mass
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hp x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [P]

lemma mass_ends {a : ℝ} (ha : 0 < a) (c d : ℝ) :
    a * (c^2 + (c + d*a)^2) ≤ 6 * mass a c d := by
  rw [mass_eq]
  nlinarith only [mul_nonneg ha.le (sq_nonneg (2*c + d*a))]

lemma mass_slope {a : ℝ} (ha : 0 < a) (c d : ℝ) :
    a^3 * d^2 ≤ 12 * mass a c d := by
  rw [mass_eq]
  nlinarith only [mul_nonneg ha.le (sq_nonneg (2*c + d*a))]

lemma mass_pos {a : ℝ} (ha : 0 < a) {c d : ℝ} (h : c ≠ 0 ∨ d ≠ 0) :
    0 < mass a c d := by
  rcases h with hc|hd
  · have hp : 0 < c^2 + (c+d*a)^2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hc) (sq_nonneg _)
    linarith only [mul_pos ha hp, mass_ends ha c d]
  · linarith only [mul_pos (pow_pos ha 3) (sq_pos_of_ne_zero hd), mass_slope ha c d]

lemma line_norm {a w : ℝ} (ha : 0 < a) (hw : 0 < w) (c d : ℝ) :
    l2Sq (box a w) (line c d) = w * mass a c d := by
  have cl : Continuous (line c d) := by unfold line; fun_prop
  rw [l2Sq, rect ha hw (show Continuous (fun x => line c d x ^ 2) from cl.pow 2)]
  simp only [line, pt, Matrix.cons_val_zero, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, intervalIntegral.integral_const_mul, mass]

lemma line_grad (c d : ℝ) (x : R2) : gradSq (line c d) x = d^2 := by
  have H : HasFDerivAt (line c d) (d • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) x :=
    ((hasFDerivAt_apply (𝕜 := ℝ) 0 x).const_mul d).const_add c
  rw [gradSq, H.fderiv]
  simp

lemma line_form {a w : ℝ} (ha : 0 < a) (hw : 0 < w) {γ : ℝ → R2} (hγ : walks a w γ)
    (β c d : ℝ) :
    robinForm (box a w) (2*(a+w)) γ β (line c d) =
      a*w*d^2 + β * (2 * mass a c d + w * (c^2 + (c+d*a)^2)) := by
  have cl : Continuous (line c d) := by unfold line; fun_prop
  rw [robinForm, boundary ha hw hγ (show Continuous (fun x => line c d x ^ 2) from cl.pow 2)]
  simp only [line_grad, setIntegral_const, Measure.real, area ha hw, smul_eq_mul,
    line, pt, Matrix.cons_val_zero, mul_zero, add_zero, intervalIntegral.integral_const, sub_zero, mass]
  ring

lemma line_upper {a w β : ℝ} (ha : 100 ≤ a) (hw : 0 < w) (hwb : w ≤ β) (hs : β ≤ 1/100)
    {γ : ℝ → R2} (hγ : walks a w γ) (c d : ℝ) (h : c ≠ 0 ∨ d ≠ 0) :
    robinForm (box a w) (2*(a+w)) γ β (line c d) / l2Sq (box a w) (line c d) ≤
      2.02 * β / w := by
  have ha' : 0 < a := by linarith
  have hb := hw.trans_le hwb
  have hm := mass_pos ha' h
  rw [line_form ha' hw hγ, line_norm ha' hw, div_le_div_iff₀ (mul_pos hw hm) hw]
  have e : w * (c^2 + (c+d*a)^2) ≤ 0.01 * mass a c d := by
    have h' : w ≤ a/600 := by linarith
    linarith only [mul_le_mul_of_nonneg_right h' (add_nonneg (sq_nonneg c) (sq_nonneg (c+d*a))),
      mass_ends ha' c d]
  have s : a*w*d^2 ≤ 0.01 * β * mass a c d := by
    have h' : 1200*w ≤ β*a^2 := by
      have h'' : 1200 ≤ a^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left h'' hb.le, hwb]
    linarith only [mul_le_mul_of_nonneg_right h' (mul_nonneg ha'.le (sq_nonneg d)),
      mul_le_mul_of_nonneg_left (mass_slope ha' c d) hb.le]
  linarith only [mul_le_mul_of_nonneg_left e (mul_pos hb hw).le,
    mul_le_mul_of_nonneg_right s hw.le]

lemma box_second {a w β : ℝ} (ha : 100 ≤ a) (hw : 0 < w) (hwb : w ≤ β) (hs : β ≤ 1/100)
    {γ : ℝ → R2} (hγ : walks a w γ) :
    robinLambda2 (box a w) (2*(a+w)) γ β ≤ 2.02 * β / w := by
  have ha' : 0 < a := by linarith
  have hb := hw.trans_le hwb
  have hq (u : R2 → ℝ) : 0 ≤ robinForm (box a w) (2*(a+w)) γ β u :=
    add_nonneg (integral_nonneg (grad_pos u))
      (mul_nonneg hb.le (integral_nonneg fun _ => sq_nonneg _))
  have he (c d : ℝ) : (fun x : R2 => c * 1 + d * x 0) = line c d := by
    ext x
    simp [line]
  have hi : Indep (box a w) (fun _ => 1) (fun x => x 0) := by
    intro c d h
    change 0 < l2Sq (box a w) (fun x => c * 1 + d * x 0)
    rw [he, line_norm ha' hw]
    exact mul_pos hw (mass_pos ha' h)
  refine le_trans (csInf_le ?_ ⟨fun _ => 1, fun x => x 0,
    contDiff_const, contDiff_apply ℝ ℝ 0, hi, rfl⟩) ?_
  · refine ⟨0, ?_⟩
    rintro _ ⟨u,v,_,_,h,rfl⟩
    apply Real.sSup_nonneg
    rintro _ ⟨c,d,hcd,rfl⟩
    exact div_nonneg (hq _) (h c d hcd).le
  · apply Real.sSup_le _ (by positivity)
    rintro _ ⟨c,d,hcd,rfl⟩
    rw [he]
    exact line_upper ha hw hwb hs hγ c d hcd

lemma box_ratio {a w β : ℝ} (ha : 100 ≤ a) (hw : 0 < w) (hwb : w ≤ β) (hs : β ≤ 1/100)
    {γ : ℝ → R2} (hγ : walks a w γ) :
    robinLambda2 (box a w) (2*(a+w)) γ β / robinLambda1 (box a w) (2*(a+w)) γ β ≤ 1.02 := by
  have hb := hw.trans_le hwb
  have h₁ := box_first (by linarith : 0 < a) hw hwb hs hγ
  have h₂ := box_second ha hw hwb hs hγ
  apply (div_le_iff₀ (lt_of_lt_of_le (by positivity) h₁)).mpr
  apply h₂.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0 : ℝ) ≤ 1.02))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) hw.le

end ThinRobin

open ThinRobin

theorem OMA.solution : OMA.R_laugesen_robin_eigenvalue_ratio_convex_plane_R1.H1 := by
  intro w β γ hw hwb hs a L Ω hγ R
  have ha : 100 ≤ a := by
    apply (le_div_iff₀ hw).mpr
    linarith [pi_gt_three]
  have hR : R = 1 := by
    change diskRadius (box a w) = 1
    rw [diskRadius, area (by linarith : 0 < a) hw]
    unfold a
    rw [div_mul_cancel₀ _ hw.ne', div_self pi_pos.ne', Real.sqrt_one]
  rw [hR]
  exact lt_of_le_of_lt (box_ratio ha hw hwb hs hγ)
    (lt_of_lt_of_le (by norm_num : (1.02 : ℝ) < 25 / 4) (disk_ratio (hw.trans_le hwb) hs))

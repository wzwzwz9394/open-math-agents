import OMAStatements.S_arxiv_1809_10759
import Mathlib

/-!
# Thin convex bodies disprove the uniform two-cap assertion

The bodies are round cones with two long coordinates and d very short
ones. The radial weight in the long plane is (1 - r/d)^d. We use smooth
relative perimeter relaxation, proving existence of an exact minimizer
for the Minkowski definition in the question by a finite translation argument.

The first part is the one-dimensional obstruction. On a long annulus
the cap hypothesis would keep an angular profile strictly between the
pure phases. Three localized slope variations contradict near minimality
there, using a median disk competitor to exclude a fully split profile.
The rest of the proof supplies the geometric estimates used in this argument.

## Reading guide

* `no_collapse` uses the tail primitive Q to balance both changes in angle
  and changes in mass. `incompatible` allows small integrated errors.
* `Body.best` minimizes a smooth relaxation. The volume correction in
  `Best.deletion` gives the density needed to choose a representative.
* `Best.finite_shifts` bounds the volume added by a union of k translates.
  The leading constant is independent of k. Interior averages control the
  error in replacing the gradients by a common direction in each ball.
  A covering argument then gives `Best.attained` for relativePerimeter.
* `cone_best` compares with the median disk. `cone_min` uses periodic
  angular ramps to compare with any prescribed smooth half-mass profile.
* `orbit` averages over a short fiber, and `az` takes half the angular
  integral. `grad_comparison` controls the resulting profile using the
  oscillation around a circle and the error of the fiber average.
* `threshold_bound` projects the cap condition onto the long plane.
  `produce` combines the estimates, taking the short radius sufficiently
  small after all the dimension-dependent constants are fixed.
-/

open OMA.S_arxiv_1809_10759
open Filter MeasureTheory Set Real
open scoped ENNReal Topology
noncomputable section
namespace Jerison

/- Radial weights. We only integrate W d on [0,d]. The primitives H, Q
   are the remaining masses for perimeter and volume respectively. -/
def W (d : ℕ) (r : ℝ) : ℝ := (1 - r / d) ^ d

def H (d : ℕ) (r : ℝ) : ℝ := (d : ℝ) / (d+1) * (1 - r / d) ^ (d+1)

def Q (d : ℕ) (r : ℝ) : ℝ := H d r * (d + (d+1 : ℝ) * r) / (d+2)

variable {d : ℕ} {r : ℝ}

lemma cW (d : ℕ) : Continuous (W d) := by unfold W; fun_prop
lemma cH (d : ℕ) : Continuous (H d) := by unfold H; fun_prop
lemma cQ (d : ℕ) : Continuous (Q d) := by unfold Q H; fun_prop

lemma W_pos (hd : 0 < d) (hr : r < d) : 0 < W d r :=
  pow_pos (sub_pos.mpr ((div_lt_one (by positivity : (0:ℝ) < d)).mpr hr)) _

lemma W_nn (hd : 0 < d) (hr : r ≤ d) : 0 ≤ W d r :=
  pow_nonneg (sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ) < d)).mpr hr)) _

lemma W_le (hr : r ≤ d) : W d r ≤ exp (-r) :=
  Real.one_sub_div_pow_le_exp_neg hr

lemma H_deriv (hd : 0 < d) (r : ℝ) : HasDerivAt (H d) (-W d r) r := by
  have hn : (d : ℝ) ≠ 0 := by positivity
  have e := (((hasDerivAt_id' r).div_const (d:ℝ)).const_sub 1).fun_pow (d+1)
  convert e.const_mul ((d:ℝ)/(d+1)) using 1 <;> try rfl
  simp only [W, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp

lemma Q_deriv (hd : 0 < d) (r : ℝ) : HasDerivAt (Q d) (-(r * W d r)) r := by
  have hn : (d : ℝ) ≠ 0 := by positivity
  have e := ((hasDerivAt_id' r).const_mul (d+1 : ℝ)).const_add (d:ℝ)
  convert ((H_deriv hd r).mul e).div_const (d+2 : ℝ) using 1 <;> try rfl
  unfold H W
  rw [pow_succ]
  field_simp
  ring

lemma W_integral (hd : 0 < d) (a b : ℝ) :
    ∫ r in a..b, W d r = H d a - H d b := by
  rw [← neg_inj, neg_sub]
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=a) (b:=b) (f':=fun x => -W d x) (fun x _ => H_deriv hd x)
    ((cW d).neg.intervalIntegrable _ _)

lemma rW_integral (hd : 0 < d) (a b : ℝ) :
    ∫ r in a..b, r * W d r = Q d a - Q d b := by
  rw [← neg_inj, neg_sub]
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=a) (b:=b) (f':=fun x => -(x * W d x)) (fun x _ => Q_deriv hd x)
    ((continuous_id'.mul (cW d)).neg.intervalIntegrable _ _)

lemma Q_zero (d : ℕ) : Q d 0 = (d:ℝ) / (d+1) * d / (d+2) := by
  simp [Q,H]

lemma Q_end (hd : 0 < d) : Q d d = 0 := by
  simp [Q,H,div_self (by positivity : (d:ℝ) ≠ 0)]

lemma Q_ratio (hd : 0 < d) (r : ℝ) :
    Q d r / Q d 0 = W d r * (1 - r/d) * (1 + r + r/d) := by
  have hn : (d : ℝ) ≠ 0 := by positivity
  rw [Q_zero]
  unfold Q H W
  rw [pow_succ]
  field_simp
  ring

lemma exp17 : 5.42 < exp 1.7 := by
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.7) 7)
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp10 : 1000 < exp 10 := by
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 10) 6)
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma Q_half (hd : 1000 ≤ d) : Q d 1.7 < Q d 0 / 2 := by
  have dd : (1000:ℝ) ≤ d := by exact_mod_cast hd
  have dp : 0 < d := by omega
  have dp' : 0 < (d:ℝ) := by positivity
  have qp : 0 < Q d 0 := by rw [Q_zero]; positivity
  have e : 1.7 / (d:ℝ) ≤ 0.0017 := (div_le_iff₀ dp').mpr (by linarith)
  have he := W_le (d:=d) (r:=1.7) (by linarith)
  rw [Real.exp_neg] at he
  have hl : W d 1.7 < 1/5.42 :=
    he.trans_lt (by rw [← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) exp17)
  have hn := W_nn dp (r:=1.7) (by linarith)
  suffices Q d 1.7 / Q d 0 < 1/2 by linarith [(div_lt_iff₀ qp).mp this]
  rw [Q_ratio dp]
  have h1 : W d 1.7 * (1 - 1.7 / d) ≤ W d 1.7 := by
    apply mul_le_of_le_one_right hn
    exact sub_le_self _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (show 1+1.7+1.7/(d:ℝ) ≤ 2.7017 by linarith)
    (show 0 ≤ W d 1.7 * (1 - 1.7 / d) from mul_nonneg hn (by linarith))]

theorem median_disk (hd : 1000 ≤ d) :
    ∃ R : ℝ, 0 < R ∧ R < d ∧
      (∫ r in (0:ℝ)..R, r * W d r) = (∫ r in (0:ℝ)..d, r * W d r) / 2 ∧
      π * R * W d R < 0.994 := by
  have dd : (1000:ℝ) ≤ d := by exact_mod_cast hd
  have dp : 0 < d := by omega
  have dp' : 0 < (d:ℝ) := by positivity
  have qp : 0 < Q d 0 := by rw [Q_zero]; positivity
  obtain ⟨R,⟨h0,hR⟩,e⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1.7 by norm_num)
    (cQ d).continuousOn (show Q d 0 / 2 ∈ Icc (Q d 1.7) (Q d 0) from
      ⟨(Q_half hd).le, by linarith⟩)
  have rp : 0 < R := lt_of_le_of_ne h0 (fun h => by rw [← h] at e; linarith)
  have rd : R < d := by linarith
  refine ⟨R,rp,rd,?_,?_⟩
  · rw [rW_integral dp, rW_integral dp, Q_end dp, e]; ring
  have rel := Q_ratio dp R
  rw [e, div_right_comm, div_self qp.ne'] at rel
  have t : R / d ≤ 0.0017 := (div_le_iff₀ dp').mpr (by linarith)
  have k : 0.9983 * (1+R) ≤ (1 - R / d) * (1+R+R/d) :=
    mul_le_mul (by linarith) (le_add_of_nonneg_right (by positivity)) (by positivity)
      (by linarith)
  have hp := W_pos dp rd
  have bound : π * R < 2 * 0.994 * (0.9983 * (1+R)) := by
    nlinarith [mul_lt_mul_of_pos_right Real.pi_lt_d2 rp]
  nlinarith only [rel, mul_lt_mul_of_pos_right (bound.trans_le
    (mul_le_mul_of_nonneg_left k (by norm_num))) hp]

theorem split_bound (hd : 1000 ≤ d) :
    0.995 < ∫ r in (0.001:ℝ)..10, W d r := by
  have dd : (1000:ℝ) ≤ d := by exact_mod_cast hd
  have dp : 0 < d := by omega
  have dp' : 0 < (d:ℝ) := by positivity
  rw [W_integral dp]
  have h : (0.999:ℝ) ≤ d / (d+1:ℝ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have t : 0.001 / (d:ℝ) ≤ 0.000001 := (div_le_iff₀ dp').mpr (by linarith)
  have sm : 0.997 < H d 0.001 := by
    have u := one_add_mul_le_pow (show (-2:ℝ) ≤ -(0.001 / (d:ℝ)) by linarith) (d+1)
    rw [← sub_eq_add_neg, Nat.cast_add, Nat.cast_one, add_mul, mul_neg,
      mul_div_cancel₀ _ dp'.ne'] at u
    unfold H
    have k : (0.9989:ℝ) ≤ (1 - 0.001 / d) ^ (d+1) := by linarith
    exact lt_of_lt_of_le (show (0.997:ℝ) < 0.999*0.9989 by norm_num)
      (mul_le_mul h k (by norm_num) (by positivity))
  have big : H d 10 < 0.001 := by
    have he := W_le (d:=d) (r:=10) (by linarith)
    rw [Real.exp_neg] at he
    have hl : W d 10 < 1/1000 :=
      he.trans_lt (by rw [← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) exp10)
    have bp : 0 ≤ 1 - 10 / (d:ℝ) :=
      sub_nonneg.mpr ((div_le_one dp').mpr (by linarith))
    unfold H
    rw [pow_succ]
    apply lt_of_le_of_lt (mul_le_of_le_one_left (mul_nonneg (pow_nonneg bp _) bp)
      ((div_le_one (by positivity)).mpr (by linarith)))
    exact lt_of_le_of_lt (mul_le_of_le_one_right (W_nn dp (by linarith))
      (sub_le_self _ (by positivity))) (by unfold W at hl; linarith)
  linarith

/-- Cost of a slope p in a split angular slice. -/
def arc (r p : ℝ) := Real.sqrt (1 + (r*p)^2)

def density (d : ℕ) (f : ℝ → ℝ) (r : ℝ) :=
  if 0 < f r ∧ f r < π then W d r * arc r (deriv f r) else 0

def J (d : ℕ) (f : ℝ → ℝ) := ∫ r in (0:ℝ)..d, density d f r

structure Profile (d : ℕ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 f
  range : ∀ r, f r ∈ Icc (0:ℝ) π
  mass : (∫ r in (0:ℝ)..d, r * W d r * f r) = π / 2 * (∫ r in (0:ℝ)..d, r * W d r)

structure Near (d : ℕ) (A B e : ℝ) (f : ℝ → ℝ) : Prop extends Profile d f where
  band : ∀ r ∈ Icc A B, f r ∈ Icc 1 (π - 1)
  upper : J d f ≤ 0.994 + e
  minimal : ∀ g, Profile d g → J d f ≤ J d g + e

def Collapsed : Prop :=
  ∃ A : ℝ, 11 ≤ A ∧ ∀ B : ℝ, A < B → ∀ e : ℝ, 0 < e →
    ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧ ∃ f : ℝ → ℝ, Near d A B e f

section
variable {p q a s ε : ℝ}

lemma arc_one (r p : ℝ) : 1 ≤ arc r p :=
  le_sqrt_of_sq_le (by nlinarith [sq_nonneg (r*p)])

lemma arc_lo (r p : ℝ) : r * p ≤ arc r p :=
  le_sqrt_of_sq_le (by linarith)

lemma arc_lo' (r p : ℝ) : -(r * p) ≤ arc r p :=
  le_sqrt_of_sq_le (by nlinarith)

lemma arc_hi (hp : 0 ≤ r * p) : arc r p ≤ 1 + r*p :=
  sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

lemma arc_diff (r p q : ℝ) :
    (arc r p - arc r q) * (arc r p + arc r q) = (p-q) * r * (r*p+r*q) := by
  rw [mul_comm, ← sq_sub_sq]; unfold arc; rw [ sq_sqrt (by positivity), sq_sqrt (by positivity)]
  ring

lemma arc_lower (ha : 0 < a) (hr : a ≤ r) (hs : 0 < s) (hq : s ≤ q) (hp : q ≤ p) :
    (p-q) * (a*(a*s/(1+a*s))) ≤ arc r p - arc r q := by
  have rp := ha.trans_le hr
  have z := mul_le_mul hr hq hs.le rp.le
  have z' := z.trans (mul_le_mul_of_nonneg_left hp rp.le)
  have k : a*s/(1+a*s) * (arc r p + arc r q) ≤ r*p + r*q := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have t := mul_le_mul_of_nonneg_left (add_le_add
      (arc_hi ((mul_pos ha hs).le.trans z')) (arc_hi ((mul_pos ha hs).le.trans z)))
      (mul_pos ha hs).le
    linarith
  apply le_of_mul_le_mul_right _ (show 0 < arc r p + arc r q by
    linarith [arc_one r p, arc_one r q])
  rw [arc_diff, mul_assoc (p-q), mul_assoc (p-q) r]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hp)
  rw [mul_assoc]
  exact mul_le_mul hr k (by unfold arc; positivity) rp.le

lemma arc_upper (hr : 0 ≤ r) (he : 0 ≤ ε) (hp : q ≤ p) (h : r*p ≤ ε) :
    arc r p - arc r q ≤ (p-q) * r * ε := by
  apply le_of_mul_le_mul_right _ (show 0 < arc r p + arc r q by
    linarith [arc_one r p, arc_one r q])
  rw [arc_diff, mul_assoc ((p-q)*r)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sub_nonneg.mpr hp) hr)
  have k := mul_le_mul_of_nonneg_left (add_le_add (arc_one r p) (arc_one r q)) he
  linarith [mul_le_mul_of_nonneg_left hp hr]

lemma arc_return (hr : 0 ≤ r) (hp : q ≤ p) :
    arc r q - arc r p ≤ (p-q) * r := by
  apply le_of_mul_le_mul_right _ (show 0 < arc r q + arc r p by
    linarith [arc_one r p, arc_one r q])
  rw [arc_diff, show q-p = -(p-q) by ring, neg_mul, neg_mul, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith [arc_lo' r q, arc_lo' r p])
    (mul_nonneg (sub_nonneg.mpr hp) hr)
end

variable {f : ℝ → ℝ} {A B e : ℝ}

lemma Profile.int (hf : Profile d f) (a b : ℝ) :
    IntervalIntegrable (density d f) volume a b := by
  have hc := hf.smooth.continuous
  have hd := hf.smooth.continuous_deriv le_rfl
  have hh : Continuous (fun r => W d r * arc r (deriv f r)) := by
    unfold arc
    exact (cW d).mul ((continuous_const.add ((continuous_id'.mul hd).pow 2)).sqrt)
  refine (hh.intervalIntegrable a b).mono_fun ?_ ?_
  · have hm : MeasurableSet {r | 0 < f r ∧ f r < π} :=
      (isOpen_lt continuous_const hc).measurableSet.inter
        (isOpen_lt hc continuous_const).measurableSet
    exact (hh.measurable.ite hm measurable_const).aestronglyMeasurable
  · filter_upwards with r
    simp only [density]
    split <;> simp
    positivity

lemma Near.flip (hf : Near d A B e f) : Near d A B e (fun r => π - f r) := by
  have hc := hf.smooth.continuous
  have he : J d (fun r => π - f r) = J d f := by
    unfold J
    congr 1
    funext r
    have hp := (hf.smooth.differentiable one_ne_zero r).hasDerivAt
    have h : 0 < π - f r ∧ π - f r < π ↔ 0 < f r ∧ f r < π := by
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    simp only [density, h, (hp.const_sub π).deriv, arc, mul_neg, neg_sq]
  refine ⟨⟨contDiff_const.sub hf.smooth,?_,?_⟩,?_,he.le.trans hf.upper,?_⟩
  · intro r
    obtain ⟨u,v⟩ := hf.range r
    exact ⟨by linarith, by linarith⟩
  · simp_rw [mul_sub]
    have hi : Continuous (fun r => r * W d r) := continuous_id'.mul (cW d)
    rw [intervalIntegral.integral_sub (f:=fun r => r * W d r * π) (g:=fun r => r * W d r * f r) ((hi.mul continuous_const).intervalIntegrable _ _)
      ((hi.mul hc).intervalIntegrable _ _), intervalIntegral.integral_mul_const, hf.mass]
    ring
  · intro r hr
    obtain ⟨u,v⟩ := hf.band r hr
    exact ⟨by linarith, by linarith⟩
  · intro g hg
    exact he.le.trans (hf.minimal g hg)

lemma Near.hit (hf : Near d A B e f) (hd : 1000 ≤ d) (he : e < 0.001) :
    ∃ r ∈ Icc (0.001:ℝ) 10, f r = 0 ∨ f r = π := by
  by_contra! h
  have dp : 0 < d := by omega
  have dd : (1000:ℝ) ≤ d := by exact_mod_cast hd
  have k : (∫ r in (0.001:ℝ)..10, W d r) ≤ J d f := by
    apply le_trans _ (intervalIntegral.integral_mono_interval (f:=density d f)
      (c:=0) (a:=0.001) (b:=10) (d:=(d:ℝ)) (by norm_num) (by norm_num)
      (by linarith) ?_ (hf.toProfile.int _ _))
    · apply intervalIntegral.integral_mono_on (by norm_num)
        ((cW d).intervalIntegrable _ _) (hf.toProfile.int _ _)
      intro x hx
      obtain ⟨u,v⟩ := h x hx
      obtain ⟨a,b⟩ := hf.range x
      rw [density, if_pos ⟨lt_of_le_of_ne a u.symm,lt_of_le_of_ne b v⟩]
      exact le_mul_of_one_le_right (W_nn dp (hx.2.trans (by linarith))) (arc_one _ _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      change 0 ≤ density d f x
      unfold density
      split
      · exact mul_nonneg (W_nn dp hx.2) (le_trans zero_le_one (arc_one _ _))
      · exact le_rfl
  linarith [split_bound hd, hf.upper]

lemma barrier_cross (cf : Continuous f) {z : ℝ} (hz : z ≤ A)
    (hA : f A ∈ Icc 1 (π - 1)) (h : f z ≤ 1/4 ∨ π - 1/4 ≤ f z) :
    ∃ y ∈ Icc z A, f y = 1/4 ∨ f y = π - 1/4 := by
  rcases h with h|h
  · obtain ⟨y,hy,ey⟩ := intermediate_value_Icc hz cf.continuousOn
      (show (1/4:ℝ) ∈ Icc (f z) (f A) from ⟨h,by linarith [hA.1]⟩)
    exact ⟨y,hy,Or.inl ey⟩
  · obtain ⟨y,hy,ey⟩ := intermediate_value_Icc' hz cf.continuousOn
      (show π-1/4 ∈ Icc (f A) (f z) from ⟨by linarith [hA.2],h⟩)
    exact ⟨y,hy,Or.inr ey⟩

lemma Near.last (hf : Near d A B e f) (hd : 1000 ≤ d) (he : e < 0.001)
    (ha : 11 ≤ A) (hb : A < B) :
    ∃ g : ℝ → ℝ, Near d A B e g ∧ ∃ x ∈ Icc (0.001:ℝ) A, g x = 1/4 ∧
      ∀ r ∈ Icc x B, g r ∈ Icc (1/4) (π-1/4) := by
  let S := Icc (0.001:ℝ) A ∩ {x | f x = 1/4 ∨ f x = π-1/4}
  have cf := hf.smooth.continuous
  have hs : IsCompact S := isCompact_Icc.inter_right
    ((isClosed_eq cf continuous_const).union (isClosed_eq cf continuous_const))
  have hA := hf.band A ⟨le_rfl,hb.le⟩
  obtain ⟨r,hr,er⟩ := hf.hit hd he
  obtain ⟨z,hz,ez⟩ := barrier_cross cf (show r ≤ A by linarith [hr.2]) hA
    (by rcases er with er|er <;> [left; right] <;> linarith)
  obtain ⟨x,hx,mx⟩ := hs.exists_isGreatest ⟨z,⟨hr.1.trans hz.1,hz.2⟩,ez⟩
  have band : ∀ y ∈ Icc x B, f y ∈ Icc (1/4) (π-1/4) := by
    rintro y ⟨xy,yB⟩
    by_cases ay : A ≤ y
    · obtain ⟨lo,hi⟩ := hf.band y ⟨ay,yB⟩
      exact ⟨by linarith,by linarith⟩
    rcases xy.eq_or_lt with h|h
    · rw [← h]
      rcases hx.2 with hx|hx <;> rw [hx] <;> constructor <;> linarith [pi_gt_three]
    by_contra! hh
    obtain ⟨w,hw,ew⟩ := barrier_cross cf (le_of_not_ge ay) hA (by
      simp only [mem_Icc] at hh
      grind)
    exact h.not_ge (hw.1.trans (mx (show w ∈ S from
      ⟨⟨hx.1.1.trans (h.le.trans hw.1),hw.2⟩,ew⟩)))
  rcases hx.2 with e₀|e₀
  · exact ⟨f,hf,x,hx.1,e₀,band⟩
  · refine ⟨_,hf.flip,x,hx.1,by linarith,?_⟩
    intro y hy
    obtain ⟨lo,hi⟩ := band y hy
    exact ⟨by linarith,by linarith⟩

structure Bump (d : ℕ) (a b : ℝ) (k : ℝ → ℝ) : Prop where
  cont : Continuous k
  nn : ∀ x, 0 ≤ k x
  loc : ∀ x, k x ≠ 0 → x ∈ Ioo a b
  unit : (∫ x in (0:ℝ)..d, k x) = 1

section
variable {a b m : ℝ} {u k : ℝ → ℝ}

lemma extend_interval (ha : 0 ≤ a) (hb : b ≤ d) (ck : Continuous k)
    (loc : ∀ x, k x ≠ 0 → x ∈ Ioo a b) :
    (∫ x in (0:ℝ)..d, k x) = ∫ x in a..b, k x := by
  have h₀ : (∫ x in (0:ℝ)..a, k x) = 0 := by
    convert intervalIntegral.integral_congr (a:=0) (b:=a) (μ:=volume) (f:=k)
      (g:=fun _ => (0:ℝ)) ?_ using 1
    · simp
    · rw [uIcc_of_le ha]
      exact fun x hx => Classical.byContradiction fun h => (loc x h).1.not_ge hx.2
  have h₁ : (∫ x in b..d, k x) = 0 := by
    convert intervalIntegral.integral_congr (a:=b) (b:=(d:ℝ)) (μ:=volume) (f:=k)
      (g:=fun _ => (0:ℝ)) ?_ using 1
    · simp
    · rw [uIcc_of_le hb]
      exact fun x hx => Classical.byContradiction fun h => (loc x h).2.not_ge hx.1
  rw [← intervalIntegral.integral_add_adjacent_intervals (ck.intervalIntegrable 0 a)
    (ck.intervalIntegrable a d), ← intervalIntegral.integral_add_adjacent_intervals
    (ck.intervalIntegrable a b) (ck.intervalIntegrable b d), h₀,h₁,zero_add,add_zero]

lemma bump_of_integral (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ d) (hm : 0 < m)
    (cu : Continuous u) (hu : m < ∫ x in a..b, u x) :
    ∃ k, Bump d a b k ∧ ∀ x, k x ≠ 0 → m * k x ≤ u x := by
  let v (x : ℝ) := max (u x) 0
  let g (n : ℕ) (x : ℝ) := min (v x) (n * max 0 (min (x-a) (b-x)))
  have cv : Continuous v := cu.max continuous_const
  have cg (n) : Continuous (g n) := by unfold g; fun_prop
  have gn (n x) : 0 ≤ g n x :=
    le_min (le_max_right _ _) (mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _))
  have lim : Tendsto (fun n => ∫ x in a..b, g n x) atTop (𝓝 (∫ x in a..b, v x)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence v
      (.of_forall fun n => (cg n).aestronglyMeasurable) _ (cv.intervalIntegrable _ _)
    · rw [uIoc_of_le hab]
      filter_upwards [Ioo_ae_eq_Ioc (a:=a) (b:=b) (μ:=volume)] with x hx
      intro h
      have h' : x ∈ Ioo a b := hx.mpr h
      have t : 0 < max 0 (min (x-a) (b-x)) :=
        lt_max_of_lt_right (lt_min (sub_pos.mpr h'.1) (sub_pos.mpr h'.2))
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const t).eventually
        (eventually_ge_atTop (v x))] with n hn
      exact (min_eq_left hn).symm
    · exact .of_forall fun n => .of_forall fun x _ => by
        rw [Real.norm_of_nonneg (gn n x)]
        exact min_le_left _ _
  have e := hu.trans_le (intervalIntegral.integral_mono_on hab (cu.intervalIntegrable _ _)
    (cv.intervalIntegrable _ _) (fun _ _ => le_max_left _ _))
  obtain ⟨n,hn⟩ := (lim.eventually_const_le e).exists
  let I := ∫ x in a..b, g n x
  have ip : 0 < I := hm.trans_le hn
  have pos (x) (h : g n x / I ≠ 0) : 0 < g n x :=
    lt_of_le_of_ne (gn n x) (fun he => h (by rw [← he,zero_div]))
  have loc (x) (h : g n x / I ≠ 0) : x ∈ Ioo a b := by
    have ht := (lt_min_iff.mp (pos x h)).2
    have hh := pos_of_mul_pos_right ht (Nat.cast_nonneg _)
    have h' := lt_min_iff.mp ((lt_max_iff.mp hh).resolve_left (lt_irrefl _))
    exact ⟨sub_pos.mp h'.1,sub_pos.mp h'.2⟩
  refine ⟨fun x => g n x / I,⟨(cg n).div_const I,fun x => div_nonneg (gn n x) ip.le,loc,?_⟩,?_⟩
  · rw [extend_interval ha hb ((cg n).div_const I) loc, intervalIntegral.integral_div]
    exact div_self ip.ne'
  · intro x hx
    have pp := pos x hx
    have t : g n x ≤ u x := (le_max_iff.mp (show g n x ≤ max (u x) 0 from min_le_left _ _)).resolve_right pp.not_ge
    exact le_trans (mul_le_mul_of_nonneg_right hn (div_nonneg pp.le ip.le))
      (by change I * (g n x / I) ≤ _; rw [mul_div_cancel₀ _ ip.ne']; exact t)
end

section
variable {f : ℝ → ℝ} {a A L B ε s : ℝ}

lemma first_bump (cf : ContDiff ℝ 1 f) (ha : 0 ≤ a) (hab : a ≤ A) (hd : A ≤ d)
    (fa : f a = 1/4) (fA : 1 ≤ f A) (hs : 0 ≤ s) (hsA : s*A ≤ 1/8) :
    ∃ k, Bump d a A k ∧ ∀ x, k x ≠ 0 → 1/4 * k x ≤ deriv f x - s := by
  have dc := cf.continuous_deriv le_rfl
  apply bump_of_integral ha hab hd (by norm_num) (dc.sub continuous_const)
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub (dc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=f) (fun x _ => (cf.differentiable one_ne_zero x).hasDerivAt)
      (dc.intervalIntegrable _ _)]
  nlinarith [mul_nonneg hs ha]

lemma second_bump (cf : ContDiff ℝ 1 f) (ha : 0 < A) (hab : A ≤ L) (hd : L ≤ d)
    (fA : 0 ≤ f A) (fL : f L ≤ π) (hL : 1 + π < ε * log (L/A)) :
    ∃ k, Bump d A L k ∧ ∀ x, k x ≠ 0 → k x ≤ ε/x - deriv f x := by
  have dc := cf.continuous_deriv le_rfl
  have cc : Continuous (fun x => ε / max x A) :=
    continuous_const.div (continuous_id'.max continuous_const)
      (fun x => ne_of_gt (lt_max_of_lt_right ha))
  have hn : 0 ∉ uIcc A L := by rw [uIcc_of_le hab]; exact fun h => ha.not_ge h.1
  have eq : (∫ x in A..L, ε / max x A) = ε * log (L/A) := by
    calc
      _ = ∫ x in A..L, ε * x⁻¹ := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hab]
        exact fun x hx => by dsimp; rw [max_eq_left hx.1,div_eq_mul_inv]
      _ = _ := by rw [intervalIntegral.integral_const_mul, integral_inv hn]
  have m : (1:ℝ) < ∫ x in A..L, ε / max x A - deriv f x := by
    rw [intervalIntegral.integral_sub (cc.intervalIntegrable _ _)
      (dc.intervalIntegrable _ _), eq, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f:=f) (fun x _ => (cf.differentiable one_ne_zero x).hasDerivAt)
        (dc.intervalIntegrable _ _)]
    linarith
  obtain ⟨k,hk,h⟩ := bump_of_integral ha.le hab hd zero_lt_one (cc.sub dc) m
  refine ⟨k,hk,fun x hx => ?_⟩
  simpa only [Pi.sub_apply,one_mul,max_eq_left (hk.loc x hx).1.le] using h x hx

lemma last_bump (hb : 1 ≤ B) (hd : B ≤ d) : ∃ k, Bump d (B-1) B k := by
  obtain ⟨k,hk,_⟩ := bump_of_integral (sub_nonneg.mpr hb) (show B-1 ≤ B by linarith) hd
    (by norm_num : (0:ℝ) < 1/2) (continuous_const (y:=(1:ℝ)))
    (by rw [intervalIntegral.integral_const,smul_eq_mul]; linarith)
  exact ⟨k,hk⟩

end

/-- Integrated change in angle. -/
def shift (k : ℝ → ℝ) (x : ℝ) := ∫ r in (0:ℝ)..x, k r

def moment (d : ℕ) (k : ℝ → ℝ) := ∫ r in (0:ℝ)..d, Q d r * k r

section
variable {a b x : ℝ} {k : ℝ → ℝ}

lemma shift_diff (ck : Continuous k) (x : ℝ) : HasDerivAt (shift k) (k x) x :=
  intervalIntegral.integral_hasDerivAt_right (ck.intervalIntegrable _ _)
    ck.stronglyMeasurable.stronglyMeasurableAtFilter ck.continuousAt

lemma shift_C1 (ck : Continuous k) : ContDiff ℝ 1 (shift k) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (shift_diff ck x).differentiableAt,?_⟩
  rwa [show deriv (shift k) = k from funext (fun x => (shift_diff ck x).deriv)]

lemma shift_mass (hd : 0 < d) (ck : Continuous k) :
    (∫ r in (0:ℝ)..d, r * W d r * shift k r) = moment d k := by
  unfold moment
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (u:=Q d) (v:=shift k)
    (u':=fun r => -(r * W d r)) (v':=k) (fun r _ => Q_deriv hd r)
    (fun r _ => shift_diff ck r)
    ((continuous_id'.mul (cW d)).neg.intervalIntegrable _ _) (ck.intervalIntegrable _ _),
    Q_end hd, show shift k 0 = 0 by simp [shift]]
  simp [neg_mul]

lemma Bump.left (h : Bump d a b k) (ha : 0 ≤ a) (hx : x ≤ a) : shift k x = 0 := by
  unfold shift
  convert intervalIntegral.integral_congr (f:=k) (g:=fun _ => (0:ℝ))
    (a:=0) (b:=x) (μ:=volume) ?_ using 1
  · simp
  · exact fun y hy => Classical.byContradiction fun e =>
      (h.loc y e).1.not_ge (hy.2.trans (max_le ha hx))

lemma Bump.right (h : Bump d a b k) (hb : b ≤ d) (hx : b ≤ x) : shift k x = 1 := by
  have z : (∫ r in (d:ℝ)..x, k r) = 0 := by
    convert intervalIntegral.integral_congr (f:=k) (g:=fun _ => (0:ℝ))
      (a:=(d:ℝ)) (b:=x) (μ:=volume) ?_ using 1
    · simp
    · exact fun y hy => Classical.byContradiction fun e =>
        (h.loc y e).2.not_ge ((le_min hb hx).trans hy.1)
  unfold shift
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.cont.intervalIntegrable 0 d)
    (h.cont.intervalIntegrable d x), h.unit,z,add_zero]

lemma Bump.range (h : Bump d a b k) (ha : 0 ≤ a) (hb : b ≤ d) (x : ℝ) :
    shift k x ∈ Icc (0:ℝ) 1 := by
  rcases le_total x 0 with e|e
  · rw [h.left ha (e.trans ha)]; simp
  rcases le_total (d:ℝ) x with e'|e'
  · rw [h.right hb (hb.trans e')]; simp
  refine ⟨intervalIntegral.integral_nonneg e (fun r _ => h.nn r),?_⟩
  exact (intervalIntegral.integral_mono_interval le_rfl e e'
    (.of_forall h.nn) (h.cont.intervalIntegrable _ _)).trans h.unit.le

lemma Bump.mom_le (h : Bump d a b k) {C : ℝ} (he : ∀ r ∈ Ioo a b, Q d r ≤ C) :
    moment d k ≤ C := by
  have hh := intervalIntegral.integral_mono_on (μ:=volume) (show (0:ℝ) ≤ d by positivity)
    (f:=fun r => Q d r * k r) (g:=fun r => C * k r)
    (((cQ d).mul h.cont).intervalIntegrable _ _) ((continuous_const.mul h.cont).intervalIntegrable _ _)
    (by intro r _; by_cases e : k r = 0
        · simp [e]
        · exact mul_le_mul_of_nonneg_right (he r (h.loc r e)) (h.nn r))
  unfold moment
  rwa [intervalIntegral.integral_const_mul,h.unit,mul_one] at hh

lemma Bump.le_mom (h : Bump d a b k) {C : ℝ} (he : ∀ r ∈ Ioo a b, C ≤ Q d r) :
    C ≤ moment d k := by
  have hh := intervalIntegral.integral_mono_on (μ:=volume) (show (0:ℝ) ≤ d by positivity)
    (f:=fun r => C * k r) (g:=fun r => Q d r * k r)
    ((continuous_const.mul h.cont).intervalIntegrable _ _) (((cQ d).mul h.cont).intervalIntegrable _ _)
    (by intro r _; by_cases e : k r = 0
        · simp [e]
        · exact mul_le_mul_of_nonneg_right (he r (h.loc r e)) (h.nn r))
  unfold moment
  rwa [intervalIntegral.integral_const_mul,h.unit,mul_one] at hh
end

section
variable {q t z₀ z₁ z₂ : ℝ}

/-- Choose lengths for the second and third variations to cancel both moments. -/
lemma balance (hq : 0 < q) (ht : 0 < t) (htq : 16*t ≤ q)
    (h₀ : z₀ ≤ 1) (h₁ : z₁ ≤ z₀) (h₁' : q ≤ z₁) (h₂ : 0 ≤ z₂) (h₂' : z₂ ≤ q/2) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u ≤ 1/8 ∧ u = t+v ∧
      u*z₁ = t*z₀ + v*z₂ ∧ u*z₁ ≤ 2*t ∧ v*q ≤ 2*t := by
  let u := t * (z₀-z₂) / (z₁-z₂)
  have p : 0 < z₁-z₂ := by linarith
  have a : t ≤ u := (le_div_iff₀ p).mpr
    (mul_le_mul_of_nonneg_left (by linarith) ht.le)
  have nn := ht.le.trans a
  have e : u*(z₁-z₂) = t*(z₀-z₂) := div_mul_cancel₀ _ p.ne'
  have k : u*z₁ ≤ 2*t := by
    linarith [mul_le_mul_of_nonneg_left h₀ ht.le,
      mul_nonneg ht.le h₂,mul_le_mul_of_nonneg_left (show 2*z₂ ≤ z₁ by linarith) nn]
  have m := (mul_le_mul_of_nonneg_left h₁' nn).trans k
  refine ⟨u,u-t,nn,sub_nonneg.mpr a,?_,by ring,by linarith,k,?_⟩
  · exact le_of_mul_le_mul_right (by linarith) hq
  · nlinarith

def mix (t u v : ℝ) (k j l : ℝ → ℝ) (r : ℝ) :=
  u * j r - t * k r - v * l r

variable {u v : ℝ} {k j l : ℝ → ℝ}

lemma mix_cont (hk : Continuous k) (hj : Continuous j) (hl : Continuous l) :
    Continuous (mix t u v k j l) := by unfold mix; fun_prop

lemma shift_mix (hk : Continuous k) (hj : Continuous j) (hl : Continuous l) (x : ℝ) :
    shift (mix t u v k j l) x = u * shift j x - t * shift k x - v * shift l x := by
  have hi (w : ℝ) (f : ℝ → ℝ) (h : Continuous f) :
      IntervalIntegrable (fun r => w * f r) volume 0 x :=
    (continuous_const.mul h).intervalIntegrable _ _
  unfold shift mix
  rw [intervalIntegral.integral_sub (f:=fun r => u * j r - t * k r)
      ((hi u j hj).sub (hi t k hk)) (hi v l hl),
    intervalIntegral.integral_sub (hi u j hj) (hi t k hk)]
  simp only [intervalIntegral.integral_const_mul]

lemma moment_mix (hk : Continuous k) (hj : Continuous j) (hl : Continuous l) :
    moment d (mix t u v k j l) = u * moment d j - t * moment d k - v * moment d l := by
  have hi (w : ℝ) (f : ℝ → ℝ) (h : Continuous f) :
      IntervalIntegrable (fun r => w * (Q d r * f r)) volume 0 d :=
    (continuous_const.mul ((cQ d).mul h)).intervalIntegrable _ _
  unfold moment mix
  simp_rw [mul_sub, mul_left_comm (Q d _) u, mul_left_comm (Q d _) t, mul_left_comm (Q d _) v]
  rw [intervalIntegral.integral_sub (f:=fun r => u * (Q d r * j r) - t * (Q d r * k r))
      ((hi u j hj).sub (hi t k hk)) (hi v l hl),
    intervalIntegral.integral_sub (hi u j hj) (hi t k hk)]
  simp only [intervalIntegral.integral_const_mul]
end

/-- Three consecutive intervals, with the last two reserved for restoring volume
    and returning to the original angle. -/
structure Variation (d : ℕ) (f : ℝ → ℝ) (a A L B s ε t u v : ℝ)
    (k j l : ℝ → ℝ) : Prop where
  ha : 0.001 ≤ a
  haA : a ≤ A
  hAL : A ≤ L
  hLB : L ≤ B - 1
  hB : B ≤ d
  safe : ∀ r ∈ Icc a B, f r ∈ Icc (1/4) (π-1/4)
  b₀ : Bump d a A k
  b₁ : Bump d A L j
  b₂ : Bump d (B-1) B l
  cap₀ : ∀ r, k r ≠ 0 → 1/4 * k r ≤ deriv f r - s
  cap₁ : ∀ r, j r ≠ 0 → j r ≤ ε/r - deriv f r
  tp : 0 < t
  up : 0 ≤ u
  vp : 0 ≤ v
  small : u ≤ 1/8
  ends : u = t + v
  vol : u * moment d j = t * moment d k + v * moment d l

namespace Variation
variable {a L s ε t u v : ℝ} {k j l : ℝ → ℝ}
variable (V : Variation d f a A L B s ε t u v k j l)
include V

lemma vanishes {r : ℝ} (hr : r ∉ Icc a B) :
    shift (mix t u v k j l) r = 0 ∧ mix t u v k j l r = 0 := by
  have h := V.ha
  have i := V.haA
  have m := V.hAL
  have n := V.hLB
  have p := V.hB
  constructor
  · rw [shift_mix V.b₀.cont V.b₁.cont V.b₂.cont]
    rcases lt_or_ge r a with h|h
    · rw [V.b₀.left (by linarith) h.le,V.b₁.left (by linarith) (by linarith),
        V.b₂.left (by linarith) (by linarith)]
      ring
    · have b : B < r := lt_of_not_ge (fun e => hr ⟨h,e⟩)
      rw [V.b₀.right (by linarith) (by linarith),V.b₁.right (by linarith) (by linarith),
        V.b₂.right p b.le,V.ends]
      ring
  · have z : ∀ {x y : ℝ} {g : ℝ → ℝ}, Bump d x y g → a ≤ x → y ≤ B → g r = 0 := by
      intro x y g H l₁ l₂
      by_contra he
      exact hr ⟨l₁.trans (H.loc r he).1.le,(H.loc r he).2.le.trans l₂⟩
    simp [mix,z V.b₀ le_rfl (by linarith),z V.b₁ i (by linarith),
      z V.b₂ (by linarith) le_rfl]

lemma safe_new {r : ℝ} (hr : r ∈ Icc a B) :
    0 < f r + shift (mix t u v k j l) r ∧ f r + shift (mix t u v k j l) r < π := by
  have h := V.ha
  have i := V.haA
  have m := V.hAL
  have n := V.hLB
  have p := V.hB
  rw [shift_mix V.b₀.cont V.b₁.cont V.b₂.cont]
  have mulI {w x : ℝ} (hw : 0 ≤ w) (hx : x ∈ Icc (0:ℝ) 1) :
      0 ≤ w*x ∧ w*x ≤ w := ⟨mul_nonneg hw hx.1, mul_le_of_le_one_right hw hx.2⟩
  obtain ⟨p₀,q₀⟩ := mulI V.tp.le (V.b₀.range (by linarith) (by linarith) r)
  obtain ⟨p₁,q₁⟩ := mulI V.up (V.b₁.range (by linarith) (by linarith) r)
  obtain ⟨p₂,q₂⟩ := mulI V.vp (V.b₂.range (by linarith) p r)
  obtain ⟨lo,hi⟩ := V.safe r hr
  constructor <;> linarith [V.small,V.ends]

lemma profile (hd : 0 < d) (hf : Profile d f) :
    Profile d (fun r => f r + shift (mix t u v k j l) r) := by
  have ck : Continuous (mix t u v k j l) := mix_cont V.b₀.cont V.b₁.cont V.b₂.cont
  refine ⟨hf.smooth.add (shift_C1 ck),?_,?_⟩
  · intro r
    by_cases hr : r ∈ Icc a B
    · exact ⟨(V.safe_new hr).1.le,(V.safe_new hr).2.le⟩
    · rw [(V.vanishes hr).1, add_zero]
      exact hf.range r
  · have hi : Continuous (fun r => r * W d r) := continuous_id'.mul (cW d)
    simp_rw [mul_add]
    rw [intervalIntegral.integral_add (f:=fun r => r * W d r * f r)
      (g:=fun r => r * W d r * shift (mix t u v k j l) r)
      ((hi.mul hf.smooth.continuous).intervalIntegrable _ _)
      ((hi.mul (shift_C1 ck).continuous).intervalIntegrable _ _),
      hf.mass, shift_mass hd ck, moment_mix V.b₀.cont V.b₁.cont V.b₂.cont, V.vol]
    ring
end Variation

/-- Conditions on the weights in the early, compensation and return intervals. -/
structure Budget (d : ℕ) (A L B s ε q c : ℝ) : Prop where
  sp : 0 < s
  ep : 0 < ε
  qp : 0 < q
  earn : ∀ r ∈ Icc (0.001:ℝ) A,
    c ≤ W d r * (0.001 * (0.001*s / (1+0.001*s)))
  pay : ∀ r ∈ Icc A L, r * W d r ≤ 2 * Q d r
  back : ∀ r ∈ Icc (B-1) B, r * W d r ≤ ε*q/2

namespace Variation
variable {a L s ε t u v q c : ℝ} {k j l : ℝ → ℝ}
variable (V : Variation d f a A L B s ε t u v k j l)
include V

lemma pointCost (bd : Budget d A L B s ε q c) (hd : 0 < d)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) d) :
    W d r * (arc r (deriv f r + mix t u v k j l r) - arc r (deriv f r)) ≤
      (2*u*ε) * (Q d r * j r) - t*c*k r + (v*(ε*q/2)) * l r := by
  have nn := W_nn hd hr.2
  by_cases h : k r ≠ 0
  · obtain ⟨h₀,h₁⟩ := V.b₀.loc r h
    have e : j r = 0 := Classical.byContradiction fun e =>
      h₁.asymm (V.b₁.loc r e).1
    have e' : l r = 0 := Classical.byContradiction fun e =>
      (h₁.trans_le (V.hAL.trans V.hLB)).asymm (V.b₂.loc r e).1
    have ht : t ≤ 1/4 := by linarith [V.vp,V.ends,V.small]
    have st : s ≤ deriv f r - t*k r := by
      linarith only [V.cap₀ r h,mul_le_mul_of_nonneg_right ht (V.b₀.nn r)]
    have rp := V.ha.trans h₀.le
    have tk := mul_nonneg V.tp.le (V.b₀.nn r)
    have hh := arc_lower (by norm_num : (0:ℝ) < 0.001) rp bd.sp st
      (sub_le_self (deriv f r) tk)
    simp only [mix,e,e',mul_zero,sub_zero,zero_sub,← sub_eq_add_neg,add_zero]
    linarith only [mul_le_mul_of_nonneg_left hh nn,
      mul_le_mul_of_nonneg_left (bd.earn r ⟨rp,h₁.le⟩) tk]
  push Not at h
  by_cases e : j r ≠ 0
  · obtain ⟨h₀,h₁⟩ := V.b₁.loc r e
    have e' : l r = 0 := Classical.byContradiction fun e =>
      (h₁.trans_le V.hLB).asymm (V.b₂.loc r e).1
    have rp : 0 < r := by linarith [V.ha,V.haA]
    have uj := mul_nonneg V.up (V.b₁.nn r)
    have jp : u*j r ≤ j r := mul_le_of_le_one_left (V.b₁.nn r) (by linarith [V.small])
    have st : r * (deriv f r + u*j r) ≤ ε := by
      rw [mul_comm]
      exact (le_div_iff₀ rp).mp (by linarith only [V.cap₁ r e,jp])
    have hh := arc_upper rp.le bd.ep.le (le_add_of_nonneg_right uj) st
    simp only [mix,h,e',mul_zero,sub_zero,add_zero]
    linarith only [mul_le_mul_of_nonneg_left hh nn,
      mul_le_mul_of_nonneg_right (bd.pay r ⟨h₀.le,h₁.le⟩) (mul_nonneg uj bd.ep.le)]
  push Not at e
  by_cases g : l r = 0
  · simp [mix,h,e,g]
  have vl := mul_nonneg V.vp (V.b₂.nn r)
  have hh := arc_return hr.1 (sub_le_self (deriv f r) vl)
  simp only [mix,h,e,mul_zero,sub_zero,zero_sub,← sub_eq_add_neg,zero_add]
  linarith only [mul_le_mul_of_nonneg_left hh nn,
    mul_le_mul_of_nonneg_right (bd.back r (Ioo_subset_Icc_self (V.b₂.loc r g))) vl]

lemma densityCost (bd : Budget d A L B s ε q c) (hd : 0 < d)
    (hf : Profile d f) (r : ℝ) (hr : r ∈ Icc (0:ℝ) d) :
    density d (fun x => f x + shift (mix t u v k j l) x) r - density d f r ≤
      (2*u*ε) * (Q d r * j r) - t*c*k r + (v*(ε*q/2)) * l r := by
  have h := V.pointCost bd hd r hr
  have ck : Continuous (mix t u v k j l) := mix_cont V.b₀.cont V.b₁.cont V.b₂.cont
  have dF := ((hf.smooth.differentiable one_ne_zero r).hasDerivAt.fun_add
    (shift_diff ck r)).deriv
  unfold density
  rw [dF]
  by_cases he : r ∈ Icc a B
  · obtain ⟨lo,hi⟩ := V.safe r he
    rw [if_pos (V.safe_new he),if_pos (show 0 < f r ∧ f r < π from
      ⟨by linarith,by linarith⟩),← mul_sub]
    exact h
  · obtain ⟨e,e'⟩ := V.vanishes he
    simp only [e,e',add_zero,sub_self]
    simpa only [e',add_zero,sub_self,mul_zero] using h
end Variation

namespace Variation
variable {a L s ε t u v q c : ℝ} {k j l : ℝ → ℝ}
variable (V : Variation d f a A L B s ε t u v k j l)
include V

lemma drop (bd : Budget d A L B s ε q c) (hd : 0 < d)
    (hf : Profile d f) (h₁ : u * moment d j ≤ 2*t) (h₂ : v*q ≤ 2*t) :
    ∃ g, Profile d g ∧ J d g - J d f ≤ 5*t*ε - t*c := by
  let g x := f x + shift (mix t u v k j l) x
  have hg : Profile d g := V.profile hd hf
  refine ⟨g,hg,?_⟩
  let m x := (2*u*ε) * (Q d x * j x)
  let n x := t*c*k x
  let p x := (v*(ε*q/2)) * l x
  have cm : Continuous m := continuous_const.mul ((cQ d).mul V.b₁.cont)
  have cn : Continuous n := continuous_const.mul V.b₀.cont
  have cp : Continuous p := continuous_const.mul V.b₂.cont
  have hh := intervalIntegral.integral_mono_on (show (0:ℝ) ≤ d by positivity)
    (f:=fun r => density d g r - density d f r) (g:=fun x => m x - n x + p x)
    ((hg.int 0 d).sub (hf.int 0 d)) (((cm.sub cn).add cp).intervalIntegrable _ _)
    (V.densityCost bd hd hf)
  rw [intervalIntegral.integral_sub (hg.int _ _) (hf.int _ _),
    intervalIntegral.integral_add (f:=fun x => m x - n x) ((cm.sub cn).intervalIntegrable _ _)
      (cp.intervalIntegrable _ _),
    intervalIntegral.integral_sub (cm.intervalIntegrable _ _) (cn.intervalIntegrable _ _)] at hh
  unfold m n p at hh
  simp only [intervalIntegral.integral_const_mul, V.b₀.unit, V.b₂.unit,mul_one] at hh
  apply hh.trans
  unfold moment at h₁
  linarith only [mul_le_mul_of_nonneg_right h₁ bd.ep.le,mul_le_mul_of_nonneg_right h₂ bd.ep.le]
end Variation

section
variable {x y R : ℝ}

lemma W_lower (hd : 0 < d) (hx : 0 ≤ x) (hr : x ≤ R) (h : 2*R ≤ d) :
    exp (-2*R) ≤ W d x := by
  have dp : (0:ℝ) < d := by positivity
  have hy : 0 ≤ x/d := div_nonneg hx dp.le
  have ht : x/d ≤ 1/2 := (div_le_iff₀ dp).mpr (by linarith)
  have h₁ : exp (-(2*(x/d))) ≤ 1 - x/d := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*(x/d)))
      (show 0 ≤ 1-x/d by linarith)]
  have h₂ := pow_le_pow_left₀ (exp_pos _).le h₁ d
  rw [← Real.exp_nat_mul,show (d:ℝ) * -(2*(x/d)) = -2*x by field_simp] at h₂
  exact (Real.exp_le_exp.mpr (by linarith)).trans h₂

lemma Q_fact (d : ℕ) (r : ℝ) :
    Q d r = W d r * (1-r/d) * ((d:ℝ)/(d+1)) * ((d+(d+1:ℝ)*r)/(d+2)) := by
  unfold Q H W
  rw [pow_succ]
  ring

lemma Q_bounds (hd : 1000 ≤ d) (hx : 0 ≤ x) (hr : x ≤ d) :
    0 ≤ Q d x ∧ Q d x ≤ W d x * (1+x) := by
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have wn := W_nn (show 0 < d by omega) hr
  have e : 0 ≤ 1-x/d := sub_nonneg.mpr ((div_le_one dp).mpr hr)
  rw [Q_fact]
  refine ⟨by positivity, mul_le_mul ?_ ?_ (by positivity) wn⟩
  · exact le_trans (mul_le_of_le_one_right (mul_nonneg wn e)
      ((div_le_one (by positivity)).mpr (by linarith)))
      (mul_le_of_le_one_right wn (sub_le_self _ (by positivity)))
  · exact (div_le_iff₀ (by positivity)).mpr (by linarith)

lemma Q_lower (hd : 1000 ≤ d) (hx : 0 ≤ x) (hr : 4*x ≤ d) :
    W d x * (1+x) / 2 ≤ Q d x := by
  have dd : (1000:ℝ) ≤ d := by exact_mod_cast hd
  have dp : 0 < (d:ℝ) := by linarith
  have hp : (0.75:ℝ) ≤ 1-x/d :=
    le_sub_comm.mpr ((div_le_iff₀ dp).mpr (by linarith))
  have hp' : (0.9:ℝ) ≤ d/(d+1:ℝ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hp'' : 0.9*(1+x) ≤ (d+(d+1:ℝ)*x)/(d+2) :=
    (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have wn := W_nn (d:=d) (r:=x) (show 0 < d by omega) (by linarith)
  rw [Q_fact]
  have k := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hp wn)
    hp' (by norm_num) (mul_nonneg wn (by linarith))) hp'' (by positivity)
    (mul_nonneg (mul_nonneg wn (by linarith)) (by positivity))
  linarith [mul_nonneg wn hx]

lemma Q_anti (hd : 0 < d) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ d) :
    Q d y ≤ Q d x := by
  rw [← sub_nonneg, ← rW_integral hd]
  exact intervalIntegral.integral_nonneg hxy
    (fun _ h => mul_nonneg (hx.trans h.1) (W_nn hd (h.2.trans hy)))

lemma Q_small (hd : 1000 ≤ d) (hx : 1 ≤ x) (hr : x ≤ d) :
    Q d x ≤ 4/x ∧ x * W d x ≤ 4/x := by
  have xp : 0 < x := by linarith
  have e : 1+x ≤ 4/x * exp x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ xp]
    have h := Real.sum_le_exp_of_nonneg xp.le 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    nlinarith
  have h : W d x * (1+x) ≤ 4/x := by
    apply le_trans (mul_le_mul_of_nonneg_right (W_le hr) (by positivity))
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_comm]
    exact e
  have wn := W_nn (show 0 < d by omega) hr
  exact ⟨(Q_bounds hd xp.le hr).2.trans h,by linarith⟩
end

/-- All constants other than the fiber dimension are fixed in advance. -/
structure Choices (A L B s ε q c t : ℝ) : Prop where
  large : 11 ≤ A
  sA : s*A ≤ 1/8
  AL : A < L
  LB : L < B - 1
  logL : 1 + π < ε * log (L/A)
  tp : 0 < t
  tq : 16*t ≤ q
  cp : 0 < c
  ep : 10*ε ≤ c
  ok : ∀ d : ℕ, 1000 ≤ d → 4*B ≤ d →
    Budget d A L B s ε q c ∧ q ≤ Q d L ∧ Q d (B-1) ≤ q/2

lemma pick (A : ℝ) (hA : 11 ≤ A) : ∃ L B s ε q c t, Choices A L B s ε q c t := by
  have ap : 0 < A := by linarith
  let s := 1/(8*A)
  have sp : 0 < s := by unfold s; positivity
  let c := exp (-2*A) * (0.001 * (0.001*s / (1+0.001*s)))
  have cp : 0 < c := by unfold c; positivity
  let ε := c/10
  have ep : 0 < ε := by unfold ε; positivity
  let L := exp ((2+π)/ε) * A
  have al : A < L := lt_mul_of_one_lt_left ap (one_lt_exp_iff.mpr (by positivity))
  let q := exp (-2*L) / 2
  have qp : 0 < q := by unfold q; positivity
  let B := L + 2 + 8/q + 8/(ε*q)
  have lb : L < B-1 := by
    unfold B
    linarith [show 0 < 8/q by positivity, show 0 < 8/(ε*q) by positivity]
  have xq : 8/q ≤ B-1 := by
    unfold B
    linarith [show 0 < 8/(ε*q) by positivity]
  have xe : 8/(ε*q) ≤ B-1 := by
    unfold B
    linarith [show 0 < 8/q by positivity]
  refine ⟨L,B,s,ε,q,c,q/16,hA,?_,al,lb,?_,by positivity,by linarith,cp,
    by unfold ε; linarith,?_⟩
  · unfold s
    field_simp
    norm_num
  · unfold L
    rw [mul_div_cancel_right₀ _ ap.ne', log_exp, mul_div_cancel₀ _ ep.ne']
    linarith
  intro d hd db
  have dp : 0 < d := by omega
  refine ⟨⟨sp,ep,qp,?_,?_,?_⟩,?_,?_⟩
  · intro r hr
    exact mul_le_mul_of_nonneg_right
      (W_lower dp (by linarith [hr.1]) hr.2 (by linarith)) (by positivity)
  · intro r hr
    have rp := ap.le.trans hr.1
    linarith only [Q_lower hd rp (by linarith [hr.2]),
      W_nn dp (show r ≤ d by linarith [hr.2])]
  · intro r hr
    refine (Q_small hd (show 1 ≤ r by linarith [hr.1]) (by linarith [hr.2])).2.trans ?_
    have rp : 0 < r := by linarith [hr.1]
    rw [div_le_iff₀ rp]
    linarith only [(div_le_iff₀ (mul_pos ep qp)).mp (xe.trans hr.1)]
  · have lp := ap.trans al
    have e := W_lower dp lp.le le_rfl (show 2*L ≤ d by linarith)
    unfold q
    linarith only [e,Q_lower hd lp.le (by linarith),
      mul_nonneg (W_nn dp (show L ≤ d by linarith)) lp.le]
  · have h : 1 ≤ B - 1 := by linarith
    refine (Q_small hd h (by linarith)).1.trans ?_
    rw [div_le_iff₀ (show 0 < B-1 by linarith)]
    linarith only [(div_le_iff₀ qp).mp xq]

theorem no_collapse : ¬ Collapsed := by
  rintro ⟨A,hA,H⟩
  obtain ⟨L,B,s,ε,q,c,t,P⟩ := pick A hA
  have al := P.AL
  have lb := P.LB
  have tp := P.tp
  have cp := P.cp
  let e := min (t*c/4) 0.0005
  have ep : 0 < e := by unfold e; positivity
  have es : e < 0.001 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt (4*B)
  obtain ⟨d,hd,F,hF⟩ := H B (by linarith) e ep (max 1000 N)
  have dd := (le_max_left 1000 N).trans hd
  have db := hN.le.trans (show (N:ℝ) ≤ d by exact_mod_cast (le_max_right 1000 N).trans hd)
  have dp : 0 < d := by omega
  obtain ⟨budget,hq,hb⟩ := P.ok d dd db
  obtain ⟨f,hf,x,⟨hx,xa⟩,ex,safe⟩ := hF.last dd es hA (by linarith)
  obtain ⟨k,hk,capK⟩ := first_bump hf.smooth (by linarith) xa
    (show A ≤ d by linarith) ex (hf.band A ⟨le_rfl,by linarith⟩).1 budget.sp.le P.sA
  obtain ⟨j,hj,capJ⟩ := second_bump hf.smooth (by linarith) al.le
    (show L ≤ d by linarith) (hf.range _).1 (hf.range _).2 P.logL
  obtain ⟨l,hl⟩ := last_bump (show 1 ≤ B by linarith) (show B ≤ d by linarith)
  have za : moment d k ≤ 1 := hk.mom_le (fun r hr =>
    (Q_anti dp le_rfl (by linarith [hr.1] : 0 ≤ r) (by linarith [hr.2])).trans
      (by simpa [W] using (Q_bounds dd le_rfl (Nat.cast_nonneg d)).2))
  have zb : moment d j ≤ moment d k :=
    (hj.mom_le (C:=Q d A) (fun r hr => Q_anti dp (by linarith) hr.1.le
      (by linarith [hr.2]))).trans
      (hk.le_mom (fun r hr => Q_anti dp (by linarith [hr.1]) hr.2.le (by linarith)))
  have zc : q ≤ moment d j := hj.le_mom (fun r hr =>
    hq.trans (Q_anti dp (by linarith [hr.1]) hr.2.le (by linarith)))
  have ze : 0 ≤ moment d l :=
    hl.le_mom (fun r hr => (Q_bounds dd (by linarith [hr.1]) (by linarith [hr.2])).1)
  have zf : moment d l ≤ q/2 := hl.mom_le (fun r hr =>
    (Q_anti dp (by linarith) hr.1.le (by linarith [hr.2])).trans hb)
  obtain ⟨u,v,up,vp,us,eu,ez,hu,hv⟩ := balance budget.qp tp P.tq za zb zc ze zf
  have V : Variation d f x A L B s ε t u v k j l :=
    ⟨hx,xa,al.le,lb.le,by linarith,safe,hk,hj,hl,capK,capJ,tp,up,vp,us,eu,ez⟩
  obtain ⟨g,hg,hdrop⟩ := V.drop budget dp hf.toProfile hu hv
  have ec : e ≤ t*c/4 := min_le_left _ _
  linarith only [hf.minimal g hg, hdrop, ec, mul_pos tp cp,
    mul_le_mul_of_nonneg_left P.ep tp.le]

/- C¹ truncations used to turn circular averages into angle profiles. -/
def ramp (h x : ℝ) := max 0 (min (x/h) 1)
def soft (h : ℝ) := shift (ramp h)

section
variable {h x y : ℝ}

lemma ramp_cont (h : ℝ) : Continuous (ramp h) := by unfold ramp; fun_prop
lemma ramp_nn (h x : ℝ) : 0 ≤ ramp h x := le_max_left _ _
lemma ramp_le (h x : ℝ) : ramp h x ≤ 1 := max_le zero_le_one (min_le_right _ _)
lemma ramp_mono (hh : 0 < h) : Monotone (ramp h) :=
  fun _ _ hxy => max_le_max le_rfl (min_le_min (div_le_div_of_nonneg_right hxy hh.le) le_rfl)
lemma ramp_zero (hh : 0 < h) (hx : x ≤ 0) : ramp h x = 0 :=
  max_eq_left ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg hx hh.le))
lemma ramp_one (hh : 0 < h) (hx : h ≤ x) : ramp h x = 1 := by
  rw [ramp,min_eq_right ((one_le_div hh).mpr hx),max_eq_right zero_le_one]

lemma soft_C1 (h : ℝ) : ContDiff ℝ 1 (soft h) := shift_C1 (ramp_cont h)
lemma soft_diff (h x : ℝ) : HasDerivAt (soft h) (ramp h x) x := shift_diff (ramp_cont h) x
lemma soft_mono (h : ℝ) : Monotone (soft h) :=
  monotone_of_deriv_nonneg ((soft_C1 h).differentiable one_ne_zero)
    (fun x => by rw [(soft_diff h x).deriv]; exact ramp_nn _ _)

lemma soft_zero (hh : 0 < h) (hx : x ≤ 0) : soft h x = 0 := by
  unfold soft shift
  convert intervalIntegral.integral_congr (f:=ramp h) (g:=fun _ => (0:ℝ))
    (a:=0) (b:=x) (μ:=volume) ?_ using 1
  · simp
  · rw [uIcc_of_ge hx]
    exact fun y hy => ramp_zero hh hy.2

lemma soft_nonneg (hh : 0 < h) (x : ℝ) : 0 ≤ soft h x := by
  rcases le_total x 0 with e|e
  · exact (soft_zero hh e).ge
  exact (soft_zero hh le_rfl).ge.trans (soft_mono h e)

lemma soft_sub (hh : 0 < h) (hx : h ≤ x) (hy : h ≤ y) :
    soft h y - soft h x = y-x := by
  unfold soft shift
  rw [intervalIntegral.integral_interval_sub_left (ramp_cont h |>.intervalIntegrable 0 y)
    (ramp_cont h |>.intervalIntegrable 0 x)]
  convert intervalIntegral.integral_congr (f:=ramp h) (g:=fun _ => (1:ℝ))
    (a:=x) (b:=y) (μ:=volume) ?_ using 1
  · simp
  · exact fun z hz => ramp_one hh ((le_min hx hy).trans hz.1)

lemma soft_bounds (hh : 0 < h) (hx : 0 ≤ x) : x - h ≤ soft h x ∧ soft h x ≤ x := by
  constructor
  · rcases le_total x h with h'|h'
    · exact (sub_nonpos.mpr h').trans (soft_nonneg hh x)
    linarith [soft_sub hh le_rfl h',soft_nonneg hh h]
  · have e := intervalIntegral.integral_mono_on (μ:=volume) hx
      ((ramp_cont h).intervalIntegrable _ _)
      ((continuous_const (y:=(1:ℝ))).intervalIntegrable _ _) (fun x _ => ramp_le h x)
    simpa [soft,shift] using e
end

def step (h a b x : ℝ) := soft h (x-a) - soft h (x-b)

section
variable {a b h x : ℝ}

lemma step_diff (h a b x : ℝ) :
    HasDerivAt (step h a b) (ramp h (x-a) - ramp h (x-b)) x := by
  unfold step
  simpa only [Function.comp_def,mul_one] using
    ((soft_diff h (x-a)).comp x ((hasDerivAt_id' x).sub_const a)).fun_sub
      ((soft_diff h (x-b)).comp x ((hasDerivAt_id' x).sub_const b))

lemma step_C1 (h a b : ℝ) : ContDiff ℝ 1 (step h a b) := by
  exact ((soft_C1 h).comp (contDiff_id.sub contDiff_const)).sub
    ((soft_C1 h).comp (contDiff_id.sub contDiff_const))

lemma step_der (hh : 0 < h) (hab : a ≤ b) (x : ℝ) :
    deriv (step h a b) x ∈ Icc (0:ℝ) 1 := by
  rw [(step_diff _ _ _ _).deriv]
  exact ⟨sub_nonneg.mpr (ramp_mono hh (by linarith)),
    (sub_le_self _ (ramp_nn _ _)).trans (ramp_le _ _)⟩

lemma step_zero (hh : 0 < h) (hab : a ≤ b) (hx : x ≤ a) : step h a b x = 0 := by
  rw [step,soft_zero hh (sub_nonpos.mpr hx),soft_zero hh (sub_nonpos.mpr (hx.trans hab)),
    sub_zero]

lemma step_one (hh : 0 < h) (hab : a ≤ b) (hx : b+h ≤ x) : step h a b x = b-a := by
  unfold step
  rw [soft_sub hh (by linarith) (by linarith)]
  ring

lemma step_range (hh : 0 < h) (hab : a ≤ b) (x : ℝ) :
    step h a b x ∈ Icc (0:ℝ) (b-a) := by
  have e := monotone_of_deriv_nonneg ((step_C1 h a b).differentiable one_ne_zero)
    (fun r => (step_der hh hab r).1)
  refine ⟨sub_nonneg.mpr (soft_mono _ (by linarith : x-b ≤ x-a)),?_⟩
  rcases le_total x (b+h) with h₁|h₁
  · exact (e h₁).trans (step_one hh hab le_rfl).le
  exact (step_one hh hab h₁).le
end

structure Clip (h : ℝ) (C : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 C
  range : ∀ x, C x ∈ Icc (0:ℝ) π
  slope : ∀ x, deriv C x ∈ Icc (0:ℝ) (1+2*h)
  approx : ∀ x ∈ Icc (0:ℝ) π, |C x - x| ≤ 4*h
  away : ∀ x, C x ∈ Ioo (0:ℝ) π → x ∈ Ioo h (π-h)

lemma clip_exists {h : ℝ} (hh : 0 < h) (hs : h ≤ 0.01) : ∃ C, Clip h C := by
  let b := π - 2*h
  have hb : h < b := by unfold b; linarith [pi_gt_three]
  have bp := sub_pos.mpr hb
  let u := π/(b-h)
  have hp : 0 < u := by unfold u; positivity
  have U : u*(b-h) = π := div_mul_cancel₀ _ bp.ne'
  have lo : 1 ≤ u := (one_le_div bp).mpr (by unfold b; linarith)
  have hi : u ≤ 1+2*h := by
    apply (div_le_iff₀ bp).mpr
    unfold b
    nlinarith [pi_gt_three]
  let S := step h h b
  have cs : ContDiff ℝ 1 S := step_C1 _ _ _
  refine ⟨fun x => u * S x,⟨contDiff_const.mul cs,?_,?_,?_,?_⟩⟩
  · intro x
    have hr : S x ∈ Icc (0:ℝ) (b-h) := step_range hh hb.le x
    exact ⟨mul_nonneg hp.le hr.1,(mul_le_mul_of_nonneg_left hr.2 hp.le).trans U.le⟩
  · intro x
    have hr : deriv S x ∈ Icc (0:ℝ) 1 := step_der hh hb.le x
    rw [((cs.differentiable one_ne_zero x).hasDerivAt.const_mul u).deriv]
    exact ⟨mul_nonneg hp.le hr.1,(mul_le_of_le_one_right hp.le hr.2).trans hi⟩
  · intro x hx
    have hr : S x ∈ Icc (0:ℝ) (b-h) := step_range hh hb.le x
    have eu : u*S x ≤ S x + 3*h := by
      have e := mul_le_mul_of_nonneg_left hr.2 (sub_nonneg.mpr lo)
      have eq : b = π - 2*h := rfl
      linarith
    have el : S x ≤ u*S x := le_mul_of_one_le_left hr.1 lo
    have ex : S x ≤ x := by
      rcases le_total x h with h'|h'
      · exact (step_zero hh hb.le h').le.trans hx.1
      · exact (sub_le_self _ (soft_nonneg hh (x-b))).trans
          ((soft_bounds hh (sub_nonneg.mpr h')).2.trans (sub_le_self x hh.le))
    have ez : x - 4*h ≤ S x := by
      rcases le_total x b with h'|h'
      · unfold S step
        rw [soft_zero hh (sub_nonpos.mpr h'),sub_zero]
        rcases le_total x h with e|e
        · exact le_trans (by linarith) (soft_nonneg hh _)
        · exact le_trans (by linarith) (soft_bounds hh (sub_nonneg.mpr e)).1
      · have mono := monotone_of_deriv_nonneg (cs.differentiable one_ne_zero)
          (fun r => (step_der hh hb.le r).1)
        have low := (soft_bounds hh bp.le).1
        have hi' := mono h'
        change soft h (b-h) - soft h (b-b) ≤ S x at hi'
        rw [soft_zero hh (show b-b ≤ 0 by linarith)] at hi'
        have eq : b = π - 2*h := rfl
        linarith [hx.2]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro x hx
    constructor
    · by_contra! e
      have eq : S x = 0 := step_zero hh hb.le e
      exact hx.1.not_ge (by rw [eq,mul_zero])
    · by_contra! e
      have eq : S x = b-h := step_one hh hb.le (by unfold b; linarith)
      exact hx.2.not_ge (by rw [eq,U])

def sat (x : ℝ) := x + soft 0.1 (1.2-x) - soft 0.1 (x-(π-1.2))

lemma sat_C1 : ContDiff ℝ 1 sat :=
  (contDiff_id.add ((soft_C1 _).comp (contDiff_const.sub contDiff_id))).sub
    ((soft_C1 _).comp (contDiff_id.sub contDiff_const))

lemma sat_id {x : ℝ} (lo : 1.2 ≤ x) (hi : x ≤ π-1.2) : sat x = x := by
  rw [sat,soft_zero (by norm_num) (sub_nonpos.mpr lo),soft_zero (by norm_num)
    (sub_nonpos.mpr hi),add_zero,sub_zero]

lemma sat_range (x : ℝ) : sat x ∈ Icc (1.1:ℝ) (π-1.1) := by
  have hp : (0:ℝ) < 0.1 := by norm_num
  rcases le_total x 1.2 with a|a
  · rw [sat,soft_zero hp (show x-(π-1.2) ≤ 0 by linarith [pi_gt_three])]
    obtain ⟨u,v⟩ := soft_bounds hp (sub_nonneg.mpr a)
    constructor <;> linarith [pi_gt_three]
  rcases le_total x (π-1.2) with b|b
  · rw [sat_id a b]; constructor <;> linarith
  rw [sat,soft_zero hp (sub_nonpos.mpr a)]
  obtain ⟨u,v⟩ := soft_bounds hp (sub_nonneg.mpr b)
  constructor <;> linarith [pi_gt_three]

lemma sat_slope (x : ℝ) : deriv sat x ∈ Icc (0:ℝ) 1 := by
  have hp : (0:ℝ) < 0.1 := by norm_num
  have hh : HasDerivAt sat (1 - ramp 0.1 (1.2-x) - ramp 0.1 (x-(π-1.2))) x := by
    unfold sat
    simpa only [Function.comp_def,mul_neg,mul_one,sub_eq_add_neg] using
      ((hasDerivAt_id' x).fun_add
        ((soft_diff 0.1 (1.2-x)).comp x ((hasDerivAt_id' x).const_sub 1.2))).fun_sub
        ((soft_diff 0.1 (x-(π-1.2))).comp x ((hasDerivAt_id' x).sub_const (π-1.2)))
  rw [hh.deriv]
  rcases le_total 1.2 x with h|h
  · rw [ramp_zero hp (sub_nonpos.mpr h)]
    constructor <;> linarith [ramp_nn 0.1 (x-(π-1.2)),ramp_le 0.1 (x-(π-1.2))]
  · rw [ramp_zero hp (show x-(π-1.2) ≤ 0 by linarith [pi_gt_three])]
    constructor <;> linarith [ramp_nn 0.1 (1.2-x),ramp_le 0.1 (1.2-x)]

def mask (a b x : ℝ) := step 1 (a-2) (a-1) x - step 1 b (b+1) x
lemma mask_C1 (a b : ℝ) : ContDiff ℝ 1 (mask a b) :=
  (step_C1 _ _ _).sub (step_C1 _ _ _)

section
variable {a b x : ℝ}

lemma mask_one (h : x ∈ Icc a b) : mask a b x = 1 := by
  rw [mask, step_one zero_lt_one (by linarith) (by linarith [h.1]),
    step_zero zero_lt_one (by linarith) h.2]
  ring

lemma mask_zero (hab : a ≤ b) (h : x ∉ Ioo (a-2) (b+2)) : mask a b x = 0 := by
  simp only [mem_Ioo, not_and_or, not_lt] at h
  rcases h with h|h
  · rw [mask,step_zero zero_lt_one (by linarith) h,
      step_zero zero_lt_one (by linarith) (by linarith),sub_zero]
  · rw [mask,step_one zero_lt_one (by linarith) (by linarith),
      step_one zero_lt_one (by linarith) (by linarith)]
    ring

lemma mask_range (hab : a ≤ b) (x : ℝ) : mask a b x ∈ Icc (0:ℝ) 1 := by
  unfold mask
  obtain ⟨u,v⟩ := step_range zero_lt_one (show a-2 ≤ a-1 by linarith) x
  obtain ⟨p,q⟩ := step_range zero_lt_one (show b ≤ b+1 by linarith) x
  rcases le_total x b with h|h
  · rw [step_zero zero_lt_one (show b ≤ b+1 by linarith) h]; constructor <;> linarith
  · rw [step_one zero_lt_one (show a-2 ≤ a-1 by linarith) (by linarith)]
    constructor <;> linarith

lemma mask_der (a b x : ℝ) : |deriv (mask a b) x| ≤ 1 := by
  obtain ⟨u,v⟩ := step_der zero_lt_one (show a-2 ≤ a-1 by linarith) x
  obtain ⟨p,q⟩ := step_der zero_lt_one (show b ≤ b+1 by linarith) x
  have e := (((step_C1 1 (a-2) (a-1)).differentiable one_ne_zero x).hasDerivAt.fun_sub
    ((step_C1 1 b (b+1)).differentiable one_ne_zero x).hasDerivAt).deriv
  unfold mask
  rw [e,abs_le]; constructor <;> linarith
end

/-- Estimates needed from a smoothed bisection, before correcting its angle
    profile. The two errors are charged separately for angular oscillation
    and imperfect containment of caps. -/
structure Raw (d : ℕ) (A B h P : ℝ) (F M D E : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 F
  range : ∀ r, F r ∈ Icc (0:ℝ) π
  mass : |(∫ r in (0:ℝ)..d, r * W d r * F r) -
    π / 2 * (∫ r in (0:ℝ)..d, r * W d r)| ≤ h
  min : ∀ g, Profile d g → P ≤ J d g
  disk : P ≤ 0.994
  cm : IntervalIntegrable M volume 0 d
  cd : IntervalIntegrable D volume 0 d
  ce : IntervalIntegrable E volume 0 d
  mb : (∫ r in (0:ℝ)..d, M r) ≤ P + h
  db : (∫ r in (0:ℝ)..d, D r) ≤ h
  eb : (∫ r in (0:ℝ)..d, E r) ≤ h
  nn : ∀ r ∈ Icc (0:ℝ) d, 0 ≤ M r ∧ 0 ≤ D r ∧ 0 ≤ E r
  grad : ∀ r ∈ Icc (0:ℝ) d, F r ∈ Ioo h (π-h) →
    W d r * arc r (deriv F r) ≤ M r + D r
  cap : ∀ r ∈ Icc (A-2) (B+2), F r ∉ Icc 1.3 (π-1.3) → (1+r)*W d r ≤ E r

def blended (A B : ℝ) (C F : ℝ → ℝ) (r : ℝ) :=
  C (F r) + mask A B r * (sat (C (F r)) - C (F r))

section
variable {C F M D E : ℝ → ℝ} {h P : ℝ}

lemma blended_c1 (cf : ContDiff ℝ 1 F) (cc : ContDiff ℝ 1 C) (A B : ℝ) :
    ContDiff ℝ 1 (blended A B C F) :=
  (cc.comp cf).add ((mask_C1 A B).mul ((sat_C1.comp (cc.comp cf)).sub (cc.comp cf)))

lemma blended_range (cc : Clip h C) (hab : A ≤ B) (F : ℝ → ℝ) (r : ℝ) :
    blended A B C F r ∈ Icc (0:ℝ) π := by
  have z := mask_range hab r
  obtain ⟨p,q⟩ := cc.range (F r)
  obtain ⟨m,n⟩ := sat_range (C (F r))
  unfold blended
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr z.2) p,
      mul_nonneg z.1 (show 0 ≤ sat (C (F r)) by linarith)]
  · linarith only [mul_le_mul_of_nonneg_left q (sub_nonneg.mpr z.2),
      mul_le_mul_of_nonneg_left (show sat (C (F r)) ≤ π by linarith) z.1]

lemma blended_band (C F : ℝ → ℝ) (hr : r ∈ Icc A B) :
    blended A B C F r ∈ Icc (1.1:ℝ) (π-1.1) := by
  rw [blended, mask_one hr,one_mul,add_sub_cancel]
  exact sat_range _

lemma blended_deriv (cf : ContDiff ℝ 1 F) (cc : ContDiff ℝ 1 C) (A B r : ℝ) :
    deriv (blended A B C F) r =
      (1 - mask A B r + mask A B r * deriv sat (C (F r))) *
        deriv C (F r) * deriv F r +
      deriv (mask A B) r * (sat (C (F r)) - C (F r)) := by
  have v := ((cc.differentiable one_ne_zero (F r)).hasDerivAt.comp r
    (cf.differentiable one_ne_zero r).hasDerivAt)
  have w := (sat_C1.differentiable one_ne_zero (C (F r))).hasDerivAt.comp r v
  have z := ((mask_C1 A B).differentiable one_ne_zero r).hasDerivAt
  have hd := (v.fun_add (z.fun_mul (w.fun_sub v))).deriv
  unfold blended
  simp only [Function.comp_def] at hd
  rw [hd]
  ring
end

lemma arc_add_bound {p z u K : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) (hu' : u ≤ K) (hk : 1 ≤ K) :
    arc r (u*p + z) ≤ K*arc r p + r*|z| := by
  have l : arc r (u*p + z) ≤ arc r (u*p) + r*|z| := by
    rcases le_total z 0 with e|e
    · rw [abs_of_nonpos e]
      linarith only [arc_return hr (show u*p+z ≤ u*p by linarith)]
    · rw [abs_of_nonneg e]
      have hh := arc_return hr (show -(u*p+z) ≤ -(u*p) by linarith)
      simp only [arc,mul_neg,neg_sq] at hh
      unfold arc
      linarith only [hh]
  apply l.trans
  gcongr
  have hs : 1 ≤ K^2 := one_le_pow₀ hk
  have e : (r*(u*p))^2 ≤ K^2 * (r*p)^2 := by
    rw [show r*(u*p) = u*(r*p) by ring,mul_pow]
    gcongr
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (zero_le_one.trans hk)
    (zero_le_one.trans (arc_one _ _)),?_⟩
  rw [mul_pow K,arc,sq_sqrt (by positivity)]
  linarith

section
variable {C F M D E : ℝ → ℝ} {h P : ℝ}

lemma slope_factor (cc : Clip h C) (hab : A ≤ B) (F : ℝ → ℝ) (r : ℝ) :
    (1 - mask A B r + mask A B r * deriv sat (C (F r))) * deriv C (F r)
      ∈ Icc (0:ℝ) (1+2*h) := by
  obtain ⟨m,n⟩ := mask_range hab r
  obtain ⟨u,v⟩ := sat_slope (C (F r))
  obtain ⟨p,q⟩ := cc.slope (F r)
  exact ⟨mul_nonneg (add_nonneg (sub_nonneg.mpr n) (mul_nonneg m u)) p,
    (mul_le_of_le_one_left p (by nlinarith)).trans q⟩

lemma sat_good (cc : Clip h C) (hh : h ≤ 0.01) (x : ℝ) (hr : x ∈ Icc 1.3 (π-1.3)) :
    sat (C x) = C x := by
  obtain ⟨h₁,h₂⟩ := hr
  obtain ⟨u,v⟩ := abs_le.mp (cc.approx x ⟨by linarith,by linarith⟩)
  exact sat_id (by linarith) (by linarith)

lemma mask_off {a b : ℝ} (hab : a ≤ b) (hr : r ∉ Icc (a-2) (b+2)) :
    mask a b r = 0 ∧ deriv (mask a b) r = 0 := by
  have h0 := mask_zero (x:=r) hab (fun e => hr (Ioo_subset_Icc_self e))
  exact ⟨h0,IsLocalMin.deriv_eq_zero (show IsLocalMin (mask a b) r from
    .of_forall (fun s => h0.le.trans (mask_range hab s).1))⟩
end

section
variable {h P : ℝ} {C F M D E : ℝ → ℝ}

lemma sat_jump (cc : Clip h C) (x : ℝ) : |sat (C x) - C x| ≤ 4 := by
  obtain ⟨u,v⟩ := cc.range x
  obtain ⟨u',v'⟩ := sat_range (C x)
  rw [abs_le]; constructor <;> linarith [Real.pi_lt_d2]

lemma blended_error (raw : Raw d A B h P F M D E) (cc : Clip h C)
    (hd : 0 < d) (hab : A ≤ B) (hh : h ≤ 0.01) (r : ℝ) (hr : r ∈ Icc (0:ℝ) d) :
    |r * W d r * (blended A B C F r - F r)| ≤ 4*h*(r * W d r) + 4*E r := by
  have wn := W_nn hd hr.2
  have rn := mul_nonneg hr.1 wn
  have en := (raw.nn r hr).2.2
  have inj : r*W d r * |mask A B r * (sat (C (F r)) - C (F r))| ≤ 4*E r := by
    by_cases o : r ∈ Icc (A-2) (B+2)
    · by_cases g : F r ∈ Icc 1.3 (π-1.3)
      · rw [sat_good cc hh _ g]; simp; linarith
      have j : |mask A B r * (sat (C (F r)) - C (F r))| ≤ 4 := by
        rw [abs_mul,abs_of_nonneg (mask_range hab r).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (mask_range hab r).2).trans (sat_jump cc _)
      linarith only [mul_le_mul_of_nonneg_left j rn,raw.cap r o g,wn]
    · simp only [(mask_off hab o).1,zero_mul,abs_zero,mul_zero]; linarith
  rw [abs_mul,abs_of_nonneg rn,blended,add_sub_right_comm]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) rn).trans
  rw [mul_add,mul_comm (4*h)]
  exact add_le_add (mul_le_mul_of_nonneg_left (cc.approx _ (raw.range r)) rn) inj

lemma arc_perturb (r p z : ℝ) (hr : 0 ≤ r) :
    arc r (p + z) ≤ arc r p + r*|z| := by
  simpa only [one_mul] using arc_add_bound (p:=p) (z:=z) hr
    (show (0:ℝ) ≤ 1 by norm_num) le_rfl le_rfl

lemma blended_cost (raw : Raw d A B h P F M D E) (cc : Clip h C)
    (hd : 0 < d) (hab : A ≤ B) (hp : 0 < h) (hh : h ≤ 0.01)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) d) :
    density d (blended A B C F) r ≤ (1+2*h)*(M r+D r) + 4*E r := by
  have wn := W_nn hd hr.2
  obtain ⟨mn,dn,en⟩ := raw.nn r hr
  have K : 1 ≤ 1+2*h := by linarith
  have z : 0 ≤ (1+2*h)*(M r+D r) := by positivity
  unfold density
  split
  case isFalse => exact add_nonneg z (by positivity)
  case isTrue e =>
    let v := (1 - mask A B r + mask A B r * deriv sat (C (F r))) * deriv C (F r)
    let w := deriv (mask A B) r * (sat (C (F r)) - C (F r))
    have wt : |w| ≤ 4 :=
      (abs_mul _ _).le.trans ((mul_le_of_le_one_left (abs_nonneg _) (mask_der _ _ _)).trans
        (sat_jump cc _))
    rw [blended_deriv raw.smooth cc.smooth]
    have err := arc_perturb r (v * deriv F r) w hr.1
    apply (mul_le_mul_of_nonneg_left err wn).trans
    rw [mul_add]
    by_cases mid : C (F r) ∈ Ioo (0:ℝ) π
    · have vu := slope_factor cc hab F r
      have k : W d r * arc r (v * deriv F r) ≤ (1+2*h)*(M r+D r) := by
        have am := arc_add_bound (z:=0) (p:=deriv F r) hr.1 vu.1 vu.2 K
        simp only [add_zero,abs_zero,mul_zero] at am
        exact (mul_le_mul_of_nonneg_left am wn).trans
          (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (raw.grad r hr (cc.away _ mid)) (by positivity))
      apply add_le_add k
      by_cases o : r ∈ Icc (A-2) (B+2)
      · by_cases g : F r ∈ Icc 1.3 (π-1.3)
        · simp only [w,sat_good cc hh _ g,sub_self,mul_zero,abs_zero]; linarith
        linarith only [raw.cap r o g,wn,mul_le_mul_of_nonneg_left wt (mul_nonneg hr.1 wn)]
      · simp only [w,(mask_off hab o).2,zero_mul,abs_zero,mul_zero]; linarith
    · have o : r ∈ Icc (A-2) (B+2) := by
        by_contra off
        apply mid
        simpa [blended,(mask_off hab off).1,mem_Ioo] using e
      have g : F r ∉ Icc 1.3 (π-1.3) := by
        intro g
        apply mid
        simpa [blended,sat_good cc hh _ g,mem_Ioo] using e
      have dv : deriv C (F r) = 0 := by
        by_cases ht : 0 < C (F r)
        · exact IsLocalMax.deriv_eq_zero (show IsLocalMax C (F r) from
            .of_forall (fun s => (cc.range s).2.trans (le_of_not_gt (fun he => mid ⟨ht,he⟩))))
        exact IsLocalMin.deriv_eq_zero (show IsLocalMin C (F r) from
          .of_forall (fun s => (le_of_not_gt ht).trans (cc.range s).1))
      simp only [v,dv,mul_zero,zero_mul,arc,show (0:ℝ)^2 = 0 by norm_num,add_zero,Real.sqrt_one,mul_one]
      linarith only [raw.cap r o g,wn,z,mul_le_mul_of_nonneg_left wt (mul_nonneg hr.1 wn)]
end

def mass (d : ℕ) (f : ℝ → ℝ) := ∫ r in (0:ℝ)..d, r * W d r * f r
def goalMass (d : ℕ) := π / 2 * (∫ r in (0:ℝ)..d, r * W d r)

lemma mass_int (d : ℕ) {f : ℝ → ℝ} (cf : Continuous f) :
    IntervalIntegrable (fun r => r * W d r * f r) volume 0 d :=
  ((continuous_id'.mul (cW d)).mul cf).intervalIntegrable _ _

lemma mass_add (d : ℕ) {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g) :
    mass d (fun r => f r + g r) = mass d f + mass d g := by
  unfold mass
  simp_rw [mul_add]
  exact intervalIntegral.integral_add (mass_int d cf) (mass_int d cg)

lemma mass_mul (d : ℕ) (t : ℝ) (g : ℝ → ℝ) :
    mass d (fun r => t * g r) = t * mass d g := by
  unfold mass
  simp_rw [mul_left_comm (_ * W d _) t]
  rw [intervalIntegral.integral_const_mul]

lemma rW_le_one (hd : 0 < d) : (∫ r in (0:ℝ)..d, r * W d r) ≤ 1 := by
  rw [rW_integral hd,Q_end hd,sub_zero,Q_zero]
  exact (div_le_one (by positivity)).mpr
    ((mul_le_of_le_one_left (Nat.cast_nonneg d)
      ((div_le_one (by positivity)).mpr (by linarith))).trans (by linarith))

lemma mask_mass {A : ℝ} (ha : 11 ≤ A) (hd : 2*(A+5) ≤ d) :
    exp (-2*(A+3)) ≤ mass d (mask (A+2) (A+3)) := by
  have dp : 0 < d := by exact_mod_cast (show (0:ℝ) < d by linarith)
  have ab : A+2 ≤ A+3 := by linarith
  have hm := (mask_C1 (A+2) (A+3)).continuous
  have low := intervalIntegral.integral_mono_on (μ:=volume) ab
    ((continuous_const (y:=exp (-2*(A+3)))).intervalIntegrable _ _)
    (((continuous_id'.mul (cW d)).mul hm).intervalIntegrable _ _)
    (by
      intro r hr
      change exp _ ≤ r * W d r * mask (A+2) (A+3) r
      rw [mask_one hr,mul_one]
      have m := W_lower dp (show 0 ≤ r by linarith [hr.1]) hr.2 (by linarith)
      exact m.trans (le_mul_of_one_le_left ((exp_pos _).le.trans m) (by linarith [hr.1])))
  rw [intervalIntegral.integral_const,smul_eq_mul,show A+3-(A+2)=1 by ring,one_mul] at low
  apply low.trans
  apply intervalIntegral.integral_mono_interval (by linarith : (0:ℝ) ≤ A+2)
      ab (by linarith : A+3 ≤ (d:ℝ)) _ (mass_int d hm)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact mul_nonneg (mul_nonneg hr.1.le (W_nn dp hr.2)) (mask_range ab r).1

section
variable {h P : ℝ} {C F M D E : ℝ → ℝ}

lemma blended_mass (raw : Raw d A B h P F M D E) (cc : Clip h C)
    (hd : 0 < d) (hab : A ≤ B) (hp : 0 < h) (hh : h ≤ 0.01) :
    |mass d (blended A B C F) - goalMass d| ≤ 9*h := by
  let g := blended A B C F
  have cg := (blended_c1 raw.smooth cc.smooth A B).continuous
  have ct : Continuous (fun x => x * W d x) := continuous_id'.mul (cW d)
  have dg : Continuous (fun x => x * W d x * (g x - F x)) :=
    ct.mul (cg.sub raw.smooth.continuous)
  have dl : IntervalIntegrable (fun r => 4*h*(r * W d r)) volume 0 d :=
    (continuous_const.mul ct).intervalIntegrable _ _
  have dr : IntervalIntegrable (fun r => 4*E r) volume 0 d := raw.ce.const_mul _
  have e := intervalIntegral.integral_mono_on (μ:=volume) (show (0:ℝ) ≤ d by positivity)
    (f:=fun r => |r * W d r * (g r - F r)|)
    (g:=fun r => 4*h*(r * W d r) + 4*E r)
    (dg.abs.intervalIntegrable _ _) (dl.add dr)
    (blended_error raw cc hd hab hh)
  rw [intervalIntegral.integral_add dl dr,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at e
  have he := (intervalIntegral.abs_integral_le_integral_abs (f:=fun r => r * W d r * (g r - F r))
    (show (0:ℝ) ≤ d by positivity)).trans e
  simp_rw [mul_sub] at he
  rw [intervalIntegral.integral_sub (mass_int d cg) (mass_int d raw.smooth.continuous)] at he
  change |mass d g - mass d F| ≤ _ at he
  have ei : |mass d F - goalMass d| ≤ h := raw.mass
  change |mass d g - goalMass d| ≤ _
  rw [← sub_add_sub_cancel (mass d g) (mass d F) (goalMass d)]
  apply (abs_add_le _ _).trans
  linarith only [he,ei,raw.eb,mul_le_mul_of_nonneg_left (rW_le_one hd) hp.le]

lemma repaired_profile {g : ℝ → ℝ} (cg : ContDiff ℝ 1 g)
    (gr : ∀ r, g r ∈ Icc (0:ℝ) π)
    (band : ∀ r ∈ Icc A B, g r ∈ Icc 1.1 (π-1.1))
    (hb : A+5 ≤ B) (t : ℝ) (ht : |t| ≤ 0.1)
    (hm : mass d g + t * mass d (mask (A+2) (A+3)) = goalMass d) :
    let G := fun x => g x + t * mask (A+2) (A+3) x
    Profile d G ∧ ∀ r ∈ Icc A B, G r ∈ Icc 1 (π-1) := by
  intro G
  have ab : A+2 ≤ A+3 := by linarith
  have cm := mask_C1 (A+2) (A+3)
  have bk : ∀ r ∈ Icc A B, G r ∈ Icc 1 (π-1) := by
    intro r hr
    obtain ⟨lo,hi⟩ := band r hr
    have e : |t * mask (A+2) (A+3) r| ≤ 0.1 := by
      rw [abs_mul,abs_of_nonneg (mask_range ab r).1]
      exact (mul_le_of_le_one_right (abs_nonneg t) (mask_range ab r).2).trans ht
    unfold G
    constructor <;> linarith [(abs_le.mp e).1,(abs_le.mp e).2]
  refine ⟨⟨cg.add (contDiff_const.mul cm),?_,?_⟩,bk⟩
  · intro r
    by_cases e : r ∈ Icc A B
    · obtain ⟨lo,hi⟩ := bk r e
      exact ⟨by linarith,by linarith⟩
    have h₁ : r ∉ Ioo (A+2-2) (A+3+2) :=
      fun h => e ⟨by linarith [h.1],by linarith [h.2]⟩
    simpa [G,mask_zero ab h₁] using gr r
  · change mass d G = goalMass d
    unfold G
    rw [mass_add d (g:=fun x => t * mask (A+2) (A+3) x) cg.continuous (continuous_const.mul cm.continuous), mass_mul,hm]
end

lemma repaired_density {g : ℝ → ℝ} {t : ℝ} (cg : ContDiff ℝ 1 g)
    (band : ∀ r ∈ Icc A B, g r ∈ Icc 1.1 (π-1.1))
    (hb : A+5 ≤ B) (hd : 0 < d) (hr : r ∈ Icc (0:ℝ) d) :
    density d (fun x => g x + t * mask (A+2) (A+3) x) r ≤
      density d g r + |t| * (r * W d r) := by
  have cm := mask_C1 (A+2) (A+3)
  have dw := (cg.differentiable one_ne_zero r).hasDerivAt.fun_add
    ((cm.differentiable one_ne_zero r).hasDerivAt.const_mul t)
  have wn := W_nn hd hr.2
  have nn := mul_nonneg (abs_nonneg t) (mul_nonneg hr.1 wn)
  unfold density
  rw [dw.deriv]
  by_cases e : r ∈ Icc A B
  · obtain ⟨p,q⟩ := band r e
    rw [if_pos (show 0 < g r ∧ g r < π from ⟨by linarith,by linarith⟩)]
    split
    · have bound : |t * deriv (mask (A+2) (A+3)) r| ≤ |t| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (mask_der _ _ _)
      have h := arc_perturb r (deriv g r) (t * deriv (mask (A+2) (A+3)) r) hr.1
      linarith only [mul_le_mul_of_nonneg_left h wn,
        mul_le_mul_of_nonneg_left bound (mul_nonneg hr.1 wn)]
    exact add_nonneg (mul_nonneg wn (zero_le_one.trans (arc_one _ _))) nn
  · have out : r ∉ Icc (A+2-2) (A+3+2) :=
      fun h => e ⟨by linarith [h.1],by linarith [h.2]⟩
    obtain ⟨u,v⟩ := mask_off (by linarith) out
    simp only [u,v,mul_zero,add_zero]
    exact le_add_of_nonneg_right nn

section
variable {h P : ℝ} {C F M D E : ℝ → ℝ}

lemma repaired_cost (raw : Raw d A B h P F M D E) (cc : Clip h C)
    (hd : 0 < d) (hb : A+5 ≤ B) (hp : 0 < h) (hh : h ≤ 0.01)
    {t : ℝ} (hg : Profile d (fun x => blended A B C F x + t * mask (A+2) (A+3) x)) :
    J d (fun x => blended A B C F x + t * mask (A+2) (A+3) x) ≤ P + 10*h + |t| := by
  let g x := blended A B C F x + t * mask (A+2) (A+3) x
  have hg' : Profile d g := hg
  have hi : IntervalIntegrable (fun r => (1+2*h)*(M r+D r)) volume 0 d :=
    (raw.cm.add raw.cd).const_mul _
  have hj : IntervalIntegrable (fun r => 4*E r) volume 0 d := raw.ce.const_mul _
  have hk : IntervalIntegrable (fun r => |t| * (r * W d r)) volume 0 d :=
    ((continuous_id'.mul (cW d)).intervalIntegrable _ _).const_mul _
  have k := intervalIntegral.integral_mono_on (show (0:ℝ) ≤ d by positivity)
    (f:=density d g) (g:=fun r => (1+2*h)*(M r+D r) + 4*E r + |t| * (r * W d r))
    (hg'.int _ _) ((hi.add hj).add hk) (by
      intro r hr
      exact (repaired_density (t:=t) (blended_c1 raw.smooth cc.smooth A B)
        (fun _ h => blended_band C F h) hb hd hr).trans
          (add_le_add_left (blended_cost raw cc hd (by linarith) hp hh r hr) _))
  rw [intervalIntegral.integral_add (f:=fun r => (1+2*h)*(M r+D r) + 4*E r)
    (hi.add hj) hk, intervalIntegral.integral_add hi hj] at k
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_add raw.cm raw.cd] at k
  apply k.trans
  have lo := mul_le_mul_of_nonneg_left (rW_le_one hd) (abs_nonneg t)
  have m := add_le_add raw.mb raw.db
  linarith only [lo,raw.eb,m,mul_le_mul_of_nonneg_left
      (show (∫ r in (0:ℝ)..d, M r) + (∫ r in (0:ℝ)..d, D r) ≤ 2 by
        linarith only [m,raw.disk,hh]) hp.le]
end

/-- The estimates before truncation can be arbitrarily accurate on each
fixed annulus with sufficiently large fiber dimension. -/
def Averaged : Prop :=
  ∃ A : ℝ, 11 ≤ A ∧ ∀ B : ℝ, A+5 ≤ B → ∀ h : ℝ, 0 < h → h ≤ 0.01 →
    ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧ ∃ P F M D E, Raw d A B h P F M D E

lemma raw_near {h P : ℝ} {F M D E : ℝ → ℝ}
    (raw : Raw d A B h P F M D E) (ha : 11 ≤ A) (hb : A+5 ≤ B)
    (hd : 2*(A+5) ≤ d) (hp : 0 < h) (hh : h ≤ 0.01)
    (z : ℝ) (hz : z ≤ 0.1) (sm : 9*h ≤ z * exp (-2*(A+3))) :
    ∃ g, Near d A B (10*h+z) g := by
  have dp : 0 < d := by exact_mod_cast (show (0:ℝ) < d by linarith)
  obtain ⟨C,hc⟩ := clip_exists hp hh
  let g := blended A B C F
  let m := mass d (mask (A+2) (A+3))
  have low : exp (-2*(A+3)) ≤ m := mask_mass ha hd
  have mp := (exp_pos _).trans_le low
  let t := (goalMass d - mass d g)/m
  have zp : 0 ≤ z := le_of_mul_le_mul_right
    (show 0 * exp (-2*(A+3)) ≤ z * exp (-2*(A+3)) by linarith) (exp_pos _)
  have ht : |t| ≤ z := by
    unfold t
    rw [abs_div,abs_of_pos mp,abs_sub_comm,div_le_iff₀ mp]
    exact (blended_mass raw hc dp (by linarith) hp hh).trans
      (sm.trans (mul_le_mul_of_nonneg_left low zp))
  obtain ⟨hg,hb'⟩ := repaired_profile (blended_c1 raw.smooth hc.smooth _ _)
    (blended_range hc (by linarith) F) (fun _ hr => blended_band C F hr)
    hb t (ht.trans hz) (by
      change mass d g + t * m = _
      rw [show t * m = goalMass d - mass d g from div_mul_cancel₀ _ mp.ne']
      ring)
  have cost := repaired_cost raw hc dp hb hp hh hg
  exact ⟨_,hg,hb',by linarith only [cost,ht,raw.disk],
    fun p h => by linarith only [cost,ht,raw.min p h]⟩

theorem realize_profiles : Averaged → Collapsed := by
  rintro ⟨A,ha,H⟩
  refine ⟨A,ha,?_⟩
  intro B hB e ep N
  let z := min 0.1 (e/2)
  let h := min (z/10) (z * exp (-2*(A+3)) / 9)
  have zp : 0 < z := by unfold z; positivity
  have hp : 0 < h := by unfold h; positivity
  have hz : z ≤ 0.1 := min_le_left _ _
  have he : z ≤ e/2 := min_le_right _ _
  have hi : h ≤ z/10 := min_le_left _ _
  have sm : 9*h ≤ z * exp (-2*(A+3)) :=
    by linarith only [show h ≤ z * exp (-2*(A+3)) / 9 from min_le_right _ _]
  obtain ⟨k,hk⟩ := exists_nat_gt (2*(A+5))
  obtain ⟨d,hd,P,F,M,D,E,raw⟩ :=
    H (max (A+5) B) (le_max_left _ _) h hp (by linarith) (max N k)
  obtain ⟨g,hg⟩ := raw_near raw ha (le_max_left _ _)
    (hk.le.trans (by exact_mod_cast (le_max_right N k).trans hd))
    hp (by linarith) z hz sm
  have ee : 10*h+z ≤ e := by linarith
  refine ⟨d,(le_max_left N k).trans hd,g,hg.toProfile,?_,?_,?_⟩
  · exact fun r hr => hg.band r ⟨hr.1,hr.2.trans (le_max_right _ _)⟩
  · linarith only [hg.upper,ee]
  · exact fun p h => (hg.minimal p h).trans (by linarith only [ee])

theorem incompatible : ¬ Averaged := fun h => no_collapse (realize_profiles h)

lemma soft_lip {h a b : ℝ} (hab : a ≤ b) : soft h b - soft h a ≤ b - a := by
  unfold soft shift
  rw [intervalIntegral.integral_interval_sub_left ((ramp_cont h).intervalIntegrable 0 b)
    ((ramp_cont h).intervalIntegrable 0 a)]
  simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_one] using
    intervalIntegral.integral_mono_on (μ:=volume) hab
      ((ramp_cont h).intervalIntegrable _ _)
      ((continuous_const (y:=(1:ℝ))).intervalIntegrable _ _) (fun x _ => ramp_le h x)

def softMin (h x y : ℝ) := x - soft h (x-y)

lemma softMin_le {h x y X Y t : ℝ} (h₁ : x ≤ X+t) (h₂ : y ≤ Y+t) :
    softMin h x y ≤ softMin h X Y + t := by
  unfold softMin
  rcases le_total (x-y) (X-Y) with e|e
  · linarith only [soft_lip (h:=h) e,h₂]
  · linarith only [soft_mono h e,h₁]

lemma softMin_bounds {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    min x y ≤ softMin h x y ∧ softMin h x y ≤ min x y + h := by
  unfold softMin
  rcases le_total x y with e|e
  · rw [min_eq_left e,soft_zero hh (sub_nonpos.mpr e)]
    constructor <;> linarith
  rw [min_eq_right e]
  obtain ⟨u,v⟩ := soft_bounds hh (sub_nonneg.mpr e)
  constructor <;> linarith

lemma sqrt_smooth_lip {a b h : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a) (_hb : 0 ≤ b) :
    Real.sqrt (a^2+h) - Real.sqrt (b^2+h) ≤ |a-b| := by
  rcases le_total a b with e|e
  · exact (sub_nonpos.mpr (sqrt_le_sqrt (by gcongr))).trans (abs_nonneg _)
  rw [abs_of_nonneg (sub_nonneg.mpr e),sub_le_iff_le_add]
  apply Real.sqrt_le_iff.mpr
  have k := Real.le_sqrt_of_sq_le (show b^2 ≤ b^2+h by linarith)
  exact ⟨by linarith,by nlinarith [mul_le_mul_of_nonneg_left k (sub_nonneg.mpr e), Real.sq_sqrt (by positivity : 0 ≤ b^2+h)]⟩

section
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

lemma smoothNet {E : Set X} (hE : E.Finite) (ε : ℝ) :
    ∀ δ : ℝ, 0 < δ → ∃ f : X → ℝ, ContDiff ℝ 1 f ∧
      (∀ x y, f x ≤ f y + dist x y) ∧ (∀ x ∈ E, f x ≤ δ) ∧
      ∀ x ∉ Metric.thickening ε E, ε ≤ f x := by
  induction E, hE using Set.Finite.induction_on with
  | empty =>
    intro δ _
    exact ⟨fun _ => ε, contDiff_const,fun x y => le_add_of_nonneg_right dist_nonneg,
      by simp,fun _ _ => le_rfl⟩
  | @insert a E _ _ ih =>
    intro δ hp
    have hh := half_pos hp
    obtain ⟨f,cf,lf,ef,bf⟩ := ih (δ/2) hh
    let g (x : X) := Real.sqrt (‖x-a‖^2+(δ/2)^2)
    have cg : ContDiff ℝ 1 g := by
      have c : ContDiff ℝ 1 (fun x : X => x-a) := contDiff_id.sub contDiff_const
      exact ((c.norm_sq ℝ).add contDiff_const).sqrt (fun x => by positivity)
    have lg : ∀ x y, g x ≤ g y + dist x y := by
      intro x y
      have v : g x - g y ≤ |‖x-a‖-‖y-a‖| :=
        sqrt_smooth_lip (sq_nonneg _) (norm_nonneg _) (norm_nonneg _)
      rw [dist_eq_norm]
      have w := abs_norm_sub_norm_le (x-a) (y-a)
      rw [sub_sub_sub_cancel_right] at w
      linarith
    refine ⟨fun x => softMin (δ/2) (f x) (g x),cf.sub ((soft_C1 _).comp (cf.sub cg)),
      fun x y => softMin_le (lf x y) (lg x y),?_,?_⟩
    · intro x hx
      apply (softMin_bounds hh (f x) (g x)).2.trans
      have e : min (f x) (g x) ≤ δ/2 := by
        rcases Set.mem_insert_iff.mp hx with rfl|hx
        · exact (min_le_right _ _).trans (by simp [g,Real.sqrt_sq hh.le])
        exact (min_le_left _ _).trans (ef x hx)
      linarith
    · intro x hx
      rw [Metric.mem_thickening_iff] at hx
      push Not at hx
      apply le_trans _ (softMin_bounds hh _ _).1
      refine le_min (bf x ?_) ?_
      · rw [Metric.mem_thickening_iff]
        exact fun ⟨z,hz,h⟩ => (hx z (Set.mem_insert_of_mem a hz)).not_gt h
      · have v := hx a (Set.mem_insert _ _)
        rw [dist_eq_norm] at v
        exact v.trans (le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))

lemma smoothDistance {E : Set X} (ht : TotallyBounded E) (ε : ℝ)
    {δ : ℝ} (hp : 0 < δ) :
    ∃ f : X → ℝ, ContDiff ℝ 1 f ∧ LipschitzWith 1 f ∧ (∀ x ∈ E, f x ≤ δ) ∧
      ∀ x ∉ Metric.thickening ε E, ε ≤ f x := by
  obtain ⟨t,sub,fin,cov⟩ := Metric.finite_approx_of_totallyBounded ht (δ/2) (half_pos hp)
  obtain ⟨f,cf,lf,ef,bf⟩ := smoothNet fin ε _ (half_pos hp)
  refine ⟨f,cf,LipschitzWith.of_dist_le_mul ?_,?_,?_⟩
  · intro x y
    rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
    constructor <;> linarith [lf x y,lf y x,dist_comm x y]
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (cov hx)
    have e : dist x y < δ/2 := hxy
    linarith [lf x y,ef y hy]
  · intro x hx
    apply bf
    rw [Metric.mem_thickening_iff] at hx ⊢
    exact fun ⟨z,hz,h⟩ => hx ⟨z, sub hz,h⟩
end

lemma step_lip {h a b : ℝ} (hh : 0 < h) (hab : a ≤ b) (x y : ℝ) :
    |step h a b x - step h a b y| ≤ |x-y| := by
  have e := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (step_C1 h a b).differentiable one_ne_zero x)
    (C:=1) (fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (step_der hh hab x).1]
      exact (step_der hh hab x).2) (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs,one_mul] using e

section
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

lemma transition_exists {E : Set X} (ht : TotallyBounded E) {ε δ : ℝ}
    (hp : 0 < δ) (he : 2*δ < ε) :
    ∃ u : X → ℝ, ContDiff ℝ 1 u ∧ (∀ x, u x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ E, u x = 1) ∧ (∀ x ∉ Metric.thickening ε E, u x = 0) ∧
      ∀ x, ‖fderiv ℝ u x‖ ≤ (ε - 2*δ)⁻¹ := by
  obtain ⟨f,cf,lf,ef,bf⟩ := smoothDistance ht ε hp
  have t := sub_pos.mpr he
  have h : δ ≤ ε-δ := by linarith
  let u (x : X) := 1 - step δ δ (ε-δ) (f x) / (ε - 2*δ)
  have eu : ε-δ-δ = ε - 2*δ := by ring
  have lip : LipschitzWith ⟨(ε - 2*δ)⁻¹, (inv_pos.mpr t).le⟩ u := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have k := step_lip hp h (f y) (f x)
    have b := lf.dist_le_mul y x
    rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_comm y x] at b
    change dist (u x) (u y) ≤ (ε-2*δ)⁻¹ * dist x y
    unfold u
    rw [Real.dist_eq,sub_sub_sub_cancel_left, ← sub_div,abs_div,abs_of_pos t,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (k.trans b) (inv_pos.mpr t).le
  refine ⟨u,contDiff_const.sub (((step_C1 _ _ _).comp cf).div_const _),?_,?_,?_,
    fun x => norm_fderiv_le_of_lipschitz ℝ lip⟩
  · intro x
    obtain ⟨lo,hi⟩ := step_range hp h (f x)
    rw [eu] at hi
    exact ⟨sub_nonneg.mpr ((div_le_one t).mpr hi),sub_le_self _ (div_nonneg lo t.le)⟩
  · intro x hx
    simp [u,step_zero hp h (ef x hx)]
  · intro x hx
    unfold u
    rw [step_one hp h (by linarith [bf x hx]),eu,div_self t.ne',sub_self]

lemma phase_flat {u : X → ℝ} (hu : ∀ x, u x ∈ Icc (0:ℝ) 1) {x : X}
    (hx : u x = 0 ∨ u x = 1) : fderiv ℝ u x = 0 := by
  rcases hx with h|h
  · exact IsLocalMin.fderiv_eq_zero (show IsLocalMin u x from
      .of_forall (fun y => h.le.trans (hu y).1))
  exact IsLocalMax.fderiv_eq_zero (show IsLocalMax u x from
    .of_forall (fun y => (hu y).2.trans h.ge))
end

section
variable {n : ℕ} {Ω E : Set (Space n)} {u : Space n → ℝ}

def phase (E : Set (Space n)) : Space n → ℝ := E.indicator (fun _ => 1)
def energy (Ω : Set (Space n)) (u : Space n → ℝ) : ℝ :=
  ∫ x in Ω, ‖fderiv ℝ u x‖
def err (Ω E : Set (Space n)) (u : Space n → ℝ) : ℝ :=
  ∫ x in Ω, |u x - phase E x|

structure Body (Ω : Set (Space n)) : Prop where
  pos : 0 ∈ Ω
  op : IsOpen Ω
  bd : Bornology.IsBounded Ω
  cv : Convex ℝ Ω

structure Test (u : Space n → ℝ) : Prop where
  smooth : ContDiff ℝ 1 u
  range : ∀ x, u x ∈ Icc (0:ℝ) 1

lemma Body.fin (D : Body Ω) : volume Ω ≠ ⊤ := D.bd.measure_lt_top.ne
lemma Body.int {f : Space n → ℝ} (D : Body Ω) (hc : Continuous f) :
    IntegrableOn f Ω := (hc.continuousOn.integrableOn_compact D.bd.isCompact_closure).mono_set
      subset_closure

lemma Test.cgrad (h : Test u) : Continuous (fun x => ‖fderiv ℝ u x‖) :=
  (h.smooth.continuous_fderiv one_ne_zero).norm

lemma Body.int_err (D : Body Ω) (hE : MeasurableSet E) (h : Test u) :
    IntegrableOn (fun x => |u x - phase E x|) Ω :=
  ((D.int h.smooth.continuous).sub ((integrableOn_const (μ:=volume) (C:=(1:ℝ)) D.fin).indicator hE)).abs

lemma Body.support_bound (D : Body Ω) {S : Set (Space n)} (hs : MeasurableSet S)
    {f : Space n → ℝ} (hi : IntegrableOn f Ω) {c : ℝ} (hle : ∀ x ∈ Ω, f x ≤ c)
    (hz : ∀ x ∈ Ω, x ∉ S → f x = 0) :
    (∫ x in Ω, f x) ≤ volume.real (S ∩ Ω) * c := by
  have k := setIntegral_mono_on hi ((integrableOn_const (C:=c) D.fin).indicator hs)
    D.op.measurableSet (by
      intro x hx
      by_cases e : x ∈ S
      · rw [indicator_of_mem e]; exact hle x hx
      · rw [indicator_of_notMem e,hz x hx e])
  rwa [setIntegral_indicator hs, setIntegral_const,smul_eq_mul,inter_comm] at k

lemma transition_energy (D : Body Ω) (hE : MeasurableSet E) (he : E ⊆ Ω)
    {ε δ : ℝ} (hp : 0 < δ) (hε : 2*δ < ε) :
    ∃ u : Space n → ℝ, Test u ∧
      err Ω E u ≤ volume.real (Metric.thickening ε E ∩ Ω) - volume.real E ∧
      energy Ω u ≤ (volume.real (Metric.thickening ε E ∩ Ω) - volume.real E) * (ε-2*δ)⁻¹ := by
  have ht : TotallyBounded E := (D.bd.subset he).isCompact_closure.totallyBounded.subset
    subset_closure
  obtain ⟨u,cu,ru,eu,bu,du⟩ := transition_exists ht hp hε
  have hu : Test u := ⟨cu,ru⟩
  let S := Metric.thickening ε E \ E
  have ms : MeasurableSet S := (show MeasurableSet (Metric.thickening ε E) from Metric.isOpen_thickening.measurableSet).diff hE
  have sub := subset_inter (Metric.self_subset_thickening (by linarith : 0 < ε) E) he
  have eq : volume.real (S ∩ Ω) = volume.real (Metric.thickening ε E ∩ Ω) - volume.real E := by
    rw [show S ∩ Ω = (Metric.thickening ε E ∩ Ω) \ E by unfold S; ext x; simp; tauto]
    exact measureReal_sdiff sub hE (measure_ne_top_of_subset inter_subset_right D.fin)
  refine ⟨u,hu,?_,?_⟩
  · rw [← eq, ← mul_one (volume.real _)]
    apply D.support_bound ms (D.int_err hE hu)
    · intro x _
      by_cases h : x ∈ E
      · simp [phase,h,eu x h]
      simp [phase,h,abs_of_nonneg (ru x).1,(ru x).2]
    · intro x _ e
      by_cases h : x ∈ E
      · simp [phase,h,eu x h]
      have b := bu x (fun t => e ⟨t,h⟩)
      simp [phase,h,b]
  · rw [← eq]
    apply D.support_bound ms (D.int hu.cgrad) (fun x _ => du x)
    intro x _ e
    have hx : u x = 0 ∨ u x = 1 := by
      by_cases h : x ∈ E
      · exact Or.inr (eu x h)
      exact Or.inl (bu x (fun t => e ⟨t,h⟩))
    rw [phase_flat ru hx,norm_zero]
end

section
variable {n : ℕ} {Ω E : Set (Space n)}

/-- Upper bound on relaxed relative perimeter. -/
def Relax (Ω E : Set (Space n)) (P : ℝ) :=
  ∀ η : ℝ, 0 < η → ∃ u : Space n → ℝ, Test u ∧ err Ω E u < η ∧ energy Ω u < P + η

lemma approx_perimeter (D : Body Ω) (hE : MeasurableSet E) (he : E ⊆ Ω)
    {P : ℝ} (hp : relativePerimeter Ω E < ENNReal.ofReal P) {η : ℝ} (hη : 0 < η) :
    ∃ u : Space n → ℝ, Test u ∧ err Ω E u < η ∧ energy Ω u < P := by
  have p := ENNReal.ofReal_pos.mp (bot_le.trans_lt hp)
  unfold relativePerimeter at hp
  have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < η/P :=
    (show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (div_pos hη p)))
  obtain ⟨ε,h,ep,eb⟩ := ((frequently_lt_of_liminf_lt (h:=hp)).and_eventually ev).exists
  let x := volume.real (Metric.thickening ε E ∩ Ω) - volume.real E
  have b : x < P*ε := by
    have sub := subset_inter (Metric.self_subset_thickening ep E) he
    have nt : volume (Metric.thickening ε E ∩ Ω) ≠ ⊤ :=
      measure_ne_top_of_subset inter_subset_right D.fin
    have ht := (ENNReal.div_lt_iff (.inl (ENNReal.ofReal_pos.mpr ep).ne')
      (.inl ENNReal.ofReal_ne_top)).mp h
    have z := (ENNReal.toReal_lt_toReal (ne_top_of_le_ne_top nt tsub_le_self)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).mpr ht
    rw [ENNReal.toReal_sub_of_le (measure_mono sub) nt,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal p.le, ENNReal.toReal_ofReal ep.le] at z
    exact z
  have xn : 0 ≤ x := sub_nonneg.mpr (measureReal_mono
    (subset_inter (Metric.self_subset_thickening ep E) he)
    (measure_ne_top_of_subset inter_subset_right D.fin))
  let δ := (P*ε-x)/(4*P)
  have dp : 0 < δ := div_pos (sub_pos.mpr b) (by positivity)
  have eq : δ*(4*P) = P*ε-x := div_mul_cancel₀ _ (by positivity)
  have de : 2*δ < ε := lt_of_mul_lt_mul_left (by nlinarith [mul_pos p ep]) p.le
  obtain ⟨u,hu,eu,gu⟩ := transition_energy D hE he dp de
  refine ⟨u,hu,eu.trans_lt (b.trans (by linarith [(lt_div_iff₀ p).mp eb])),gu.trans_lt ?_⟩
  rw [← div_eq_mul_inv,div_lt_iff₀ (sub_pos.mpr de)]
  change x < P * (ε-2*δ)
  linarith

lemma relax_perimeter (D : Body Ω) (hE : MeasurableSet E) (he : E ⊆ Ω)
    (ht : relativePerimeter Ω E ≠ ⊤) :
    Relax Ω E (relativePerimeter Ω E).toReal := by
  intro η hη
  apply approx_perimeter D hE he _ hη
  conv_lhs => rw [← ENNReal.ofReal_toReal ht]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
end

/- Translation estimates for smooth approximants. -/
section
variable {n : ℕ} {Ω S : Set (Space n)} {u : Space n → ℝ}

lemma segment_integral (hu : Test u) (x v : Space n) :
    (∫ t in Ioc (0:ℝ) 1, (fderiv ℝ u (x+t • v)) v) = u (x+v) - u x := by
  let g (t : ℝ) := x+t • v
  let f (t : ℝ) := fderiv ℝ u (g t) v
  have cf : Continuous f :=
    ((hu.smooth.continuous_fderiv one_ne_zero).comp
      (show Continuous g by unfold g; fun_prop)).clm_apply continuous_const
  have de : ∀ t, HasDerivAt (u ∘ g) (f t) t := by
    intro t
    have k : HasDerivAt g v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
    exact (hu.smooth.differentiable one_ne_zero (g t)).hasFDerivAt.comp_hasDerivAt t k
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => de t)
    (cf.intervalIntegrable (μ:=volume) 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at e
  simpa only [g, f, Function.comp_apply,zero_smul,one_smul,add_zero] using e

lemma segment_bound (hu : Test u) (x v : Space n) :
    |u (x+v) - u x| ≤ ∫ t in Ioc (0:ℝ) 1, ‖fderiv ℝ u (x+t • v)‖ * ‖v‖ := by
  rw [← segment_integral hu,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have cf := (hu.smooth.continuous_fderiv one_ne_zero).comp
    (show Continuous (fun t : ℝ => x+t • v) by fun_prop)
  have c₁ : Continuous (fun t : ℝ => ‖fderiv ℝ u (x+t • v) v‖) :=
    (cf.clm_apply continuous_const).norm
  have c₂ : Continuous (fun t : ℝ => ‖fderiv ℝ u (x+t • v)‖ * ‖v‖) :=
    cf.norm.mul continuous_const
  exact setIntegral_mono_on (c₁.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (c₂.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
    (fun t _ => ContinuousLinearMap.le_opNorm _ _)
end

section
variable {n : ℕ} {Ω S : Set (Space n)} {u : Space n → ℝ}

lemma Body.shift_le (D : Body Ω) (hs : MeasurableSet S) (sub : S ⊆ Ω)
    {g : Space n → ℝ} (cg : Continuous g) (gn : ∀ x, 0 ≤ g x)
    {v : Space n} (sv : ∀ x ∈ S, x + v ∈ Ω) :
    (∫ x in S, g (x+v)) ≤ ∫ x in Ω, g x := by
  have tr : Integrable (fun x => Ω.indicator g (x+v)) :=
    (measurePreserving_add_right volume v).integrable_comp_of_integrable
      ((D.int cg).integrable_indicator D.op.measurableSet)
  have cs : IntegrableOn (fun x => g (x+v)) S :=
    (D.int (cg.comp (continuous_id'.add continuous_const))).mono_set sub
  calc
    _ ≤ ∫ x in S, Ω.indicator g (x+v) := by
      apply setIntegral_mono_on cs tr.integrableOn hs
      intro x hx
      rw [indicator_of_mem (sv x hx)]
    _ ≤ ∫ x, Ω.indicator g (x+v) :=
      setIntegral_le_integral tr (.of_forall fun x => indicator_nonneg (fun y _ => gn y) _)
    _ = _ := by rw [integral_add_right_eq_self (Ω.indicator g) v,integral_indicator D.op.measurableSet]

lemma Body.line_le (D : Body Ω) (hs : MeasurableSet S) (sub : S ⊆ Ω)
    (hu : Test u) {v : Space n} (sv : ∀ x ∈ S, x + v ∈ Ω) :
    (∫ x in S, |u (x+v) - u x|) ≤ energy Ω u * ‖v‖ := by
  let T := Ioc (0:ℝ) 1
  let G (x : Space n) (t : ℝ) := ‖fderiv ℝ u (x+t • v)‖ * ‖v‖
  have cg : Continuous (Function.uncurry G) := by
    apply (hu.cgrad.comp _).mul continuous_const
    fun_prop
  have ig : Integrable (Function.uncurry G)
      ((volume.restrict S).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict]
    exact (cg.continuousOn.integrableOn_compact (D.bd.isCompact_closure.prod
      (isCompact_Icc (a:=(0:ℝ)) (b:=1)))).mono_set
      (prod_mono (sub.trans subset_closure) Ioc_subset_Icc_self)
  have left : Continuous (fun x => |u (x+v) - u x|) :=
    ((hu.smooth.continuous.comp (continuous_id'.add continuous_const)).sub hu.smooth.continuous).abs
  calc
    _ ≤ ∫ x in S, ∫ t in T, G x t :=
      setIntegral_mono_on ((D.int left).mono_set sub) ig.integral_prod_left hs
        (fun x _ => segment_bound hu x v)
    _ = ∫ t in T, ∫ x in S, G x t := integral_integral_swap ig
    _ ≤ ∫ _t in T, energy Ω u * ‖v‖ := by
      apply setIntegral_mono_on ig.integral_prod_right
        (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
      intro t ht
      change (∫ x in S, ‖fderiv ℝ u (x+t • v)‖ * ‖v‖) ≤ energy Ω u * ‖v‖
      rw [integral_mul_const]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply D.shift_le hs sub hu.cgrad (fun _ => norm_nonneg _)
      intro x hx
      have e := D.cv (sub hx) (sv x hx) (sub_nonneg.mpr ht.2) ht.1.le
        (show 1-t+t=1 by ring)
      convert e using 1
      module
    _ = _ := by simp [T,Real.volume_real_Ioc]
end

section
variable {n : ℕ} {Ω : Set (Space n)} {u : Space n → ℝ}

def osc (Ω : Set (Space n)) (u : Space n → ℝ) (h : ℝ) (x : Space n) :=
  ∫ y in Ω ∩ Metric.ball x h, |u y - u x|

def disp (Ω : Set (Space n)) (u : Space n → ℝ) (x v : Space n) :=
  Ω.indicator (fun y => |u y - u x|) (x+v)

lemma osc_eq (D : Body Ω) (u : Space n → ℝ) (h : ℝ) (x : Space n) :
    osc Ω u h x = ∫ v in Metric.ball (0:Space n) h, disp Ω u x v := by
  unfold osc
  rw [← integral_indicator (D.op.measurableSet.inter Metric.isOpen_ball.measurableSet),
    ← integral_add_left_eq_self _ x, ← integral_indicator Metric.isOpen_ball.measurableSet]
  congr 1
  funext v
  have e : x+v ∈ Metric.ball x h ↔ v ∈ Metric.ball (0:Space n) h := by
    simp [Metric.mem_ball,dist_eq_norm]
  unfold disp
  by_cases hv : v ∈ Metric.ball (0:Space n) h
  · by_cases ho : x+v ∈ Ω
    · rw [indicator_of_mem (show x+v ∈ Ω ∩ Metric.ball x h from ⟨ho,e.mpr hv⟩),
        indicator_of_mem hv,indicator_of_mem ho]
    rw [indicator_of_notMem (show x+v ∉ Ω ∩ Metric.ball x h from fun t => ho t.1),
      indicator_of_mem hv,indicator_of_notMem ho]
  rw [indicator_of_notMem (show x+v ∉ Ω ∩ Metric.ball x h from fun t => hv (e.mp t.2)),
    indicator_of_notMem hv]

lemma Body.disp_le (D : Body Ω) (hu : Test u) (v : Space n) :
    (∫ x in Ω, disp Ω u x v) ≤ energy Ω u * ‖v‖ := by
  let Y := (fun x => x+v) ⁻¹' Ω
  have my : MeasurableSet Y := D.op.measurableSet.preimage (continuous_id'.add
    (continuous_const (y:=v))).measurable
  have f : (fun x => disp Ω u x v) = Y.indicator (fun x => |u (x+v)-u x|) := by
    funext x
    by_cases e : x+v ∈ Ω
    · rw [indicator_of_mem (show x ∈ Y from e),disp,indicator_of_mem e]
    rw [indicator_of_notMem (show x ∉ Y from e),disp,indicator_of_notMem e]
  rw [f,setIntegral_indicator my]
  exact D.line_le (D.op.measurableSet.inter my) inter_subset_left hu (fun _ h => h.2)
end

section
variable {n : ℕ} {Ω : Set (Space n)} {u : Space n → ℝ}

lemma energy_nn (Ω : Set (Space n)) (u : Space n → ℝ) : 0 ≤ energy Ω u :=
  integral_nonneg (fun _ => norm_nonneg _)

lemma Body.osc_estimate (D : Body Ω) (hu : Test u) (h : ℝ) :
    IntegrableOn (osc Ω u h) Ω ∧
    (∫ x in Ω, osc Ω u h x) ≤
      volume.real (Metric.ball (0:Space n) h) * (energy Ω u * h) := by
  let T := Metric.ball (0:Space n) h
  let G := Function.uncurry (disp Ω u)
  have ig : Integrable G ((volume.restrict Ω).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict]
    let V : Set (Space n × Space n) := (fun p => p.1+p.2) ⁻¹' Ω
    have vm : MeasurableSet V := D.op.measurableSet.preimage
      (continuous_fst.add continuous_snd).measurable
    have ca : Continuous (fun p : Space n × Space n => |u (p.1+p.2) - u p.1|) :=
      ((hu.smooth.continuous.comp (continuous_fst.add continuous_snd)).sub
        (hu.smooth.continuous.comp continuous_fst)).abs
    have e : G = V.indicator (fun p => |u (p.1+p.2) - u p.1|) := by
      funext p
      change Ω.indicator (fun y => |u y - u p.1|) (p.1+p.2) = _
      by_cases v : p.1+p.2 ∈ Ω
      · rw [indicator_of_mem v,indicator_of_mem (show p ∈ V from v)]
      · rw [indicator_of_notMem v,indicator_of_notMem (show p ∉ V from v)]
    rw [e]
    have k := D.bd.isCompact_closure.prod (isCompact_closedBall (0:Space n) h)
    exact ((ca.continuousOn.integrableOn_compact k).mono_set
      (prod_mono subset_closure Metric.ball_subset_closedBall)).indicator vm
  have e : osc Ω u h = fun x => ∫ v in T, disp Ω u x v := funext (osc_eq D u h)
  rw [e]
  refine ⟨ig.integral_prod_left,?_⟩
  rw [integral_integral_swap ig]
  have t : (volume : Measure (Space n)) T ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have z := setIntegral_mono_on (f:=fun v => ∫ x in Ω, disp Ω u x v)
    ig.integral_prod_right (integrableOn_const (C:=energy Ω u * h) t)
    Metric.isOpen_ball.measurableSet (fun v hv =>
      (D.disp_le hu v).trans (mul_le_mul_of_nonneg_left (show ‖v‖ < h by simpa [T,Metric.mem_ball] using hv).le
        (energy_nn _ _)))
  rw [setIntegral_const,smul_eq_mul] at z
  exact z
end

section
variable {n : ℕ} {Ω : Set (Space n)}

def bv (n : ℕ) (r : ℝ) := volume.real (Metric.ball (0:Space n) r)

lemma bv_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < bv n r :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume _ hr).ne'
    Metric.isBounded_ball.measure_lt_top.ne

lemma bv_mul {a : ℝ} (ha : 0 < a) (r : ℝ) (y : Space n) :
    volume.real (Metric.ball y (a*r)) = a^n * bv n r := by
  unfold bv
  rw [measureReal_def, Measure.addHaar_ball_mul_of_pos volume y ha r,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [Space,measureReal_def]

lemma Body.room (D : Body Ω) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Ω, ∀ h : ℝ, 0 < h → h ≤ 1 →
      c * bv n h ≤ volume.real (Ω ∩ Metric.ball x (h/2)) := by
  obtain ⟨R,rp,inc⟩ := Metric.isOpen_iff.mp D.op 0 D.pos
  let K := Metric.diam Ω + 1
  have dk : 0 ≤ Metric.diam Ω := Metric.diam_nonneg
  have kp : 1 ≤ K := by unfold K; linarith
  have k : 0 < K := by linarith
  have cp : 0 < R/(2*K) := by positivity
  refine ⟨(R/(2*K))^n, pow_pos cp _, ?_⟩
  intro x hx h hp hh
  let t := h/(2*K)
  have tp : 0 < t := by unfold t; positivity
  have tk : t*(2*K) = h := div_mul_cancel₀ _ (by positivity)
  have ts : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  let y := (1-t) • x
  rw [← bv_mul cp h y,show R/(2*K)*h = t*R by unfold t; ring]
  apply measureReal_mono _ (measure_ne_top_of_subset inter_subset_left D.fin)
  intro w hw
  let z := t⁻¹ • (w-y)
  have wz : w = (1-t) • x + t • z := by
    unfold z y
    rw [smul_inv_smul₀ tp.ne']
    abel
  have hz : z ∈ Ω := by
    apply inc
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr tp),
      inv_mul_lt_iff₀ tp,← dist_eq_norm]
    exact hw
  constructor
  · rw [wz]
    exact D.cv hx hz (sub_nonneg.mpr ts) tp.le (by ring)
  · rw [Metric.mem_ball,dist_eq_norm,wz,show (1-t) • x + t • z - x = t • (z-x) by module,
      norm_smul,Real.norm_eq_abs,abs_of_pos tp,← dist_eq_norm]
    have b : dist z x < K := (Metric.dist_le_diam_of_mem D.bd hz hx).trans_lt
      (by unfold K; linarith)
    linarith only [mul_lt_mul_of_pos_left b tp,tk]
end

section
variable {n : ℕ} {Ω : Set (Space n)} {u v : Space n → ℝ}

def cell (Ω : Set (Space n)) (h : ℝ) (y : Space n) := Ω ∩ Metric.ball y (h/2)
def sample (Ω : Set (Space n)) (h : ℝ) (y : Space n) (u : Space n → ℝ) :=
  ∫ z in cell Ω h y, u z

lemma Body.sample_range (D : Body Ω) (hu : Test u) (h : ℝ) (y : Space n) :
    sample Ω h y u ∈ Icc (0:ℝ) (volume.real Ω) := by
  refine ⟨integral_nonneg (fun z => (hu.range z).1),?_⟩
  unfold sample
  apply le_trans (setIntegral_mono_set (D.int hu.smooth.continuous)
    (.of_forall (fun z => (hu.range z).1)) (s:=cell Ω h y)
    (ae_of_all _ fun _ h => h.1)) _
  have k := setIntegral_mono_on (D.int hu.smooth.continuous)
      (integrableOn_const (C:=(1:ℝ)) D.fin) D.op.measurableSet (fun z _ => (hu.range z).2)
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using k

lemma Body.sample_dev (D : Body Ω) (hu : Test u) {h : ℝ} {x y : Space n}
    (hxy : x ∈ Metric.ball y (h/2)) :
    |volume.real (cell Ω h y) * u x - sample Ω h y u| ≤ osc Ω u h x := by
  have sub : cell Ω h y ⊆ Ω ∩ Metric.ball x h := by
    rintro z ⟨hz,hz'⟩
    exact ⟨hz,Metric.mem_ball.mpr (by linarith [dist_triangle z y x,dist_comm y x, Metric.mem_ball.mp hxy,Metric.mem_ball.mp hz'])⟩
  have cv : Continuous (fun z => |u z - u x|) := (hu.smooth.continuous.sub continuous_const).abs
  have fn : volume (cell Ω h y) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left D.fin
  rw [abs_sub_comm,sample,← smul_eq_mul,← setIntegral_const,
    ← integral_sub ((D.int hu.smooth.continuous).mono_set (show cell Ω h y ⊆ Ω from inter_subset_left))
      (integrableOn_const (C:=u x) fn)]
  exact (abs_integral_le_integral_abs).trans (setIntegral_mono_set
    ((D.int cv).mono_set inter_subset_left) (.of_forall (fun _ => abs_nonneg _))
      (ae_of_all _ fun z => @sub z))

def err₂ (Ω : Set (Space n)) (u v : Space n → ℝ) : ℝ := ∫ z in Ω, |u z - v z|

lemma Body.cell_control (D : Body Ω) (hu : Test u) (hv : Test v)
    {h c b : ℝ} (room : ∀ y ∈ Ω, c * bv n h ≤ volume.real (cell Ω h y))
    (near : ∀ x ∈ Ω, ∃ y ∈ Ω, x ∈ Metric.ball y (h/2) ∧
      |sample Ω h y u - sample Ω h y v| ≤ b) :
    c * bv n h * err₂ Ω u v ≤
      bv n h * (energy Ω u * h) + bv n h * (energy Ω v * h) + volume.real Ω * b := by
  obtain ⟨iu,eu⟩ := D.osc_estimate hu h
  obtain ⟨iv,ev⟩ := D.osc_estimate hv h
  have ij : IntegrableOn (fun x => |u x-v x|) Ω :=
    D.int (hu.smooth.continuous.sub hv.smooth.continuous).abs
  have i := integrableOn_const (C:=b) D.fin
  have e := setIntegral_mono_on (f:=fun x => c * bv n h * |u x - v x|)
    (g:=fun x => osc Ω u h x + osc Ω v h x + b)
    (ij.const_mul _) ((iu.add iv).add i) D.op.measurableSet (by
      intro x hx
      obtain ⟨y,hy,hxy,xy⟩ := near x hx
      apply (mul_le_mul_of_nonneg_right (room y hy) (abs_nonneg _)).trans
      rw [← abs_of_nonneg (measureReal_nonneg (μ:=volume) (s:=cell Ω h y)),
        ← abs_mul,mul_sub,abs_le]
      obtain ⟨pu,qu⟩ := abs_le.mp (D.sample_dev hu hxy)
      obtain ⟨pv,qv⟩ := abs_le.mp (D.sample_dev hv hxy)
      obtain ⟨px,qx⟩ := abs_le.mp xy
      constructor <;> linarith only [pu,qu,pv,qv,px,qx])
  rw [integral_const_mul,integral_add (f:=fun x => osc Ω u h x + osc Ω v h x)
    (iu.add iv) i,integral_add iu iv,setIntegral_const,smul_eq_mul] at e
  exact e.trans (add_le_add_left (add_le_add eu ev) _)
end

section
variable {n : ℕ} {Ω : Set (Space n)} {u : ℕ → Space n → ℝ}

/-- A single subsequence for all observations on all finite nets. -/
lemma Body.samples (D : Body Ω) (hu : ∀ i, Test (u i)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ h : ℝ, 0 < h →
      ∃ r : ℝ, 0 < r ∧ r ≤ h ∧ ∀ b : ℝ, 0 < b →
        ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ x ∈ Ω,
          ∃ y ∈ Ω, x ∈ Metric.ball y (r/2) ∧
            |sample Ω r y (u (σ i)) - sample Ω r y (u (σ j))| ≤ b := by
  let r (m : ℕ) := 1/((m:ℝ)+1)
  have rp (m) : 0 < r m := by unfold r; positivity
  have tb := D.bd.isCompact_closure.totallyBounded.subset subset_closure
  choose s sub fin cover using fun m =>
    Metric.finite_approx_of_totallyBounded tb (r m / 2) (half_pos (rp m))
  let I := Σ m : ℕ, ↥(s m)
  let (m : ℕ) : Finite (s m) := (fin m).to_subtype
  have : Countable I := by unfold I; infer_instance
  let F : ℕ → I → Icc (0:ℝ) (volume.real Ω) :=
    fun i a => ⟨_,D.sample_range (hu i) (r a.1) a.2.1⟩
  obtain ⟨f,σ,mono,hf⟩ := CompactSpace.tendsto_subseq F
  refine ⟨σ,mono,?_⟩
  intro h hp
  obtain ⟨m,hm⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hp)).exists
  refine ⟨r m,rp m,le_of_lt hm,?_⟩
  intro b bp
  have H (z : ↥(s m)) : ∀ᶠ i in atTop,
      |sample Ω (r m) z (u (σ i)) - (f ⟨m,z⟩).val| < b/2 := by
    have t := (continuous_subtype_val.tendsto _).comp
      ((tendsto_pi_nhds.mp hf) (⟨m,z⟩ : I))
    filter_upwards [Metric.tendsto_nhds.mp t _ (half_pos bp)] with i hi
    rw [Real.dist_eq] at hi
    exact hi
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Filter.eventually_all.mpr H)
  refine ⟨N,?_⟩
  intro i hi j hj x hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (cover m hx)
  refine ⟨y,sub m hy,hxy,?_⟩
  obtain ⟨a,c⟩ := abs_lt.mp (hN i hi ⟨y,hy⟩)
  obtain ⟨d,e⟩ := abs_lt.mp (hN j hj ⟨y,hy⟩)
  rw [abs_le]; constructor <;> linarith
end

section
variable {n : ℕ} {Ω : Set (Space n)} {u : ℕ → Space n → ℝ}

lemma Body.select (D : Body Ω) (hu : ∀ i, Test (u i))
    {K : ℝ} (kp : 0 < K) (hu' : ∀ i, energy Ω (u i) ≤ K) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, err₂ Ω (u (σ i)) (u (σ j)) < ε := by
  obtain ⟨σ,mono,obs⟩ := D.samples hu
  obtain ⟨c,cp,room⟩ := D.room
  refine ⟨σ,mono,?_⟩
  intro ε ep
  obtain ⟨r,rp,rh,grid⟩ := obs (min 1 (c*ε/(4*K))) (by positivity)
  have rs := rh.trans (min_le_left _ _)
  have rk := (le_div_iff₀ (by positivity : 0 < 4*K)).mp (rh.trans (min_le_right _ _))
  have vp := bv_pos rp n
  have mp : 0 < volume.real Ω + 1 := by positivity
  let b := (c*bv n r*ε/4)/(volume.real Ω+1)
  have bp : 0 < b := by unfold b; positivity
  have be : b*(volume.real Ω+1) = c*bv n r*ε/4 := div_mul_cancel₀ _ mp.ne'
  obtain ⟨N,hN⟩ := grid b bp
  refine ⟨N,?_⟩
  intro i hi j hj
  have le := D.cell_control (hu (σ i)) (hu (σ j)) (fun y hy => room y hy r rp rs)
    (hN i hi j hj)
  apply lt_of_mul_lt_mul_left _ (mul_pos cp vp).le
  apply lt_of_le_of_lt le
  have small (p : ℕ) : bv n r * (energy Ω (u p) * r) ≤ bv n r * (c*ε/4) :=
    mul_le_mul_of_nonneg_left (by linarith only [rk,mul_le_mul_of_nonneg_right (hu' p) rp.le]) vp.le
  linarith only [small (σ i),small (σ j),bp,be,mul_pos (mul_pos cp vp) ep]
end

section
variable {n : ℕ} {Ω : Set (Space n)} {u v : Space n → ℝ}

lemma l1_dist (iu : IntegrableOn u Ω volume) (iv : IntegrableOn v Ω volume) :
    dist (iu.toL1 u) (iv.toL1 v) = err₂ Ω u v := by
  rw [L1.dist_eq_integral_dist]
  exact integral_congr_ae (by
    filter_upwards [iu.coeFn_toL1,iv.coeFn_toL1] with x hx hy
    rw [hx,hy,Real.dist_eq])

lemma Body.l1_compact (D : Body Ω) {w : ℕ → Space n → ℝ} (hw : ∀ i, Test (w i))
    {K : ℝ} (kp : 0 < K) (hw' : ∀ i, energy Ω (w i) ≤ K) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ f : Space n → ℝ,
      Measurable f ∧ IntegrableOn f Ω ∧
      Tendsto (fun i => err₂ Ω (w (σ i)) f) atTop (𝓝 0) := by
  obtain ⟨σ,mono,hσ⟩ := D.select hw kp hw'
  have iw (i : ℕ) := D.int (hw i).smooth.continuous
  let F (i : ℕ) := (iw (σ i)).toL1 (w (σ i))
  have c : CauchySeq F := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨N,h⟩ := hσ ε hε
    exact ⟨N,fun i hi j hj => by unfold F; rw [l1_dist (iw _) (iw _)]; exact h i hi j hj⟩
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete c
  have ig := L1.integrable_coeFn g
  refine ⟨σ,mono,g,(Lp.stronglyMeasurable g).measurable,ig,?_⟩
  have k : Tendsto (fun i => dist (F i) g) atTop (𝓝 0) := by
    simpa using hg.dist (tendsto_const_nhds (x:=g))
  apply k.congr'
  exact .of_forall fun i => by
    have e := l1_dist (iw (σ i)) (show IntegrableOn g Ω volume from ig)
    rw [Integrable.toL1_coeFn] at e
    exact e

def rounded (Ω : Set (Space n)) (f : Space n → ℝ) := Ω ∩ {x | 1/2 < f x}

lemma round_le {E : Set (Space n)} {x : Space n} (hx : x ∈ Ω) (f : Space n → ℝ) :
    |f x - phase (rounded Ω f) x| ≤ |f x - phase E x| := by
  by_cases e : 1/2 < f x
  · have he : x ∈ rounded Ω f := ⟨hx,e⟩
    unfold phase
    rw [indicator_of_mem he]
    by_cases h : x ∈ E
    · rw [indicator_of_mem h]
    rw [indicator_of_notMem h,sub_zero,abs_of_pos (by linarith : 0 < f x)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have he : x ∉ rounded Ω f := fun h => e h.2
    unfold phase
    rw [indicator_of_notMem he]
    by_cases h : x ∈ E
    · rw [indicator_of_mem h,sub_zero,abs_of_neg (by linarith : f x-1 < 0)]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    rw [indicator_of_notMem h]
end

section
variable {n : ℕ} {Ω E : Set (Space n)} {u v f : Space n → ℝ}

lemma Body.phase_int (D : Body Ω) (he : MeasurableSet E) :
    IntegrableOn (phase E) Ω :=
  (integrableOn_const (C:=(1:ℝ)) D.fin).indicator he

lemma phase_vol (he : MeasurableSet E) (hs : E ⊆ Ω) :
    (∫ x in Ω, phase E x) = volume.real E := by
  rw [phase,setIntegral_indicator he,inter_eq_self_of_subset_right hs,
    setIntegral_const,smul_eq_mul,mul_one]

lemma err₂_tri (iu : IntegrableOn u Ω) (iv : IntegrableOn v Ω)
    (it : IntegrableOn f Ω) : err₂ Ω u f ≤ err₂ Ω u v + err₂ Ω v f := by
  rw [← l1_dist iu it,← l1_dist iu iv,← l1_dist iv it]
  exact dist_triangle _ _ _

lemma err₂_sym (Ω : Set (Space n)) (u v : Space n → ℝ) :
    err₂ Ω u v = err₂ Ω v u := by
  simp only [err₂,abs_sub_comm]

lemma Body.round_est (D : Body Ω) (iu : IntegrableOn u Ω)
    (if' : IntegrableOn f Ω) (mf : Measurable f) (he : MeasurableSet E) :
    err Ω (rounded Ω f) u ≤ 2 * err₂ Ω u f + err Ω E u := by
  have me : MeasurableSet (rounded Ω f) :=
    D.op.measurableSet.inter (measurableSet_lt measurable_const mf)
  have tr := err₂_tri iu if' (D.phase_int me)
  have tf := err₂_tri if' iu (D.phase_int he)
  have hi : err₂ Ω f (phase (rounded Ω f)) ≤ err₂ Ω f (phase E) :=
    setIntegral_mono_on ((if'.sub (D.phase_int me)).abs) ((if'.sub (D.phase_int he)).abs)
      D.op.measurableSet (fun _ hx => round_le hx _)
  rw [err₂_sym Ω f u] at tf
  change err₂ Ω u (phase (rounded Ω f)) ≤ 2 * err₂ Ω u f + err₂ Ω u (phase E)
  linarith

lemma Body.vol_est (D : Body Ω) (iu : IntegrableOn u Ω)
    (he : MeasurableSet E) (hs : E ⊆ Ω) :
    |(∫ x in Ω, u x) - volume.real E| ≤ err Ω E u := by
  rw [← phase_vol he hs,← integral_sub iu (D.phase_int he)]
  exact abs_integral_le_integral_abs

lemma Body.half_iff (D : Body Ω) (he : MeasurableSet E) (hs : E ⊆ Ω) :
    IsBisection Ω E ↔ volume.real E = volume.real Ω / 2 := by
  have fin := measure_ne_top_of_subset hs D.fin
  have h := ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨fin,fin⟩) D.fin
  rw [ENNReal.toReal_add fin fin] at h
  simp only [IsBisection,he,hs,true_and,← h,measureReal_def]
  constructor <;> intro hi <;> linarith
end

section
variable {n : ℕ} {Ω E : Set (Space n)} {P : ℝ}

/-- Least possible smooth relaxation among half-volume phases. -/
structure Best (Ω E : Set (Space n)) (P : ℝ) : Prop where
  half : IsBisection Ω E
  relax : Relax Ω E P
  least : ∀ F, IsBisection Ω F → ∀ s, Relax Ω F s → P ≤ s

lemma Relax.nonneg (h : Relax Ω E P) : 0 ≤ P := by
  by_contra! e
  obtain ⟨u,_,_,he⟩ := h (-P) (by linarith)
  linarith only [he,energy_nn Ω u]

lemma Best.lower (D : Body Ω) (h : Best Ω E P) (F : Set (Space n)) (hf : IsBisection Ω F) :
    ENNReal.ofReal P ≤ relativePerimeter Ω F := by
  by_cases ht : relativePerimeter Ω F = ⊤
  · rw [ht]; exact le_top
  have e := h.least F hf _ (relax_perimeter D hf.1 hf.2.1 ht)
  exact (ENNReal.ofReal_le_ofReal e).trans (ENNReal.ofReal_toReal ht).le

lemma Best.minimizing (D : Body Ω) (h : Best Ω E P)
    (e : relativePerimeter Ω E ≤ ENNReal.ofReal P) : IsMinimizing Ω E :=
  ⟨h.half,fun F hf => e.trans (h.lower D F hf)⟩

lemma Body.relax_limit (D : Body Ω) {w : ℕ → Space n → ℝ}
    (hw : ∀ i, Test (w i)) (hp : 0 ≤ P)
    (approx : ∀ i : ℕ, ∃ V, IsBisection Ω V ∧
      err Ω V (w i) < 1/((i:ℝ)+1) ∧ energy Ω (w i) < P + 1/((i:ℝ)+1)) :
    ∃ F, IsBisection Ω F ∧ Relax Ω F P := by
  have e (i : ℕ) : energy Ω (w i) ≤ P + 1 := by
    obtain ⟨_,_,_,k⟩ := approx i
    exact k.le.trans (add_le_add_right
      ((div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg (α:=ℝ) i)])) _)
  obtain ⟨σ,mono,f,mf,fi,lim⟩ := D.l1_compact hw (show 0 < P+1 by linarith) e
  let F := rounded Ω f
  have mF : MeasurableSet F := D.op.measurableSet.inter (measurableSet_lt measurable_const mf)
  have sF : F ⊆ Ω := inter_subset_left
  have t : Tendsto (fun i => 1/((σ i:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp mono.tendsto_atTop
  have ev (η : ℝ) (hη : 0 < η) : ∃ i, err Ω F (w i) < η ∧
      energy Ω (w i) < P+η ∧ 1/((i:ℝ)+1) < η := by
    have he := (show (0:ℝ) < η/4 by positivity)
    obtain ⟨i,li,ti⟩ := ((lim.eventually (gt_mem_nhds he)).and
      (t.eventually (gt_mem_nhds he))).exists
    obtain ⟨V,hV,ev,gv⟩ := approx (σ i)
    have k := D.round_est (D.int (hw (σ i)).smooth.continuous) fi mf hV.1
    change err Ω F (w (σ i)) ≤ _ at k
    exact ⟨σ i,by linarith,by linarith,by linarith⟩
  refine ⟨F,(D.half_iff mF sF).mpr ?_,fun η hη => ?_⟩
  · by_contra h
    have p := abs_pos.mpr (sub_ne_zero.mpr h)
    obtain ⟨i,gi,_,ti⟩ := ev _ (half_pos p)
    obtain ⟨V,hV,vi,_⟩ := approx i
    have eq := (D.half_iff hV.1 hV.2.1).mp hV
    have iu := D.int (hw i).smooth.continuous
    obtain ⟨fl,fr⟩ := abs_lt.mp ((D.vol_est iu mF sF).trans_lt gi)
    obtain ⟨vl,vr⟩ := abs_lt.mp ((D.vol_est iu hV.1 hV.2.1).trans_lt (vi.trans ti))
    rcases le_total (volume.real Ω / 2) (volume.real F) with z|z
    · rw [abs_of_nonneg (sub_nonneg.mpr z)] at fl vr
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr z)] at fr vl
      linarith
  · obtain ⟨i,hi,gi,_⟩ := ev η hη
    exact ⟨w i,hw i,hi,gi⟩

lemma Body.best (D : Body Ω) (he : IsBisection Ω E) (hP : Relax Ω E P) :
    ∃ F p, Best Ω F p := by
  let S := {s : ℝ | ∃ F, IsBisection Ω F ∧ Relax Ω F s}
  have ne : S.Nonempty := ⟨P,E,he,hP⟩
  have low : ∀ p ∈ S, 0 ≤ p := fun _ ⟨_,_,e⟩ => e.nonneg
  let p := sInf S
  have pp : 0 ≤ p := le_csInf ne low
  have ex (i : ℕ) : ∃ u, Test u ∧ ∃ V, IsBisection Ω V ∧
      err Ω V u < 1/((i:ℝ)+1) ∧ energy Ω u < p+1/((i:ℝ)+1) := by
    let a := (1/((i:ℝ)+1))/2
    have ap : 0 < a := by unfold a; positivity
    obtain ⟨s,⟨V,hV,h⟩,lt⟩ := exists_lt_of_csInf_lt ne (show sInf S < p+a from
      lt_add_of_pos_right p ap)
    obtain ⟨u,hu,eu,gu⟩ := h a ap
    change s < p+a at lt
    refine ⟨u,hu,V,hV,?_,?_⟩ <;> unfold a at * <;> linarith
  choose w hw h using ex
  obtain ⟨F,hF,e⟩ := D.relax_limit hw pp h
  exact ⟨F,p,hF,e,fun G hG s hs => csInf_le (show BddBelow S from ⟨0,low⟩)
    (show s ∈ S from ⟨G,hG,hs⟩)⟩
end

/- A rank-one volume correction supported inside the body. -/
section
variable {n : ℕ} {Ω E : Set (Space n)} {g : Space n → ℝ} {v : Space n} {t K : ℝ}

lemma det_slide (L : Space n →L[ℝ] ℝ) (w : Space n) :
    (ContinuousLinearMap.id ℝ (Space n) + L.smulRight w).det = 1 + L w := by
  let b := Module.finBasis ℝ (Space n)
  change LinearMap.det (LinearMap.id + (L.smulRight w).toLinearMap) = _
  rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id]
  have he : LinearMap.toMatrix b b (L.smulRight w).toLinearMap =
      Matrix.replicateCol Unit (fun i => b.repr w i) *
      Matrix.replicateRow Unit (fun i => L (b i)) := by
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.mul_apply, mul_comm]
  rw [he,Matrix.det_one_add_replicateCol_mul_replicateRow]
  have e := congrArg L (b.sum_repr w)
  simpa only [dotProduct, map_sum, map_smul, smul_eq_mul, mul_comm] using congrArg (fun r : ℝ => 1 + r) e

def slide (g : Space n → ℝ) (v : Space n) (t : ℝ) (x : Space n) :=
  x + g x • t • v

def speed (g : Space n → ℝ) (v : Space n) (x : Space n) := fderiv ℝ g x v

lemma slide_det (hg : ContDiff ℝ 1 g) (x : Space n) :
    (fderiv ℝ (slide g v t) x).det = 1 + t * speed g v x := by
  have a := (hasFDerivAt_id (𝕜:=ℝ) x).add
    (((hg.differentiable one_ne_zero x).hasFDerivAt).smul_const (t • v))
  unfold slide
  rw [show (fun y => y + g y • t • v) = id + (fun y => g y • t • v) from rfl,
    a.fderiv,det_slide,map_smul,smul_eq_mul]
  rfl
end

section
variable {n : ℕ} {g : Space n → ℝ} {v : Space n} {t K : ℝ}

structure Motion (g : Space n → ℝ) (v : Space n) (K : ℝ) : Prop where
  smooth : ContDiff ℝ 1 g
  pos : 0 < K
  lip : ∀ x y, |g x - g y| * ‖v‖ ≤ K * ‖x-y‖
  bound : ∀ x, |speed g v x| ≤ K

lemma motion_exists (hg : ContDiff ℝ 1 g) (cg : HasCompactSupport g) (v : Space n) :
    ∃ K, Motion g v K := by
  obtain ⟨C,b⟩ := (cg.fderiv ℝ).exists_bound_of_continuous (hg.continuous_fderiv one_ne_zero)
  have c := (norm_nonneg _).trans (b 0)
  have lip : LipschitzWith ⟨C,c⟩ g :=
    lipschitzWith_of_nnnorm_fderiv_le (hg.differentiable one_ne_zero) (fun x => b x)
  refine ⟨C*‖v‖+1,hg,by positivity,fun x y => ?_,fun x => ?_⟩
  · have l := lip.dist_le_mul x y
    rw [Real.dist_eq,dist_eq_norm] at l
    change |g x - g y| ≤ C * ‖x-y‖ at l
    nlinarith only [mul_le_mul_of_nonneg_right l (norm_nonneg v),norm_nonneg (x-y)]
  · rw [speed,← Real.norm_eq_abs]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (b x) (norm_nonneg v))).trans (by linarith)

lemma Motion.near (M : Motion g v K) (t : ℝ) (x y : Space n) :
    ‖slide g v t x - slide g v t y - (x-y)‖ ≤ |t| *K*‖x-y‖ := by
  rw [show slide g v t x - slide g v t y - (x-y) = (g x - g y) • t • v by
    unfold slide; rw [sub_smul]; abel, norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  nlinarith only [mul_le_mul_of_nonneg_left (M.lip x y) (abs_nonneg t)]

lemma Motion.jac (M : Motion g v K) (ht : |t| *K ≤ 1/2) (x : Space n) :
    0 < (fderiv ℝ (slide g v t) x).det ∧
    (fderiv ℝ (slide g v t) x).det ≤ 1+|t| *K := by
  rw [slide_det M.smooth]
  have b : |t * speed g v x| ≤ |t| * K := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (M.bound x) (abs_nonneg _)
  obtain ⟨l,r⟩ := abs_le.mp b
  constructor <;> linarith

lemma Motion.homeo (M : Motion g v K) (ht : |t| *K ≤ 1/2) :
    ∃ e : Space n ≃ₜ Space n, (e : Space n → Space n) = slide g v t := by
  let c : NNReal := ⟨|t| *K,mul_nonneg (abs_nonneg _) M.pos.le⟩
  let A := ContinuousLinearEquiv.refl ℝ (Space n)
  have a : ApproximatesLinearOn (slide g v t) A.toContinuousLinearMap univ c :=
    fun x _ y _ => M.near t x y
  have h : Subsingleton (Space n) ∨ c < ‖A.symm.toContinuousLinearMap‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial (Space n) with h|h
    · exact Or.inl h
    right
    change c < ‖ContinuousLinearMap.id ℝ (Space n)‖₊⁻¹
    rw [ContinuousLinearMap.nnnorm_id, inv_one]
    exact show |t| * K < (1:ℝ) by linarith
  exact ⟨a.toHomeomorph _ h,rfl⟩
end

section
variable {n : ℕ} {Ω E : Set (Space n)} {g : Space n → ℝ} {v : Space n} {t K : ℝ}
  {e : Space n ≃ₜ Space n}

lemma Motion.inverse (M : Motion g v K) (ht : |t| *K ≤ 1/2)
    (he : (e : Space n → Space n) = slide g v t) :
    ContDiff ℝ 1 e.symm ∧ ∀ y, ‖fderiv ℝ e.symm y‖ ≤ 1+2*(|t| *K) := by
  have ce : ContDiff ℝ 1 e := by
    rw [he]; exact contDiff_id.add (M.smooth.smul contDiff_const)
  have kp := mul_nonneg (abs_nonneg t) M.pos.le
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro y
    have nz : (fderiv ℝ e (e.symm y)).det ≠ 0 := by
      rw [he]; exact (M.jac ht _).1.ne'
    let L := (fderiv ℝ e (e.symm y)).toContinuousLinearEquivOfDetNeZero nz
    exact e.toOpenPartialHomeomorph.contDiffAt_symm (f₀':=L) (a:=y) (mem_univ y)
      ((ce.differentiable one_ne_zero _).hasFDerivAt) ce.contDiffAt
  · have lip : LipschitzWith ⟨1+2*(|t| *K),by positivity⟩ e.symm := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      have h := M.near t (e.symm x) (e.symm y)
      rw [← he,e.apply_symm_apply,e.apply_symm_apply,norm_sub_rev] at h
      have b := norm_sub_le (e.symm x - e.symm y - (x-y)) (-(x-y))
      rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at b
      rw [dist_eq_norm,dist_eq_norm]
      change _ ≤ (1+2*(|t| *K))*‖x-y‖
      nlinarith only [b,h,mul_le_mul_of_nonneg_left
        (show ‖e.symm x - e.symm y‖ ≤ 2*‖x-y‖ by
          linarith [mul_le_mul_of_nonneg_right ht (norm_nonneg (e.symm x - e.symm y))]) kp]
    exact fun _ => norm_fderiv_le_of_lipschitz ℝ lip

lemma Motion.change (M : Motion g v K) (ht : |t| *K ≤ 1/2)
    (he : (e : Space n → Space n) = slide g v t)
    (hE : MeasurableSet E) (f : Space n → ℝ) :
    (∫ y in e '' E, f y) = ∫ x in E, (1+t*speed g v x) * f (e x) := by
  have ce : ContDiff ℝ 1 e := by
    rw [he]; exact contDiff_id.add (M.smooth.smul contDiff_const)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hE
    (fun x _ => (ce.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
    e.injective.injOn]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul,he,abs_of_pos (M.jac ht x).1,slide_det M.smooth]

lemma Motion.image_vol (D : Body Ω) (M : Motion g v K) (ht : |t| *K ≤ 1/2)
    (he : (e : Space n → Space n) = slide g v t)
    (hE : MeasurableSet E) (sE : E ⊆ Ω) :
    volume.real (e '' E) = volume.real E + t * ∫ x in E, speed g v x := by
  have c : Continuous (speed g v) :=
    (M.smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h := M.change ht he hE (fun _ => 1)
  simp only [mul_one,setIntegral_const,smul_eq_mul] at h
  rw [h,integral_add (integrableOn_const (C:=(1:ℝ)) (μ:=volume) (measure_ne_top_of_subset sE D.fin))
    (((D.int c).mono_set sE).const_mul t),integral_const_mul,setIntegral_const,smul_eq_mul,mul_one]
end

section
variable {n : ℕ} {Ω E : Set (Space n)} {g : Space n → ℝ} {v : Space n} {t K : ℝ}
  {e : Space n ≃ₜ Space n}

lemma slide_preserves (h : ∀ x, x ∉ Ω → g x = 0)
    (he : (e : Space n → Space n) = slide g v t) : e '' Ω = Ω := by
  have fixed (x) (hx : x ∉ Ω) : e x = x := by simp [he,slide,h x hx]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_contra hy
    exact hy ((e.injective (fixed (e x) hy)).symm ▸ hx)
  · intro hy
    refine ⟨e.symm y,?_,e.apply_symm_apply y⟩
    by_contra h'
    have a := fixed (e.symm y) h'
    rw [e.apply_symm_apply] at a
    exact h' (a ▸ hy)

lemma Motion.move (D : Body Ω) (M : Motion g v K) (ht : |t| *K ≤ 1/2)
    (he : (e : Space n → Space n) = slide g v t)
    (pres : e '' Ω = Ω) (hE : MeasurableSet E) {u : Space n → ℝ} (hu : Test u) :
    Test (u ∘ e.symm) ∧ err Ω (e '' E) (u ∘ e.symm) ≤ 2 * err Ω E u ∧
    energy Ω (u ∘ e.symm) ≤ (1+4*(|t| *K)) * energy Ω u := by
  obtain ⟨cs,bs⟩ := M.inverse ht he
  have cg : Continuous (speed g v) :=
    (M.smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hJ : Continuous (fun x => 1+t*speed g v x) := continuous_const.add (continuous_const.mul cg)
  have a (f : Space n → ℝ) := M.change ht he D.op.measurableSet f
  simp only [pres] at a
  have ce := hu.smooth.comp cs
  refine ⟨⟨ce,fun x => hu.range _⟩,?_,?_⟩
  · unfold err
    rw [a,← integral_const_mul]
    have eq (x) : phase (e '' E) (e x) = phase E x := by
      by_cases h : x ∈ E <;> simp [phase,e.injective.mem_set_image,h]
    simp only [Function.comp_apply,e.symm_apply_apply,eq]
    have iu := D.int_err hE hu
    apply setIntegral_mono_on _ (iu.const_mul 2) D.op.measurableSet
    · intro x _
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      have b := (M.jac ht x).2
      rw [slide_det M.smooth] at b
      linarith
    · apply iu.bdd_mul (c:=2) hJ.aestronglyMeasurable
      filter_upwards with x
      obtain ⟨jp,jb⟩ := M.jac ht x
      rw [slide_det M.smooth] at jp jb
      rw [Real.norm_eq_abs,abs_of_pos jp]
      linarith
  · unfold energy
    rw [a,← integral_const_mul]
    have ci : Continuous (fun x => (1+t*speed g v x) * ‖fderiv ℝ (u ∘ e.symm) (e x)‖) :=
      hJ.mul (((ce.continuous_fderiv one_ne_zero).comp e.continuous).norm)
    apply setIntegral_mono_on (D.int ci) ((D.int hu.cgrad).const_mul _) D.op.measurableSet
    intro x _
    obtain ⟨jp,jb⟩ := M.jac ht x
    rw [slide_det M.smooth] at jp jb
    rw [fderiv_comp _ (hu.smooth.differentiable one_ne_zero _) (cs.differentiable one_ne_zero _),
      e.symm_apply_apply]
    have kp := mul_nonneg (abs_nonneg t) M.pos.le
    calc
      _ ≤ (1+|t| *K) * (‖fderiv ℝ u x‖ * (1 + 2*(|t| *K))) :=
        mul_le_mul jb ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (bs _) (norm_nonneg _))) (norm_nonneg _) (by positivity)
      _ = ((1+|t| *K)*(1 + 2*(|t| *K))) * ‖fderiv ℝ u x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left ht kp]) (norm_nonneg _)
end

section
variable {n : ℕ} {Ω E : Set (Space n)}

def kernel (n i : ℕ) : ContDiffBump (0 : Space n) :=
  ⟨(1/((i:ℝ)+1))/2, 1/((i:ℝ)+1), by positivity, by
    have : (0:ℝ) < 1/((i:ℝ)+1) := by positivity
    linarith⟩

lemma kernel_small (n : ℕ) : Tendsto (fun i => (kernel n i).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

lemma Body.vol_pos (D : Body Ω) : 0 < volume.real Ω :=
  ENNReal.toReal_pos (D.op.measure_pos volume ⟨0,D.pos⟩).ne' D.fin

open scoped Convolution in
lemma Body.bump_samples (D : Body Ω) (h : IsBisection Ω E) :
    ∃ (x y : Space n) (b : ContDiffBump (0:Space n)),
      Metric.ball x b.rOut ⊆ Ω ∧ Metric.ball y b.rOut ⊆ Ω ∧
      (∫ z in E, b (x-z)) ≠ ∫ z in E, b (y-z) := by
  have hv := (D.half_iff h.1 h.2.1).mp h
  have ep : volume E ≠ 0 := by
    have : 0 < volume.real E := by linarith [D.vol_pos]
    exact fun H => by simp [measureReal_def,H] at this
  have fp : volume (Ω \ E) ≠ 0 := by
    have : 0 < volume.real (Ω \ E) := by
      rw [measureReal_sdiff h.2.1 h.1 D.fin]; linarith [D.vol_pos]
    exact fun H => by simp [measureReal_def,H] at this
  have hi : Integrable (phase E) :=
    (integrableOn_const (C:=(1:ℝ)) (measure_ne_top_of_subset h.2.1 D.fin)).integrable_indicator h.1
  have lim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ:=kernel n) (K:=2) (kernel_small n) (.of_forall (fun i => by simp [kernel]; linarith))
    hi.locallyIntegrable
  obtain ⟨x,hx,tx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae ep (ae_restrict_of_ae lim)
  obtain ⟨y,hy,ty⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae fp (ae_restrict_of_ae lim)
  obtain ⟨r,rp,rx⟩ := Metric.isOpen_iff.mp D.op x (h.2.1 hx)
  obtain ⟨s,sp,sy⟩ := Metric.isOpen_iff.mp D.op y hy.1
  have lt : phase E y < phase E x := by simp [phase,hx,hy.2]
  obtain ⟨i,li,ri,si⟩ := ((ty.eventually_lt tx lt).and
    (((kernel_small n).eventually (gt_mem_nhds rp)).and
     ((kernel_small n).eventually (gt_mem_nhds sp)))).exists
  refine ⟨x,y,kernel n i,(Metric.ball_subset_ball ri.le).trans rx,
    (Metric.ball_subset_ball si.le).trans sy,?_⟩
  have val (w : Space n) :
      ((kernel n i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] phase E) w =
      (∫ z in E, kernel n i (w-z)) / ∫ z, kernel n i z := by
    rw [convolution_eq_swap,← integral_div]
    rw [← integral_indicator h.1]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ E <;>
      simp [phase,hz,ContDiffBump.normed_def]
  rw [val,val] at li
  intro eq
  rw [eq] at li
  exact lt_irrefl _ li
end

section
variable {n : ℕ} {Ω E : Set (Space n)}

lemma Body.pick_speed (D : Body Ω) (h : IsBisection Ω E) :
    ∃ g v K, Motion g v K ∧ (∀ z, z ∉ Ω → g z = 0) ∧ (∫ z in E, speed g v z) ≠ 0 := by
  obtain ⟨x,y,b,bx,by',ne⟩ := D.bump_samples h
  let u (z : Space n) := b (y-z)
  let v := y-x
  have hu : Test u := ⟨(b.contDiff (n:=1)).comp (contDiff_const.sub contDiff_id),
    fun _ => ⟨b.nonneg,b.le_one⟩⟩
  let G (z : Space n) (t : ℝ) := (fderiv ℝ u (z+t • v)) v
  have cg : Continuous (Function.uncurry G) := by
    apply ((hu.smooth.continuous_fderiv one_ne_zero).comp _).clm_apply continuous_const
    fun_prop
  have ig : Integrable (Function.uncurry G)
      ((volume.restrict E).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (cg.continuousOn.integrableOn_compact (D.bd.isCompact_closure.prod
      (isCompact_Icc (a:=(0:ℝ)) (b:=1)))).mono_set
      (prod_mono (h.2.1.trans subset_closure) Ioc_subset_Icc_self)
  have nz : (∫ t in Ioc (0:ℝ) 1, ∫ z in E, G z t) ≠ 0 := by
    rw [← integral_integral_swap ig]
    have eq (z : Space n) : (∫ t in Ioc (0:ℝ) 1, G z t) = b (x-z) - b (y-z) := by
      rw [show (∫ t in Ioc (0:ℝ) 1, G z t) = u (z+v)-u z from segment_integral hu z v]
      unfold u v; rw [show y-(z+(y-x)) = x-z by abel]
    simp_rw [eq]
    have ib (a : Space n) : IntegrableOn (fun z => b (a-z)) E :=
      (D.int (f:=fun z => b (a-z)) (b.continuous.comp (continuous_const.sub continuous_id'))).mono_set h.2.1
    rw [integral_sub (ib x) (ib y)]
    exact sub_ne_zero.mpr ne
  obtain ⟨t,ht,nt⟩ : ∃ t ∈ Ioc (0:ℝ) 1, (∫ z in E, G z t) ≠ 0 := by
    by_contra! he
    exact nz (setIntegral_eq_zero_of_forall_eq_zero he)
  let g (z : Space n) := u (z+t • v)
  have sm : ContDiff ℝ 1 g := hu.smooth.comp (contDiff_id.add contDiff_const)
  have supp (z) (hz : z ∉ Ω) : g z = 0 := by
    apply b.zero_of_le_dist
    rw [dist_zero_right]
    by_contra! lb
    let a := y - (z+t • v)
    have mem (p : Space n) : p-a ∈ Metric.ball p b.rOut := by
      rw [Metric.mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
      exact lb
    apply hz
    have hv := D.cv (by' (mem y)) (bx (mem x)) (sub_nonneg.mpr ht.2) ht.1.le
      (show 1-t+t=1 by ring)
    rwa [show (1-t) • (y-a) + t • (x-a) = z by unfold a v; module] at hv
  have c : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
    D.bd.isCompact_closure (fun z hz => subset_closure (by
      by_contra hn; exact hz (supp z hn)))
  obtain ⟨K,M⟩ := motion_exists sm c v
  refine ⟨g,v,K,M,supp,?_⟩
  have eq (z) : speed g v z = G z t := by
    have hf := (hu.smooth.differentiable one_ne_zero (z+t • v)).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜:=ℝ) z).add_const (t • v))
    unfold speed g
    rw [show (fun z => u (z+t • v)) = u ∘ (fun z => id z + t • v) from rfl,hf.fderiv]
    rfl
  simp_rw [eq]
  exact nt
end

section
variable {n : ℕ} {Ω E F : Set (Space n)} {g : Space n → ℝ} {v : Space n}
  {t K P s : ℝ} {e : Space n ≃ₜ Space n}

lemma Motion.relax (D : Body Ω) (M : Motion g v K) (ht : |t| * K ≤ 1/2)
    (he : (e : Space n → Space n) = slide g v t)
    (pres : e '' Ω = Ω) (hF : MeasurableSet F) (h : Relax Ω F s) :
    Relax Ω (e '' F) ((1+4*(|t| * K))*s) := by
  intro η hη
  obtain ⟨u,hu,eu,gu⟩ := h (η/4) (by positivity)
  obtain ⟨hw,ew,gw⟩ := M.move D ht he pres hF hu
  have k := M.pos
  refine ⟨_,hw,by linarith,?_⟩
  nlinarith only [gw,hη,mul_le_mul_of_nonneg_right ht hη.le,
    mul_lt_mul_of_pos_left gu (show 0 < 1+4*(|t| * K) by positivity)]

lemma Best.adjust (D : Body Ω) (h : Best Ω E P)
    (M : Motion g v K) (supp : ∀ z, z ∉ Ω → g z = 0)
    (hf : MeasurableSet F) (sf : F ⊆ Ω) (r : Relax Ω F s)
    (ht : |t| * K ≤ 1/2)
    (mass : t * (∫ x in F, speed g v x) = volume.real E - volume.real F) :
    P ≤ (1+4*(|t| * K))*s := by
  obtain ⟨e,he⟩ := M.homeo ht
  have pres := slide_preserves supp he
  have sub : e '' F ⊆ Ω := (image_mono sf).trans pres.subset
  have meas : MeasurableSet (e '' F) := e.measurableEmbedding.measurableSet_image' hf
  apply h.least _ ((D.half_iff meas sub).mpr ?_) _ (M.relax D ht he pres hf r)
  rw [M.image_vol D ht he hf sf,mass,(D.half_iff h.half.1 h.half.2.1).mp h.half]
  ring

lemma Motion.lost (D : Body Ω) (M : Motion g v K)
    (me : MeasurableSet E) (se : E ⊆ Ω) (mf : MeasurableSet F) (sf : F ⊆ E) :
    |(∫ x in E, speed g v x) - ∫ x in F, speed g v x| ≤
      (volume.real E - volume.real F) * K := by
  have c : Continuous (speed g v) :=
    (M.smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i := (D.int c).mono_set se
  rw [← setIntegral_sdiff mf i sf, ← measureReal_sdiff sf mf (measure_ne_top_of_subset se D.fin),
    ← smul_eq_mul,← setIntegral_const]
  apply abs_integral_le_integral_abs.trans
  exact setIntegral_mono_on (i.mono_set sdiff_subset).abs
    (integrableOn_const (measure_ne_top_of_subset (sdiff_subset.trans se) D.fin))
    (me.diff mf) (fun x _ => M.bound x)
end

section
variable {n : ℕ} {Ω E : Set (Space n)} {P : ℝ}

/-- Deleting a small part of the minimum saves at most a constant times its volume. -/
lemma Best.deletion (D : Body Ω) (h : Best Ω E P) :
    ∃ L : ℝ, 0 < L ∧ ∀ F ⊆ E, MeasurableSet F → ∀ s, Relax Ω F s →
      P ≤ s + L * (volume.real E - volume.real F) := by
  obtain ⟨g,v,K,M,supp,nz⟩ := D.pick_speed h.half
  let a := |∫ x in E, speed g v x|
  have ap : 0 < a := abs_pos.mpr nz
  have kp := M.pos
  have pn := h.relax.nonneg
  refine ⟨8*K*(P+1)/a,by positivity,?_⟩
  intro F sf mf s r
  let q := volume.real E - volume.real F
  have qn : 0 ≤ q := sub_nonneg.mpr (measureReal_mono sf
    (measure_ne_top_of_subset h.half.2.1 D.fin))
  change P ≤ s + 8*K*(P+1)/a*q
  rw [← sub_le_iff_le_add',div_mul_eq_mul_div,le_div_iff₀ ap]
  by_cases ls : P ≤ s
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ls) ap.le).trans (by positivity)
  have sn := r.nonneg
  by_cases big : a ≤ 4*K*q
  · nlinarith only [mul_le_mul_of_nonneg_left big pn,mul_nonneg sn ap.le,
      mul_nonneg kp.le qn,mul_nonneg (mul_nonneg kp.le qn) pn]
  let b := ∫ x in F, speed g v x
  have ab : a ≤ q*K + |b| := sub_le_iff_le_add.mp
    ((abs_sub_abs_le_abs_sub _ _).trans (M.lost D h.half.1 h.half.2.1 mf sf))
  have bp : 0 < |b| := by nlinarith
  have bn := abs_pos.mp bp
  let t := q/b
  have eq : |t| * |b| = q := by rw [← abs_mul,div_mul_cancel₀ q bn,abs_of_nonneg qn]
  have small : |t| * K ≤ 1/2 := by
    apply le_of_mul_le_mul_right _ bp
    nlinarith [congrArg (fun r => K*r) eq]
  have adj := h.adjust D M supp mf (sf.trans h.half.2.1) r small (div_mul_cancel₀ q bn)
  have ba : |t| * a ≤ 2*q := by
    nlinarith only [mul_le_mul_of_nonneg_left
      (show a ≤ 2*|b| by nlinarith) (abs_nonneg t),eq]
  have sp : s ≤ P+1 := by linarith
  have sa := mul_le_mul_of_nonneg_left ba (mul_nonneg kp.le sn)
  nlinarith only [mul_le_mul_of_nonneg_right adj ap.le,sa,
    mul_le_mul_of_nonneg_left sp (mul_nonneg kp.le qn)]
end

section
variable {n : ℕ} {Ω F : Set (Space n)} {h c s : ℝ} {u : Space n → ℝ}

lemma Body.test_mass (D : Body Ω) (hu : Test u) (hf : MeasurableSet F) (sf : F ⊆ Ω)
    (hp : 0 < h) (cp : 0 < c)
    (room : ∀ x ∈ Ω, c * bv n h ≤ volume.real (cell Ω h x)) :
    c*bv n h * (volume.real F - err Ω F u) ≤
      volume.real F * (volume.real F + err Ω F u) + bv n h * (energy Ω u * h) := by
  obtain ⟨io,eo⟩ := D.osc_estimate hu h
  have iu := D.int hu.smooth.continuous
  have a : volume.real F - err Ω F u ≤ ∫ x in F, u x := by
    have e := setIntegral_mono_set (s:=F) (D.int_err hf hu)
      (.of_forall fun _ => abs_nonneg _) (ae_of_all _ fun _ => @sf _)
    have b : |(∫ x in F, u x) - volume.real F| ≤ ∫ x in F, |u x - phase F x| := by
      rw [← phase_vol hf (Subset.rfl : F ⊆ F),← integral_sub (iu.mono_set sf)
        ((D.phase_int hf).mono_set sf)]
      exact abs_integral_le_integral_abs
    unfold err
    linarith [(abs_le.mp b).1]
  have vp := bv_pos hp n
  have fi := measure_ne_top_of_subset sf D.fin
  calc
    _ ≤ c*bv n h * (∫ x in F, u x) := mul_le_mul_of_nonneg_left a (by positivity)
    _ = ∫ x in F, c*bv n h * u x := (integral_const_mul _ _).symm
    _ ≤ ∫ x in F, volume.real F + err Ω F u + osc Ω u h x := by
      apply setIntegral_mono_on ((iu.mono_set sf).const_mul _)
        ((integrableOn_const fi).add (io.mono_set sf)) hf
      intro x hx
      have k := (abs_le.mp (D.sample_dev hu (Metric.mem_ball_self (x:=x)
        (half_pos hp)))).2
      have l := setIntegral_mono_set iu (.of_forall fun y => (hu.range y).1)
        (s:=cell Ω h x) (ae_of_all _ fun _ h => h.1)
      change sample Ω h x u ≤ _ at l
      have m := (abs_le.mp (D.vol_est iu hf sf)).2
      change c*bv n h * u x ≤ volume.real F + err Ω F u + osc Ω u h x
      linarith only [k,l,m,mul_le_mul_of_nonneg_right (room x (sf hx)) (hu.range x).1]
    _ ≤ _ := by
      rw [integral_add (integrableOn_const (C:=volume.real F+err Ω F u) fi) (io.mono_set sf),
        setIntegral_const,smul_eq_mul]
      apply add_le_add_right
      exact (setIntegral_mono_set io (.of_forall fun _ => integral_nonneg
        (fun _ => abs_nonneg _)) (ae_of_all _ fun _ => @sf _)).trans eo

lemma Body.small_mass (D : Body Ω) (hf : MeasurableSet F) (sf : F ⊆ Ω)
    (hp : 0 < h) (cp : 0 < c)
    (room : ∀ x ∈ Ω, c * bv n h ≤ volume.real (cell Ω h x))
    (sm : 2 * volume.real F ≤ c * bv n h) (r : Relax Ω F s) :
    c * volume.real F ≤ 2 * h * s := by
  have vp := bv_pos hp n
  have vn := measureReal_nonneg (μ:=volume) (s:=F)
  have raw : c*bv n h * volume.real F ≤ volume.real F * volume.real F + bv n h * (s*h) := by
    by_contra! bad
    let k := volume.real F + c*bv n h + bv n h*h
    have kp : 0 < k := by unfold k; positivity
    obtain ⟨δ,dp,lt⟩ := exists_between (div_pos (sub_pos.mpr bad) kp)
    obtain ⟨u,hu,eu,gu⟩ := r δ dp
    have b := D.test_mass hu hf sf hp cp room
    have le := (lt_div_iff₀ kp).mp lt
    unfold k at le
    linarith only [le,b,mul_le_mul_of_nonneg_left eu.le vn,
      mul_le_mul_of_nonneg_left eu.le (mul_pos cp vp).le,
      mul_le_mul_of_nonneg_left gu.le (mul_pos vp hp).le]
  apply le_of_mul_le_mul_left _ vp
  linarith only [raw,mul_le_mul_of_nonneg_left sm vn]
end

section
variable {n : ℕ} {Ω : Set (Space n)} {u w : Space n → ℝ}

def rest (w : Space n → ℝ) (x : Space n) := 1-w x

lemma Test.rest (hw : Test w) : Test (Jerison.rest w) := by
  refine ⟨contDiff_const.sub hw.smooth,fun x => ?_⟩
  obtain ⟨l,r⟩ := hw.range x
  exact ⟨sub_nonneg.mpr r,sub_le_self _ l⟩

lemma Test.mul (hu : Test u) (hw : Test w) : Test (u*w) :=
  ⟨hu.smooth.mul hw.smooth,fun x => ⟨mul_nonneg (hu.range x).1 (hw.range x).1,
    mul_le_one₀ (hu.range x).2 (hw.range x).1 (hw.range x).2⟩⟩

lemma Test.mul_grad (hu : Test u) (hw : Test w) (x : Space n) :
    ‖fderiv ℝ (u*w) x‖ ≤ u x * ‖fderiv ℝ w x‖ + w x * ‖fderiv ℝ u x‖ := by
  rw [fderiv_mul (hu.smooth.differentiable one_ne_zero x) (hw.smooth.differentiable one_ne_zero x)]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hu.range x).1,
    abs_of_nonneg (hw.range x).1]

lemma Body.split_grad (D : Body Ω) (hu : Test u) (hw : Test w) :
    energy Ω (u*w) + energy Ω (u*rest w) ≤
      energy Ω u + 2 * ∫ x in Ω, u x * ‖fderiv ℝ w x‖ := by
  have i : IntegrableOn (fun x => u x * ‖fderiv ℝ w x‖) Ω := D.int (hu.smooth.continuous.mul hw.cgrad)
  unfold energy
  rw [← integral_add (D.int (hu.mul hw).cgrad) (D.int (hu.mul hw.rest).cgrad),
    ← integral_const_mul,← integral_add (D.int hu.cgrad)
      (i.const_mul 2)]
  apply setIntegral_mono_on ((D.int (hu.mul hw).cgrad).add (D.int (hu.mul hw.rest).cgrad))
    ((D.int hu.cgrad).add (i.const_mul 2))
    D.op.measurableSet
  intro x _
  simp only [Pi.add_apply]
  have b := hu.mul_grad hw.rest x
  unfold rest at b
  rw [fderiv_const_sub, norm_neg] at b
  unfold rest
  linarith only [b,hu.mul_grad hw x]
end

section
variable {n : ℕ} {Ω E Y Z : Set (Space n)} {u w : Space n → ℝ}

lemma Body.layer (D : Body Ω) (hu : Test u) (hE : MeasurableSet E)
    {S : Set (Space n)} (ms : MeasurableSet S) (sub : S ⊆ Ω) {f : Space n → ℝ}
    (fi : IntegrableOn f Ω) {b : ℝ} (_bn : 0 ≤ b)
    (le : ∀ x, f x ≤ b * (|u x-phase E x| + phase S x)) :
    (∫ x in Ω, f x) ≤ b * (err Ω E u + volume.real S)
    := by
  have i := D.int_err hE hu
  have j := D.phase_int ms
  apply (setIntegral_mono_on fi ((i.add j).const_mul b) D.op.measurableSet (fun x _ => le x)).trans
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add i j,phase_vol ms sub]
  exact le_rfl

lemma Body.split_err (D : Body Ω) (hu : Test u) (hw : Test w)
    (mE : MeasurableSet E) (sE : E ⊆ Ω) (mY : MeasurableSet Y) (mZ : MeasurableSet Z)
    (sy : ∀ x ∈ Y, w x = 1) (sz : ∀ x ∉ Z, w x = 0) :
    err Ω (E ∩ Y) (u*w) ≤ err Ω E u + volume.real (E ∩ (Z \ Y)) ∧
    err Ω (E \ Y) (u*rest w) ≤ err Ω E u + volume.real (E ∩ (Z \ Y)) := by
  have ms := mE.inter (mZ.diff mY)
  have sub : E ∩ (Z \ Y) ⊆ Ω := inter_subset_left.trans sE
  constructor
  · rw [← one_mul (err Ω E u + _)]
    apply D.layer hu mE ms sub (D.int_err (mE.inter mY) (hu.mul hw)) zero_le_one
    intro x
    obtain ⟨a,b⟩ := hu.range x
    obtain ⟨p,q⟩ := hw.range x
    by_cases e : x ∈ E
    · by_cases y : x ∈ Y
      · simp [phase,e,y,sy x y]
      by_cases z : x ∈ Z
      · simp [phase,e,y,z,abs_of_nonneg (mul_nonneg a p)]
        linarith [mul_le_one₀ b p q,abs_nonneg (u x - 1)]
      simp [phase,e,y,z,sz x z]
    simpa [phase,e,abs_of_nonneg (mul_nonneg a p),abs_of_nonneg a] using
      mul_le_of_le_one_right a q
  · rw [← one_mul (err Ω E u + _)]
    apply D.layer hu mE ms sub (D.int_err (mE.diff mY) (hu.mul hw.rest)) zero_le_one
    intro x
    obtain ⟨a,b⟩ := hu.range x
    obtain ⟨p,q⟩ := hw.rest.range x
    by_cases e : x ∈ E
    · by_cases y : x ∈ Y
      · simp [phase,e,y,rest,sy x y]
      by_cases z : x ∈ Z
      · simp only [phase,Pi.mul_apply,indicator_of_mem e,
          indicator_of_mem (show x ∈ E \ Y from ⟨e,y⟩),
          indicator_of_mem (show x ∈ E ∩ (Z \ Y) from ⟨e,z,y⟩),one_mul]
        rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_one₀ b p q))]
        linarith [mul_nonneg a p,abs_nonneg (u x-1)]
      simp [phase,e,y,z,rest,sz x z]
    simpa [phase,e,abs_of_nonneg (mul_nonneg a p),abs_of_nonneg a] using
      mul_le_of_le_one_right a q
end

section
variable {n : ℕ} {Ω E Y Z : Set (Space n)} {u w : Space n → ℝ}

lemma Body.split_cost (D : Body Ω) (hu : Test u) (hw : Test w)
    (mE : MeasurableSet E) (sE : E ⊆ Ω) (mY : MeasurableSet Y) (mZ : MeasurableSet Z)
    (sy : ∀ x ∈ Y, w x = 1) (sz : ∀ x ∉ Z, w x = 0)
    {b : ℝ} (bn : 0 ≤ b) (bound : ∀ x, ‖fderiv ℝ w x‖ ≤ b) :
    energy Ω (u*w) + energy Ω (u*rest w) ≤
      energy Ω u + 2 * (b * (err Ω E u + volume.real (E ∩ (Z \ Y)))) := by
  apply (D.split_grad hu hw).trans
  gcongr
  apply D.layer hu mE (mE.inter (mZ.diff mY)) (inter_subset_left.trans sE)
    (D.int (hu.smooth.continuous.mul hw.cgrad)) bn
  intro x
  simp only [Pi.mul_apply]
  have a := (hu.range x).1
  have nn (S : Set (Space n)) : 0 ≤ phase S x :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases r : w x = 0 ∨ w x = 1
  · rw [phase_flat hw.range r,norm_zero,mul_zero]
    exact mul_nonneg bn (add_nonneg (abs_nonneg _) (nn _))
  have y : x ∉ Y := fun h => r (Or.inr (sy x h))
  have z : x ∈ Z := by by_contra hz; exact r (Or.inl (sz x hz))
  rw [mul_comm (u x)]
  apply mul_le_mul (bound x) _ a bn
  by_cases e : x ∈ E
  · simp [phase,e,y,z]
    linarith [(hu.range x).2, abs_nonneg (u x-1)]
  simp [phase,e,abs_of_nonneg a]

lemma lower_test {a : ℝ} (low : ∀ p, Relax Ω E p → a ≤ p)
    {ε : ℝ} (ep : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∀ u, Test u → err Ω E u < η →
      a - ε ≤ energy Ω u := by
  by_contra! bad
  have r : Relax Ω E (a-ε) := by
    intro η hp
    obtain ⟨u,hu,e,b⟩ := bad η hp
    exact ⟨u,hu,e,by linarith⟩
  linarith [low _ r]
end

section
variable {n : ℕ} {Ω E : Set (Space n)} {r R : ℝ}

def ballMass (E : Set (Space n)) (x : Space n) (r : ℝ) := volume.real (E ∩ Metric.ball x r)

lemma mass_mono (fin : volume E ≠ ⊤) (x : Space n) : Monotone (ballMass E x) :=
  fun _ _ h => measureReal_mono (inter_subset_inter_right _ (Metric.ball_subset_ball h))
    (measure_ne_top_of_subset inter_subset_left fin)

lemma mass_cont (fin : volume E ≠ ⊤) (x : Space n) (rp : 0 < r) :
    ContinuousAt (ballMass E x) r := by
  have eq : ballMass E x = fun a => ∫ z in E, phase (Metric.ball x a) z := by
    funext a
    rw [phase,setIntegral_indicator Metric.isOpen_ball.measurableSet,setIntegral_const,
      smul_eq_mul,mul_one]; rfl
  rw [eq]
  apply continuousAt_of_dominated (F:=fun a => phase (Metric.ball x a))
    (bound:=fun _ => (1:ℝ))
  · exact .of_forall fun _ => (measurable_const.indicator
      Metric.isOpen_ball.measurableSet).aestronglyMeasurable
  · refine .of_forall (fun a => .of_forall fun z => ?_)
    by_cases hz : z ∈ Metric.ball x a <;> simp [phase,hz]
  · exact integrableOn_const fin
  · apply ae_restrict_of_ae
    have ne : ∀ᵐ z ∂volume, dist z x ≠ r :=
      ae_iff.mpr (by simpa [Metric.sphere] using Measure.addHaar_sphere_of_ne_zero volume x rp.ne')
    filter_upwards [ne] with z hz
    rcases lt_or_gt_of_ne hz with h|h
    · apply (continuousAt_const (y:=(1:ℝ))).congr
      filter_upwards [lt_mem_nhds h] with a ha
      exact (indicator_of_mem (show z ∈ Metric.ball x a from ha) (fun _ => (1:ℝ))).symm
    · apply (continuousAt_const (y:=(0:ℝ))).congr
      filter_upwards [gt_mem_nhds h] with a ha
      exact (indicator_of_notMem (show z ∉ Metric.ball x a from not_lt.mpr ha.le) (fun _ => (1:ℝ))).symm

lemma mass_slope (fin : volume E ≠ ⊤) (x : Space n) (rp : 0 < r) (lt : r < R)
    (mp : 0 < ballMass E x R) :
    ∃ a ∈ Ico r R, ∀ δ : ℝ, 0 < δ → a+δ ≤ R →
      ballMass E x (a+δ) - ballMass E x a ≤ δ * (2*ballMass E x R/(R-r)) := by
  let k := 2*ballMass E x R/(R-r)
  have c : ContinuousOn (fun a => ballMass E x a - k*a) (Icc r R) :=
    (show ContinuousOn (ballMass E x) (Icc r R) from fun _ h =>
      (mass_cont fin x (rp.trans_le h.1)).continuousWithinAt).sub
        (continuousOn_const.mul continuousOn_id)
  obtain ⟨a,ha,ma⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr lt.le) c
  have ar : a < R := by
    by_contra! e
    have b := ma (show r ∈ Icc r R from ⟨le_rfl,lt.le⟩)
    rw [le_antisymm ha.2 e] at b
    change ballMass E x r - k*r ≤ ballMass E x R - k*R at b
    have eq : k*(R-r) = 2*ballMass E x R := div_mul_cancel₀ _ (by linarith)
    have m : 0 ≤ ballMass E x r := measureReal_nonneg
    linarith
  refine ⟨a,⟨ha.1,ar⟩,fun δ dp bd => ?_⟩
  have t := ma (show a+δ ∈ Icc r R from ⟨by linarith [ha.1],bd⟩)
  change ballMass E x (a+δ) - k*(a+δ) ≤ ballMass E x a - k*a at t
  change _ ≤ δ * k
  linarith
end

section
variable {n : ℕ} {Ω E : Set (Space n)} {a R k P : ℝ}

lemma Body.partition (D : Body Ω) (mE : MeasurableSet E) (sE : E ⊆ Ω)
    (r : Relax Ω E P) (x : Space n) (lt : a < R) (kp : 0 < k)
    (slope : ∀ δ : ℝ, 0 < δ → a+δ ≤ R → ballMass E x (a+δ)-ballMass E x a ≤ δ*k)
    {A B : ℝ} (inside : ∀ p, Relax Ω (E ∩ Metric.ball x a) p → A ≤ p)
    (outside : ∀ p, Relax Ω (E \ Metric.ball x a) p → B ≤ p) :
    A+B ≤ P + 4*k := by
  by_contra! bad
  let ε := (A+B-(P+4*k))/5
  have ep : 0 < ε := by unfold ε; linarith
  obtain ⟨η₁,h₁,l₁⟩ := lower_test inside ep
  obtain ⟨η₂,h₂,l₂⟩ := lower_test outside ep
  let η := min η₁ η₂
  have hp : 0 < η := lt_min h₁ h₂
  obtain ⟨δ,dp,ds⟩ := exists_between (lt_min (sub_pos.mpr lt) (div_pos (half_pos hp) kp))
  obtain ⟨dR,db⟩ := lt_min_iff.mp ds
  have dh := (lt_div_iff₀ kp).mp db
  let Y := Metric.ball x a
  let Z := Metric.ball x (a+δ)
  have syz : Y ⊆ Z := Metric.ball_subset_ball (by linarith)
  have mY : MeasurableSet Y := Metric.isOpen_ball.measurableSet
  have mZ : MeasurableSet Z := Metric.isOpen_ball.measurableSet
  have sm : volume.real (E ∩ (Z \ Y)) ≤ δ*k := by
    rw [show E ∩ (Z \ Y) = ((E ∩ Z) \ (E ∩ Y)) by ext; simp; tauto,
      measureReal_sdiff (inter_subset_inter_right E syz) (mE.inter mY)
        (measure_ne_top_of_subset (inter_subset_left.trans sE) D.fin)]
    exact slope _ dp (by linarith)
  have tb : TotallyBounded Y := (Metric.isBounded_ball (x:=x) (r:=a)).isCompact_closure.totallyBounded.subset
    subset_closure
  obtain ⟨w,cw,rw',wy,wz',dw⟩ := transition_exists (ε:=δ) tb (by positivity : 0 < δ/4)
    (by linarith)
  have hw : Test w := ⟨cw,rw'⟩
  have wz (z) (hz : z ∉ Z) : w z = 0 := by
    apply wz'
    rw [show Y = Metric.ball x a from rfl]
    exact fun h => hz (by unfold Z; rw [add_comm]; exact Metric.thickening_ball x δ a h)
  obtain ⟨u,hu,eu,gu⟩ := r (min (η/2) (min ε (δ*(ε/4)))) (by positivity)
  obtain ⟨eh,ee⟩ := lt_min_iff.mp eu
  have e₁ := (lt_min_iff.mp ee).2
  have e₂ : energy Ω u < P + ε :=
    gu.trans_le (add_le_add_right ((min_le_right _ _).trans (min_le_left _ _)) _)
  obtain ⟨i,j⟩ := D.split_err hu hw mE sE mY mZ wy wz
  have hη : err Ω E u + volume.real (E ∩ (Z \ Y)) < η := by linarith
  have l := l₁ _ (hu.mul hw) (i.trans_lt (hη.trans_le (min_le_left _ _)))
  have q := l₂ _ (hu.mul hw.rest) (j.trans_lt (hη.trans_le (min_le_right _ _)))
  have cost := D.split_cost hu hw mE sE mY mZ wy wz (inv_pos.mpr (show 0 < δ-2*(δ/4) by
    linarith)).le dw
  have b : (δ-2*(δ/4))⁻¹ * (err Ω E u + volume.real (E ∩ (Z \ Y))) ≤ ε/2 + 2*k := by
    rw [inv_mul_le_iff₀ (by linarith : 0 < δ-2*(δ/4))]
    linarith only [sm,e₁]
  have hε : 5*ε = A+B-(P+4*k) := by unfold ε; ring
  linarith only [ep,hε,cost,b,l,q,e₂]
end

section
variable {n : ℕ} {Ω E : Set (Space n)} {P : ℝ}

/-- Loss of ballMass in concentric balls when the larger ball has low density. -/
lemma Best.shrink (D : Body Ω) (H : Best Ω E P) :
    ∃ c k : ℝ, 0 < c ∧ 0 < k ∧ ∀ (x : Space n) (r R : ℝ), 0 < r → r < R → R ≤ 1 →
    2 * ballMass E x R ≤ c * bv n (k*(R-r)) →
    2^(n+1) * ballMass E x r ≤ ballMass E x R := by
  obtain ⟨L,lp,del⟩ := H.deletion D
  obtain ⟨c,cp,room⟩ := D.room
  let N := (2:ℝ)^(n+1)
  let k := min 1 (c / (N*2*(L+8)))
  have kp : 0 < k := by unfold k N; positivity
  have np : 0 < N := by unfold N; positivity
  have ck := (le_div_iff₀ (by positivity : 0 < N*2*(L+8))).mp
    (show k ≤ c/(N*2*(L+8)) from min_le_right _ _)
  have me := H.half.1
  have se := H.half.2.1
  have fin := measure_ne_top_of_subset se D.fin
  refine ⟨c,k,cp,kp,fun x r R rp lt bd sm => ?_⟩
  have mr : 0 ≤ ballMass E x r := measureReal_nonneg
  have mR := mass_mono fin x lt.le
  by_cases mp : 0 < ballMass E x R
  · obtain ⟨a,ha,slope⟩ := mass_slope fin x rp lt mp
    have ar := mass_mono fin x ha.1
    have aR := mass_mono fin x ha.2.le
    let h := k*(R-r)
    have dp := sub_pos.mpr lt
    have hp : 0 < h := mul_pos kp dp
    have hl : h ≤ 1 := mul_le_one₀ (min_le_left _ _) dp.le (by linarith)
    have ma : MeasurableSet (E ∩ Metric.ball x a) := me.inter Metric.isOpen_ball.measurableSet
    have inside (p) (e : Relax Ω (E ∩ Metric.ball x a) p) :
        c*ballMass E x r/(2*h) ≤ p := by
      rw [div_le_iff₀ (by positivity),mul_comm p]
      exact (mul_le_mul_of_nonneg_left ar cp.le).trans
        (D.small_mass ma (inter_subset_left.trans se) hp cp (fun y hy => room y hy h hp hl)
          (by change 2 * ballMass E x a ≤ c*bv n (k*(R-r)); linarith) e)
    have outside (p) (e : Relax Ω (E \ Metric.ball x a) p) :
        P - L*ballMass E x R ≤ p := by
      have b := del _ sdiff_subset (me.diff Metric.isOpen_ball.measurableSet) p e
      have eq := measureReal_sdiff_add_inter (μ:=volume) (s:=E) (t:=Metric.ball x a)
        Metric.isOpen_ball.measurableSet fin
      change _ + ballMass E x a = _ at eq
      linarith only [b,mul_le_mul_of_nonneg_left eq.le lp.le,
        mul_le_mul_of_nonneg_left eq.ge lp.le,mul_le_mul_of_nonneg_left aR lp.le]
    have q := D.partition me se H.relax x ha.2 (by positivity) slope inside outside
    have u : c*ballMass E x r/(2*h) ≤ L*ballMass E x R + 4*(2*ballMass E x R/(R-r)) := by linarith
    have p := (div_le_iff₀ (by positivity : 0 < 2*h)).mp u
    have q' : c*ballMass E x r ≤ 2*k*(L+8)*ballMass E x R := by
      apply p.trans
      unfold h
      have e := div_mul_cancel₀ (2*ballMass E x R) dp.ne'
      linarith only [congrArg (fun z => k*z) e,
        mul_le_mul_of_nonneg_left (show R-r ≤ 1 by linarith)
          (show 0 ≤ k*L*ballMass E x R by positivity)]
    apply le_of_mul_le_mul_left _ cp
    change c * (N * ballMass E x r) ≤ _
    linarith only [mul_le_mul_of_nonneg_left q' np.le,mul_le_mul_of_nonneg_right ck mp.le]
  · rw [show ballMass E x r = 0 by linarith,mul_zero]; linarith
end

section
variable {n : ℕ} {Ω E : Set (Space n)} {P : ℝ}

lemma mass_pos (fin : volume E ≠ ⊤) {x : Space n}
    (hx : x ∈ (volume.restrict E).support) {r : ℝ} (rp : 0 < r) :
    0 < ballMass E x r := by
  have h := (Measure.mem_support_iff_forall _).mp hx _ (Metric.ball_mem_nhds x rp)
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,inter_comm] at h
  exact ENNReal.toReal_pos h.ne' (measure_ne_top_of_subset inter_subset_left fin)

lemma Best.dense (D : Body Ω) (H : Best Ω E P) (hn : 0 < n) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ (volume.restrict E).support, ∀ R : ℝ, 0 < R → R ≤ 1 →
      b*bv n R ≤ ballMass E x R := by
  obtain ⟨c,k,cp,kp,shr⟩ := H.shrink D
  have fin := measure_ne_top_of_subset H.half.2.1 D.fin
  refine ⟨c*(k/4)^n/2,by positivity,?_⟩
  intro x hx R rp rl
  by_contra! bad
  let f (s : ℝ) := 2*ballMass E x s
  let g (s : ℝ) := c * (k*((s-R/2)/2))^n * bv n 1
  let S := {s ∈ Icc (R/2) R | f s ≤ g s}
  have cf : ContinuousOn f (Icc (R/2) R) := continuousOn_const.mul
    (fun _ h => (mass_cont fin x ((half_pos rp).trans_le h.1)).continuousWithinAt)
  have cg : Continuous g := by unfold g; fun_prop
  have cs : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le cf cg.continuousOn) (fun _ h => h.1)
  have eq : bv n R = R^n * bv n 1 := by
    simpa only [bv,mul_one] using bv_mul rp 1 (0:Space n)
  have ne : R ∈ S := by
    refine ⟨⟨by linarith,le_rfl⟩,?_⟩
    unfold f g
    rw [show k*((R-R/2)/2) = k/4*R by ring,mul_pow]
    rw [eq] at bad
    linarith
  obtain ⟨s,hs,ls⟩ := cs.exists_isLeast ⟨R,ne⟩
  have sl := hs.1.1
  have su := hs.1.2.trans rl
  have sm : 2*ballMass E x s ≤ c * (k*((s-R/2)/2))^n * bv n 1 := hs.2
  have sp : R/2 < s := by
    apply lt_of_le_of_ne sl
    intro rfl'
    rw [← rfl',sub_self,zero_div,mul_zero,zero_pow hn.ne',mul_zero,zero_mul] at sm
    linarith [mass_pos fin hx (half_pos rp)]
  let r := s-(s-R/2)/2
  have rr : R/2 ≤ r := by unfold r; linarith
  have sr : r < s := by unfold r; linarith
  have e : bv n (k*(s-r)) = (k*((s-R/2)/2))^n * bv n 1 := by
    have a := bv_mul (mul_pos kp (sub_pos.mpr sr)) 1 (0:Space n)
    rw [mul_one,show s-r = (s-R/2)/2 by unfold r; ring] at a
    rw [show s-r = (s-R/2)/2 by unfold r; ring]
    exact a
  have step := shr x r s ((half_pos rp).trans_le rr) sr su (by rw [e]; linarith)
  have mem : r ∈ S := by
    refine ⟨⟨rr,sr.le.trans hs.1.2⟩,?_⟩
    unfold f g
    rw [show k*((s-R/2)/2) = 2*(k*((r-R/2)/2)) by unfold r; ring,mul_pow] at sm
    rw [pow_succ] at step
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^n)
    linarith only [step, sm,show 0 ≤ ballMass E x s from measureReal_nonneg]
  exact sr.not_ge (ls mem)
end

section
variable {n : ℕ} {Ω E F : Set (Space n)} {P : ℝ}

lemma Best.congr (h : Best Ω E P) (mf : MeasurableSet F) (sf : F ⊆ Ω)
    (eq : F =ᵐ[volume] E) : Best Ω F P := by
  refine ⟨⟨mf,sf,?_⟩,?_,h.least⟩
  · rw [measure_congr eq]; exact h.half.2.2
  intro η hp
  obtain ⟨u,hu,e,g⟩ := h.relax η hp
  refine ⟨u,hu,?_,g⟩
  have a : err Ω F u = err Ω E u := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae eq] with x hx
    have k : x ∈ F ↔ x ∈ E := iff_of_eq hx
    by_cases f : x ∈ F
    · simp [phase,f,k.mp f]
    simp [phase,f,mt k.mpr f]
  rwa [a]

lemma Best.regular [Nontrivial (Space n)] (D : Body Ω) (H : Best Ω E P) (hn : 0 < n) :
    ∃ F, Best Ω F P ∧ ∃ b : ℝ, 0 < b ∧ ∀ x ∈ F, ∀ R : ℝ, 0 < R → R ≤ 1 →
      b*bv n R ≤ ballMass F x R := by
  obtain ⟨b,bp,d⟩ := H.dense D hn
  let F := Ω ∩ (volume.restrict E).support
  have eq : F =ᵐ[volume] E := by
    have s : ∀ᵐ x ∂volume, x ∈ E → x ∈ (volume.restrict E).support :=
      (ae_restrict_iff' H.half.1).mp Measure.support_mem_ae
    filter_upwards [s,Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume H.half.1]
      with x sx tx
    apply propext
    refine ⟨fun hx => ?_,fun h => ⟨H.half.2.1 h,sx h⟩⟩
    by_contra he
    rw [indicator_of_notMem he] at tx
    have t := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp tx
    rw [ENNReal.toReal_zero] at t
    obtain ⟨r,rp,rl,lt⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
      ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)).and
        (t.eventually (gt_mem_nhds bp)))).exists
    change (volume (E ∩ Metric.closedBall x r) / volume (Metric.closedBall x r)).toReal < b at lt
    rw [ENNReal.toReal_div,← measureReal_def,← measureReal_def,
      Measure.addHaar_real_closedBall_eq_addHaar_real_ball,Measure.addHaar_real_ball_center] at lt
    have l := (div_lt_iff₀ (bv_pos rp n)).mp lt
    exact l.not_ge ((d x hx.2 r rp rl.le).trans (measureReal_mono
      (inter_subset_inter_right E Metric.ball_subset_closedBall)
      (measure_ne_top_of_subset (inter_subset_left.trans H.half.2.1) D.fin)))
  refine ⟨F,H.congr (D.op.measurableSet.inter Measure.isClosed_support.measurableSet)
    inter_subset_left eq,b,bp,fun x hx R rp rl => ?_⟩
  have e : (F ∩ Metric.ball x R : Set (Space n)) =ᵐ[volume] (E ∩ Metric.ball x R : Set (Space n)) := by
    filter_upwards [eq] with y hy
    exact propext (and_congr (iff_of_eq hy) Iff.rfl)
  rw [ballMass,measureReal_def,measure_congr e]
  exact d x hx.2 R rp rl
end

/- Parameter integrals with compactly supported averaging measures. -/
section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsFiniteMeasure μ] {K : Set Y}

lemma avg_C1 (ck : IsCompact K) (ak : ∀ᵐ y ∂μ, y ∈ K)
    {F : X → Y → ℝ} {G : X → Y → (X →L[ℝ] ℝ)}
    (cf : Continuous (Function.uncurry F)) (cg : Continuous (Function.uncurry G))
    (de : ∀ x y, HasFDerivAt (fun z => F z y) (G x y) x) :
    ContDiff ℝ 1 (fun x => ∫ y, F x y ∂μ) ∧
      ∀ x, fderiv ℝ (fun z => ∫ y, F z y ∂μ) x = ∫ y, G x y ∂μ := by
  have ci (x : X) : Continuous (F x) := cf.comp (continuous_const.prodMk continuous_id')
  have cj (x : X) : Continuous (G x) := cg.comp (continuous_const.prodMk continuous_id')
  have bound (x : X) : ∃ B : ℝ, ∀ᵐ y ∂μ, ∀ z ∈ Metric.closedBall x 1, ‖G z y‖ ≤ B := by
    obtain ⟨B,b⟩ := ((isCompact_closedBall x 1).prod ck).exists_bound_of_continuousOn cg.continuousOn
    refine ⟨B,?_⟩
    filter_upwards [ak] with y hy
    exact fun z hz => b (z,y) ⟨hz,hy⟩
  have hd (x : X) : HasFDerivAt (fun z => ∫ y, F z y ∂μ) (∫ y, G x y ∂μ) x := by
    obtain ⟨B,b⟩ := bound x
    obtain ⟨C,c⟩ := ck.exists_bound_of_continuousOn (ci x).continuousOn
    have i : Integrable (F x) μ :=
      Integrable.mono' (integrable_const C) (ci x).aestronglyMeasurable
        (ak.mono fun y hy => c y hy)
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F:=F) (F':=G)
      (Metric.closedBall_mem_nhds x zero_lt_one)
      (.of_forall fun z => (ci z).aestronglyMeasurable) i (cj x).aestronglyMeasurable
      b (integrable_const B) (.of_forall fun y z _ => de z y)
  refine ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨_,?_,hd⟩,fun x => (hd x).fderiv⟩
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨B,b⟩ := bound x
  apply continuousAt_of_dominated (F:=G) _ _ (integrable_const B)
  · exact .of_forall fun _ =>
      (cg.comp (continuous_id'.prodMk continuous_const)).continuousAt
  · exact .of_forall fun z => (cj z).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with z hz
    exact b.mono fun _ h => h z hz
end

section
variable {n : ℕ} {u : Space n → ℝ} {s : ℝ}

def blob (n : ℕ) (s : ℝ) := Metric.ball (0:Space n) s
def smear (s : ℝ) (u : Space n → ℝ) (y : Space n) :=
  ∫ z in blob n s, u (y+z)
def pole (s : ℝ) (u : Space n → ℝ) (y : Space n) :=
  ∫ z in blob n s, fderiv ℝ u (y+z)

def lowpass (a s : ℝ) (u : Space n → ℝ) (x : Space n) :=
  (bv n s)⁻¹ * smear s u (a • x)

lemma blob_fin (n : ℕ) (s : ℝ) : volume (blob n s) ≠ ⊤ :=
  Metric.isBounded_ball.measure_lt_top.ne

lemma Test.smear_C1 (hu : Test u) (s : ℝ) :
    ContDiff ℝ 1 (Jerison.smear s u) ∧
    ∀ y, fderiv ℝ (Jerison.smear s u) y = pole s u y := by
  let : IsFiniteMeasure (volume.restrict (blob n s)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (blob_fin n s)⟩
  apply avg_C1 (μ:=volume.restrict (blob n s)) (isCompact_closedBall (0:Space n) s)
    (F:=fun y z => u (y+z)) (G:=fun y z => fderiv ℝ u (y+z))
  · exact (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun _ h =>
      Metric.ball_subset_closedBall h
  · exact hu.smooth.continuous.comp (continuous_fst.add continuous_snd)
  · exact (hu.smooth.continuous_fderiv one_ne_zero).comp (continuous_fst.add continuous_snd)
  · intro y z
    exact ((hu.smooth.differentiable one_ne_zero (y+z)).hasFDerivAt).comp y
      ((hasFDerivAt_id (𝕜:=ℝ) y).add_const z)

lemma Test.lowpass (hu : Test u) (a : ℝ) (sp : 0 < s) :
    Test (Jerison.lowpass a s u) ∧
    ∀ x, fderiv ℝ (Jerison.lowpass a s u) x =
      (bv n s)⁻¹ • a • pole s u (a • x) := by
  obtain ⟨c,d⟩ := hu.smear_C1 s
  have vp := bv_pos sp n
  refine ⟨⟨contDiff_const.mul (c.comp (show ContDiff ℝ 1 (fun x : Space n => a • x) by fun_prop)),?_⟩,?_⟩
  · intro x
    have i : IntegrableOn (fun z : Space n => u (a • x+z)) (blob n s) :=
      ((hu.smooth.continuous.comp (continuous_const.add continuous_id')).continuousOn.integrableOn_compact
        (isCompact_closedBall _ s)).mono_set Metric.ball_subset_closedBall
    exact ⟨mul_nonneg (inv_pos.mpr vp).le (integral_nonneg fun _ => (hu.range _).1),
      (inv_mul_le_iff₀ vp).mpr (by
        have b := setIntegral_mono_on i (integrableOn_const (C:=(1:ℝ)) (blob_fin n s))
          Metric.isOpen_ball.measurableSet (fun z _ => (hu.range _).2)
        rw [setIntegral_const,smul_eq_mul] at b
        exact b)⟩
  · intro x
    have k := ((c.differentiable one_ne_zero (a • x)).hasFDerivAt).comp x
      ((hasFDerivAt_id (𝕜:=ℝ) x).const_smul a)
    rw [d] at k
    have h := (k.const_mul (bv n s)⁻¹).fderiv
    change fderiv ℝ (fun y => (bv n s)⁻¹ * (Jerison.smear s u ∘ (fun x : Space n => a • x)) y) x = _
    rw [h]
    ext z
    simp
end

section
variable {n : ℕ} {Ω : Set (Space n)} {f : Space n → ℝ} {a s : ℝ}

structure Fits (Ω : Set (Space n)) (a s : ℝ) : Prop where
  pos : 0 < a
  le : a ≤ 1
  size : 0 < s
  maps : ∀ z ∈ blob n s, ∀ x ∈ Ω, a • x + z ∈ Ω

lemma Fits.small (F : Fits Ω a s) {q : ℝ} (qp : 0 < q) (le : q ≤ s) :
    Fits Ω a q := ⟨F.pos,F.le,qp,fun z hz => F.maps z (Metric.ball_subset_ball le hz)⟩

lemma Fits.pull (D : Body Ω) (F : Fits Ω a s)
    (i : IntegrableOn f Ω) (p : ∀ x ∈ Ω, 0 ≤ f x) {z : Space n} (hz : z ∈ blob n s) :
    IntegrableOn (fun x => f (a • x+z)) Ω ∧
    (∫ x in Ω, f (a • x+z)) ≤ (a^n)⁻¹ * ∫ x in Ω, f x := by
  let g (y : Space n) := Ω.indicator f (y+z)
  have ig : Integrable g := (measurePreserving_add_right volume z).integrable_comp_of_integrable
    (i.integrable_indicator D.op.measurableSet)
  have ig' := (integrable_comp_smul_iff volume g F.pos.ne').mpr ig
  have eq : ∀ x ∈ Ω, g (a • x) = f (a • x+z) :=
    fun x hx => indicator_of_mem (F.maps z hz x hx) _
  refine ⟨ig'.integrableOn.congr (ae_restrict_of_forall_mem D.op.measurableSet eq),?_⟩
  calc
    _ = ∫ x in Ω, g (a • x) := (setIntegral_congr_fun D.op.measurableSet eq).symm
    _ ≤ ∫ x, g (a • x) :=
      setIntegral_le_integral ig' (.of_forall fun _ => indicator_nonneg p _)
    _ = _ := by
      rw [Measure.integral_comp_smul_of_nonneg volume g a (hR:=F.pos.le)]
      unfold g
      rw [integral_add_right_eq_self (Ω.indicator f) z, integral_indicator D.op.measurableSet,
        smul_eq_mul]
      simp [Space]

lemma Fits.total (D : Body Ω) (F : Fits Ω a s)
    (m : Measurable f) (i : IntegrableOn f Ω) (p : ∀ x ∈ Ω, 0 ≤ f x) :
    IntegrableOn (fun x => smear s f (a • x)) Ω ∧
    a^n * (∫ x in Ω, smear s f (a • x)) ≤ bv n s * ∫ x in Ω, f x := by
  let g (x z : Space n) := f (a • x+z)
  have mg : AEStronglyMeasurable (Function.uncurry g)
      ((volume.restrict Ω).prod (volume.restrict (blob n s))) :=
    (m.comp (show Measurable (fun q : Space n × Space n => a • q.1 + q.2) by
      fun_prop)).aestronglyMeasurable
  have tr {z} (hz : z ∈ blob n s) := F.pull D i p hz
  have ig : Integrable (Function.uncurry g)
      ((volume.restrict Ω).prod (volume.restrict (blob n s))) := by
    apply (integrable_prod_iff' mg).mpr
    refine ⟨(ae_restrict_mem Metric.isOpen_ball.measurableSet).mono
      (fun z hz => (tr hz).1),?_⟩
    apply Integrable.mono'
      (integrableOn_const (C:=(a^n)⁻¹ * ∫ x in Ω, f x) (blob_fin n s)) mg.norm.prod_swap.integral_prod_right'
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    apply le_trans _ (tr hz).2
    exact le_of_eq (setIntegral_congr_fun D.op.measurableSet (fun x hx =>
      Real.norm_of_nonneg (p _ (F.maps z hz x hx))))
  refine ⟨ig.integral_prod_left,?_⟩
  change a^n * (∫ x in Ω, ∫ z in blob n s, g x z) ≤ _
  rw [integral_integral_swap ig]
  have h := setIntegral_mono_on (f:=fun z => ∫ x in Ω, g x z)
    ig.integral_prod_right (integrableOn_const (C:=(a^n)⁻¹ * ∫ x in Ω, f x) (blob_fin n s))
    Metric.isOpen_ball.measurableSet (fun z hz => (tr hz).2)
  rw [setIntegral_const,smul_eq_mul] at h
  have ap := F.pos
  apply (mul_le_mul_of_nonneg_left h (pow_pos ap n).le).trans
  change a^n*(bv n s * ((a^n)⁻¹ * ∫ x in Ω, f x)) ≤ _
  rw [mul_left_comm,← mul_assoc (a^n), mul_inv_cancel₀ (pow_pos ap n).ne',one_mul]
end

section
variable {n : ℕ} {Ω E : Set (Space n)} {u v : Space n → ℝ} {a s : ℝ}

lemma blob_int {X : Type} [NormedAddCommGroup X]
    {f : Space n → X} (c : Continuous f) (s : ℝ) : IntegrableOn f (blob n s) :=
  (c.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    Metric.ball_subset_closedBall

lemma Fits.approx (D : Body Ω) (F : Fits Ω a s) (ha : 1/2 ≤ a^n) (mE : MeasurableSet E)
    (hu : Test u) (hv : Test v) {δ : ℝ}
    (step : ∀ x ∈ Ω, ∀ z ∈ blob n s, |v (a • x+z)-v x| ≤ δ) :
    err Ω E (lowpass a s u) ≤ 2*(err Ω E u + err Ω E v) +
      volume.real Ω * δ + err Ω E v := by
  let f (x) := |u x-v x|
  have c : Continuous f := (hu.smooth.continuous.sub hv.smooth.continuous).abs
  have i := D.int c
  have uv : (∫ x in Ω, f x) ≤ err Ω E u + err Ω E v := by
    unfold err
    rw [← integral_add (D.int_err mE hu) (D.int_err mE hv)]
    apply setIntegral_mono_on i ((D.int_err mE hu).add (D.int_err mE hv)) D.op.measurableSet
    intro x _
    simpa only [f, Pi.add_apply, abs_sub_comm (phase E x)] using abs_sub_le (u x) (phase E x) (v x)
  obtain ⟨ig,b⟩ := F.total D c.measurable i (fun x _ => abs_nonneg _)
  have vp := bv_pos F.size n
  have g : (bv n s)⁻¹ * (∫ x in Ω, smear s f (a • x)) ≤ 2*(err Ω E u + err Ω E v) := by
    have nn : 0 ≤ ∫ x in Ω, smear s f (a • x) :=
      integral_nonneg fun _ => integral_nonneg (fun _ => abs_nonneg _)
    rw [inv_mul_le_iff₀ vp]
    linarith only [b,mul_le_mul_of_nonneg_left uv vp.le,mul_le_mul_of_nonneg_right ha nn]
  apply le_trans _ (add_le_add_left (add_le_add_left g _) _)
  have j := integrableOn_const (C:=δ) D.fin
  have ij : IntegrableOn (fun x => (bv n s)⁻¹ * smear s f (a • x) + δ) Ω :=
    (ig.const_mul _).add j
  unfold err
  rw [← integral_const_mul,← smul_eq_mul,← setIntegral_const,
    ← integral_add (ig.const_mul _) j,
    ← integral_add ij (D.int_err mE hv)]
  apply setIntegral_mono_on (D.int_err mE (hu.lowpass a F.size).1)
    (ij.add (D.int_err mE hv)) D.op.measurableSet
  intro x hx
  simp only [Pi.add_apply]
  apply (abs_sub_le _ (v x) _).trans
  apply add_le_add_left
  have iu : IntegrableOn (fun z => u (a • x + z)) (blob n s) :=
    blob_int (hu.smooth.continuous.comp (continuous_const.add continuous_id')) s
  have i' : IntegrableOn (fun z => f (a • x + z)) (blob n s) :=
    blob_int (c.comp (continuous_const.add continuous_id')) s
  have r := setIntegral_mono_on (iu.sub (integrableOn_const (C:=v x) (blob_fin n s))).abs
    (i'.add (integrableOn_const (C:=δ) (blob_fin n s))) Metric.isOpen_ball.measurableSet
    (fun z hz => (abs_sub_le _ (v (a • x+z)) _).trans
      (add_le_add_right (step x hx z hz) _))
  have k := abs_integral_le_integral_abs.trans r
  simp only [Pi.add_apply,Pi.sub_apply] at k
  rw [integral_sub iu (integrableOn_const (C:=v x) (blob_fin n s)),
    integral_add i' (integrableOn_const (C:=δ) (blob_fin n s)), setIntegral_const,
    setIntegral_const,smul_eq_mul,smul_eq_mul] at k
  change |smear s u (a • x)-bv n s*v x| ≤ smear s f (a • x) + bv n s*δ at k
  unfold lowpass
  rw [← inv_mul_cancel_left₀ vp.ne' (v x),← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr vp)]
  exact (mul_le_mul_of_nonneg_left k (inv_pos.mpr vp).le).trans
    (by rw [mul_add,inv_mul_cancel_left₀ vp.ne'])
end

section
variable {n : ℕ} {Ω E : Set (Space n)} {u : Space n → ℝ} {a s P ε : ℝ}

lemma Test.cpole (hu : Test u) (s : ℝ) : Continuous (pole s u) := by
  obtain ⟨c,eq⟩ := hu.smear_C1 s
  rw [← funext eq]
  exact c.continuous_fderiv one_ne_zero

lemma Fits.align (F : Fits Ω a s) (_D : Body Ω) (hu : Test u) :
    bv n s * energy Ω (lowpass a s u) ≤ ∫ x in Ω, ‖pole s u (a • x)‖ := by
  obtain ⟨_,d⟩ := hu.lowpass a F.size
  have vp := bv_pos F.size n
  unfold energy
  simp_rw [d,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr vp),abs_of_pos F.pos]
  rw [integral_const_mul,mul_inv_cancel_left₀ vp.ne',integral_const_mul]
  exact mul_le_of_le_one_left (integral_nonneg (fun _ => norm_nonneg _)) F.le

lemma Best.near_mean (H : Best Ω E P) (D : Body Ω) (ep : 0 < ε) :
    ∃ a r η : ℝ, 0 < r ∧ 0 < η ∧ Fits Ω a r ∧
      ∀ s, 0 < s → s ≤ r → ∀ u, Test u → err Ω E u < η →
        bv n s * (P-ε) ≤ a^n * ∫ x in Ω, ‖pole s u (a • x)‖ := by
  obtain ⟨τ,tp,low⟩ := lower_test (H.least E H.half) (half_pos ep)
  let η := τ / 16
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨v,hv,ev,_⟩ := H.relax η hp
  let δ := η / (volume.real Ω+1)
  have vn := measureReal_nonneg (μ:=volume) (s:=Ω)
  have dp : 0 < δ := by unfold δ; positivity
  have db : volume.real Ω * δ ≤ η := by
    have d : δ*(volume.real Ω+1) = η := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨ρ,pp,cont⟩ := Metric.uniformContinuousOn_iff.mp
    (D.bd.isCompact_closure.uniformContinuousOn_of_continuous hv.smooth.continuous.continuousOn) δ dp
  let M := Metric.diam Ω
  have mn : 0 ≤ M := Metric.diam_nonneg
  have ct : Tendsto (fun a : ℝ => a^n) (𝓝[<] (1:ℝ)) (𝓝 1) := by
    simpa using (show Tendsto (fun a : ℝ => a) (𝓝[<] 1) (𝓝 1) from nhdsWithin_le_nhds).pow n
  have ca : Tendsto (fun a : ℝ => (1-a)*M) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ)) |>.sub
      (show Tendsto (fun a : ℝ => a) (𝓝[<] 1) (𝓝 1) from nhdsWithin_le_nhds)).mul_const M
  have cb : Tendsto (fun a : ℝ => a^n*(P-ε/2)) (𝓝[<] 1) (𝓝 (P-ε/2)) :=
    by simpa using ct.mul_const (P-ε/2)
  obtain ⟨a,al,ap,aq,as',ab⟩ := ((show ∀ᶠ a : ℝ in 𝓝[<] 1, a < 1 from self_mem_nhdsWithin).and
    ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and
    ((ct.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))).and
    ((ca.eventually (gt_mem_nhds (half_pos pp))).and
      (cb.eventually (lt_mem_nhds (show P-ε < P-ε/2 by linarith))))))).exists
  obtain ⟨R,rp,ball⟩ := Metric.isOpen_iff.mp D.op 0 D.pos
  let r := min (ρ/2) ((1-a)*R)
  have om := sub_pos.mpr al
  have hr : 0 < r := by unfold r; positivity
  have fit : Fits Ω a r := by
    refine ⟨ap,al.le,hr,?_⟩
    intro z hz x hx
    have b : (1-a)⁻¹ • z ∈ Ω := by
      apply ball
      rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr om),
        inv_mul_lt_iff₀ om]
      have e : ‖z‖ < r := by simpa [blob,Metric.mem_ball] using hz
      exact e.trans_le (min_le_right _ _)
    simpa only [smul_inv_smul₀ om.ne'] using D.cv hx b ap.le om.le (show a+(1-a)=1 by ring)
  refine ⟨a,r,η,hr,hp,fit,?_⟩
  intro s sp sr u hu eu
  have F := fit.small sp sr
  have close (x) (hx : x ∈ Ω) (z) (hz : z ∈ blob n s) : |v (a • x + z) - v x| ≤ δ := by
    rw [← Real.dist_eq]
    apply le_of_lt (cont _ (subset_closure (F.maps z hz x hx)) _ (subset_closure hx) ?_)
    have zn : ‖z‖ < s := by simpa [blob,Metric.mem_ball] using hz
    have xn : ‖x‖ ≤ M := by simpa [M] using Metric.dist_le_diam_of_mem D.bd hx D.pos
    rw [dist_eq_norm,show a • x + z - x = z-(1-a) • x by module]
    apply (norm_sub_le _ _).trans_lt
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos om]
    linarith only [zn,sr,show r ≤ ρ/2 from min_le_left _ _,as',mul_le_mul_of_nonneg_left xn om.le]
  have err' := F.approx D aq.le H.half.1 hu hv close
  have lower := low _ (hu.lowpass a sp).1 (err'.trans_lt (by
    unfold η at db ev eu
    linarith only [tp,ev,eu,db]))
  have vp := bv_pos sp n
  linarith only [mul_le_mul_of_nonneg_left (F.align D hu) (pow_pos ap n).le,
    mul_le_mul_of_nonneg_left lower (mul_pos vp (pow_pos ap n)).le,
    mul_le_mul_of_nonneg_left ab.le vp.le]
end

section
variable {n : ℕ}

lemma norming (L : Space n →L[ℝ] ℝ) :
    ∃ w : Space n, ‖w‖ ≤ 1 ∧ L w = ‖L‖ := by
  obtain ⟨w,hw,ma⟩ := (isCompact_closedBall (0:Space n) 1).exists_isMaxOn
    ⟨0,Metric.mem_closedBall_self zero_le_one⟩ L.continuous.continuousOn
  have b (v : Space n) (hv : ‖v‖ ≤ 1) : L v ≤ L w :=
    ma (show v ∈ Metric.closedBall 0 1 by simpa [Metric.mem_closedBall] using hv)
  have bw : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hw
  have bp : 0 ≤ L w := by simpa using b 0 (by simp)
  refine ⟨w,bw,le_antisymm ((le_abs_self _).trans ?_) ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) bw)
  apply L.opNorm_le_bound bp
  intro v
  by_cases h : v = 0
  · simp [h]
  have vp := norm_pos_iff.mpr h
  have up : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr vp),inv_mul_cancel₀ vp.ne']
  have l := b _ up
  have r := b (-(‖v‖⁻¹ • v)) (by rwa [norm_neg])
  rw [map_smul,smul_eq_mul,inv_mul_le_iff₀ vp] at l
  rw [map_neg,map_smul,smul_eq_mul,← mul_neg,inv_mul_le_iff₀ vp] at r
  rw [Real.norm_eq_abs,abs_le,mul_comm]
  exact ⟨by linarith,l⟩

lemma angle_cost (L : Space n →L[ℝ] ℝ) {w v : Space n} {ε h : ℝ}
    (hw : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ 2*h) (ep : 0 < ε) (hp : 0 < h) :
    max (L v) 0 ≤ (max (inner ℝ w v) 0 + 2*h*ε) * ‖L‖ + h/ε * (‖L‖ - L w) := by
  have lw : L w ≤ ‖L‖ :=
    (le_abs_self _).trans ((L.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hw))
  apply max_le _ (add_nonneg (mul_nonneg (by positivity) (norm_nonneg _))
    (mul_nonneg (by positivity) (sub_nonneg.mpr lw)))
  let t := ε/h
  have tp : 0 < t := div_pos ep hp
  have th : t*h = ε := div_mul_cancel₀ _ hp.ne'
  have s : ‖t • v‖ ≤ 2*ε := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos tp]
    linarith only [th,mul_le_mul_of_nonneg_left hv tp.le]
  have sq : ‖w + t • v‖ ≤ 1 + t*(max (inner ℝ w v) 0 + 2*h*ε) := by
    nlinarith only [sq_nonneg (‖w + t • v‖ - 1),norm_add_sq_real w (t • v),
      real_inner_smul_right w v t, pow_le_pow_left₀ (norm_nonneg _) hw 2,
      pow_le_pow_left₀ (norm_nonneg _) s 2,mul_le_mul_of_nonneg_left
        (le_max_left (inner ℝ w v) 0) tp.le,congrArg (fun z => z*ε) th]
  have l : L (w+t • v) ≤ ‖L‖ * (1+t*(max (inner ℝ w v) 0 + 2*h*ε)) :=
    (le_abs_self _).trans ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left sq (norm_nonneg _)))
  rw [map_add,map_smul,smul_eq_mul] at l
  apply le_of_mul_le_mul_left _ tp
  have e : t * (h/ε) = 1 := by unfold t; field_simp
  linarith only [l,congrArg (fun z => z * (‖L‖ - L w)) e]
end

section
variable {n : ℕ} {f : Space n → ℝ} {r q h : ℝ} {b c v : Space n}

def walk (b c : Space n) (f : Space n → ℝ) (x : Space n) :=
  ∫ t in Ioc (0:ℝ) 1, f (x+(c+t • (b-c)))

lemma blob_body (rp : 0 < r) (n : ℕ) : Body (blob n r) :=
  ⟨Metric.mem_ball_self rp,Metric.isOpen_ball,Metric.isBounded_ball,convex_ball _ _⟩

lemma path_bound (hb : ‖b‖ ≤ h) (hc : ‖c‖ ≤ h) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    ‖c+t • (b-c)‖ ≤ h := by
  rw [show c+t • (b-c) = (1-t) • c + t • b by module]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_pos ht.1]
  linarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hb ht.1.le]

lemma smear_shift (cf : Continuous f) (nn : ∀ x, 0 ≤ f x)
    (qp : 0 < q) (hv : ‖v‖ ≤ h) (gap : q+h ≤ r) (y : Space n) :
    smear q (fun x => f (x+v)) y ≤ smear r f y := by
  have qr : q ≤ r := by linarith [norm_nonneg v]
  have d := blob_body (qp.trans_le qr) n
  let g (z) := f (y+z)
  have z := d.shift_le (S:=blob n q) Metric.isOpen_ball.measurableSet
    (Metric.ball_subset_ball qr) (g:=g) (cf.comp (continuous_const.add continuous_id'))
    (fun _ => nn _) (v:=v) (fun x hx => by
      have nx : ‖x‖ < q := by simpa [blob,Metric.mem_ball] using hx
      rw [blob,Metric.mem_ball,dist_zero_right]
      linarith [norm_add_le x v])
  simpa only [smear,g,add_assoc] using z

lemma smear_walk (cf : Continuous f) (b c y : Space n) (q : ℝ) :
    IntegrableOn (fun t : ℝ => smear q (fun x => f (x+(c+t • (b-c)))) y) (Ioc (0:ℝ) 1) ∧
    smear q (walk b c f) y =
    ∫ t in Ioc (0:ℝ) 1, smear q (fun x => f (x+(c+t • (b-c)))) y := by
  let G (z : Space n) (t : ℝ) := f (y+z+(c+t • (b-c)))
  have cg : Continuous (Function.uncurry G) := by apply cf.comp; fun_prop
  suffices ig : Integrable (Function.uncurry G) ((volume.restrict (blob n q)).prod
      (volume.restrict (Ioc (0:ℝ) 1))) from ⟨ig.integral_prod_right,integral_integral_swap ig⟩
  rw [Measure.prod_restrict]
  exact (cg.continuousOn.integrableOn_compact ((isCompact_closedBall _ q).prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=1)))).mono_set
    (prod_mono Metric.ball_subset_closedBall Ioc_subset_Icc_self)

lemma walk_hi (cf : Continuous f) (nn : ∀ x, 0 ≤ f x)
    (hb : ‖b‖ ≤ h) (hc : ‖c‖ ≤ h) (qp : 0 < q) (gap : q+h ≤ r) (y : Space n) :
    smear q (walk b c f) y ≤ smear r f y := by
  obtain ⟨i,e⟩ := smear_walk cf b c y q
  rw [e]
  have a := setIntegral_mono_on i
    (integrableOn_const (C:=smear r f y) measure_Ioc_lt_top.ne) measurableSet_Ioc
    (fun t ht => smear_shift cf nn qp (path_bound hb hc ht) gap y)
  simpa [setIntegral_const] using a
end

section
variable {n : ℕ} {f : Space n → ℝ} {p q h : ℝ} {b c : Space n}

lemma walk_lo (cf : Continuous f) (nn : ∀ x, 0 ≤ f x)
    (hb : ‖b‖ ≤ h) (hc : ‖c‖ ≤ h) (pp : 0 < p) (gap : p+h ≤ q) (y : Space n) :
    smear p f y ≤ smear q (walk b c f) y := by
  obtain ⟨i,e⟩ := smear_walk cf b c y q
  rw [e]
  have low (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      smear p f y ≤ smear q (fun x => f (x+(c+t • (b-c)))) y := by
    let v := c+t • (b-c)
    have n : ‖-v‖ ≤ h := by rw [norm_neg]; exact path_bound hb hc ht
    have l := smear_shift (f:=fun x => f (x+v))
      (cf.comp (continuous_id'.add continuous_const)) (fun x => nn _) pp n gap y
    simpa only [ add_assoc,neg_add_cancel,add_zero] using l
  have a := setIntegral_mono_on (integrableOn_const (C:=smear p f y) measure_Ioc_lt_top.ne)
    i measurableSet_Ioc low
  simpa [setIntegral_const] using a

lemma walk_cont (cf : Continuous f) (b c : Space n) : Continuous (walk b c f) := by
  have e : (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1) = volume.restrict (Icc (0:ℝ) 1) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  unfold walk
  simp_rw [e]
  exact continuous_parametric_integral_of_continuous
    (f:=fun x t => f (x+(c+t • (b-c)))) (by apply cf.comp; fun_prop) isCompact_Icc
end

section
variable {n : ℕ} {u : Space n → ℝ} {h ε q r : ℝ} {b c w : Space n}

def speedNorm (u : Space n → ℝ) (x : Space n) := ‖fderiv ℝ u x‖
def uphill (u : Space n → ℝ) (v x : Space n) := max (fderiv ℝ u x v) 0

lemma Test.cup (hu : Test u) (v : Space n) : Continuous (uphill u v) :=
  ((hu.smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const).max continuous_const

lemma Test.walk_up (hu : Test u) (b c x : Space n) :
    u (x+b) - u (x+c) ≤ walk b c (uphill u (b-c)) x := by
  have e := segment_integral hu (x+c) (b-c)
  rw [show x+c+(b-c)=x+b by abel] at e
  rw [← e]
  have ct : Continuous (fun t : ℝ => x+c+t • (b-c)) := by fun_prop
  have d := ((hu.smooth.continuous_fderiv one_ne_zero).comp ct).clm_apply
    (continuous_const (y:=b-c))
  unfold walk
  simp_rw [← add_assoc]
  exact setIntegral_mono_on (d.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (((hu.cup _).comp ct).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    measurableSet_Ioc (fun _ _ => le_max_left _ _)

lemma Test.pole_le (_hu : Test u) (r : ℝ) (y : Space n) :
    ‖pole r u y‖ ≤ smear r (speedNorm u) y := norm_integral_le_integral_norm _

lemma Test.up_dir (hu : Test u) (ep : 0 < ε) (hp : 0 < h)
    (hw : ‖w‖ ≤ 1) {v : Space n} (hv : ‖v‖ ≤ 2*h)
    (y : Space n) (r : ℝ) (eq : pole r u y w = ‖pole r u y‖) :
    smear r (uphill u v) y ≤
      (max (inner ℝ w v) 0 + 2*h*ε) * smear r (speedNorm u) y +
      h/ε * (smear r (speedNorm u) y - ‖pole r u y‖) := by
  have di : IntegrableOn (fun z => fderiv ℝ u (y+z)) (blob n r) :=
    blob_int ((hu.smooth.continuous_fderiv one_ne_zero).comp (continuous_const.add continuous_id')) _
  have i : IntegrableOn (fun z => speedNorm u (y+z)) (blob n r) := di.norm
  have j : IntegrableOn (fun z => fderiv ℝ u (y+z) w) (blob n r) :=
    blob_int (((hu.smooth.continuous_fderiv one_ne_zero).comp
      (continuous_const.add continuous_id')).clm_apply continuous_const) _
  have k : IntegrableOn (fun z => uphill u v (y+z)) (blob n r) :=
    blob_int ((hu.cup v).comp (continuous_const.add continuous_id')) _
  have ij : IntegrableOn (fun z => speedNorm u (y+z) - fderiv ℝ u (y+z) w) (blob n r) := i.sub j
  rw [← eq,pole,ContinuousLinearMap.integral_apply di]
  unfold smear
  rw [← integral_sub i j,← integral_const_mul,← integral_const_mul,
    ← integral_add (i.const_mul _) (ij.const_mul _)]
  exact setIntegral_mono_on k ((i.const_mul _).add (ij.const_mul _))
    Metric.isOpen_ball.measurableSet (fun _ _ => angle_cost _ hw hv ep hp)
end

/-- When inserting a translate, compare with a translate which has largest
projection so far. The projected increments telescope. -/
lemma collect_steps {V : Type} [Zero V] [DecidableEq V] (S : Finset V)
    (X : Finset V → ℝ) (z : V → ℝ) {h m e : ℝ}
    (start : X ∅ ≤ 0) (zero : z 0 = 0) (hp : 0 ≤ h)
    (bound : ∀ b ∈ S, z b ≤ h) (mp : 0 ≤ m)
    (step : ∀ T ⊆ S, ∀ b ∈ S, b ∉ T → ∀ c, c = 0 ∨ c ∈ T →
      X (insert b T) ≤ X T + max (z b-z c) 0 * m + e) :
    X S ≤ h*m + S.card*e := by
  classical
  suffices ∀ T ⊆ S, ∃ c, (c = 0 ∨ c ∈ T) ∧ X T ≤ z c*m + T.card*e by
    obtain ⟨c,hc,l⟩ := this S (Finset.Subset.refl _)
    have b : z c ≤ h := by
      rcases hc with rfl|a
      · exact zero.le.trans hp
      exact bound c a
    exact l.trans (add_le_add_left (mul_le_mul_of_nonneg_right b mp) _)
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun _ => ⟨0,Or.inl rfl,by simpa [zero] using start⟩
  | @insert b T n ih =>
    intro sub
    have ts := (Finset.insert_subset_iff.mp sub).2
    obtain ⟨c,hc,l⟩ := ih ts
    have k := step T ts b (Finset.insert_subset_iff.mp sub).1 n c hc
    rw [Finset.card_insert_of_notMem n,Nat.cast_add,Nat.cast_one]
    rcases le_total (z c) (z b) with a|a
    · rw [max_eq_left (sub_nonneg.mpr a)] at k
      exact ⟨b,Or.inr (Finset.mem_insert_self _ _),by linarith⟩
    · rw [max_eq_right (sub_nonpos.mpr a)] at k
      exact ⟨c,hc.imp_right (fun t => Finset.mem_insert_of_mem t),by linarith⟩

section
variable {n : ℕ} {Ω E S : Set (Space n)} {u : Space n → ℝ} {b c : Space n}

def hits (Ω E : Set (Space n)) (T : Finset (Space n)) :=
  {x | x ∈ Ω ∧ x ∉ E ∧ ∃ v ∈ T, x+v ∈ E}

def excess (Ω E : Set (Space n)) (T : Finset (Space n)) := phase (hits Ω E T)

def miss (E : Set (Space n)) (u : Space n → ℝ) (x : Space n) :=
  |u x - phase E x|

lemma hits_meas (mΩ : MeasurableSet Ω) (mE : MeasurableSet E) (T : Finset (Space n)) :
    MeasurableSet (hits Ω E T) := by
  have e : hits Ω E T = (Ω \ E) ∩ ⋃ v ∈ T, (fun x => x+v) ⁻¹' E := by
    ext x; simp [hits,and_assoc]; tauto
  rw [e]
  exact (mΩ.diff mE).inter (MeasurableSet.biUnion T.countable_toSet (fun v _ =>
    mE.preimage (continuous_id'.add continuous_const).measurable))

lemma excess_empty (Ω E : Set (Space n)) : excess Ω E ∅ = 0 := by
  funext x; simp [excess,hits,phase]

lemma excess_nn (Ω E : Set (Space n)) (T : Finset (Space n)) (x) : 0 ≤ excess Ω E T x :=
  indicator_nonneg (fun _ _ => zero_le_one) _

lemma excess_int (D : Body Ω) (mE : MeasurableSet E) (T : Finset (Space n))
    (y : Space n) (q : ℝ) :
    IntegrableOn (fun z => excess Ω E T (y+z)) (blob n q) := by
  let S := (fun z => y+z) ⁻¹' hits Ω E T
  have ms : MeasurableSet S := (hits_meas D.op.measurableSet mE T).preimage
    (continuous_const.add continuous_id').measurable
  exact (integrableOn_const (C:=(1:ℝ)) (blob_fin n q)).indicator ms

lemma shifted (D : Body Ω) (mS : MeasurableSet S)
    {f : Space n → ℝ} (i : IntegrableOn f Ω) (p : ∀ x ∈ Ω, 0 ≤ f x)
    (b : Space n) (map : ∀ z ∈ S, b+z ∈ Ω) :
    IntegrableOn (fun z => f (b+z)) S ∧ (∫ z in S, f (b+z)) ≤ ∫ x in Ω, f x := by
  have ig : Integrable (fun z => Ω.indicator f (b+z)) :=
    (measurePreserving_add_left volume b).integrable_comp_of_integrable
      (i.integrable_indicator D.op.measurableSet)
  have eq : ∀ z ∈ S, Ω.indicator f (b+z) = f (b+z) :=
    fun z hz => indicator_of_mem (map z hz) _
  refine ⟨ig.integrableOn.congr (ae_restrict_of_forall_mem mS eq),?_⟩
  calc
    _ = ∫ z in S, Ω.indicator f (b+z) := (setIntegral_congr_fun mS eq).symm
    _ ≤ ∫ z, Ω.indicator f (b+z) := setIntegral_le_integral ig
      (.of_forall fun _ => indicator_nonneg p _)
    _ = _ := by rw [integral_add_left_eq_self (Ω.indicator f) b,integral_indicator D.op.measurableSet]

lemma new_hit [DecidableEq (Space n)] (hu : Test u)
    (Ω E : Set (Space n)) (T : Finset (Space n)) (b c : Space n)
    (hc : c = 0 ∨ c ∈ T) (x : Space n) :
    excess Ω E (insert b T) x ≤ excess Ω E T x +
      (walk b c (uphill u (b-c)) x + miss E u (x+b) + miss E u (x+c)) := by
  have wn : 0 ≤ walk b c (uphill u (b-c)) x :=
    integral_nonneg fun _ => le_max_right _ _
  have bn : 0 ≤ miss E u (x+b) := abs_nonneg _
  have cn : 0 ≤ miss E u (x+c) := abs_nonneg _
  by_cases e : x ∈ hits Ω E (insert b T)
  · rw [excess,phase,indicator_of_mem e]
    by_cases old : x ∈ hits Ω E T
    · rw [excess,phase,indicator_of_mem old]; linarith
    have q (v) (hv : v ∈ T) : x+v ∉ E := fun h => old ⟨e.1,e.2.1,v,hv,h⟩
    have xb : x+b ∈ E := by
      obtain ⟨v,hv,hx⟩ := e.2.2
      rcases Finset.mem_insert.mp hv with rfl|l
      · exact hx
      exact (q v l hx).elim
    have xc : x+c ∉ E := by
      rcases hc with rfl|l
      · simpa using e.2.1
      exact q c l
    have m : 1-u (x+b) ≤ miss E u (x+b) := by
      simp only [miss,phase,indicator_of_mem xb,abs_sub_comm (u _)]
      exact le_abs_self _
    have n' : u (x+c) ≤ miss E u (x+c) := by
      simpa [miss,phase,xc] using le_abs_self (u (x+c))
    linarith only [m,n',hu.walk_up b c x,excess_nn Ω E T x]
  rw [excess,phase,indicator_of_notMem e]
  linarith only [wn,bn,cn,excess_nn Ω E T x]
end

section
variable {n : ℕ} {Ω E : Set (Space n)} {u : Space n → ℝ} {r q h ε : ℝ} {y b c w : Space n}

lemma window (map : ∀ z ∈ blob n r, y+z ∈ Ω) (gap : q+h ≤ r)
    (hb : ‖b‖ ≤ h) {z} (hz : z ∈ blob n q) : y+z+b ∈ Ω := by
  rw [add_assoc]
  apply map
  have m : ‖z‖ < q := by simpa [blob,Metric.mem_ball] using hz
  rw [blob,Metric.mem_ball,dist_zero_right]
  linarith [norm_add_le z b]

lemma err_window (D : Body Ω) (hu : Test u) (mE : MeasurableSet E)
    (map : ∀ z ∈ blob n r, y+z ∈ Ω) (gap : q+h ≤ r) (hb : ‖b‖ ≤ h) :
    IntegrableOn (fun z => miss E u (y+z+b)) (blob n q) ∧
    (∫ z in blob n q, miss E u (y+z+b)) ≤ err Ω E u := by
  have l := shifted D (S:=blob n q) Metric.isOpen_ball.measurableSet
    (f:=miss E u) (D.int_err mE hu) (fun _ _ => abs_nonneg _) (y+b)
    (fun z hz => by rw [add_right_comm]; exact window map gap hb hz)
  simpa only [add_right_comm y b,err,miss] using l

lemma excess_step [DecidableEq (Space n)] (D : Body Ω) (hu : Test u) (me : MeasurableSet E)
    (map : ∀ z ∈ blob n r, y+z ∈ Ω) (gap : q+h ≤ r) (qp : 0 < q)
    (T : Finset (Space n)) (ct : c = 0 ∨ c ∈ T) (hb : ‖b‖ ≤ h) (hc : ‖c‖ ≤ h) :
    smear q (excess Ω E (insert b T)) y ≤ smear q (excess Ω E T) y +
      (smear r (uphill u (b-c)) y + err Ω E u + err Ω E u) := by
  obtain ⟨bi,be⟩ := err_window D hu me map gap hb
  obtain ⟨ci,ce⟩ := err_window D hu me map gap hc
  have wi : IntegrableOn (fun z => walk b c (uphill u (b-c)) (y+z)) (blob n q) :=
    blob_int ((walk_cont (hu.cup _) b c).comp (continuous_const.add continuous_id')) q
  have we := walk_hi (hu.cup (b-c)) (fun _ => le_max_right _ _) hb hc qp gap y
  have l := setIntegral_mono_on (excess_int D me (insert b T) y q)
    ((excess_int D me T y q).add ((wi.add bi).add ci)) Metric.isOpen_ball.measurableSet
    (fun z _ => new_hit hu Ω E T b c ct (y+z))
  simp only [Pi.add_apply] at l
  have i : IntegrableOn (fun z => walk b c (uphill u (b-c)) (y+z) + miss E u (y+z+b))
      (blob n q) := wi.add bi
  have j : IntegrableOn (fun z => walk b c (uphill u (b-c)) (y+z) + miss E u (y+z+b) +
      miss E u (y+z+c)) (blob n q) := i.add ci
  rw [integral_add (excess_int D me T y q) j,integral_add i ci,integral_add wi bi] at l
  exact l.trans (add_le_add_right (add_le_add (add_le_add we be) ce) _)

lemma excess_local (D : Body Ω) (hu : Test u) (me : MeasurableSet E)
    (map : ∀ z ∈ blob n r, y+z ∈ Ω) (gap : q+h ≤ r) (qp : 0 < q)
    (hp : 0 < h) (ep : 0 < ε) (S : Finset (Space n)) (hs : ∀ v ∈ S, ‖v‖ ≤ h) :
    smear q (excess Ω E S) y ≤ h*smear r (speedNorm u) y +
      S.card * (2*h*ε * smear r (speedNorm u) y +
        h/ε * (smear r (speedNorm u) y - ‖pole r u y‖) + 2*err Ω E u) := by
  classical
  obtain ⟨w,hw,eq⟩ := norming (pole r u y)
  apply collect_steps (m:=smear r (speedNorm u) y) S (fun T => smear q (excess Ω E T) y) (fun v => inner ℝ w v)
    (by simp [excess_empty,smear]) (by simp) hp.le _
    (integral_nonneg fun _ => norm_nonneg _)
  · intro T sub b hb _ c ct
    have nb := hs b hb
    have nc : ‖c‖ ≤ h := by
      rcases ct with rfl|m
      · simpa using hp.le
      exact hs c (sub m)
    have t := excess_step D hu me map gap qp T ct nb nc
    have a := hu.up_dir ep hp hw (show ‖b-c‖ ≤ 2*h by linarith [norm_sub_le b c]) y r eq
    rw [inner_sub_right] at a
    linarith only [t,a]
  · intro b hb
    exact (real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hw).trans (hs b hb))
end

section
variable {n : ℕ} {Ω E : Set (Space n)} {u : Space n → ℝ} {v : Space n} {h : ℝ}

def zone (Ω : Set (Space n)) (v : Space n) := Ω ∩ {x | x+v ∈ Ω}

def toll (Ω E : Set (Space n)) (u : Space n → ℝ) (h : ℝ) (v : Space n) :=
  (zone Ω v).indicator (fun x => h * walk v 0 (speedNorm u) x +
    miss E u x + miss E u (x+v))

lemma Body.mzone (D : Body Ω) (v : Space n) : MeasurableSet (zone Ω v) :=
  D.op.measurableSet.inter (D.op.measurableSet.preimage (continuous_id'.add continuous_const).measurable)

lemma miss_meas (mE : MeasurableSet E) (hu : Test u) : Measurable (miss E u) :=
  (hu.smooth.continuous.measurable.sub (measurable_const.indicator mE)).abs

lemma toll_meas (D : Body Ω) (mE : MeasurableSet E) (hu : Test u) (h : ℝ) (v : Space n) :
    Measurable (toll Ω E u h v) :=
  (((measurable_const.mul (walk_cont hu.cgrad v 0).measurable).add (miss_meas mE hu)).add
    ((miss_meas mE hu).comp (continuous_id'.add continuous_const).measurable)).indicator (D.mzone v)

lemma toll_nn (Ω E : Set (Space n)) (u : Space n → ℝ) (hp : 0 < h) (v x : Space n) :
    0 ≤ toll Ω E u h v x := by
  apply indicator_nonneg _ _
  exact fun _ _ => add_nonneg (add_nonneg
    (mul_nonneg hp.le (integral_nonneg (fun _ => norm_nonneg _))) (abs_nonneg _)) (abs_nonneg _)

lemma Test.walk_bill (D : Body Ω) (hu : Test u) (v : Space n) :
    (∫ x in zone Ω v, walk v 0 (speedNorm u) x) ≤ energy Ω u := by
  let T := Ioc (0:ℝ) 1
  let G (x : Space n) (t : ℝ) := ‖fderiv ℝ u (x+t • v)‖
  have cg : Continuous (Function.uncurry G) := by apply hu.cgrad.comp; fun_prop
  have ig : Integrable (Function.uncurry G)
      ((volume.restrict (zone Ω v)).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict]
    exact (cg.continuousOn.integrableOn_compact (D.bd.isCompact_closure.prod
      (isCompact_Icc (a:=(0:ℝ)) (b:=1)))).mono_set
      (prod_mono (inter_subset_left.trans subset_closure) Ioc_subset_Icc_self)
  simp only [walk,sub_zero,zero_add]
  change (∫ x in zone Ω v, ∫ t in T, G x t) ≤ _
  rw [integral_integral_swap ig]
  have l := setIntegral_mono_on (f:=fun t => ∫ x in zone Ω v, G x t)
    ig.integral_prod_right (integrableOn_const (C:=energy Ω u) measure_Ioc_lt_top.ne)
    measurableSet_Ioc (by
      intro t ht
      apply D.shift_le (D.mzone v) inter_subset_left hu.cgrad (fun _ => norm_nonneg _) (v:=t • v)
      intro x hx
      have e := D.cv hx.1 (show x+v ∈ Ω from hx.2) (sub_nonneg.mpr ht.2) ht.1.le
        (show 1-t+t=1 by ring)
      convert e using 1
      module)
  simpa [T,Real.volume_real_Ioc] using l

lemma toll_cost (D : Body Ω) (mE : MeasurableSet E) (hu : Test u) (hp : 0 < h)
    (v : Space n) :
    Integrable (toll Ω E u h v) ∧
      (∫ x in Ω, toll Ω E u h v x) ≤ h*energy Ω u + 2*err Ω E u := by
  obtain ⟨i',b'⟩ := shifted D (D.mzone v) (f:=miss E u) (D.int_err mE hu)
    (fun _ _ => abs_nonneg _) v (fun x hx => by rw [add_comm]; exact hx.2)
  simp_rw [add_comm v] at i' b'
  have sub : zone Ω v ⊆ Ω := inter_subset_left
  have i : IntegrableOn (miss E u) (zone Ω v) := (D.int_err mE hu).mono_set sub
  have b : (∫ x in zone Ω v, miss E u x) ≤ err Ω E u := setIntegral_mono_set
    (D.int_err mE hu) (.of_forall fun _ => abs_nonneg _) (ae_of_all _ fun _ => @sub _)
  have j : IntegrableOn (fun x => h * walk v 0 (speedNorm u) x) (zone Ω v) :=
    ((D.int (walk_cont hu.cgrad v 0)).mono_set sub).const_mul _
  have k : IntegrableOn (fun x => h * walk v 0 (speedNorm u) x + miss E u x)
      (zone Ω v) := j.add i
  refine ⟨(k.add i').integrable_indicator (D.mzone v),?_⟩
  rw [toll,setIntegral_indicator (D.mzone v),inter_eq_self_of_subset_right sub,integral_add k i',
    integral_add j i,integral_const_mul]
  change (∫ x in zone Ω v, miss E u (x+v)) ≤ err Ω E u at b'
  linarith only [mul_le_mul_of_nonneg_left (hu.walk_bill D v) hp.le,b,b']
end

section
variable {n : ℕ} {Ω E : Set (Space n)} {u : Space n → ℝ} {v : Space n} {p q r h : ℝ}

def debt (Ω E : Set (Space n)) (u : Space n → ℝ) (h : ℝ) (T : Finset (Space n)) (x : Space n) :=
  (∑ v ∈ T, toll Ω E u h v x) - excess Ω E T x

lemma debt_nn (hu : Test u) (se : E ⊆ Ω) (hp : 0 < h)
    (T : Finset (Space n)) (hs : ∀ v ∈ T, ‖v‖ ≤ h) (x : Space n) :
    0 ≤ debt Ω E u h T x := by
  rw [debt,sub_nonneg,excess,phase]
  by_cases e : x ∈ hits Ω E T
  · rw [indicator_of_mem e]
    obtain ⟨v,hv,hx⟩ := e.2.2
    apply le_trans _ (Finset.single_le_sum (f:=fun v => toll Ω E u h v x)
      (fun v _ => toll_nn Ω E u hp v x) hv)
    rw [toll,indicator_of_mem (show x ∈ zone Ω v from ⟨e.1,se hx⟩)]
    have b := segment_bound hu x v
    rw [integral_mul_const] at b
    have eq : walk v 0 (speedNorm u) x = ∫ t in Ioc (0:ℝ) 1, ‖fderiv ℝ u (x+t • v)‖ := by
      simp only [walk,zero_add,sub_zero,speedNorm]
    rw [eq]
    have a : u x ≤ miss E u x := by simpa [miss,phase,e.2.1] using le_abs_self (u x)
    have c : 1-u (x+v) ≤ miss E u (x+v) := by
      simp only [miss,phase,indicator_of_mem hx,abs_sub_comm (u _)]
      exact le_abs_self _
    linarith only [a,c,(le_abs_self _).trans b,mul_le_mul_of_nonneg_left (hs v hv)
      (show 0 ≤ ∫ t in Ioc (0:ℝ) 1, ‖fderiv ℝ u (x+t • v)‖ from
        integral_nonneg (fun _ => norm_nonneg _))]
  rw [indicator_of_notMem e]
  exact Finset.sum_nonneg fun v _ => toll_nn Ω E u hp v x

lemma debt_cost (D : Body Ω) (me : MeasurableSet E) (hu : Test u) (hp : 0 < h)
    (T : Finset (Space n)) :
    Measurable (debt Ω E u h T) ∧ IntegrableOn (debt Ω E u h T) Ω ∧
    (∫ x in Ω, debt Ω E u h T x) ≤ (T.card:ℝ)*(h*energy Ω u+2*err Ω E u) -
      volume.real (hits Ω E T) := by
  have m := hits_meas D.op.measurableSet me T
  have j (v) (_ : v ∈ T) : IntegrableOn (toll Ω E u h v) Ω :=
    (toll_cost D me hu hp v).1.integrableOn
  have i : IntegrableOn (fun x => ∑ v ∈ T, toll Ω E u h v x) Ω := integrable_finsetSum _ j
  refine ⟨(Finset.measurable_fun_sum _ (fun v _ => toll_meas D me hu _ v)).sub
    (measurable_const.indicator m),i.sub (D.phase_int m),?_⟩
  unfold debt excess
  rw [integral_sub i (D.phase_int m),phase_vol m (fun _ hx => hx.1),integral_finsetSum _ j]
  gcongr
  exact (Finset.sum_le_sum fun v _ => (toll_cost D me hu hp v).2).trans
    (by rw [Finset.sum_const,nsmul_eq_mul])
end

section
variable {n : ℕ} {Ω E : Set (Space n)} {u : Space n → ℝ} {v y : Space n}
  {p q r h ε : ℝ}

lemma toll_lo (D : Body Ω) (me : MeasurableSet E) (hu : Test u)
    (map : ∀ z ∈ blob n r, y+z ∈ Ω) (hp : 0 < h) (pp : 0 < p)
    (l : p+h ≤ q) (g : q+h ≤ r) (hv : ‖v‖ ≤ h) :
    IntegrableOn (fun z => toll Ω E u h v (y+z)) (blob n q) ∧
    h * smear p (speedNorm u) y ≤ smear q (toll Ω E u h v) y := by
  have i := ((measurePreserving_add_left volume y).integrable_comp_of_integrable
    (toll_cost D me hu hp v).1).integrableOn (s:=blob n q)
  refine ⟨i,?_⟩
  have nz : ‖(0:Space n)‖ ≤ h := by simpa using hp.le
  apply (mul_le_mul_of_nonneg_left
    (walk_lo (f:=speedNorm u) hu.cgrad (fun _ => norm_nonneg _) hv nz pp l y) hp.le).trans
  rw [smear,← integral_const_mul]
  have j : IntegrableOn (fun z => walk v 0 (speedNorm u) (y+z)) (blob n q) :=
    blob_int ((walk_cont hu.cgrad v 0).comp (continuous_const.add continuous_id')) q
  apply setIntegral_mono_on (j.const_mul _) i Metric.isOpen_ball.measurableSet
  intro z hz
  have mem : y+z ∈ zone Ω v :=
    ⟨map _ (Metric.ball_subset_ball (by linarith : q ≤ r) hz),window map g hv hz⟩
  change _ ≤ toll Ω E u h v (y+z)
  rw [toll,indicator_of_mem mem]
  exact (le_add_of_nonneg_right (show 0 ≤ miss E u (y+z) from abs_nonneg _)).trans
    (le_add_of_nonneg_right (abs_nonneg _))

lemma debt_local (D : Body Ω) (me : MeasurableSet E) (hu : Test u)
    (map : ∀ z ∈ blob n r, y+z ∈ Ω) (hp : 0 < h) (pp : 0 < p)
    (l : p+h ≤ q) (g : q+h ≤ r) (ep : 0 < ε)
    (T : Finset (Space n)) (hs : ∀ v ∈ T, ‖v‖ ≤ h) :
    (T.card:ℝ) * h * ‖pole p u y‖ -
      (h * smear r (speedNorm u) y + (T.card:ℝ) *
        (2*h*ε * smear r (speedNorm u) y +
          h/ε * (smear r (speedNorm u) y - ‖pole r u y‖) + 2*err Ω E u)) ≤
      smear q (debt Ω E u h T) y := by
  have a := excess_local D hu me map g (by linarith : 0 < q) hp ep T hs
  have i (v) (hv : v ∈ T) := (toll_lo D me hu map hp pp l g (hs v hv)).1
  have j : IntegrableOn (fun z => ∑ v ∈ T, toll Ω E u h v (y+z)) (blob n q) :=
    integrable_finsetSum _ i
  unfold smear debt
  rw [integral_sub j (excess_int D me T y q),integral_finsetSum _ i]
  apply sub_le_sub _ a
  have b (v) (hv : v ∈ T) : h * ‖pole p u y‖ ≤ smear q (toll Ω E u h v) y :=
    (mul_le_mul_of_nonneg_left (hu.pole_le p y) hp.le).trans
      (toll_lo D me hu map hp pp l g (hs v hv)).2
  have k := Finset.sum_le_sum b
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc] at k
  exact k
end

section
variable {n : ℕ} {Ω E : Set (Space n)} {u : Space n → ℝ}
  {a p q r h ε : ℝ}

lemma Body.linear_bound (D : Body Ω) {f g j l : Space n → ℝ}
    (fi : IntegrableOn f Ω) (gi : IntegrableOn g Ω)
    (ji : IntegrableOn j Ω) (li : IntegrableOn l Ω)
    (A B C K : ℝ) (b : ∀ x ∈ Ω, A*f x + B*g x - C*j x - K ≤ l x) :
    A*(∫ x in Ω, f x) + B*(∫ x in Ω, g x) - C*(∫ x in Ω, j x) - volume.real Ω*K ≤
      ∫ x in Ω, l x := by
  have i : IntegrableOn (fun x => A*f x + B*g x) Ω :=
    (fi.const_mul A).add (gi.const_mul B)
  have t : IntegrableOn (fun x => A*f x + B*g x - C*j x) Ω := i.sub (ji.const_mul C)
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (fi.const_mul A) (gi.const_mul B),← integral_sub i (ji.const_mul C),
    ← smul_eq_mul,← setIntegral_const,← integral_sub t (integrableOn_const (C:=K) D.fin)]
  exact setIntegral_mono_on (t.sub (integrableOn_const D.fin)) li D.op.measurableSet b

private lemma reorder_cost {k h ε A B C E W : ℝ}
    (b : k*h*A - (h*C+k*(2*h*ε*C+h/ε*(C-B)+2*E)) ≤ W) :
    k*h*A+k*(h/ε)*B-(h+k*(2*h*ε+h/ε))*C-k*(2*E) ≤ W := by
  linarith only [b]

private lemma scale_cost {A B C D K X Y Z W S R V : ℝ}
    (lo : A*X + B*Y - C*Z - D*K ≤ W) (cn : 0 ≤ C) (sn : 0 ≤ S)
    (bj : S*Z ≤ R) (up : S*W ≤ V) :
    A*(S*X) + B*(S*Y) - C*R - S*D*K ≤ V := by
  linarith only [up,mul_le_mul_of_nonneg_left lo sn,mul_le_mul_of_nonneg_left bj cn]

lemma debt_high (D : Body Ω) (F : Fits Ω a q) (me : MeasurableSet E) (se : E ⊆ Ω)
    (hu : Test u) (hp : 0 < h) (T : Finset (Space n)) (hs : ∀ v ∈ T, ‖v‖ ≤ h)
    (ql : q ≤ r) :
    IntegrableOn (fun x => smear q (debt Ω E u h T) (a • x)) Ω ∧
    a^n * (∫ x in Ω, smear q (debt Ω E u h T) (a • x)) ≤
      bv n r * (T.card*(h*energy Ω u+2*err Ω E u) - volume.real (hits Ω E T)) := by
  have m := debt_cost D me hu hp T
  have nn := debt_nn hu se hp T hs
  have z := F.total D m.1 m.2.1 (fun x _ => nn x)
  have bq : bv n q ≤ bv n r :=
    measureReal_mono (Metric.ball_subset_ball ql) (blob_fin n r)
  exact ⟨z.1,z.2.trans (mul_le_mul bq m.2.2 (integral_nonneg nn)
    (bv_pos (F.size.trans_le ql) n).le)⟩

lemma Fits.norm_bill (D : Body Ω) (F : Fits Ω a r) (hu : Test u) :
    IntegrableOn (fun x => smear r (speedNorm u) (a • x)) Ω ∧
    a^n * (∫ x in Ω, smear r (speedNorm u) (a • x)) ≤ bv n r * energy Ω u :=
  F.total D (f:=speedNorm u) hu.cgrad.measurable (D.int hu.cgrad)
    (fun _ _ => norm_nonneg _)

lemma debt_mid (D : Body Ω) (F : Fits Ω a r) (me : MeasurableSet E) (se : E ⊆ Ω)
    (hu : Test u) (hp : 0 < h) (pp : 0 < p) (l : p+h ≤ q) (g : q+h ≤ r)
    (ep : 0 < ε) (T : Finset (Space n)) (hs : ∀ v ∈ T, ‖v‖ ≤ h) :
    let k := (T.card:ℝ)
    k*h * (∫ x in Ω, ‖pole p u (a • x)‖) +
      k*(h/ε) * (∫ x in Ω, ‖pole r u (a • x)‖) -
      (h+k*(2*h*ε+h/ε)) * (∫ x in Ω, smear r (speedNorm u) (a • x)) -
      volume.real Ω * (k*(2*err Ω E u)) ≤
      ∫ x in Ω, smear q (debt Ω E u h T) (a • x) := by
  intro k
  have ql : q ≤ r := by linarith only [g,hp]
  have fq := F.small (by linarith only [pp,hp,l] : 0 < q) ql
  have z := debt_high D fq me se hu hp T hs ql
  have m := F.norm_bill D hu
  have i (s : ℝ) : IntegrableOn (fun x => ‖pole s u (a • x)‖) Ω :=
    D.int (((hu.cpole s).comp (show Continuous (fun x : Space n => a • x) by fun_prop)).norm)
  exact D.linear_bound (i p) (i r) m.1 z.1 (k*h) (k*(h/ε)) (h+k*(2*h*ε+h/ε))
    (k*(2*err Ω E u)) (fun x hx => by
      have b := debt_local (y:=a • x) (r:=r) D me hu (fun z hz => F.maps z hz x hx) hp pp l g ep T hs
      exact reorder_cost b)

lemma debt_avg (D : Body Ω) (F : Fits Ω a r) (me : MeasurableSet E) (se : E ⊆ Ω)
    (hu : Test u) (hp : 0 < h) (pp : 0 < p) (l : p+h ≤ q) (g : q+h ≤ r)
    (ep : 0 < ε) (T : Finset (Space n)) (hs : ∀ v ∈ T, ‖v‖ ≤ h) :
    let k := (T.card:ℝ)
    k*h * (a^n * ∫ x in Ω, ‖pole p u (a • x)‖) +
      k*(h/ε) * (a^n * ∫ x in Ω, ‖pole r u (a • x)‖) -
      (h+k*(2*h*ε+h/ε)) * (bv n r * energy Ω u) -
      a^n * volume.real Ω * (k*(2*err Ω E u)) ≤
      bv n r * (k*(h*energy Ω u+2*err Ω E u) - volume.real (hits Ω E T)) := by
  intro k
  have ql : q ≤ r := by linarith only [g,hp]
  have fq := F.small (by linarith only [pp,hp,l] : 0 < q) ql
  have z := debt_high D fq me se hu hp T hs ql
  have m := F.norm_bill D hu
  have lo := debt_mid D F me se hu hp pp l g ep T hs
  have ap := F.pos
  have kp : 0 ≤ k := Nat.cast_nonneg _
  have pos : 0 ≤ h+k*(2*h*ε+h/ε) := by positivity
  exact scale_cost lo pos (pow_pos ap n).le m.2 z.2
end

lemma account {ε V C U N M J h k P E : ℝ}
    (ep : 0 < ε) (es : ε ≤ 1) (vp : 0 < V) (hp : 0 < h) (kp : 0 ≤ k)
    (cost : U ≤ P+ε^2) (lo : V*(P-ε^2) ≤ N) (inner : V*(P-2*ε^2) ≤ M)
    (small : 2*(C+V)*E ≤ V*h*ε)
    (bill : k*h*M + k*(h/ε)*N - (h+k*(2*h*ε+h/ε))*(V*U) - C*(k*(2*E)) ≤
      V*(k*(h*U+2*E) - J)) :
    J ≤ h*(P+ε*(1+k*(2*P+8))) := by
  have e2 : ε^2 ≤ ε := by nlinarith
  have c := cost.trans (add_le_add_right e2 _)
  have i : V*U-M ≤ 3*V*ε := by linarith only [mul_le_mul_of_nonneg_left cost vp.le,inner,mul_le_mul_of_nonneg_left e2 vp.le]
  have j : V*U-N ≤ 2*V*ε^2 := by linarith only [mul_le_mul_of_nonneg_left cost vp.le,lo]
  have l : k*(h/ε)*(V*U-N) ≤ 2*k*h*V*ε := by
    apply (mul_le_mul_of_nonneg_left j (show 0 ≤ k*(h/ε) by positivity)).trans
    exact le_of_eq (by field_simp)
  apply le_of_mul_le_mul_left _ vp
  linarith only [bill,l,mul_le_mul_of_nonneg_left small kp,
    mul_le_mul_of_nonneg_left c (mul_pos vp hp).le,
    mul_le_mul_of_nonneg_left i (mul_nonneg kp hp.le),
    mul_le_mul_of_nonneg_left (c.trans (add_le_add_right es _))
      (show 0 ≤ k*h*ε*V by positivity)]

section
variable {n : ℕ} {Ω E : Set (Space n)} {a r ε P : ℝ}

lemma inner_radius (rp : 0 < r) (ep : 0 < ε) (P : ℝ) (n : ℕ) :
    ∃ p : ℝ, 0 < p ∧ p < r ∧ bv n r * (P-2*ε^2) ≤ bv n p * (P-ε^2) := by
  have b := bv_pos rp n
  have ct : Tendsto (fun t : ℝ => t^n * bv n r * (P-ε^2)) (𝓝[<] 1)
      (𝓝 (bv n r * (P-ε^2))) := by
    simpa using (((show Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) from
      nhdsWithin_le_nhds).pow n).mul_const (bv n r)).mul_const (P-ε^2)
  have l : bv n r*(P-2*ε^2) < bv n r*(P-ε^2) := by nlinarith [mul_pos b (sq_pos_of_pos ep)]
  obtain ⟨t,lt,tp,h⟩ := ((show ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 from self_mem_nhdsWithin).and
    ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and
      (ct.eventually (lt_mem_nhds l)))).exists
  have eq : bv n (t*r) = t^n * bv n r := bv_mul tp r 0
  exact ⟨t*r,mul_pos tp rp,mul_lt_of_lt_one_left rp lt,by rw [eq]; exact h.le⟩
end

section
variable {n : ℕ} {Ω E : Set (Space n)} {P ε : ℝ}

lemma Best.finite_bound (D : Body Ω) (H : Best Ω E P) (ep : 0 < ε) (es : ε ≤ 1) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h < h₀ → ∀ T : Finset (Space n),
    (∀ v ∈ T, ‖v‖ ≤ h) →
      volume.real (hits Ω E T) ≤ h*(P+ε*(1+(T.card:ℝ)*(2*P+8))) := by
  obtain ⟨a,r,η,rp,ηp,F,low⟩ := H.near_mean D (sq_pos_of_pos ep)
  have ap := F.pos
  have vp := bv_pos rp n
  obtain ⟨p,pp,pr,lo⟩ := inner_radius rp ep P n
  refine ⟨(r-p)/2,by linarith,?_⟩
  intro h hp hh T hs
  let C := a^n * volume.real Ω
  have cp : 0 ≤ C := mul_nonneg (pow_pos ap n).le measureReal_nonneg
  let V := bv n r
  have den : 0 < 2*(C+V) := by unfold V; positivity
  obtain ⟨u,hu,e,g⟩ := H.relax (min η (min (ε^2) (V*h*ε/(2*(C+V))))) (by unfold V; positivity)
  obtain ⟨eη,e'⟩ := lt_min_iff.mp e
  have b := debt_avg D F H.half.1 H.half.2.1 hu hp pp
    (show p+h ≤ p+h from le_rfl) (by linarith) ep T hs
  have sm := (lt_div_iff₀ den).mp (lt_min_iff.mp e').2
  rw [mul_comm] at sm
  exact account ep es vp hp (Nat.cast_nonneg _) (g.le.trans
      (add_le_add_right ((min_le_right _ _).trans (min_le_left _ _)) _))
    (low r rp le_rfl u hu eη) (lo.trans (low p pp pr.le u hu eη)) sm.le b

lemma Best.finite_shifts (D : Body Ω) (H : Best Ω E P) (k : ℕ) (ep : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h < h₀ → ∀ T : Finset (Space n),
    T.card ≤ k → (∀ v ∈ T, ‖v‖ ≤ h) →
      volume.real (hits Ω E T) ≤ h*(P+ε) := by
  have pn := H.relax.nonneg
  let C := 1+(k:ℝ)*(2*P+8)
  have cp : 0 < C := by unfold C; positivity
  let t := min 1 (ε/C)
  have tp : 0 < t := lt_min zero_lt_one (div_pos ep cp)
  obtain ⟨h₀,hp,ub⟩ := H.finite_bound D tp (min_le_left _ _)
  refine ⟨h₀,hp,fun h pos hlt T num hs => (ub h pos hlt T hs).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ pos.le
  apply add_le_add_right
  apply le_trans _ ((le_div_iff₀ cp).mp (show t ≤ ε/C from min_le_right _ _))
  unfold C
  exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr num) (by positivity)) _) tp.le
end

section
variable {n : ℕ} {Ω E : Set (Space n)} {h δ b : ℝ}

def halo (Ω E : Set (Space n)) (d : ℝ) := (Metric.thickening d E ∩ Ω) \ E

lemma halo_meas (D : Body Ω) (me : MeasurableSet E) (d : ℝ) :
    MeasurableSet (halo Ω E d) :=
  (Metric.isOpen_thickening.measurableSet.inter D.op.measurableSet).diff me

lemma smear_phase (me : MeasurableSet E) (x : Space n) (h : ℝ) :
    smear h (phase E) x = ballMass E x h := by
  have c (z : Space n) : (blob n h).indicator (fun t => phase E (x+t)) z =
      phase (E ∩ Metric.ball x h) (x+z) := by
    have eq : x+z ∈ Metric.ball x h ↔ z ∈ blob n h := by
      simp [blob,Metric.mem_ball,dist_eq_norm]
    by_cases a : z ∈ blob n h <;> by_cases e : x+z ∈ E <;> simp [phase,a,e,eq]
  rw [smear,← integral_indicator (show MeasurableSet (blob n h) from Metric.isOpen_ball.measurableSet)]
  simp_rw [c]
  rw [integral_add_left_eq_self (phase (E ∩ Metric.ball x h)) x, phase,
    integral_indicator (me.inter Metric.isOpen_ball.measurableSet),setIntegral_const,smul_eq_mul,mul_one]
  rfl

lemma halo_sample (me : MeasurableSet E)
    (dense : ∀ y ∈ E, ∀ R : ℝ, 0 < R → R ≤ 1 → b*bv n R ≤ ballMass E y R)
    (dp : 0 < δ) (ds : δ < 1) (hp : 0 < h) (hs : h ≤ 1) {x : Space n}
    (hx : x ∈ halo Ω E ((1-δ)*h)) :
    b*δ^n * bv n h ≤ smear h (phase E) x := by
  obtain ⟨y,hy,d⟩ := Metric.mem_thickening_iff.mp hx.1.1
  have l : bv n (δ*h) = δ^n*bv n h := bv_mul dp h 0
  rw [smear_phase me,mul_assoc,← l]
  apply (dense y hy (δ*h) (mul_pos dp hp) (mul_le_one₀ ds.le hp.le hs)).trans
  apply measureReal_mono _ (measure_ne_top_of_subset inter_subset_right
    Metric.isBounded_ball.measure_lt_top.ne)
  apply inter_subset_inter_right
  intro z hz
  rw [Metric.mem_ball] at hz ⊢
  linarith [dist_triangle z y x,dist_comm y x]
end

section
variable {n : ℕ} {E S : Set (Space n)} {h c : ℝ}

lemma throw_one (me : MeasurableSet E) (ms : MeasurableSet S) (fin : volume S ≠ ⊤)
    (hp : 0 < h) (lower : ∀ x ∈ S, c * bv n h ≤ smear h (phase E) x) :
    ∃ v ∈ blob n h, volume.real (S \ {x | x+v ∈ E}) ≤ (1-c)*volume.real S := by
  let f (x v : Space n) := phase E (x+v)
  have ig : Integrable (Function.uncurry f)
      ((volume.restrict S).prod (volume.restrict (blob n h))) := by
    let K := (fun t : Space n × Space n => t.1+t.2) ⁻¹' E
    have mK : MeasurableSet K := me.preimage (continuous_fst.add continuous_snd).measurable
    rw [Measure.prod_restrict]
    have ft : (volume.prod volume) (S ×ˢ blob n h) ≠ ⊤ := by
      rw [Measure.prod_prod]; exact ENNReal.mul_ne_top fin (blob_fin _ _)
    exact (integrableOn_const (C:=(1:ℝ)) ft).indicator mK
  have b := setIntegral_mono_on (g:=fun x => ∫ v in blob n h, f x v)
    (integrableOn_const (C:=c*bv n h) fin) ig.integral_prod_left ms lower
  rw [setIntegral_const,smul_eq_mul,integral_integral_swap ig] at b
  have vp := bv_pos hp n
  obtain ⟨v,hv,l⟩ := exists_setAverage_le (f:=fun v => ∫ x in S, f x v)
    (Metric.measure_ball_pos volume (0:Space n) hp).ne' (blob_fin n h) ig.integral_prod_right
  rw [setAverage_eq,smul_eq_mul] at l
  change (bv n h)⁻¹ * (∫ v in blob n h, ∫ x in S, f x v) ≤ ∫ x in S, f x v at l
  rw [inv_mul_le_iff₀ vp] at l
  have m : MeasurableSet {z | z+v ∈ E} := me.preimage (continuous_id'.add continuous_const).measurable
  have eq : (∫ x in S, f x v) = volume.real (S ∩ {x | x+v ∈ E}) := by
    change (∫ x in S, phase {z | z+v ∈ E} x) = _
    rw [phase,setIntegral_indicator m,
      setIntegral_const,smul_eq_mul,mul_one]
  have le := b.trans l
  rw [eq] at le
  refine ⟨v,hv,?_⟩
  have s := measureReal_sdiff_add_inter (μ:=volume) (s:=S) (t:={x | x+v ∈ E})
    (me.preimage (continuous_id'.add continuous_const).measurable) fin
  have k : c*volume.real S ≤ volume.real (S ∩ {x | x+v ∈ E}) := by
    apply le_of_mul_le_mul_left _ vp
    linarith only [le]
  linarith only [k,s]
end

section
variable {n : ℕ} {Ω E S : Set (Space n)} {h c : ℝ}

lemma throw_many (D : Body Ω) (me : MeasurableSet E) (ms : MeasurableSet S)
    (sub : S ⊆ Ω \ E) (hp : 0 < h) (cs : c ≤ 1)
    (lower : ∀ x ∈ S, c * bv n h ≤ smear h (phase E) x) (k : ℕ) :
    ∃ T : Finset (Space n), T.card ≤ k ∧ (∀ v ∈ T, ‖v‖ ≤ h) ∧
      volume.real (S \ hits Ω E T) ≤ (1-c)^k * volume.real S := by
  classical
  induction k with
  | zero => exact ⟨∅,by simp,by simp,by simp [hits]⟩
  | succ k ih =>
    obtain ⟨T,num,hs,le⟩ := ih
    have mt := ms.diff (hits_meas D.op.measurableSet me T)
    have fin : volume (S \ hits Ω E T) ≠ ⊤ :=
      measure_ne_top_of_subset (sdiff_subset.trans (sub.trans sdiff_subset)) D.fin
    obtain ⟨v,hv,b⟩ := throw_one me mt fin hp (fun x hx => lower x hx.1)
    refine ⟨insert v T,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ num),?_,?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl|a
      · exact le_of_lt (by simpa [blob,Metric.mem_ball] using hv)
      exact hs w a
    · have eq : S \ hits Ω E (insert v T) = (S \ hits Ω E T) \ {x | x+v ∈ E} := by
        ext x
        by_cases e : x ∈ S
        · simp [hits,e,(sub e).1,(sub e).2,and_comm]
        simp [e]
      rw [eq,pow_succ',mul_assoc]
      exact b.trans (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr cs))
end

section
variable {n : ℕ} {Ω E : Set (Space n)} {P : ℝ}

lemma expensive (D : Body Ω) (me : MeasurableSet E) (se : E ⊆ Ω) (pn : 0 ≤ P)
    (lt : ENNReal.ofReal P < relativePerimeter Ω E) :
    ∃ C : ℝ, P < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, C*t < volume.real (halo Ω E t) := by
  obtain ⟨y,py,yl⟩ := exists_between lt
  have yt := ne_top_of_lt yl
  have cp := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top yt).mpr py
  rw [ENNReal.toReal_ofReal pn] at cp
  refine ⟨y.toReal,cp,?_⟩
  unfold relativePerimeter at yl
  filter_upwards [eventually_lt_of_lt_liminf yl,self_mem_nhdsWithin] with t hl ht
  have tp : 0 < t := ht
  have b := (ENNReal.lt_div_iff_mul_lt (.inl (ENNReal.ofReal_pos.mpr tp).ne')
    (.inl ENNReal.ofReal_ne_top)).mp hl
  have nt : volume (Metric.thickening t E ∩ Ω) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right D.fin
  have sub := subset_inter (Metric.self_subset_thickening tp E) se
  have e := (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top yt ENNReal.ofReal_ne_top)
    (ne_top_of_le_ne_top nt tsub_le_self)).mpr b
  rw [ENNReal.toReal_sub_of_le (measure_mono sub) nt,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal tp.le] at e
  rw [halo,measureReal_sdiff sub me nt]
  exact e

lemma efficient_params (n : ℕ) {P C b : ℝ} (pn : 0 ≤ P) (pc : P < C) (bp : 0 < b) :
    ∃ (δ c : ℝ) (k : ℕ) (ε : ℝ), 0 < δ ∧ δ < 1 ∧ c ≤ b*δ^n ∧ c ≤ 1 ∧
      0 < ε ∧ P+ε < (1-(1-c)^k)*(C*(1-δ)) := by
  have cp := pn.trans_lt pc
  let δ := (C-P)/(2*C)
  have dp : 0 < δ := div_pos (sub_pos.mpr pc) (by positivity)
  have ds : δ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have d : P < C*(1-δ) := by
    have a : δ*(2*C) = C-P := div_mul_cancel₀ _ (by positivity)
    linarith
  let c := min 1 (b*δ^n)
  have pos : 0 < c := by unfold c; positivity
  have cs : c ≤ 1 := min_le_left _ _
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr cs)
    (sub_lt_self 1 pos)
  have u : Tendsto (fun k : ℕ => (1-(1-c)^k)*(C*(1-δ))) atTop (𝓝 (C*(1-δ))) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub t).mul_const (C*(1-δ))
  obtain ⟨k,hk⟩ := (u.eventually (lt_mem_nhds d)).exists
  change P < (1-(1-c)^k)*(C*(1-δ)) at hk
  obtain ⟨ε,ep,le⟩ := exists_between (sub_pos.mpr hk)
  exact ⟨δ,c,k,ε,dp,ds,min_le_right _ _,cs,ep,by linarith⟩
end

section
variable {n : ℕ} {Ω E : Set (Space n)} {P b : ℝ}

lemma Best.per_upper (D : Body Ω) (H : Best Ω E P)
    (bp : 0 < b) (dense : ∀ y ∈ E, ∀ R : ℝ, 0 < R → R ≤ 1 → b*bv n R ≤ ballMass E y R) :
    relativePerimeter Ω E ≤ ENNReal.ofReal P := by
  by_contra! bad
  have me := H.half.1
  have se := H.half.2.1
  have pn := H.relax.nonneg
  obtain ⟨C,pc,exp⟩ := expensive D me se pn bad
  obtain ⟨δ,c,k,ε,dp,ds,cs,cl,ep,lt⟩ := efficient_params n pn pc bp
  obtain ⟨h₀,h₀p,ub⟩ := H.finite_shifts D k ep
  have pos := sub_pos.mpr ds
  obtain ⟨t,low,tp,ts⟩ := (exp.and
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
        (mul_pos (lt_min h₀p zero_lt_one) pos))))).exists
  let h := t/(1-δ)
  have eq : (1-δ)*h = t := mul_div_cancel₀ _ pos.ne'
  have hp : 0 < h := div_pos tp pos
  obtain ⟨hh,hs⟩ := lt_min_iff.mp ((div_lt_iff₀ pos).mpr ts)
  let S := halo Ω E t
  have sub : S ⊆ Ω \ E := fun _ hx => ⟨hx.1.2,hx.2⟩
  have sm (x) (hx : x ∈ S) : c*bv n h ≤ smear h (phase E) x :=
    (mul_le_mul_of_nonneg_right cs (bv_pos hp n).le).trans
      (halo_sample (Ω:=Ω) me dense dp ds hp hs.le (by rwa [eq]))
  obtain ⟨T,num,sh,bnd⟩ := throw_many D me (halo_meas D me t) sub hp cl sm k
  have f := ub h hp hh T num sh
  have fin : volume S ≠ ⊤ := measure_ne_top_of_subset (sub.trans sdiff_subset) D.fin
  have g := measureReal_sdiff_add_inter (s:=S) (hits_meas D.op.measurableSet me T) fin
  have a : volume.real (S ∩ hits Ω E T) ≤ volume.real (hits Ω E T) :=
    measureReal_mono inter_subset_right (measure_ne_top_of_subset (fun x hx => hx.1) D.fin)
  have cost : (1-(1-c)^k)*volume.real S ≤ h*(P+ε) := by
    linarith only [bnd,f,g,a]
  have cp := pn.trans_lt pc
  have wp : 0 < 1-(1-c)^k := pos_of_mul_pos_left
    ((add_pos_of_nonneg_of_pos pn ep).trans lt) (mul_pos cp pos).le
  change C*t < volume.real S at low
  rw [← eq] at low
  linarith only [mul_lt_mul_of_pos_left low wp,mul_lt_mul_of_pos_left lt hp,cost]

lemma Best.attained [Nontrivial (Space n)] (D : Body Ω) (H : Best Ω E P) (hn : 0 < n) :
    ∃ F, Best Ω F P ∧ IsMinimizing Ω F := by
  obtain ⟨F,h,b,bp,d⟩ := H.regular D hn
  exact ⟨F,h,h.minimizing D (h.per_upper D bp d)⟩
end

/- Orthogonal coordinates in the example. -/
section
variable {d : ℕ}

abbrev Bundle (d : ℕ) := WithLp 2 (ℂ × Space d)

def frame (d : ℕ) : Bundle d ≃ₗᵢ[ℝ] Space (d+2) := by
  have h : Module.finrank ℝ (Bundle d) = d+2 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℂ × Space d)).finrank_eq,
      Module.finrank_prod,Complex.finrank_real_complex]
    simp [Space,add_comm]
  have e := (stdOrthonormalBasis ℝ (Bundle d)).repr
  rw [h] at e
  exact e

def joiner (d : ℕ) : (ℂ × Space d) ≃L[ℝ] Space (d+2) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ (Space d)).symm.trans
    (frame d).toContinuousLinearEquiv

def base (d : ℕ) : Space (d+2) →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ (Space d)).comp (joiner d).symm.toContinuousLinearMap

def fibre (d : ℕ) : Space (d+2) →L[ℝ] Space d :=
  (ContinuousLinearMap.snd ℝ ℂ (Space d)).comp (joiner d).symm.toContinuousLinearMap

@[simp] lemma base_join (z : ℂ) (w : Space d) : base d (joiner d (z,w)) = z := by
  simp [base]

@[simp] lemma fibre_join (z : ℂ) (w : Space d) : fibre d (joiner d (z,w)) = w := by
  simp [fibre]

lemma join_both (x : Space (d+2)) : joiner d (base d x,fibre d x) = x :=
  (joiner d).apply_symm_apply x

lemma join_norm (z : ℂ) (w : Space d) : ‖joiner d (z,w)‖^2 = ‖z‖^2 + ‖w‖^2 := by
  change ‖frame d (WithLp.toLp 2 (z,w))‖^2 = _
  rw [LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  rfl

lemma base_le (x : Space (d+2)) : ‖base d x‖ ≤ ‖x‖ := by
  have b := join_norm (base d x) (fibre d x)
  rw [join_both] at b
  nlinarith [norm_nonneg x,sq_nonneg ‖fibre d x‖]

lemma split_inner (a : Space (d+2)) (z : ℂ) (w : Space d) :
    inner ℝ a (joiner d (z,w)) =
      inner ℝ (base d a) z + inner ℝ (fibre d a) w := by
  change inner ℝ a (frame d (WithLp.toLp 2 (z,w))) = _
  conv_lhs => lhs; rw [← (frame d).apply_symm_apply a]
  rw [LinearIsometryEquiv.inner_map_map]
  rfl

lemma join_volume (d : ℕ) : MeasurePreserving (joiner d) volume volume :=
  (frame d).measurePreserving.comp (WithLp.volume_preserving_toLp ℂ (Space d))
end

section
variable {d : ℕ} {s : ℝ}

def cone (d : ℕ) (s : ℝ) : Set (Space (d+2)) :=
  {x | ‖base d x‖/(d:ℝ) + ‖fibre d x‖/s < 1}

lemma cone_symm (d : ℕ) (s : ℝ) (x : Space (d+2)) : x ∈ cone d s ↔ -x ∈ cone d s := by
  simp [cone]

lemma cone_bound (dp : 0 < d) (sp : 0 < s) {x : Space (d+2)} (hx : x ∈ cone d s) :
    ‖base d x‖ < (d:ℝ) ∧ ‖fibre d x‖ < s := by
  have p : (0:ℝ) < d := by positivity
  change ‖base d x‖/(d:ℝ) + ‖fibre d x‖/s < 1 at hx
  exact ⟨(div_lt_one p).mp (by linarith [div_nonneg (norm_nonneg (fibre d x)) sp.le]),
    (div_lt_one sp).mp (by linarith [div_nonneg (norm_nonneg (base d x)) p.le])⟩

lemma cone_body (dp : 0 < d) (sp : 0 < s) : Body (cone d s) := by
  have p : (0:ℝ) < d := by positivity
  refine ⟨by simp [cone],isOpen_lt (by fun_prop) continuous_const,?_,?_⟩
  · apply (Metric.isBounded_ball (x:=(0:Space (d+2))) (r:=(d:ℝ)+s)).subset
    intro x hx
    obtain ⟨a,b⟩ := cone_bound dp sp hx
    rw [Metric.mem_ball,dist_zero_right]
    have e := join_norm (base d x) (fibre d x)
    rw [join_both] at e
    nlinarith only [e,p,sp,mul_pos p sp,norm_nonneg x,
      pow_lt_pow_left₀ a (norm_nonneg _) (by decide : (2:ℕ) ≠ 0),
      pow_lt_pow_left₀ b (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)]
  · intro x hx y hy a b ap bp ab
    have norm_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
        (f : Space (d+2) →L[ℝ] V) :
        ‖f (a • x+b • y)‖ ≤ a*‖f x‖ + b*‖f y‖ := by
      rw [map_add,map_smul,map_smul]
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ap,abs_of_nonneg bp]
    simp only [cone,mem_ofPred_eq] at hx hy ⊢
    have ba := div_le_div_of_nonneg_right (norm_bound (base d)) p.le
    have bb := div_le_div_of_nonneg_right (norm_bound (fibre d)) sp.le
    rw [add_div,mul_div_assoc,mul_div_assoc] at ba bb
    rcases ap.eq_or_lt with ha|ha
    · have b' : 0 < b := by linarith
      linarith only [ba,bb,ab,mul_le_mul_of_nonneg_left hx.le ap,mul_lt_mul_of_pos_left hy b']
    linarith only [ba,bb,ab,mul_lt_mul_of_pos_left hx ha,mul_le_mul_of_nonneg_left hy.le bp]

def width (d : ℕ) (s r : ℝ) := s*(1-r/(d:ℝ))

lemma cone_slice (sp : 0 < s) (z : ℂ) (y : Space d) :
    joiner d (z,y) ∈ cone d s ↔ ‖y‖ < width d s ‖z‖ := by
  simp only [cone,mem_ofPred_eq,base_join,fibre_join,width]
  rw [← div_lt_iff₀' sp]
  constructor <;> intro t <;> linarith

lemma width_pos (dp : 0 < d) (sp : 0 < s) {r : ℝ} (lt : r < d) : 0 < width d s r := by
  have : 0 < (d:ℝ) := by positivity
  exact mul_pos sp (sub_pos.mpr ((div_lt_one this).mpr lt))
end

def direction (θ : ℝ) : ℂ := (Real.cos θ:ℂ) + (Real.sin θ:ℂ) * Complex.I
def ray (r θ : ℝ) : ℂ := r • direction θ

lemma direction_eq (θ : ℝ) : direction θ = Complex.exp (θ*Complex.I) := by
  rw [Complex.exp_mul_I]
  simp [direction]

@[simp] lemma norm_direction (θ : ℝ) : ‖direction θ‖ = 1 := by
  simp [direction_eq]

@[simp] lemma norm_ray (r θ : ℝ) : ‖ray r θ‖ = |r| := by
  simp [ray]

lemma polar_ray (r θ : ℝ) : Complex.polarCoord.symm (r,θ) = ray r θ := by
  rw [Complex.polarCoord_symm_apply]
  simp [ray,direction,Complex.real_smul,mul_add]

lemma arg_ray {r θ : ℝ} (rp : 0 < r) (ht : θ ∈ Ioc (-π) π) :
    Complex.arg (ray r θ) = θ := by
  rw [ray,Complex.real_smul,Complex.arg_real_mul _ rp]
  simpa only [direction,Complex.ofReal_cos,Complex.ofReal_sin] using
    Complex.arg_cos_add_sin_mul_I ht

lemma direction_smooth : ContDiff ℝ 1 direction := by
  exact (Complex.ofRealCLM.contDiff.comp Real.contDiff_cos).add
    ((Complex.ofRealCLM.contDiff.comp Real.contDiff_sin).mul contDiff_const)

def location (d : ℕ) (s r θ : ℝ) (z : Space d) :=
  joiner d (ray r θ, width d s r • z)

lemma location_c (d : ℕ) (s : ℝ) :
    Continuous (fun t : (ℝ × ℝ) × Space d => location d s t.1.1 t.1.2 t.2) := by
  unfold location ray width
  have := direction_smooth.continuous
  fun_prop

/-- Measurable and bounded on each compact set. -/
structure Tame {X : Type} [TopologicalSpace X] [MeasurableSpace X] (f : X → ℝ) : Prop where
  meas : Measurable f
  bound : ∀ K : Set X, IsCompact K → ∃ C : ℝ, ∀ x ∈ K, ‖f x‖ ≤ C

section
variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {f : X → ℝ}

lemma tame_cont (c : Continuous f) : Tame f :=
  ⟨c.measurable,fun _ h => h.exists_bound_of_continuousOn c.continuousOn⟩

omit [BorelSpace X] in
lemma tame_phase {E : Set X} (mE : MeasurableSet E) :
    Tame (E.indicator (fun _ => (1:ℝ))) := by
  refine ⟨measurable_const.indicator mE,fun _ _ => ⟨1,fun x _ => ?_⟩⟩
  by_cases hx : x ∈ E <;> simp [hx]

lemma Tame.comp (hf : Tame f) {g : Y → X} (c : Continuous g) : Tame (f ∘ g) := by
  refine ⟨hf.meas.comp c.measurable,?_⟩
  intro K hc
  obtain ⟨C,b⟩ := hf.bound _ (hc.image c)
  exact ⟨C,fun y hy => b _ (mem_image_of_mem g hy)⟩

lemma Tame.int [T2Space X] (hf : Tame f) {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {K : Set X} (c : IsCompact K) : IntegrableOn f K μ := by
  obtain ⟨C,b⟩ := hf.bound K c
  exact Integrable.mono' (integrableOn_const (C:=C) c.measure_lt_top.ne)
    hf.meas.aestronglyMeasurable (ae_restrict_of_forall_mem c.measurableSet b)

lemma Tame.param [T2Space Y] [SecondCountableTopology X] [SecondCountableTopology Y]
    {μ : Measure Y} [IsLocallyFiniteMeasure μ] {K S : Set Y} (ck : IsCompact K)
    (ms : MeasurableSet S) (sk : S ⊆ K)
    {G : X → Y → ℝ} (hg : Tame (Function.uncurry G)) :
    Tame (fun x => ∫ y in S, G x y ∂μ) := by
  let : IsFiniteMeasure (μ.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono sk).trans_lt ck.measure_lt_top⟩
  refine ⟨(StronglyMeasurable.integral_prod_right (f:=G)
    hg.meas.stronglyMeasurable).measurable,?_⟩
  intro L cl
  obtain ⟨C,b⟩ := hg.bound (L ×ˢ K) (cl.prod ck)
  refine ⟨μ.real S * C,fun x hx => ?_⟩
  have i : IntegrableOn (G x) S μ :=
    ((hg.comp (g:=fun y => (x,y)) (continuous_const.prodMk continuous_id')).int ck).mono_set sk
  apply (norm_integral_le_integral_norm _).trans
  rw [← smul_eq_mul,← setIntegral_const]
  exact setIntegral_mono_on i.norm (integrableOn_const
    (measure_ne_top_of_subset sk ck.measure_lt_top.ne)) ms (fun y hy => b (x,y) ⟨hx,sk hy⟩)
end

section
variable {d : ℕ} {s r : ℝ}

def avgDisk (d : ℕ) (g : Space d → ℝ) := (bv d 1)⁻¹ * ∫ z in blob d 1, g z

def fibreMean (d : ℕ) (s : ℝ) (f : Space (d+2) → ℝ) (r θ : ℝ) :=
  avgDisk d (fun z => f (location d s r θ z))

lemma scaling (g : Space d → ℝ) {w : ℝ} (wp : 0 < w) :
    (∫ y in blob d w, g y) = w^d * ∫ z in blob d 1, g (w • z) := by
  let G := (blob d w).indicator g
  have e : (∫ z in blob d 1, g (w • z)) = ∫ z, G (w • z) := by
    rw [← integral_indicator (show MeasurableSet (blob d 1) from Metric.isOpen_ball.measurableSet)]
    apply integral_congr_ae
    filter_upwards with z
    have m : w • z ∈ blob d w ↔ z ∈ blob d 1 := by
      rw [blob,blob,Metric.mem_ball,Metric.mem_ball,dist_zero_right,dist_zero_right,
        norm_smul,Real.norm_eq_abs,abs_of_pos wp]
      exact mul_lt_iff_lt_one_right wp
    unfold G
    by_cases h : z ∈ blob d 1
    · rw [indicator_of_mem h,indicator_of_mem (m.mpr h)]
    rw [indicator_of_notMem h,indicator_of_notMem (mt m.mp h)]
  rw [e,Measure.integral_comp_smul_of_nonneg volume G w (hR:=wp.le),smul_eq_mul,
    show Module.finrank ℝ (Space d) = d by simp [Space],
    mul_inv_cancel_left₀ (pow_pos wp _).ne']
  exact (integral_indicator Metric.isOpen_ball.measurableSet).symm

lemma slice_plane (dp : 0 < d) (sp : 0 < s) (f : Space (d+2) → ℝ)
    (rp : 0 < r) (θ : ℝ) :
    (∫ y : Space d, (cone d s).indicator f (joiner d (ray r θ,y))) =
      (Ioo 0 (d:ℝ)).indicator (fun r => bv d s * W d r * fibreMean d s f r θ) r := by
  by_cases rd : r < d
  · rw [indicator_of_mem (show r ∈ Ioo 0 (d:ℝ) from ⟨rp,rd⟩)]
    have wp := width_pos dp sp rd
    have e (y : Space d) : joiner d (ray r θ,y) ∈ cone d s ↔ y ∈ blob d (width d s r) := by
      rw [cone_slice sp,norm_ray,abs_of_pos rp,blob,Metric.mem_ball,dist_zero_right]
    calc
      _ = ∫ y in blob d (width d s r), f (joiner d (ray r θ,y)) := by
        rw [← integral_indicator (show MeasurableSet (blob d (width d s r)) from
          Metric.isOpen_ball.measurableSet)]
        apply integral_congr_ae
        filter_upwards with y
        by_cases h : y ∈ blob d (width d s r)
        · rw [indicator_of_mem h,indicator_of_mem ((e y).mpr h)]
        rw [indicator_of_notMem h,indicator_of_notMem (mt (e y).mp h)]
      _ = _ := by
        have eq : bv d s = s^d * bv d 1 := by
          simpa only [bv,mul_one] using bv_mul sp 1 (0:Space d)
        rw [scaling _ wp,eq,fibreMean,avgDisk,width,mul_pow,W]
        unfold location width
        have v := bv_pos zero_lt_one d
        field_simp
  rw [indicator_of_notMem (show r ∉ Ioo 0 (d:ℝ) from fun h => rd h.2)]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  apply indicator_of_notMem
  intro m
  have k := (cone_bound dp sp m).1
  rw [base_join,norm_ray,abs_of_pos rp] at k
  exact rd k
end

section
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {f g : X → ℝ} {d : ℕ}

omit [BorelSpace X] in
lemma Tame.mul (hf : Tame f) (hg : Tame g) : Tame (fun x => f x * g x) := by
  refine ⟨hf.meas.mul hg.meas,fun K ck => ?_⟩
  obtain ⟨A,a⟩ := hf.bound K ck
  obtain ⟨B,b⟩ := hg.bound K ck
  refine ⟨A*B,fun x hx => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (a x hx) (b x hx) (norm_nonneg _) ((norm_nonneg _).trans (a x hx))

lemma Tame.disks [SecondCountableTopology X] {G : X → Space d → ℝ}
    (hg : Tame (Function.uncurry G)) :
    Tame (fun x => avgDisk d (G x)) := by
  have i := Tame.param (μ:=volume) (G:=G) (isCompact_closedBall (0:Space d) 1)
    Metric.isOpen_ball.measurableSet Metric.ball_subset_closedBall hg
  exact (tame_cont continuous_const).mul i

lemma Tame.on_cone {g : Space (d+2) → ℝ} (hg : Tame g) (s : ℝ) :
    Tame (Function.uncurry (fibreMean d s g)) :=
  Tame.disks (G:=fun (p : ℝ × ℝ) z => g (location d s p.1 p.2 z)) (hg.comp (location_c d s))

lemma Tame.circle [SecondCountableTopology X] {G : X → ℝ → ℝ}
    (hg : Tame (Function.uncurry G)) :
    Tame (fun x => ∫ θ in Ioo (-π) π, G x θ) :=
  Tame.param isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self hg
end

section
variable {d : ℕ} {s : ℝ} {f : Space (d+2) → ℝ}

def dial (d : ℕ) (s : ℝ) (f : Space (d+2) → ℝ) (p : ℝ × ℝ) :=
  p.1 * (bv d s * W d p.1 * fibreMean d s f p.1 p.2)

lemma cone_polar (dp : 0 < d) (sp : 0 < s) (hf : Tame f) :
    (∫ x in cone d s, f x) =
      ∫ p in Ioo (0:ℝ) (d:ℝ) ×ˢ Ioo (-π) π, dial d s f p := by
  have D := cone_body dp sp
  let G := (cone d s).indicator f
  have i : Integrable G := ((hf.int D.bd.isCompact_closure).mono_set
      subset_closure).integrable_indicator D.op.measurableSet
  have j : Integrable (fun p => G (joiner d p)) (volume.prod volume) :=
    (join_volume d).integrable_comp_of_integrable i
  rw [← integral_indicator D.op.measurableSet,← (join_volume d).integral_comp
    (joiner d).toHomeomorph.measurableEmbedding]
  erw [integral_prod _ j]
  rw [
    ← Complex.integral_comp_polarCoord_symm,polarCoord_target]
  let K := Ioo (0:ℝ) (d:ℝ) ×ˢ Ioo (-π) π
  have mK : MeasurableSet K := measurableSet_Ioo.prod measurableSet_Ioo
  have sub : K ⊆ Ioi 0 ×ˢ Ioo (-π) π := prod_mono Ioo_subset_Ioi_self Subset.rfl
  change _ = ∫ p in K, dial d s f p
  rw [← inter_eq_self_of_subset_right sub, ← setIntegral_indicator mK]
  apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  rintro ⟨r,θ⟩ ⟨rp,hθ⟩
  change 0 < r at rp
  change r • (∫ y, (cone d s).indicator f (joiner d (Complex.polarCoord.symm (r,θ),y))) =
    K.indicator (dial d s f) (r,θ)
  rw [polar_ray,slice_plane dp sp f rp,smul_eq_mul]
  by_cases a : r < d
  · rw [indicator_of_mem (show r ∈ Ioo 0 (d:ℝ) from ⟨rp,a⟩),
      indicator_of_mem (show (r,θ) ∈ K from ⟨⟨rp,a⟩,hθ⟩)]
    rfl
  rw [indicator_of_notMem (show r ∉ Ioo 0 (d:ℝ) from fun h => a h.2),mul_zero,
    indicator_of_notMem (show (r,θ) ∉ K from fun h => a h.1.2)]

lemma dial_tame (hf : Tame f) (s : ℝ) : Tame (dial d s f) :=
  (tame_cont continuous_fst).mul
    ((tame_cont (continuous_const.mul ((cW d).comp continuous_fst))).mul (hf.on_cone s))

lemma cone_integral (dp : 0 < d) (sp : 0 < s) (hf : Tame f) :
    (∫ x in cone d s, f x) =
      bv d s * ∫ r in (0:ℝ)..d, r * W d r * ∫ θ in Ioo (-π) π, fibreMean d s f r θ := by
  have j : IntegrableOn (dial d s f) (Ioo (0:ℝ) (d:ℝ) ×ˢ Ioo (-π) π) (volume.prod volume) :=
    ((dial_tame hf s).int (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [cone_polar dp sp hf]
  erw [setIntegral_prod _ j]
  rw [intervalIntegral.integral_of_le (by positivity),
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  unfold dial
  simp only [integral_const_mul]
  ring
end

section
variable {d : ℕ} {s R : ℝ}

def core (d : ℕ) (s R : ℝ) :=
  cone d s ∩ {x | ‖base d x‖ < R}

lemma core_meas (dp : 0 < d) (sp : 0 < s) (R : ℝ) : MeasurableSet (core d s R) :=
  (cone_body dp sp).op.measurableSet.inter
    (measurableSet_lt (base d).continuous.norm.measurable measurable_const)

lemma disk_const (d : ℕ) (c : ℝ) : avgDisk d (fun _ => c) = c := by
  rw [avgDisk,setIntegral_const,smul_eq_mul]
  exact inv_mul_cancel_left₀ (bv_pos zero_lt_one d).ne' c

lemma length_circle (c : ℝ) : (∫ _θ in Ioo (-π) π, c) = 2*π*c := by
  rw [setIntegral_const,smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith [pi_pos])]
  ring

lemma core_vol (dp : 0 < d) (sp : 0 < s) (rp : 0 < R) (rd : R ≤ (d:ℝ)) :
    volume.real (core d s R) = bv d s * (2*π) * ∫ r in (0:ℝ)..R, r * W d r := by
  let S := {x | ‖base d x‖ < R}
  have ms : MeasurableSet S :=
    measurableSet_lt (base d).continuous.norm.measurable measurable_const
  have e := cone_integral dp sp (f:=phase S) (tame_phase ms)
  rw [phase,setIntegral_indicator ms,setIntegral_const,smul_eq_mul,mul_one] at e
  change volume.real (core d s R) = _ at e
  rw [e,mul_assoc,intervalIntegral.integral_of_le (Nat.cast_nonneg d),
    intervalIntegral.integral_of_le rp.le]
  congr 1
  rw [← integral_const_mul]
  have sub : Ioo 0 R ⊆ Ioc (0:ℝ) d := fun _ h => ⟨h.1,h.2.le.trans rd⟩
  rw [← setIntegral_congr_set (Ioo_ae_eq_Ioc (μ:=volume) (a:=(0:ℝ)) (b:=R)),
    ← inter_eq_self_of_subset_right sub,← setIntegral_indicator measurableSet_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  have q (θ : ℝ) (z : Space d) : location d s r θ z ∈ S ↔ r < R := by
    simp only [S,mem_ofPred_eq,location,base_join,norm_ray,abs_of_pos hr.1]
  by_cases a : r < R
  · rw [indicator_of_mem (show r ∈ Ioo 0 R from ⟨hr.1,a⟩)]
    simp only [fibreMean,indicator_of_mem ((q _ _).mpr a),disk_const,length_circle]
    ring
  rw [indicator_of_notMem (show r ∉ Ioo 0 R from fun h => a h.2)]
  simp only [fibreMean,indicator_of_notMem (fun e => a ((q _ _).mp e)),disk_const,length_circle]
  ring

lemma cone_vol (dp : 0 < d) (sp : 0 < s) :
    volume.real (cone d s) = bv d s * (2*π) * ∫ r in (0:ℝ)..d, r * W d r := by
  have eq : core d s d = cone d s :=
    inter_eq_self_of_subset_left fun _ h => (cone_bound dp sp h).1
  exact eq ▸ core_vol dp sp (by positivity : 0 < (d:ℝ)) le_rfl
end

section
variable {d : ℕ} {s R : ℝ}

lemma core_thick (d : ℕ) (s R t : ℝ) :
    Metric.thickening t (core d s R) ∩ cone d s ⊆ core d s (R+t) := by
  rintro x ⟨h,hx⟩
  obtain ⟨y,hy,lt⟩ := Metric.mem_thickening_iff.mp h
  refine ⟨hx,?_⟩
  change ‖base d x‖ < R+t
  have a : ‖base d y‖ < R := hy.2
  rw [dist_eq_norm] at lt
  have b := (base_le (x-y)).trans_lt lt
  rw [map_sub] at b
  linarith [norm_sub_norm_le (base d x) (base d y)]

lemma core_cost (dp : 0 < d) (sp : 0 < s) (rp : 0 < R) (rd : R < d) :
    relativePerimeter (cone d s) (core d s R) ≤
      ENNReal.ofReal (bv d s * (2*π) * (R*W d R)) := by
  have D := cone_body dp sp
  have m := core_meas dp sp R
  have w := W_pos dp rd
  have vp := bv_pos sp d
  by_contra! bad
  obtain ⟨C,cl,exp⟩ := expensive D m inter_subset_left (by positivity) bad
  let V (u : ℝ) := bv d s * (2*π) * ∫ x in (0:ℝ)..u, x*W d x
  have cf : Continuous (fun x => x*W d x) := continuous_id'.mul (cW d)
  have de : HasDerivAt V (bv d s * (2*π) * (R*W d R)) R :=
    (intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 R)
      cf.stronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt).const_mul _
  have ev := (de.tendsto_slope_zero.mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 from nhdsWithin_mono _ (fun _ h =>
      (ne_of_gt (show (0:ℝ) < _ from h))))).eventually (gt_mem_nhds cl)
  obtain ⟨t,low,up,tp,ts⟩ := (exp.and (ev.and
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (sub_pos.mpr rd)))))).exists
  change t⁻¹ • (V (R+t)-V R) < C at up
  rw [smul_eq_mul,inv_mul_lt_iff₀ tp] at up
  have sub := subset_inter (Metric.self_subset_thickening tp (core d s R))
    (show core d s R ⊆ cone d s from inter_subset_left)
  rw [halo,measureReal_sdiff sub m (measure_ne_top_of_subset inter_subset_right D.fin),
    core_vol dp sp rp rd.le] at low
  have k := measureReal_mono (core_thick d s R t)
    (measure_ne_top_of_subset inter_subset_left D.fin)
  rw [core_vol dp sp (add_pos rp tp) (by linarith)] at k
  unfold V at up
  linarith only [up,k,low]

lemma cone_best (hd : 1000 ≤ d) (sp : 0 < s) :
    ∃ E P, Best (cone d s) E P ∧ IsMinimizing (cone d s) E ∧ P ≤ 2 * bv d s * 0.994 := by
  have dp : 0 < d := by omega
  have D := cone_body dp sp
  obtain ⟨R,rp,rd,eq,b⟩ := median_disk hd
  have half : IsBisection (cone d s) (core d s R) := by
    apply (D.half_iff (core_meas dp sp R) inter_subset_left).mpr
    rw [core_vol dp sp rp rd.le,cone_vol dp sp,eq]
    ring
  have k := core_cost dp sp rp rd
  have rel := relax_perimeter D half.1 half.2.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top k)
  obtain ⟨F,P,H⟩ := D.best half rel
  obtain ⟨E,h,mi⟩ := H.attained D (by omega)
  refine ⟨E,P,h,mi,(H.least _ half _ rel).trans ?_⟩
  have v := bv_pos sp d
  have w := W_pos dp rd
  have l := ENNReal.toReal_mono ENNReal.ofReal_ne_top k
  rw [ENNReal.toReal_ofReal (by positivity)] at l
  linarith only [l,mul_lt_mul_of_pos_left b v]
end

/- A periodic angular transition. Only the three nearest copies of the ramp
   are needed, including when we change charts along the negative real axis. -/
def gate (δ t : ℝ) := step δ (-δ) 0 t / δ
def stair (δ t : ℝ) := gate δ (t+2*π) + gate δ t + gate δ (t-2*π)
def sector (δ a θ : ℝ) := stair δ (a-θ) - stair δ (-a-θ)

section
variable {δ a θ x : ℝ}

lemma gate_low (dp : 0 < δ) (l : x ≤ -δ) : gate δ x = 0 := by
  rw [gate,step_zero dp (by linarith) l,zero_div]

lemma gate_high (dp : 0 < δ) (l : δ ≤ x) : gate δ x = 1 := by
  rw [gate,step_one dp (by linarith) (by linarith),zero_sub,neg_neg,div_self dp.ne']

lemma gate_mono (dp : 0 < δ) : Monotone (gate δ) := by
  have m := monotone_of_deriv_nonneg ((step_C1 δ (-δ) 0).differentiable one_ne_zero)
    (fun t => (step_der dp (show -δ ≤ 0 by linarith) t).1)
  exact fun _ _ h => div_le_div_of_nonneg_right (m h) dp.le

lemma stair_mono (dp : 0 < δ) : Monotone (stair δ) := by
  intro x y h
  exact add_le_add (add_le_add (gate_mono dp (by linarith)) (gate_mono dp h))
    (gate_mono dp (by linarith))

lemma stair_C1 (δ : ℝ) : ContDiff ℝ 1 (stair δ) := by
  have c : ContDiff ℝ 1 (gate δ) := (step_C1 _ _ _).div_const _
  exact ((c.comp (contDiff_id.add contDiff_const)).add c).add
    (c.comp (contDiff_id.sub contDiff_const))

lemma stair_next (dp : 0 < δ) (ds : δ ≤ π) (l : -3*π ≤ x) (u : x ≤ π) :
    stair δ (x+2*π) = stair δ x + 1 := by
  unfold stair
  rw [gate_high dp (show δ ≤ x+2*π+2*π by linarith),
    gate_low dp (show x-2*π ≤ -δ by linarith),add_sub_cancel_right]
  ring

lemma sector_wrap (dp : 0 < δ) (ds : δ ≤ π) (a' : a ∈ Icc 0 π)
    (t : θ ∈ Icc (-π) 0) : sector δ a (θ+2*π) = sector δ a θ := by
  obtain ⟨al,ar⟩ := a'
  obtain ⟨tl,tr⟩ := t
  unfold sector
  conv_rhs =>
    rw [show a-θ = a-(θ+2*π)+2*π by ring,show -a-θ = -a-(θ+2*π)+2*π by ring,
      stair_next dp ds (by linarith) (by linarith),stair_next dp ds (by linarith) (by linarith)]
  ring

lemma sector_range (dp : 0 < δ) (ds : δ ≤ π) (a' : a ∈ Icc 0 π)
    (t : θ ∈ Icc (-π) π) : sector δ a θ ∈ Icc (0:ℝ) 1 := by
  obtain ⟨al,ar⟩ := a'
  obtain ⟨tl,tr⟩ := t
  refine ⟨sub_nonneg.mpr (stair_mono dp (show -a-θ ≤ a-θ by linarith)),?_⟩
  have b := stair_mono dp (show a-θ ≤ -a-θ+2*π by linarith)
  rw [stair_next dp ds (by linarith) (by linarith)] at b
  unfold sector
  linarith

lemma sector_zero (δ θ : ℝ) : sector δ 0 θ = 0 := by simp [sector]
lemma sector_full (dp : 0 < δ) (ds : δ ≤ π) (t : θ ∈ Icc (-π) π) :
    sector δ π θ = 1 := by
  obtain ⟨tl,tr⟩ := t
  unfold sector
  rw [show π-θ = -π-θ+2*π by ring,stair_next dp ds (by linarith) (by linarith)]
  ring
end

section
variable {a θ δ x : ℝ}

lemma stair_pos_band (dp : 0 < δ) (l : δ ≤ x) (r : x ≤ 2*π-δ) :
    stair δ x = 2 := by
  rw [stair,gate_high dp (by linarith [pi_pos] : δ ≤ x+2*π),gate_high dp l,
    gate_low dp (by linarith : x-2*π ≤ -δ)]
  norm_num

lemma stair_neg_band (dp : 0 < δ) (l : -2*π+δ ≤ x) (r : x ≤ -δ) :
    stair δ x = 1 := by
  rw [stair,gate_high dp (by linarith : δ ≤ x+2*π),gate_low dp r,
    gate_low dp (by linarith [pi_pos] : x-2*π ≤ -δ)]
  norm_num

lemma sector_in (dp : 0 < δ) (u : a ≤ π) (h : |θ| ≤ a-δ) : sector δ a θ = 1 := by
  obtain ⟨l,r⟩ := abs_le.mp h
  rw [sector,stair_pos_band dp (by linarith : δ ≤ a-θ) (by linarith),
    stair_neg_band dp (by linarith) (by linarith)]
  norm_num

lemma sector_out (dp : 0 < δ) (p : 0 ≤ a) (t : θ ∈ Icc (-π) π)
    (h : a+δ ≤ |θ|) : sector δ a θ = 0 := by
  obtain ⟨l,r⟩ := t
  rcases le_total 0 θ with hl|hl
  · rw [abs_of_nonneg hl] at h
    rw [sector,stair_neg_band dp (x:=a-θ) (by linarith) (by linarith),
      stair_neg_band dp (by linarith) (by linarith),sub_self]
  rw [abs_of_nonpos hl] at h
  rw [sector,stair_pos_band dp (x:=a-θ) (by linarith) (by linarith),
    stair_pos_band dp (by linarith) (by linarith),sub_self]

def stripe (a δ : ℝ) := Icc (a-δ) (a+δ) ∪ Icc (-a-δ) (-a+δ)
def ideal (a θ : ℝ) := (Ioo (-a) a).indicator (fun _ => (1:ℝ)) θ

lemma sector_err (dp : 0 < δ) (ds : δ ≤ π) (ha : a ∈ Icc 0 π) (t : θ ∈ Icc (-π) π) :
    |sector δ a θ-ideal a θ| ≤ (stripe a δ).indicator (fun _ => (1:ℝ)) θ := by
  by_cases b : θ ∈ stripe a δ
  · rw [indicator_of_mem b]
    obtain ⟨l,r⟩ := sector_range dp ds ha t
    by_cases e : θ ∈ Ioo (-a) a
    · rw [ideal,indicator_of_mem e,abs_le]; constructor <;> linarith
    rw [ideal,indicator_of_notMem e,sub_zero,abs_of_nonneg l]; exact r
  rw [indicator_of_notMem b]
  simp only [stripe,mem_union,mem_Icc,not_or,not_and,not_le] at b
  by_cases h : |θ| < a
  · obtain ⟨l,r⟩ := abs_lt.mp h
    have k : |θ| ≤ a-δ := by
      rw [abs_le]; constructor <;> by_contra! bad <;>
        first | linarith [b.1 (by linarith)] | linarith [b.2 (by linarith)]
    rw [sector_in dp ha.2 k,ideal,indicator_of_mem (show θ ∈ Ioo (-a) a from ⟨l,r⟩)]
    simp
  have e : θ ∉ Ioo (-a) a := fun he => h (abs_lt.mpr he)
  have k : a+δ ≤ |θ| := by
    rcases le_total 0 θ with p|p
    · rw [abs_of_nonneg p] at h ⊢; linarith [b.1 (by linarith)]
    rw [abs_of_nonpos p] at h ⊢
    by_contra! bad
    linarith [b.2 (by linarith)]
  rw [sector_out dp ha.1 t k,ideal,indicator_of_notMem e]
  simp
end

section
variable {δ : ℝ} {g : ℝ → ℝ}

def fan (δ : ℝ) (g : ℝ → ℝ) (z : ℂ) := sector δ (g ‖z‖) z.arg

lemma fan_range (dp : 0 < δ) (ds : δ ≤ π) (hg : ∀ r, g r ∈ Icc 0 π) (z : ℂ) :
    fan δ g z ∈ Icc (0:ℝ) 1 :=
  sector_range dp ds (hg _) ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩

lemma arg_C1 {z : ℂ} (hz : z ∈ Complex.slitPlane) : ContDiffAt ℝ 1 Complex.arg z := by
  have h : ContDiffAt ℝ 1 Complex.log z :=
    (Complex.contDiffAt_log hz (n:=1)).restrict_scalars ℝ
  have e : Complex.arg = Complex.imCLM ∘ Complex.log := by
    ext x; exact (Complex.log_im x).symm
  rw [e]
  exact Complex.imCLM.contDiff.contDiffAt.comp z h

lemma fan_other (dp : 0 < δ) (ds : δ ≤ π) (hg : ∀ r, g r ∈ Icc 0 π)
    {z : ℂ} (neg : z.re < 0) :
    fan δ g z = sector δ (g ‖z‖) ((-z).arg + π) := by
  rcases lt_or_ge z.im 0 with l|l
  · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg l,add_assoc,← two_mul]
    exact (sector_wrap dp ds (hg _) ⟨(Complex.neg_pi_lt_arg _).le,
      (Complex.arg_neg_iff.mpr l).le⟩).symm
  have e : 0 < z.im ∨ z.im = 0 ∧ z.re < 0 := by
    rcases l.eq_or_lt with h|h
    · exact Or.inr ⟨h.symm,neg⟩
    exact Or.inl h
  rw [Complex.arg_neg_eq_arg_sub_pi_iff.mpr e,sub_add_cancel]
  rfl

lemma fan_C1 (dp : 0 < δ) (ds : δ ≤ π) (hg : ∀ r, g r ∈ Icc 0 π) (cg : ContDiff ℝ 1 g)
    {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ 1 (fan δ g) z := by
  have cr : ContDiffAt ℝ 1 (fun x : ℂ => g ‖x‖) z :=
    cg.contDiffAt.comp z (contDiffAt_norm ℝ hz)
  have aux (f : ℂ → ℝ) (cf : ContDiffAt ℝ 1 f z) :
      ContDiffAt ℝ 1 (fun x : ℂ => sector δ (g ‖x‖) (f x)) z :=
    ((stair_C1 δ).contDiffAt.comp z (cr.sub cf)).sub
      ((stair_C1 δ).contDiffAt.comp z (cr.neg.sub cf))
  by_cases neg : z.re < 0
  · have a : -z ∈ Complex.slitPlane := Or.inl (by simpa using neg)
    apply (aux (fun x => (-x).arg + π)
      (((arg_C1 a).comp z contDiffAt_id.neg).add contDiffAt_const)).congr_of_eventuallyEq
    filter_upwards [Complex.continuous_re.continuousAt.eventually (gt_mem_nhds neg)] with x hx
    exact fan_other dp ds hg hx
  apply aux Complex.arg
  apply arg_C1
  by_cases hi : z.im = 0
  · left
    exact lt_of_le_of_ne (not_lt.mp neg) (fun eq => hz (Complex.ext eq.symm hi))
  exact Or.inr hi
end

section
variable {δ a θ : ℝ}

def spike (δ : ℝ) := deriv (stair δ)
def rims (δ a θ : ℝ) := spike δ (a-θ) + spike δ (-a-θ)

lemma spike_diff (δ x : ℝ) : HasDerivAt (stair δ) (spike δ x) x :=
  ((stair_C1 δ).differentiable one_ne_zero x).hasDerivAt

lemma spike_nn (dp : 0 < δ) (x : ℝ) : 0 ≤ spike δ x :=
  (stair_mono dp).deriv_nonneg

lemma spike_int (dp : 0 < δ) (ds : δ ≤ π) (l : -π ≤ a) (r : a ≤ π) :
    (∫ θ in Ioo (-π) π, spike δ (a-θ)) = 1 := by
  have c : Continuous (spike δ) := (stair_C1 δ).continuous_deriv le_rfl
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    intervalIntegral.integral_comp_sub_left,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => spike_diff δ x) (c.intervalIntegrable _ _),
    show a- -π = a-π+2*π by ring,stair_next dp ds (by linarith [pi_pos]) (by linarith [pi_pos])]
  ring

lemma rims_cont (δ : ℝ) : Continuous (Function.uncurry (rims δ)) := by
  have c : Continuous (spike δ) := (stair_C1 δ).continuous_deriv le_rfl
  exact (c.comp (continuous_fst.sub continuous_snd)).add
    (c.comp (continuous_fst.neg.sub continuous_snd))

lemma rims_int (dp : 0 < δ) (ds : δ ≤ π) (ha : a ∈ Icc 0 π) :
    (∫ θ in Ioo (-π) π, rims δ a θ) = 2 := by
  have c : Continuous (spike δ) := (stair_C1 δ).continuous_deriv le_rfl
  have i (b : ℝ) : IntegrableOn (fun θ => spike δ (b-θ)) (Ioo (-π) π) :=
    ((show Continuous (fun θ => spike δ (b-θ)) from
      c.comp (continuous_const.sub continuous_id')).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  obtain ⟨l,r⟩ := ha
  unfold rims
  rw [integral_add (i a) (i (-a)),spike_int dp ds (by linarith) r,
    spike_int dp ds (by linarith) (by linarith)]
  norm_num

lemma sector_dθ (δ a θ : ℝ) :
    HasDerivAt (sector δ a) (spike δ (-a-θ)-spike δ (a-θ)) θ := by
  have p (b : ℝ) := (spike_diff δ (b-θ)).comp θ ((hasDerivAt_id' θ).const_sub b)
  convert! (p a).fun_sub (p (-a)) using 1
  ring

lemma sector_dr {g : ℝ → ℝ} (cg : ContDiff ℝ 1 g) (δ θ r : ℝ) :
    HasDerivAt (fun x => sector δ (g x) θ) (rims δ (g r) θ * deriv g r) r := by
  have p := (cg.differentiable one_ne_zero r).hasDerivAt
  have v := (spike_diff δ (g r-θ)).comp r (p.sub_const θ)
  have w := (spike_diff δ (-g r-θ)).comp r (p.neg.sub_const θ)
  convert! v.fun_sub w using 1
  unfold rims
  ring
end

def turnDir (θ : ℝ) := direction θ * Complex.I

lemma direction_has (θ : ℝ) : HasDerivAt direction (turnDir θ) θ := by
  have d := ((hasDerivAt_id' θ).ofReal_comp.mul_const Complex.I).cexp
  unfold turnDir
  rw [show direction = fun t : ℝ => Complex.exp (t*Complex.I) from funext direction_eq]
  simpa [direction_eq] using d

lemma axes (θ x y : ℝ) :
    ‖x • direction θ + y • turnDir θ‖^2 = x^2 + y^2 := by
  have e : x • direction θ + y • turnDir θ =
      ((x:ℂ) + y*Complex.I) * direction θ := by
    simp only [turnDir,Complex.real_smul]
    ring
  rw [e,norm_mul,norm_direction,mul_one,Complex.sq_norm]
  simp [Complex.normSq_apply,pow_two]

lemma axis_repr (z : ℂ) (θ : ℝ) : ∃ x y : ℝ, z = x • direction θ + y • turnDir θ := by
  have nz : direction θ ≠ 0 := by intro e; simpa [e] using norm_direction θ
  let a := z / direction θ
  refine ⟨a.re,a.im,?_⟩
  calc
    _ = a * direction θ := (div_mul_cancel₀ _ nz).symm
    _ = _ := by
      conv_lhs => lhs; rw [← Complex.re_add_im a]
      simp only [turnDir,Complex.real_smul]; ring

lemma two_axes_bound (L : ℂ →L[ℝ] ℝ) (θ : ℝ) {C : ℝ} (cp : 0 ≤ C)
    (b : (L (direction θ))^2 + (L (turnDir θ))^2 ≤ C^2) : ‖L‖ ≤ C := by
  apply L.opNorm_le_bound cp
  intro z
  obtain ⟨x,y,rfl⟩ := axis_repr z θ
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.norm_eq_abs,sq_abs,mul_pow,axes]
  linarith only [sq_nonneg (x*L (turnDir θ)-y*L (direction θ)),
    mul_le_mul_of_nonneg_right b (show 0 ≤ x^2+y^2 by positivity)]

section
variable {δ r θ : ℝ} {g : ℝ → ℝ}

lemma fan_ray (δ : ℝ) (g : ℝ → ℝ) (rp : 0 < r) (ht : θ ∈ Ioo (-π) π) :
    fan δ g (ray r θ) = sector δ (g r) θ := by
  rw [fan,norm_ray,abs_of_pos rp,arg_ray rp (Ioo_subset_Ioc_self ht)]

lemma fan_components (dp : 0 < δ) (ds : δ ≤ π)
    (cg : ContDiff ℝ 1 g) (hg : ∀ r, g r ∈ Icc 0 π) (rp : 0 < r) (ht : θ ∈ Ioo (-π) π) :
    let L := fderiv ℝ (fan δ g) (ray r θ)
    L (direction θ) = rims δ (g r) θ * deriv g r ∧
    r * L (turnDir θ) = spike δ (-g r - θ) - spike δ (g r - θ) := by
  have nz : ray r θ ≠ 0 := norm_pos_iff.mp (by rw [norm_ray,abs_of_pos rp]; exact rp)
  have hf := ((fan_C1 dp ds hg cg nz).differentiableAt one_ne_zero).hasFDerivAt
  constructor
  · have d : HasDerivAt (fun t => ray t θ) (direction θ) r := by
      have p := (hasDerivAt_id' r).smul_const (direction θ)
      rw [one_smul] at p
      exact p
    apply (hf.comp_hasDerivAt r d).unique
    apply (sector_dr cg δ θ r).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds rp] with t tp
    exact fan_ray δ g tp ht
  · have d : HasDerivAt (ray r) (r • turnDir θ) θ := (direction_has θ).const_smul r
    have k := hf.comp_hasDerivAt θ d
    rw [map_smul,smul_eq_mul] at k
    apply k.unique
    apply (sector_dθ δ (g r) θ).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with a ha
    exact fan_ray δ g rp ha
end

section
variable {δ r θ : ℝ} {g : ℝ → ℝ}

lemma rims_nn (dp : 0 < δ) (a θ : ℝ) : 0 ≤ rims δ a θ :=
  add_nonneg (spike_nn dp _) (spike_nn dp _)

lemma fan_bound (dp : 0 < δ) (ds : δ ≤ π)
    (cg : ContDiff ℝ 1 g) (hg : ∀ r, g r ∈ Icc 0 π) (rp : 0 < r) (t : θ ∈ Ioo (-π) π) :
    r * ‖fderiv ℝ (fan δ g) (ray r θ)‖ ≤
      if 0 < g r ∧ g r < π then rims δ (g r) θ * arc r (deriv g r) else 0 := by
  split
  · let L := fderiv ℝ (fan δ g) (ray r θ)
    let m := rims δ (g r) θ
    have mn : 0 ≤ m := rims_nn dp _ _
    obtain ⟨e,f⟩ := fan_components dp ds cg hg rp t
    change L (direction θ) = m*deriv g r at e
    have b : (r*L (turnDir θ))^2 ≤ m^2 := by
      rw [show r*L (turnDir θ) = _ from f]
      unfold m rims
      linarith only [mul_nonneg (spike_nn dp (-g r-θ)) (spike_nn dp (g r-θ))]
    rw [← le_div_iff₀' rp]
    apply two_axes_bound L θ (by unfold arc; positivity)
    rw [div_pow,mul_pow,arc,Real.sq_sqrt (by positivity),le_div_iff₀ (pow_pos rp 2),e]
    linarith only [b]
  · rename_i bad
    have e : fan δ g (ray r θ) = 0 ∨ fan δ g (ray r θ) = 1 := by
      rw [fan_ray δ g rp t]
      obtain ⟨lo,hi⟩ := hg r
      rcases lo.eq_or_lt with a|a
      · exact Or.inl (by rw [← a,sector_zero])
      rw [le_antisymm hi (not_lt.mp (fun b => bad ⟨a,b⟩))]
      exact Or.inr (sector_full dp ds (Ioo_subset_Icc_self t))
    rw [phase_flat (fan_range dp ds hg) e,norm_zero,mul_zero]
end

def iris (δ : ℝ) (z : ℂ) := gate δ (‖z‖-2*δ)
def visor (δ : ℝ) (g : ℝ → ℝ) (z : ℂ) := iris δ z * fan δ g z

section
variable {d : ℕ} {δ r θ : ℝ} {g : ℝ → ℝ}

lemma iris_zero (dp : 0 < δ) {z : ℂ} (le : ‖z‖ ≤ δ) : iris δ z = 0 :=
  gate_low dp (by linarith)

lemma iris_one (dp : 0 < δ) {z : ℂ} (le : 3*δ ≤ ‖z‖) : iris δ z = 1 :=
  gate_high dp (by linarith)

lemma iris_range (dp : 0 < δ) (z : ℂ) : iris δ z ∈ Icc (0:ℝ) 1 := by
  obtain ⟨l,r⟩ := step_range dp (show -δ ≤ 0 by linarith) (‖z‖-2*δ)
  exact ⟨div_nonneg l dp.le,(div_le_one dp).mpr (by linarith)⟩

lemma iris_C1 (dp : 0 < δ) : ContDiff ℝ 1 (iris δ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases e : z = 0
  · subst z
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) dp] with z hz
    exact iris_zero dp (le_of_lt (by simpa [Metric.mem_ball] using hz))
  exact ((step_C1 _ _ _).contDiffAt.comp z
    ((contDiffAt_norm ℝ e).sub contDiffAt_const)).div_const _

lemma iris_lip (dp : 0 < δ) (z : ℂ) : ‖fderiv ℝ (iris δ) z‖ ≤ δ⁻¹ := by
  have l : LipschitzWith ⟨δ⁻¹,(inv_pos.mpr dp).le⟩ (iris δ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [iris,iris,gate,gate,Real.dist_eq,← sub_div,abs_div,abs_of_pos dp,div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr dp).le
    apply (step_lip dp (by linarith) _ _).trans
    rw [sub_sub_sub_cancel_right,← Real.dist_eq]
    simpa only [dist_eq_norm] using dist_norm_norm_le x y
  exact norm_fderiv_le_of_lipschitz ℝ l

lemma visor_C1 (dp : 0 < δ) (ds : δ ≤ π) (G : Profile d g) : ContDiff ℝ 1 (visor δ g) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases e : z = 0
  · subst z
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) dp] with z hz
    rw [visor,iris_zero dp (le_of_lt (by simpa [Metric.mem_ball] using hz)),zero_mul]
  exact (iris_C1 dp).contDiffAt.mul (fan_C1 dp ds G.range G.smooth e)

lemma visor_range (dp : 0 < δ) (ds : δ ≤ π) (G : Profile d g) (z : ℂ) :
    visor δ g z ∈ Icc (0:ℝ) 1 := by
  have a := iris_range dp z
  have b := fan_range dp ds G.range z
  exact ⟨mul_nonneg a.1 b.1,mul_le_one₀ a.2 b.1 b.2⟩

lemma visor_grad (dp : 0 < δ) (ds : δ ≤ π) (G : Profile d g) {z : ℂ} (nz : z ≠ 0) :
    ‖fderiv ℝ (visor δ g) z‖ ≤
      ‖fderiv ℝ (fan δ g) z‖ + ‖fderiv ℝ (iris δ) z‖ := by
  unfold visor
  rw [fderiv_fun_mul ((iris_C1 dp).differentiable one_ne_zero z)
    ((fan_C1 dp ds G.range G.smooth nz).differentiableAt one_ne_zero)]
  apply (norm_add_le _ _).trans
  have a := iris_range dp z
  have b := fan_range dp ds G.range z
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg a.1,abs_of_nonneg b.1]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) a.2)
    (mul_le_of_le_one_left (norm_nonneg _) b.2)
end

section
variable {d : ℕ} {s : ℝ} {g : ℂ → ℝ}

def ringMean (d : ℕ) (g : ℂ → ℝ) (r : ℝ) :=
  r * W d r * ∫ θ in Ioo (-π) π, g (ray r θ)

lemma ring_int (hg : Tame g) (d : ℕ) : IntegrableOn (ringMean d g) (Ioo 0 d) := by
  have c : Continuous (fun p : ℝ × ℝ => ray p.1 p.2) :=
    continuous_fst.smul (direction_smooth.continuous.comp continuous_snd)
  have b := Tame.circle (G:=fun r θ => g (ray r θ)) (hg.comp c)
  have e : Tame (ringMean d g) := (tame_cont (continuous_id'.mul (cW d))).mul b
  exact (e.int isCompact_Icc).mono_set Ioo_subset_Icc_self

lemma planar (dp : 0 < d) (sp : 0 < s) (hg : Tame g) :
    (∫ x in cone d s, g (base d x)) = bv d s * ∫ r in Ioo (0:ℝ) d, ringMean d g r := by
  have h := cone_integral dp sp (hg.comp (base d).continuous)
  rw [intervalIntegral.integral_of_le (by positivity),← setIntegral_congr_set Ioo_ae_eq_Ioc] at h
  simpa only [Function.comp_apply,fibreMean,location,base_join,disk_const,ringMean] using h

def aperture (g : ℝ → ℝ) := {z : ℂ | z.arg ∈ Ioo (-g ‖z‖) (g ‖z‖)}
def wedge (d : ℕ) (s : ℝ) (g : ℝ → ℝ) := cone d s ∩ base d ⁻¹' aperture g

lemma aperture_meas {g : ℝ → ℝ} (cg : Continuous g) : MeasurableSet (aperture g) := by
  have h := (cg.comp (continuous_norm (E:=ℂ))).measurable
  exact (measurableSet_lt h.neg Complex.measurable_arg).inter (measurableSet_lt Complex.measurable_arg h)

def planarPhase (g : ℝ → ℝ) := (aperture g).indicator (fun _ => (1:ℝ))

lemma phase_ray (g : ℝ → ℝ) {r θ : ℝ} (rp : 0 < r) (t : θ ∈ Ioo (-π) π) :
    planarPhase g (ray r θ) = ideal (g r) θ := by
  have e : ray r θ ∈ aperture g ↔ θ ∈ Ioo (-g r) (g r) := by
    simp only [aperture,mem_ofPred_eq,arg_ray rp (Ioo_subset_Ioc_self t),norm_ray,abs_of_pos rp]
  unfold planarPhase ideal
  by_cases h : θ ∈ Ioo (-g r) (g r)
  · exact (indicator_of_mem (e.mpr h) _).trans (indicator_of_mem h (fun _ => (1:ℝ))).symm
  exact (indicator_of_notMem (mt e.mp h) _).trans (indicator_of_notMem h _).symm

lemma wedge_half (dp : 0 < d) (sp : 0 < s) {g : ℝ → ℝ} (G : Profile d g) :
    IsBisection (cone d s) (wedge d s g) := by
  have D := cone_body dp sp
  have a := aperture_meas G.smooth.continuous
  have m := a.preimage (base d).continuous.measurable
  apply (D.half_iff (D.op.measurableSet.inter m) inter_subset_left).mpr
  have val : volume.real (wedge d s g) = bv d s * ∫ r in Ioo (0:ℝ) d,
      ringMean d (planarPhase g) r := by
    have e := planar dp sp (g:=planarPhase g) (tame_phase a)
    change (∫ x in cone d s, (base d ⁻¹' aperture g).indicator (fun _ => (1:ℝ)) x) = _ at e
    rw [setIntegral_indicator m,setIntegral_const,smul_eq_mul,mul_one] at e
    exact e
  have eq : ∀ r ∈ Ioo (0:ℝ) d, ringMean d (planarPhase g) r = 2 * (r*W d r*g r) := by
    intro r hr
    have t : (∫ θ in Ioo (-π) π, planarPhase g (ray r θ)) = 2*g r := by
      rw [setIntegral_congr_fun measurableSet_Ioo (fun θ h => phase_ray g hr.1 h)]
      unfold ideal
      rw [setIntegral_indicator measurableSet_Ioo,
        inter_eq_self_of_subset_right (Ioo_subset_Ioo (neg_le_neg (G.range r).2) (G.range r).2),
        setIntegral_const,smul_eq_mul,Real.volume_real_Ioo_of_le (by linarith [(G.range r).1])]
      ring
    rw [ringMean,t]; ring
  change volume.real (wedge d s g) = _
  rw [val,setIntegral_congr_fun measurableSet_Ioo eq,integral_const_mul,
    setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le (Nat.cast_nonneg d),
    G.mass,cone_vol dp sp]
  ring
end

section
variable {d : ℕ} {g : ℝ → ℝ} {δ r : ℝ}

def visorErr (δ : ℝ) (g : ℝ → ℝ) (z : ℂ) := |visor δ g z - planarPhase g z|

lemma visorErr_range (dp : 0 < δ) (ds : δ ≤ π) (G : Profile d g) (z : ℂ) :
    visorErr δ g z ∈ Icc (0:ℝ) 1 := by
  obtain ⟨l,u⟩ := visor_range dp ds G z
  refine ⟨abs_nonneg _,?_⟩
  by_cases e : z ∈ aperture g
  · rw [visorErr,planarPhase,indicator_of_mem e,abs_le]; constructor <;> linarith
  rw [visorErr,planarPhase,indicator_of_notMem e,sub_zero,abs_of_nonneg l]
  exact u

lemma visorErr_tame (dp : 0 < δ) (ds : δ ≤ π) (G : Profile d g) : Tame (visorErr δ g) := by
  have a := aperture_meas G.smooth.continuous
  refine ⟨((visor_C1 dp ds G).continuous.measurable.sub
    (measurable_const.indicator a)).abs,fun _ _ => ⟨1,fun z _ => ?_⟩⟩
  have e := visorErr_range dp ds G z
  rw [Real.norm_eq_abs,abs_of_nonneg e.1]
  exact e.2

lemma W_one (_hd : 0 < d) (hr : r ∈ Icc (0:ℝ) d) : W d r ≤ 1 :=
  (W_le hr.2).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr.1))

lemma err_circle (dp : 0 < δ) (ds : δ ≤ π) (G : Profile d g) (hd : 0 < d)
    (hr : r ∈ Ioo (0:ℝ) d) :
    ringMean d (visorErr δ g) r ≤ (6*π + 4*d)*δ := by
  let A := Ioo (-π) π
  have c : Continuous (fun θ => ray r θ) := (continuous_const (y:=r)).smul direction_smooth.continuous
  have i : IntegrableOn (fun θ => visorErr δ g (ray r θ)) A :=
    (((visorErr_tame dp ds G).comp c).int isCompact_Icc).mono_set Ioo_subset_Icc_self
  have wp := W_pos hd hr.2
  have wu := W_one hd (Ioo_subset_Icc_self hr)
  have rp := hr.1
  have m : MeasurableSet A := measurableSet_Ioo
  have fi : volume A ≠ ⊤ := measure_ne_top_of_subset Ioo_subset_Icc_self isCompact_Icc.measure_lt_top.ne
  unfold ringMean
  by_cases b : 3*δ ≤ r
  · have ms : MeasurableSet (stripe (g r) δ) := measurableSet_Icc.union measurableSet_Icc
    have j := setIntegral_mono_on i ((integrableOn_const (C:=(1:ℝ)) fi).indicator ms)
      m (by
        intro θ ht
        rw [visorErr,phase_ray g rp ht,visor,iris_one dp (by rw [norm_ray,abs_of_pos rp]; exact b),
          one_mul,fan_ray δ g rp ht]
        exact sector_err dp ds (G.range r) (Ioo_subset_Icc_self ht))
    have fin : volume (stripe (g r) δ) ≠ ⊤ :=
      (isCompact_Icc.union isCompact_Icc).measure_lt_top.ne
    rw [setIntegral_indicator ms,setIntegral_const,smul_eq_mul,mul_one] at j
    have a := measureReal_mono (inter_subset_right (s:=A)) fin
    have k := measureReal_union_le (μ:=(volume : Measure ℝ))
      (Icc (g r-δ) (g r+δ)) (Icc (-g r-δ) (-g r+δ))
    rw [Real.volume_real_Icc_of_le (by linarith),Real.volume_real_Icc_of_le (by linarith)] at k
    have l := (j.trans a).trans k
    apply (mul_le_mul_of_nonneg_left l (mul_pos rp wp).le).trans
    linarith only [mul_le_mul_of_nonneg_right (show r*W d r ≤ d from
      (mul_le_of_le_one_right rp.le wu).trans hr.2.le) dp.le,mul_pos pi_pos dp]
  · have k := setIntegral_mono_on i (integrableOn_const (C:=(1:ℝ)) fi) m
      (fun θ _ => (visorErr_range dp ds G _).2)
    rw [length_circle] at k
    apply (mul_le_mul_of_nonneg_left k (mul_pos rp wp).le).trans
    linarith only [mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right rp.le wu).trans
      (lt_of_not_ge b).le) pi_pos.le, mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) dp.le]
end

section
variable {d : ℕ} {g : ℝ → ℝ} {δ r : ℝ}

def edgeCharge (δ : ℝ) := (Ioo (0:ℝ) (3*δ)).indicator (fun _ => (3:ℝ))

lemma radial_bound (dp : 0 < δ) (r : ℝ) (rp : 0 < r) (θ : ℝ) :
    r * ‖fderiv ℝ (iris δ) (ray r θ)‖ ≤ edgeCharge δ r := by
  by_cases h : r < 3*δ
  · rw [edgeCharge,indicator_of_mem (show r ∈ Ioo 0 (3*δ) from ⟨rp,h⟩)]
    exact (mul_le_mul_of_nonneg_left (iris_lip dp _) rp.le).trans
      (by rw [← div_eq_mul_inv,div_le_iff₀ dp]; exact h.le)
  rw [edgeCharge,indicator_of_notMem (show r ∉ Ioo 0 (3*δ) from fun a => h a.2),
    phase_flat (iris_range dp) (Or.inr (iris_one dp (by
      rw [norm_ray,abs_of_pos rp]; exact le_of_not_gt h))),norm_zero,mul_zero]

def planeGrad (v : ℂ → ℝ) (z : ℂ) := ‖fderiv ℝ v z‖

lemma visor_ring (dp : 0 < δ) (ds : δ ≤ π) (G : Profile d g) (hd : 0 < d)
    (hr : r ∈ Ioo (0:ℝ) d) :
    ringMean d (planeGrad (visor δ g)) r ≤ 2*density d g r + 2*π*edgeCharge δ r := by
  have rp := hr.1
  have wp := W_pos hd hr.2
  have wu := W_one hd (Ioo_subset_Icc_self hr)
  let s := if 0 < g r ∧ g r < π then arc r (deriv g r) else 0
  let f (θ : ℝ) := planeGrad (visor δ g) (ray r θ)
  have cf : Continuous f :=
    ((visor_C1 dp ds G).continuous_fderiv one_ne_zero).norm.comp
      (show Continuous (ray r) from (continuous_const (y:=r)).smul direction_smooth.continuous)
  have ci : IntegrableOn f (Ioo (-π) π) := cf.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have cr : Continuous (rims δ (g r)) :=
    (rims_cont δ).comp (continuous_const.prodMk continuous_id')
  have ir : IntegrableOn (rims δ (g r)) (Ioo (-π) π) :=
    cr.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have it : IntegrableOn (fun _ : ℝ => edgeCharge δ r) (Ioo (-π) π) :=
    integrableOn_const (measure_ne_top_of_subset Ioo_subset_Icc_self isCompact_Icc.measure_lt_top.ne)
  have l := setIntegral_mono_on (ci.const_mul r) ((ir.mul_const s).add it)
    measurableSet_Ioo (fun θ ht => by
      have nz : ray r θ ≠ 0 := norm_pos_iff.mp (by rw [norm_ray,abs_of_pos rp]; exact rp)
      have k := mul_le_mul_of_nonneg_left (visor_grad dp ds G nz) rp.le
      rw [mul_add] at k
      apply k.trans
      apply add_le_add _ (radial_bound dp r rp θ)
      have p := fan_bound dp ds G.smooth G.range rp ht
      unfold s
      split_ifs at p ⊢ <;> simpa only [mul_zero] using p)
  simp only [Pi.add_apply] at l
  rw [integral_const_mul,integral_add (ir.mul_const s) it,integral_mul_const,
    rims_int dp ds (G.range r), length_circle] at l
  have e : density d g r = W d r * s := by unfold s density; split <;> simp
  have n : 0 ≤ edgeCharge δ r := indicator_nonneg (fun _ _ => by norm_num) _
  change r*W d r * (∫ θ in Ioo (-π) π, f θ) ≤ _
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left l wp.le,
    mul_le_mul_of_nonneg_right wu (mul_nonneg pi_pos.le n)]
end

section
variable {d : ℕ} {s δ : ℝ} {g : ℝ → ℝ}

lemma lift_error (dp : 0 < δ) (ds : δ ≤ π) (G : Profile d g) (hd : 0 < d) (sp : 0 < s) :
    err (cone d s) (wedge d s g) (visor δ g ∘ base d) ≤ bv d s * d * (6*π+4*d) * δ := by
  have t := visorErr_tame dp ds G
  have D := cone_body hd sp
  have e : err (cone d s) (wedge d s g) (visor δ g ∘ base d) =
      ∫ x in cone d s, visorErr δ g (base d x) := by
    apply setIntegral_congr_fun D.op.measurableSet
    intro x hx
    by_cases h : base d x ∈ aperture g <;>
      simp [visorErr,planarPhase,phase,wedge,h,hx]
  have fi : volume (Ioo (0:ℝ) d) ≠ ⊤ :=
    measure_ne_top_of_subset Ioo_subset_Icc_self isCompact_Icc.measure_lt_top.ne
  have b := setIntegral_mono_on (ring_int t d)
    (integrableOn_const (C:=(6*π+4*d)*δ) fi) measurableSet_Ioo
    (fun _ hr => err_circle dp ds G hd hr)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo_of_le (Nat.cast_nonneg d),sub_zero] at b
  rw [e,planar hd sp t]
  exact (mul_le_mul_of_nonneg_left b (bv_pos sp d).le).trans_eq (by ring)

lemma edge_int (dp : 0 < δ) (d : ℕ) :
    IntegrableOn (edgeCharge δ) (Ioo (0:ℝ) d) ∧
    (∫ r in Ioo (0:ℝ) d, edgeCharge δ r) ≤ 9 * δ := by
  have fi : volume (Ioo (0:ℝ) (3*δ)) ≠ ⊤ :=
    measure_ne_top_of_subset Ioo_subset_Icc_self isCompact_Icc.measure_lt_top.ne
  refine ⟨((integrableOn_const (C:=(3:ℝ)) fi).integrable_indicator measurableSet_Ioo).integrableOn,?_⟩
  rw [edgeCharge,setIntegral_indicator measurableSet_Ioo,setIntegral_const,smul_eq_mul]
  have b := measureReal_mono (inter_subset_right (s:=Ioo (0:ℝ) d)) fi
  rw [Real.volume_real_Ioo_of_le (by positivity),sub_zero] at b
  linarith

lemma lift_bound {v : ℂ → ℝ} (hv : ContDiff ℝ 1 v) (D : Body (cone d s)) :
    energy (cone d s) (v ∘ base d) ≤ ∫ x in cone d s, planeGrad v (base d x) := by
  have c : Continuous (planeGrad v) := (hv.continuous_fderiv one_ne_zero).norm
  have h := hv.comp (base d).contDiff
  apply setIntegral_mono_on (D.int (h.continuous_fderiv one_ne_zero).norm)
    (D.int (c.comp (base d).continuous)) D.op.measurableSet
  intro x _
  have b := (base d).opNorm_le_bound zero_le_one
    (fun x => by rw [one_mul]; exact base_le x)
  rw [fderiv_comp x (hv.differentiable one_ne_zero _) ((base d).differentiableAt),
    ContinuousLinearMap.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right
    (norm_nonneg _) b)
end

section
variable {d : ℕ} {s δ : ℝ} {g : ℝ → ℝ}

lemma lift_energy (dp : 0 < δ) (ds : δ ≤ π) (G : Profile d g) (hd : 0 < d) (sp : 0 < s) :
    energy (cone d s) (visor δ g ∘ base d) ≤
      2 * bv d s * J d g + bv d s * (18*π) * δ := by
  have t : Tame (planeGrad (visor δ g)) :=
    tame_cont ((visor_C1 dp ds G).continuous_fderiv one_ne_zero).norm
  apply (lift_bound (visor_C1 dp ds G) (cone_body hd sp)).trans
  rw [planar hd sp t]
  have i : IntegrableOn (density d g) (Ioo (0:ℝ) d) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg d)).mp
      (G.int 0 d)).mono_set Ioo_subset_Ioc_self
  obtain ⟨j,e⟩ := edge_int dp d
  have l := setIntegral_mono_on (ring_int t d) ((i.const_mul 2).add (j.const_mul (2*π)))
    measurableSet_Ioo (fun _ hr => visor_ring dp ds G hd hr)
  simp only [Pi.add_apply] at l
  rw [integral_add (i.const_mul 2) (j.const_mul (2*π)),integral_const_mul,integral_const_mul] at l
  apply (mul_le_mul_of_nonneg_left l (bv_pos sp d).le).trans
  have a : J d g = (∫ r in Ioo (0:ℝ) d, density d g r) := by
    rw [J,intervalIntegral.integral_of_le (by positivity),setIntegral_congr_set Ioo_ae_eq_Ioc]
  rw [a]
  linarith only [mul_le_mul_of_nonneg_left e (mul_pos (bv_pos sp d) pi_pos).le]

lemma wedge_relax (G : Profile d g) (hd : 0 < d) (sp : 0 < s) :
    Relax (cone d s) (wedge d s g) (2 * bv d s * J d g) := by
  intro η ep
  have v := bv_pos sp d
  let C := bv d s * d * (6*π+4*d)
  let K := bv d s * (18*π)
  have cp : 0 < C := by unfold C; positivity
  have kp : 0 < K := by unfold K; positivity
  obtain ⟨δ,dp,up⟩ := exists_between (lt_min pi_pos (lt_min (div_pos ep cp) (div_pos ep kp)))
  obtain ⟨ds,a,b⟩ := lt_min_iff.mp up |>.imp_right lt_min_iff.mp
  refine ⟨visor δ g ∘ base d,⟨(visor_C1 dp ds.le G).comp (base d).contDiff,
    fun x => visor_range dp ds.le G _⟩,(lift_error dp ds.le G hd sp).trans_lt ?_,
      (lift_energy dp ds.le G hd sp).trans_lt (add_lt_add_right ?_ _)⟩
  · rw [mul_comm]; exact (lt_div_iff₀ cp).mp a
  · rw [mul_comm]; exact (lt_div_iff₀ kp).mp b

lemma cone_min {F P} (best : Best (cone d s) F P) (hd : 0 < d) (sp : 0 < s) :
    ∀ g, Profile d g → P / (2*bv d s) ≤ J d g := by
  intro g G
  have v := bv_pos sp d
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact best.least _ (wedge_half hd sp G) _ (wedge_relax G hd sp)
end

/- Differentiate compact averages, including the moving cross sections of the cone. -/
section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  {K S : Set Y} {μ : Measure Y} [IsLocallyFiniteMeasure μ] {f : X → Y → ℝ}

def partialMap (f : X → Y → ℝ) (x : X) (y : Y) :=
  fderiv ℝ (fun z => f z y) x

omit [FiniteDimensional ℝ X] [MeasurableSpace Y] [BorelSpace Y] in
lemma param_smooth (cf : ContDiff ℝ 1 (Function.uncurry f)) :
    Continuous (Function.uncurry (partialMap f)) := by
  let I := ContinuousLinearMap.inl ℝ X Y
  have eq : Function.uncurry (partialMap f) =
      fun p => (fderiv ℝ (Function.uncurry f) p).comp I := by
    funext p
    have d : HasFDerivAt (fun x : X => (x,p.2)) I p.1 :=
      (hasFDerivAt_id (𝕜:=ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1)
    exact (((cf.differentiable one_ne_zero p).hasFDerivAt).comp p.1 d).fderiv
  rw [eq]
  exact (cf.continuous_fderiv one_ne_zero).clm_comp continuous_const

omit [FiniteDimensional ℝ X] [MeasurableSpace Y] [BorelSpace Y] in
lemma partial_cont (cf : ContDiff ℝ 1 (Function.uncurry f)) (y : Y) :
    ContDiff ℝ 1 (fun x => f x y) :=
  cf.comp (contDiff_id.prodMk contDiff_const)

lemma param_int (ck : IsCompact K) (ms : MeasurableSet S) (sk : S ⊆ K)
    (cf : ContDiff ℝ 1 (Function.uncurry f)) (a : ℝ) :
    ContDiff ℝ 1 (fun x => a * ∫ y in S, f x y ∂μ) ∧
      ∀ x v, fderiv ℝ (fun x => a * ∫ y in S, f x y ∂μ) x v =
        a * ∫ y in S, partialMap f x y v ∂μ := by
  let : IsFiniteMeasure (μ.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono sk).trans_lt ck.measure_lt_top⟩
  obtain ⟨c,d⟩ := avg_C1 (μ:=μ.restrict S) ck
    ((ae_restrict_mem ms).mono fun _ h => sk h)
    cf.continuous (param_smooth cf)
    (fun x y => ((partial_cont cf y).differentiable one_ne_zero x).hasFDerivAt)
  refine ⟨contDiff_const.mul c,fun x v => ?_⟩
  have i : IntegrableOn (partialMap f x) S μ :=
    (((param_smooth cf).comp (continuous_const.prodMk continuous_id')).continuousOn.integrableOn_compact
      ck).mono_set sk
  rw [((c.differentiable one_ne_zero x).hasFDerivAt.const_mul a).fderiv,d,
    smul_apply,smul_eq_mul,ContinuousLinearMap.integral_apply i]
end

section
variable {d : ℕ} {s : ℝ} {u : Space (d+2) → ℝ}

def orbit (d : ℕ) (s : ℝ) (u : Space (d+2) → ℝ) (p : ℝ × ℝ) :=
  fibreMean d s u p.1 p.2

def imageValue (d : ℕ) (s : ℝ) (u : Space (d+2) → ℝ) (p : ℝ × ℝ) (z : Space d) :=
  u (location d s p.1 p.2 z)

lemma image_smooth (hu : Test u) (s : ℝ) :
    ContDiff ℝ 1 (Function.uncurry (imageValue d s u)) := by
  have v := direction_smooth
  unfold Function.uncurry imageValue location width ray
  apply hu.smooth.comp
  apply (joiner d).contDiff.comp
  exact ((contDiff_fst.fst.smul (v.comp contDiff_fst.snd)).prodMk
    ((contDiff_const.mul (contDiff_const.sub (contDiff_fst.fst.div_const _))).smul contDiff_snd))

lemma orbit_C1 (hu : Test u) (s : ℝ) :
    ContDiff ℝ 1 (orbit d s u) ∧
    ∀ p v, fderiv ℝ (orbit d s u) p v =
      avgDisk d (fun z => partialMap (imageValue d s u) p z v) :=
  param_int (μ:=volume) (isCompact_closedBall (0:Space d) 1)
    Metric.isOpen_ball.measurableSet Metric.ball_subset_closedBall
    (image_smooth hu s) (bv d 1)⁻¹

def az (f : ℝ × ℝ → ℝ) (r : ℝ) := (1/2:ℝ) * ∫ θ in Ioo (-π) π, f (r,θ)
def dr (f : ℝ × ℝ → ℝ) (r θ : ℝ) := fderiv ℝ f (r,θ) (1,0)
def da (f : ℝ × ℝ → ℝ) (r θ : ℝ) := fderiv ℝ f (r,θ) (0,1)

lemma az_C1 {f : ℝ × ℝ → ℝ} (cf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (az f) ∧
    ∀ r, deriv (az f) r = (1/2:ℝ) * ∫ θ in Ioo (-π) π, dr f r θ := by
  obtain ⟨c,e⟩ := param_int (μ:=volume) (f:=fun r θ => f (r,θ))
    (isCompact_Icc (a:=-π) (b:=π))
    measurableSet_Ioo Ioo_subset_Icc_self cf (1/2)
  refine ⟨c,fun r => ?_⟩
  rw [deriv,show fderiv ℝ (az f) r 1 = _ from e r 1]
  congr 1
  apply integral_congr_ae
  filter_upwards with θ
  have h := ((cf.differentiable one_ne_zero (r,θ)).hasFDerivAt).comp r
    ((hasFDerivAt_id (𝕜:=ℝ) r).prodMk (hasFDerivAt_const θ r))
  change fderiv ℝ (f ∘ fun x => (id x,θ)) r 1 = _
  rw [h.fderiv]
  rfl
end

section
variable {d : ℕ} {r θ s a b : ℝ} {u : Space (d+2) → ℝ}

def stepVec (d : ℕ) (s r θ b a : ℝ) (z : Space d) :=
  joiner d (r • a • turnDir θ + (r*b) • direction θ,
    (s * -(r*b*(d:ℝ)⁻¹)) • z)

lemma step_diff_eq (hu : Test u) (s r θ b a : ℝ) (z : Space d) :
    partialMap (imageValue d s u) (r,θ) z (r*b,a) =
      fderiv ℝ u (location d s r θ z) (stepVec d s r θ b a z) := by
  have dr' := hasFDerivAt_fst (𝕜:=ℝ) (p:=(r,θ))
  have dt := (direction_has θ).hasFDerivAt.comp (r,θ) (hasFDerivAt_snd (𝕜:=ℝ))
  have dw := (((dr'.mul_const (d:ℝ)⁻¹).const_sub 1).const_mul s).smul_const z
  have j := (joiner d).hasFDerivAt.comp (r,θ) ((dr'.fun_smul dt).prodMk dw)
  have e := ((hu.smooth.differentiable one_ne_zero _).hasFDerivAt.comp (r,θ) j).fderiv
  unfold partialMap imageValue location width ray
  simp only [div_eq_mul_inv]
  simp only [Function.comp_def] at e
  rw [e]
  simp [stepVec,smul_eq_mul,mul_comm (d:ℝ)⁻¹ (r*b)]

lemma step_norm (hd : 0 < d) (sp : 0 < s) (rp : 0 ≤ r) (θ : ℝ)
    (e : a^2 + b^2 = 1) {z : Space d} (hz : z ∈ blob d 1) :
    ‖stepVec d s r θ b a z‖ ≤ r*(1+s) := by
  have bp : |b| ≤ 1 := abs_le.mpr (by constructor <;> nlinarith [sq_nonneg a])
  have zn : ‖z‖ ≤ 1 := by simpa [blob,Metric.mem_ball] using
    (show dist z 0 ≤ (1:ℝ) from (Metric.mem_ball.mp hz).le)
  have di : (d:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  have y : ‖(s * -(r*b*(d:ℝ)⁻¹)) • z‖ ≤ s*r := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos sp,abs_neg,abs_mul,abs_mul,abs_of_nonneg rp,
      abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)⁻¹)]
    exact (mul_le_of_le_one_right (by positivity) zn).trans
      (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (by positivity) di).trans
        (mul_le_of_le_one_right rp bp)) sp.le)
  apply le_of_sq_le_sq _ (by positivity)
  rw [stepVec,join_norm,smul_smul r a,add_comm ((r*a) • _),axes]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) y 2,
    congrArg (fun t => r^2*t) e,mul_nonneg (sq_nonneg r) sp.le]
end

section
variable {d : ℕ} {r θ s a b : ℝ} {u : Space (d+2) → ℝ}

lemma location_ct (d : ℕ) (s r θ : ℝ) : Continuous (location d s r θ) :=
  (location_c d s).comp ((continuous_const (y:=(r,θ))).prodMk continuous_id')

lemma disk_mono {f g : Space d → ℝ} (i : IntegrableOn f (blob d 1)) (j : IntegrableOn g (blob d 1))
    (b : ∀ z ∈ blob d 1, f z ≤ g z) : avgDisk d f ≤ avgDisk d g :=
  mul_le_mul_of_nonneg_left (setIntegral_mono_on i j Metric.isOpen_ball.measurableSet b)
    (inv_pos.mpr (bv_pos zero_lt_one d)).le

lemma disk_mul (c : ℝ) (f : Space d → ℝ) :
    avgDisk d (fun z => c*f z) = c * avgDisk d f := by
  rw [avgDisk,integral_const_mul,avgDisk]; ring

lemma disk_sum {f g : Space d → ℝ} (i : IntegrableOn f (blob d 1)) (j : IntegrableOn g (blob d 1)) :
    avgDisk d (f+g) = avgDisk d f + avgDisk d g := by
  change avgDisk d (fun z => f z + g z) = _
  rw [avgDisk,avgDisk,avgDisk,integral_add i j,mul_add]

lemma step_est (hu : Test u) (hd : 0 < d) (sp : 0 < s) (rp : 0 ≤ r) (θ : ℝ)
    (e : a^2 + b^2 = 1) :
    fderiv ℝ (orbit d s u) (r,θ) (r*b,a) ≤ r*(1+s) * orbit d s (speedNorm u) (r,θ) := by
  rw [(orbit_C1 hu s).2]
  change _ ≤ _ * avgDisk d _
  rw [← disk_mul]
  have i := blob_int ((((param_smooth (image_smooth hu s)).comp
    (continuous_const (y:=(r,θ)) |>.prodMk continuous_id')).clm_apply
    (continuous_const (y:=(r*b,a))))) 1
  have j := blob_int (hu.cgrad.comp (location_ct d s r θ)) 1
  apply disk_mono i (j.const_mul _)
  intro z hz
  simp only [Function.comp_apply,Function.uncurry,step_diff_eq hu]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,mul_comm (r*(1+s))]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left (step_norm hd sp rp θ e hz) (norm_nonneg _))

lemma slope_est (hu : Test u) (hd : 0 < d) (sp : 0 < s) (rp : 0 ≤ r) (θ : ℝ)
    (_ap : 0 ≤ a) (e : a^2 + b^2 = 1) :
    a * |da (orbit d s u) r θ| + (r*b) * dr (orbit d s u) r θ ≤
      r*(1+s) * orbit d s (speedNorm u) (r,θ) := by
  have g (x : ℝ) (eq : x^2 + b^2 = 1) := step_est hu hd sp rp θ eq
  have y (x : ℝ) (eq : x^2 + b^2 = 1) :
      x * da (orbit d s u) r θ + (r*b) * dr (orbit d s u) r θ ≤
        r*(1+s) * orbit d s (speedNorm u) (r,θ) := by
    have k := g x eq
    rw [show (r*b,x) = x • ((0,1) : ℝ × ℝ) + (r*b) • ((1,0) : ℝ × ℝ) by
      ext <;> simp,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at k
    exact k
  rcases le_total 0 (da (orbit d s u) r θ) with h|h
  · rw [abs_of_nonneg h]; exact y a e
  rw [abs_of_nonpos h,mul_neg,← neg_mul]
  exact y (-a) (by rwa [neg_sq])
end

section
variable {f g : ℝ × ℝ → ℝ} {r : ℝ}

def RingInt (f : ℝ × ℝ → ℝ) (r : ℝ) :=
  IntegrableOn (fun θ => f (r,θ)) (Ioo (-π) π)

lemma Tame.ring (t : Tame f) (r : ℝ) : RingInt f r :=
  (((t.comp (continuous_const (y:=r) |>.prodMk continuous_id')).int
    isCompact_Icc).mono_set Ioo_subset_Icc_self)

lemma az_mono (i : RingInt f r) (j : RingInt g r)
    (e : ∀ θ ∈ Ioo (-π) π, f (r,θ) ≤ g (r,θ)) : az f r ≤ az g r :=
  mul_le_mul_of_nonneg_left (setIntegral_mono_on i j measurableSet_Ioo e) (by norm_num)

lemma az_const (r c : ℝ) : az (fun _ => c) r = π*c := by
  rw [az,length_circle]; ring

lemma az_mul (a : ℝ) (f : ℝ × ℝ → ℝ) (r : ℝ) :
    az (fun p => a*f p) r = a * az f r := by
  rw [az,az,integral_const_mul]; ring

lemma az_add (i : RingInt f r) (j : RingInt g r) :
    az (fun p => f p + g p) r = az f r + az g r := by
  rw [az,az,az,integral_add i j,mul_add]

lemma az_sub (i : RingInt f r) (j : RingInt g r) :
    az (fun p => f p - g p) r = az f r - az g r := by
  rw [az,az,az,integral_sub i j,mul_sub]

lemma az_nn (f : ℝ × ℝ → ℝ) (r : ℝ) (e : ∀ θ, 0 ≤ f (r,θ)) : 0 ≤ az f r :=
  mul_nonneg (by norm_num) (integral_nonneg e)

lemma az_tame (t : Tame f) : Tame (az f) :=
  (tame_cont continuous_const).mul (Tame.circle (G:=fun r θ => f (r,θ)) t)

lemma az_range (i : RingInt f r) (h : ∀ θ, f (r,θ) ∈ Icc (0:ℝ) 1) :
    az f r ∈ Icc 0 π := by
  refine ⟨az_nn _ _ (fun θ => (h θ).1),?_⟩
  have j : RingInt (fun _ => 1) r := (tame_cont continuous_const).ring _
  exact (az_mono i j (fun θ _ => (h θ).2)).trans_eq (by rw [az_const,mul_one])

def turns (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := |da f p.1 p.2|
def rays (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := dr f p.1 p.2

lemma turns_cont (cf : ContDiff ℝ 1 f) : Continuous (turns f) :=
  ((cf.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y:=((0,1):ℝ × ℝ)))).abs

lemma rays_cont (cf : ContDiff ℝ 1 f) : Continuous (rays f) :=
  (cf.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y:=((1,0):ℝ × ℝ)))

lemma da_mean (cf : ContDiff ℝ 1 f) (r x y : ℝ) (h : x ≤ y) :
    |f (r,y)-f (r,x)| ≤ ∫ θ in x..y, turns f (r,θ) := by
  have d (θ : ℝ) : HasDerivAt (fun t => f (r,t)) (da f r θ) θ := by
    have a := ((cf.differentiable one_ne_zero (r,θ)).hasFDerivAt).comp θ
      ((hasFDerivAt_const r θ).prodMk (hasFDerivAt_id (𝕜:=ℝ) θ))
    exact a.hasDerivAt
  have c : Continuous (da f r) :=
    ((cf.continuous_fderiv one_ne_zero).comp
      ((continuous_const (y:=r)).prodMk continuous_id')).clm_apply continuous_const
  have e := intervalIntegral.abs_integral_le_integral_abs (μ:=volume) (f:=da f r) h
  rwa [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (c.intervalIntegrable _ _)] at e

lemma da_return (cf : ContDiff ℝ 1 f) (close : f (r,-π) = f (r,π))
    {x y : ℝ} (hx : x ∈ Icc (-π) π) (hy : y ∈ Icc (-π) π) :
    |f (r,y)-f (r,x)| ≤ az (turns f) r := by
  have c : Continuous (fun θ => turns f (r,θ)) :=
    (turns_cont cf).comp (continuous_const.prodMk continuous_id')
  have aux (p q : ℝ) (l : -π ≤ p) (m : p ≤ q) (u : q ≤ π) :
      |f (r,q)-f (r,p)| ≤ az (turns f) r := by
    have j := da_mean cf r (-π) p l
    have k := da_mean cf r p q m
    have v := da_mean cf r q π u
    rw [close] at j
    have a := abs_sub_le (f (r,p)) (f (r,π)) (f (r,q))
    rw [abs_sub_comm (f (r,p)) (f (r,q))] at a
    rw [az,setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
      ← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable _ p)
        (c.intervalIntegrable p _),
      ← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable p q)
        (c.intervalIntegrable q _)]
    linarith only [a,j,k,v]
  rcases le_total x y with h|h
  · exact aux x y hx.1 h hy.2
  rw [abs_sub_comm]
  exact aux y x hy.1 h hx.2
end

section
variable {d : ℕ} {r s a b : ℝ} {u : Space (d+2) → ℝ}

lemma orbit_tame {f : Space (d+2) → ℝ} (t : Tame f) (s : ℝ) :
    Tame (orbit d s f) := t.on_cone s

lemma slope_total (hu : Test u) (hd : 0 < d) (sp : 0 < s) (rp : 0 ≤ r)
    (ap : 0 ≤ a) (e : a^2 + b^2 = 1) :
    a * az (turns (orbit d s u)) r + (r*b) * deriv (az (orbit d s u)) r ≤
      r*(1+s) * az (orbit d s (speedNorm u)) r := by
  have c := (orbit_C1 hu s).1
  have i := (tame_cont (turns_cont c)).ring r
  have j := (tame_cont (rays_cont c)).ring r
  have k := (orbit_tame (f:=speedNorm u) (tame_cont hu.cgrad) s).ring r
  have ai : RingInt (fun p => a * turns (orbit d s u) p) r := Integrable.const_mul i _
  have bj : RingInt (fun p => r*b * rays (orbit d s u) p) r := Integrable.const_mul j _
  have l := az_mono (f:=fun p => a * turns (orbit d s u) p + r*b * rays (orbit d s u) p)
    (g:=fun p => r*(1+s) * orbit d s (speedNorm u) p) (Integrable.add ai bj)
    (Integrable.const_mul k (r*(1+s))) (fun θ _ => slope_est hu hd sp rp θ ap e)
  rw [az_add ai bj,az_mul,az_mul,az_mul] at l
  rw [(az_C1 c).2]
  exact l

lemma circle_arc (hu : Test u) (hd : 0 < d) (sp : 0 < s) (rp : 0 ≤ r)
    {q : ℝ} (qp : 0 ≤ q) (z : 1 ≤ az (turns (orbit d s u)) r + q) :
    arc r (deriv (az (orbit d s u)) r) ≤
      r*(1+s) * az (orbit d s (speedNorm u)) r + q := by
  let y := deriv (az (orbit d s u)) r
  let R := arc r y
  have e : R^2 = 1+(r*y)^2 := Real.sq_sqrt (by positivity)
  have p : 1 ≤ R := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (r*y)])
  have rp' : 0 < R := by linarith
  have k := slope_total (a:=1/R) (b:=r*y/R) hu hd sp rp (by positivity)
    (by rw [div_pow,div_pow,← add_div,one_pow,← e,div_self (by positivity)])
  change R ≤ _
  have u1 : 1/R ≤ 1 := (div_le_one rp').mpr p
  calc
    R = 1/R + (r*(r*y/R))*y := by field_simp; nlinarith
    _ ≤ _ := by
      dsimp [y] at *
      linarith only [k,mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 1/R),
        mul_le_mul_of_nonneg_right u1 qp]
end

section
variable {d : ℕ} {f g : ℝ × ℝ → ℝ} {r h : ℝ}

lemma ring_purity (cf : ContDiff ℝ 1 f) (close : f (r,-π) = f (r,π))
    (range : ∀ θ, f (r,θ) ∈ Icc (0:ℝ) 1) (jg : RingInt g r)
    (defect : ∀ θ, f (r,θ) * (1-f (r,θ)) ≤ g (r,θ))
    (hp : 0 < h) (split : az f r ∈ Ioo h (π-h)) :
    1 ≤ az (turns f) r + 2/h * az g r := by
  have c : Continuous (fun θ => f (r,θ)) :=
    cf.continuous.comp (continuous_const.prodMk continuous_id')
  have nt : (Icc (-π) π).Nonempty := ⟨0,neg_nonpos.mpr pi_pos.le,pi_pos.le⟩
  obtain ⟨x,hx,lo⟩ := isCompact_Icc.exists_isMinOn nt c.continuousOn
  obtain ⟨y,hy,hi⟩ := isCompact_Icc.exists_isMaxOn nt c.continuousOn
  have i := (tame_cont cf.continuous).ring r
  have j : RingInt (fun _ => 1) r := (tame_cont continuous_const).ring _
  have b : RingInt (fun p => 1-f p) r := Integrable.sub j i
  have m := az_mono (f:=fun p => f (r,x) * (1-f p)) (Integrable.const_mul b (f (r,x))) jg
    (fun θ ht => (mul_le_mul_of_nonneg_right (lo (Ioo_subset_Icc_self ht))
      (sub_nonneg.mpr (range θ).2)).trans (defect θ))
  have n := az_mono (f:=fun p => (1-f (r,y)) * f p) (Integrable.const_mul i (1-f (r,y))) jg
    (fun θ ht => by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (hi (Ioo_subset_Icc_self ht)) _)
        (range θ).1).trans (defect θ))
  rw [az_mul,az_sub j i,az_const,mul_one] at m
  rw [az_mul] at n
  have a := (le_abs_self _).trans (da_return cf close hx hy)
  rw [div_mul_eq_mul_div,add_comm (az (turns f) r),← sub_le_iff_le_add,le_div_iff₀ hp]
  linarith only [m,n,mul_le_mul_of_nonneg_right a hp.le,
    mul_le_mul_of_nonneg_left (show h ≤ π-az f r by linarith [split.2]) (range x).1,
    mul_le_mul_of_nonneg_left split.1.le (sub_nonneg.mpr (range y).2)]
end

section
variable {d : ℕ} {f : Space d → ℝ}

lemma unit_body (d : ℕ) : Body (blob d 1) :=
  ⟨Metric.mem_ball_self zero_lt_one,Metric.isOpen_ball,Metric.isBounded_ball,convex_ball _ _⟩

def amp (d : ℕ) := 2*bv d 2 / bv d 1

lemma amp_pos (d : ℕ) : 0 < amp d :=
  div_pos (mul_pos (by norm_num) (bv_pos (by norm_num) d)) (bv_pos zero_lt_one d)

lemma fluctuation (cf : Test f) :
    avgDisk d (fun z => |avgDisk d f - f z|) ≤ amp d * avgDisk d (speedNorm f) := by
  have D := unit_body d
  obtain ⟨i,b⟩ := D.osc_estimate cf 2
  let V := bv d 1
  have vp : 0 < V := bv_pos zero_lt_one d
  have a := setIntegral_mono_on (D.int (continuous_const (y:=avgDisk d f) |>.sub
    cf.smooth.continuous |>.abs)) (i.const_mul V⁻¹) D.op.measurableSet (by
      intro z hz
      have sub : blob d 1 ⊆ Metric.ball z 2 := by
        intro x hx
        rw [Metric.mem_ball]
        linarith only [dist_triangle_right x z (0:Space d),
          show dist x 0 < 1 from hx,show dist z 0 < 1 from hz]
      rw [osc,inter_eq_self_of_subset_left sub]
      have eq : avgDisk d f - f z = V⁻¹ * ∫ y in blob d 1, (f y - f z) := by
        rw [integral_sub (D.int cf.smooth.continuous)
          (integrableOn_const D.fin),setIntegral_const,smul_eq_mul,mul_sub]
        rw [show volume.real (blob d 1) = V from rfl, inv_mul_cancel_left₀ vp.ne']
        rfl
      rw [Pi.sub_apply,eq,abs_mul,abs_of_pos (inv_pos.mpr vp)]
      exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (inv_pos.mpr vp).le)
  rw [integral_const_mul] at a
  apply (mul_le_mul_of_nonneg_left a (inv_pos.mpr vp).le).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (inv_pos.mpr vp).le)
    (inv_pos.mpr vp).le).trans_eq
  change V⁻¹ * (V⁻¹ * (bv d 2 * (energy (blob d 1) f * 2))) =
    2 * bv d 2 / V * (V⁻¹ * energy (blob d 1) f)
  ring
end

section
variable {d : ℕ} {u : Space (d+2) → ℝ} {s r : ℝ}

lemma image_test (hu : Test u) (s r θ : ℝ) : Test (imageValue d s u (r,θ)) :=
  ⟨(image_smooth hu s).comp ((contDiff_const (c:=(r,θ))).prodMk contDiff_id),
    fun _ => hu.range _⟩

lemma location_lip (hd : 0 < d) (sp : 0 < s) (hr : r ∈ Icc (0:ℝ) d) (θ : ℝ) :
    LipschitzWith ⟨s,sp.le⟩ (location d s r θ) := by
  have wp : 0 ≤ width d s r := mul_nonneg sp.le
    (sub_nonneg.mpr ((div_le_one (by positivity : 0 < (d:ℝ))).mpr hr.2))
  have ws : width d s r ≤ s := mul_le_of_le_one_right sp.le
    (sub_le_self _ (div_nonneg hr.1 (by positivity)))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm,location,location,← map_sub,Prod.mk_sub_mk,sub_self,← smul_sub]
  have k : ‖joiner d (0,width d s r • (x-y))‖ = ‖width d s r • (x-y)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [join_norm,norm_zero]; ring
  rw [k,norm_smul,Real.norm_eq_abs,abs_of_nonneg wp]
  exact mul_le_mul_of_nonneg_right ws (norm_nonneg _)

lemma vertical_cost (hu : Test u) (hd : 0 < d) (sp : 0 < s) (hr : r ∈ Icc (0:ℝ) d)
    (θ : ℝ) :
    avgDisk d (speedNorm (imageValue d s u (r,θ))) ≤
      s * orbit d s (speedNorm u) (r,θ) := by
  have i := blob_int (image_test hu s r θ).cgrad 1
  have j := blob_int (hu.cgrad.comp (location_ct d s r θ)) 1
  change _ ≤ _ * avgDisk d _
  rw [← disk_mul]
  apply disk_mono i (j.const_mul _)
  intro z _
  have c : DifferentiableAt ℝ (location d s r θ) z := by unfold location; fun_prop
  change ‖fderiv ℝ (u ∘ location d s r θ) z‖ ≤ s * ‖fderiv ℝ u (location d s r θ z)‖
  rw [fderiv_comp z (hu.smooth.differentiable one_ne_zero _) c,mul_comm s]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    (norm_fderiv_le_of_lipschitz ℝ (location_lip hd sp hr θ)) (norm_nonneg _))
end

section
variable {d : ℕ} {E : Set (Space (d+2))} {u : Space (d+2) → ℝ} {s r : ℝ}

def dev (d : ℕ) (s : ℝ) (u : Space (d+2) → ℝ) (E : Set (Space (d+2))) (p : ℝ × ℝ) (z : Space d) :=
  |orbit d s u p - phase E (location d s p.1 p.2 z)|

def off (d : ℕ) (s : ℝ) (u : Space (d+2) → ℝ) (E : Set (Space (d+2))) (p : ℝ × ℝ) :=
  avgDisk d (dev d s u E p)

lemma orbit_range (hu : Test u) (s : ℝ) (p : ℝ × ℝ) :
    orbit d s u p ∈ Icc (0:ℝ) 1 := by
  refine ⟨mul_nonneg (inv_pos.mpr (bv_pos zero_lt_one d)).le
    (integral_nonneg fun _ => (hu.range _).1),?_⟩
  have i := blob_int (image_test hu s p.1 p.2).smooth.continuous 1
  exact (disk_mono i (integrableOn_const (C:=(1:ℝ)) (blob_fin d 1))
    (fun _ _ => (hu.range _).2)).trans_eq (disk_const d 1)

lemma tame_dev_aux {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {f : X → ℝ} {g : X → Space (d+2)} (a : Measurable f) (b : Measurable g)
    (m : MeasurableSet E) (hf : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    Tame (fun x => |f x - phase E (g x)|) := by
  refine ⟨(a.sub ((tame_phase m).meas.comp b)).abs,fun _ _ => ⟨1,fun x _ => ?_⟩⟩
  rw [Real.norm_eq_abs,abs_abs,abs_le]
  obtain ⟨l,h⟩ := hf x
  by_cases e : g x ∈ E <;> simp [phase,e]
    <;> try constructor <;> linarith

lemma tame_dev (hu : Test u) (s : ℝ) (m : MeasurableSet E) :
    Tame (Function.uncurry (dev d s u E)) :=
  tame_dev_aux (((orbit_C1 hu s).1.continuous.comp continuous_fst).measurable)
    (location_c d s).measurable m (fun p => orbit_range hu s p.1)

lemma tame_off (hu : Test u) (s : ℝ) (m : MeasurableSet E) : Tame (off d s u E) :=
  Tame.disks (tame_dev hu s m)

lemma tame_miss (hu : Test u) (m : MeasurableSet E) : Tame (miss E u) :=
  tame_dev_aux hu.smooth.continuous.measurable measurable_id m hu.range

lemma dev_int (hu : Test u) (s : ℝ) (m : MeasurableSet E) (p : ℝ × ℝ) :
    IntegrableOn (dev d s u E p) (blob d 1) :=
  (((tame_dev hu s m).comp ((continuous_const (y:=p)).prodMk continuous_id')).int
    (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall

lemma off_nn (d : ℕ) (s : ℝ) (u : Space (d+2) → ℝ) (E : Set (Space (d+2))) (p : ℝ × ℝ) :
    0 ≤ off d s u E p :=
  mul_nonneg (inv_pos.mpr (bv_pos zero_lt_one d)).le (integral_nonneg fun _ => abs_nonneg _)

lemma off_lo (hu : Test u) (s : ℝ) (m : MeasurableSet E) (p : ℝ × ℝ) :
    orbit d s u p * (1-orbit d s u p) ≤ off d s u E p := by
  obtain ⟨l,h⟩ := orbit_range hu s p
  rw [← disk_const d (orbit d s u p * (1-orbit d s u p))]
  apply disk_mono (integrableOn_const (blob_fin d 1)) (dev_int hu s m p)
  intro z _
  unfold dev phase
  by_cases e : location d s p.1 p.2 z ∈ E
  · rw [indicator_of_mem e,abs_of_nonpos (by linarith)]
    nlinarith [sq_nonneg (1-orbit d s u p)]
  rw [indicator_of_notMem e,sub_zero,abs_of_nonneg l]
  nlinarith [sq_nonneg (orbit d s u p)]

lemma off_upper (hu : Test u) (m : MeasurableSet E) (hd : 0 < d) (sp : 0 < s)
    (hr : r ∈ Icc (0:ℝ) d) (θ : ℝ) :
    off d s u E (r,θ) ≤ amp d * s * orbit d s (speedNorm u) (r,θ) +
      orbit d s (miss E u) (r,θ) := by
  let w := imageValue d s u (r,θ)
  have ht := image_test hu s r θ
  have i : IntegrableOn (fun z => |avgDisk d w - w z|) (blob d 1) :=
    blob_int (continuous_const.sub ht.smooth.continuous).abs 1
  have j : IntegrableOn (fun z => miss E u (location d s r θ z)) (blob d 1) :=
    (((tame_miss hu m).comp (location_ct d s r θ)).int
      (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  have a := disk_mono (dev_int hu s m (r,θ)) (i.add j) (fun z _ =>
    abs_sub_le (avgDisk d w) (w z) (phase E (location d s r θ z)))
  apply a.trans
  rw [disk_sum i j,mul_assoc]
  exact add_le_add_left ((fluctuation ht).trans
    (mul_le_mul_of_nonneg_left (vertical_cost hu hd sp hr θ) (amp_pos d).le)) _
end

section
variable {d : ℕ} {s : ℝ} {f g : ℝ × ℝ → ℝ}

def circleMass (d : ℕ) (f : ℝ × ℝ → ℝ) (r : ℝ) :=
  r * W d r * az f r

def totalMass (d : ℕ) (f : ℝ × ℝ → ℝ) :=
  ∫ r in (0:ℝ)..d, circleMass d f r

lemma circle_int (t : Tame f) (d : ℕ) : IntervalIntegrable (circleMass d f) volume 0 d := by
  have k : Tame (circleMass d f) :=
    (tame_cont (continuous_id'.mul (cW d))).mul (az_tame t)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg d)).mpr
    ((k.int isCompact_Icc).mono_set Ioc_subset_Icc_self)

lemma total_norm {u : Space (d+2) → ℝ} (tu : Tame u) (hd : 0 < d) (sp : 0 < s) :
    totalMass d (orbit d s u) = (∫ x in cone d s, u x) / (2 * bv d s) := by
  have v := bv_pos sp d
  rw [cone_integral hd sp tu,eq_div_iff (by positivity),totalMass,
    ← intervalIntegral.integral_mul_const,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  unfold circleMass az orbit
  ring

lemma total_set {S : Set (Space (d+2))} (m : MeasurableSet S) (i : S ⊆ cone d s)
    (hd : 0 < d) (sp : 0 < s) :
    totalMass d (orbit d s (phase S)) = volume.real S / (2 * bv d s) := by
  rw [total_norm (u:=phase S) (tame_phase m) hd sp,phase_vol m i]

lemma circle_nn (hd : 0 < d) {r : ℝ} (hr : r ∈ Icc (0:ℝ) d) (e : ∀ θ, 0 ≤ f (r,θ)) :
    0 ≤ circleMass d f r :=
  mul_nonneg (mul_nonneg hr.1 (W_nn hd hr.2)) (az_nn _ _ e)

lemma circle_compare (hd : 0 < d) {r : ℝ} (hr : r ∈ Icc (0:ℝ) d)
    {k : ℝ × ℝ → ℝ} {a : ℝ} (i : RingInt f r) (j : RingInt g r) (l : RingInt k r)
    (e : ∀ θ, f (r,θ) ≤ a*g (r,θ) + k (r,θ)) :
    circleMass d f r ≤ a * circleMass d g r + circleMass d k r := by
  have b : RingInt (fun p => a*g p) r := Integrable.const_mul j a
  have t := az_mono (g:=fun p => a*g p+k p) i (Integrable.add b l) (fun θ _ => e θ)
  rw [az_add b l,az_mul] at t
  unfold circleMass
  linarith only [mul_le_mul_of_nonneg_left t (mul_nonneg hr.1 (W_nn hd hr.2))]

lemma total_compare (hd : 0 < d) {k : ℝ × ℝ → ℝ} {a : ℝ} (i : Tame f) (j : Tame g) (l : Tame k)
    (e : ∀ r ∈ Icc (0:ℝ) d, ∀ θ, f (r,θ) ≤ a*g (r,θ) + k (r,θ)) :
    totalMass d f ≤ a * totalMass d g + totalMass d k := by
  unfold totalMass
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((circle_int j d).const_mul a) (circle_int l d)]
  apply intervalIntegral.integral_mono_on (Nat.cast_nonneg d) (circle_int i d)
    (((circle_int j d).const_mul a).add (circle_int l d))
  exact fun r hr => circle_compare hd hr (i.ring _) (j.ring _) (l.ring _) (e r hr)

lemma total_const (d : ℕ) (hd : 0 < d) (a : ℝ) :
    totalMass d (fun _ => a) = a * π * Q d 0 := by
  unfold totalMass circleMass
  simp_rw [az_const]
  rw [intervalIntegral.integral_mul_const,rW_integral hd,Q_end hd]
  ring
end

section
variable {d : ℕ} {u : Space (d+2) → ℝ} {E : Set (Space (d+2))} {s r h : ℝ}

def costFactor (h : ℝ) := 40 + (2/h)*(2/h)
def startup (h : ℝ) := (Icc (0:ℝ) (h/2)).indicator (fun _ => (1:ℝ))
def charge (d : ℕ) (h : ℝ) (f : ℝ × ℝ → ℝ) (r : ℝ) :=
  startup h r + costFactor h * circleMass d f r

lemma start_nn (h r : ℝ) : 0 ≤ startup h r := indicator_nonneg (fun _ _ => zero_le_one) _

lemma charge_int {f : ℝ × ℝ → ℝ} (tf : Tame f) (d : ℕ) (hp : 0 < h) :
    IntervalIntegrable (charge d h f) volume 0 d ∧
    (∫ r in (0:ℝ)..d, charge d h f r) ≤ h/2 + costFactor h * totalMass d f := by
  have i : Integrable (startup h) :=
    (integrableOn_const (C:=(1:ℝ)) isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
  have j : IntervalIntegrable (startup h) volume 0 d := i.intervalIntegrable
  have k := (circle_int tf d).const_mul (costFactor h)
  refine ⟨j.add k,?_⟩
  unfold charge totalMass
  rw [intervalIntegral.integral_add j k,intervalIntegral.integral_const_mul]
  apply add_le_add_left
  rw [intervalIntegral.integral_of_le (Nat.cast_nonneg d)]
  apply (setIntegral_le_integral i (.of_forall fun r => start_nn h r)).trans
  rw [startup,integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,
    Real.volume_real_Icc_of_le (by positivity),sub_zero,mul_one]

lemma charge_nn (hd : 0 < d) (hp : 0 < h) (hr : r ∈ Icc (0:ℝ) d)
    {f : ℝ × ℝ → ℝ} (p : ∀ θ, 0 ≤ f (r,θ)) : 0 ≤ charge d h f r :=
  add_nonneg (start_nn _ _) (mul_nonneg (by unfold costFactor; positivity) (circle_nn hd hr p))

lemma orbit_end (d : ℕ) (s : ℝ) (u : Space (d+2) → ℝ) (r : ℝ) :
    orbit d s u (r,-π) = orbit d s u (r,π) := by
  simp [orbit,fibreMean,location,ray,direction]

lemma grad_comparison (hd : 0 < d) (sp : 0 < s) (hp : 0 < h)
    (hu : Test u) (m : MeasurableSet E) (hr : r ∈ Icc (0:ℝ) d)
    (k : az (orbit d s u) r ∈ Ioo h (π-h)) :
    W d r * arc r (deriv (az (orbit d s u)) r) ≤
      (1+s)*circleMass d (orbit d s (speedNorm u)) r + charge d h (off d s u E) r := by
  have wp := W_nn hd hr.2
  have on := az_nn (off d s u E) r (fun θ => off_nn _ _ _ _ _)
  by_cases small : r ≤ h/2
  · have a := circle_arc hu hd sp hr.1 zero_le_one (le_add_of_nonneg_left
      (az_nn _ _ (fun θ => abs_nonneg _)))
    have n := mul_nonneg (show 0 ≤ costFactor h by unfold costFactor; positivity)
      (circle_nn (f:=off d s u E) hd hr (fun _ => off_nn _ _ _ _ _))
    rw [charge,startup,indicator_of_mem (show r ∈ Icc 0 (h/2) from ⟨hr.1,small⟩)]
    unfold circleMass at n ⊢
    linarith only [n,mul_le_mul_of_nonneg_left a wp,W_one hd hr]
  have z := ring_purity (orbit_C1 hu s).1 (orbit_end _ _ _ r)
    (fun _ => orbit_range hu s _) ((tame_off hu s m).ring r) (fun _ => off_lo hu s m _) hp k
  have a := circle_arc hu hd sp hr.1 (mul_nonneg (by positivity) on) z
  have b : 2/h ≤ costFactor h * r := by
    have l : 1 ≤ 2/h*r := by rw [div_mul_eq_mul_div,le_div_iff₀ hp]; linarith
    unfold costFactor
    linarith only [mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 2/h),hr.1]
  unfold circleMass charge
  unfold circleMass
  linarith only [start_nn h r,mul_le_mul_of_nonneg_left a wp,
    mul_le_mul_of_nonneg_right b (mul_nonneg wp on)]
end

/- Pack translates of a positive slab into the unit fibre. -/
section
variable {d k : ℕ} {S : Set (Space d)} {t w : ℝ}

lemma push_in {v y : Space d} (hv : v ≠ 0) (hy : y ∈ blob d 1) {l : ℝ}
    (lp : 0 ≤ l) (up : l ≤ inner ℝ v y) :
    y - (l / ‖v‖^2) • v ∈ blob d 1 := by
  have a := norm_pos_iff.mpr hv
  let b := l / ‖v‖^2
  have bp : 0 ≤ b := div_nonneg lp (by positivity)
  have e : b * ‖v‖^2 = l := div_mul_cancel₀ _ (by positivity)
  have e' : ‖y - b • v‖^2 ≤ ‖y‖^2 := by
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm v y,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg bp,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left up bp, mul_nonneg bp lp,
      congrArg (b * ·) e]
  simp only [blob,Metric.mem_ball,dist_zero_right] at hy ⊢
  exact (le_of_sq_le_sq e' (norm_nonneg _)).trans_lt hy

lemma pack_slab (m : MeasurableSet S) (i : S ⊆ blob d 1) (v : Space d)
    (wp : 0 ≤ w) (big : (k:ℝ)*(2*w) ≤ t-w)
    (sl : ∀ z ∈ S, inner ℝ v z ∈ Ioc (t-w) (t+w)) :
    (k:ℝ) * volume.real S ≤ bv d 1 := by
  by_cases hv : v = 0
  · have emp : S = ∅ := eq_empty_of_forall_notMem fun z hz => by
      have l := (sl z hz).1
      rw [hv,inner_zero_left] at l
      exact l.not_ge ((by positivity : 0 ≤ (k:ℝ)*(2*w)).trans big)
    rw [emp,measureReal_empty,mul_zero]; exact (bv_pos zero_lt_one d).le
  let b (n : ℕ) := (n:ℝ)*(2*w)
  let h (n : ℕ) := (b n / ‖v‖^2) • v
  let T (n : ℕ) := (fun z => z+h n) ⁻¹' S
  have mt (n : ℕ) : MeasurableSet (T n) :=
    m.preimage (continuous_id'.add continuous_const).measurable
  have vol (n : ℕ) : volume.real (T n) = volume.real S := by
    unfold T
    rw [measureReal_def,measureReal_def,(measurePreserving_add_right volume (h n)).measure_preimage
      m.nullMeasurableSet]
  have inc (n : ℕ) (hn : n ∈ Finset.range k) : T n ⊆ blob d 1 := by
    intro z hz
    have a : b n ≤ t-w := (mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ k by
      exact_mod_cast (Finset.mem_range.mp hn).le) (by positivity : 0 ≤ 2*w)).trans big
    have j := push_in hv (i (show z+h n ∈ S from hz))
      (show 0 ≤ b n by unfold b; positivity) (a.trans (sl _ hz).1.le)
    change z+h n-h n ∈ blob d 1 at j
    rwa [add_sub_cancel_right] at j
  have bounds (n : ℕ) (z : Space d) (hz : z ∈ T n) :
      inner ℝ v z + b n ∈ Ioc (t-w) (t+w) := by
    have l := sl (z+h n) hz
    have vp := norm_pos_iff.mpr hv
    unfold h at l
    rwa [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (by positivity)] at l
  have dis (n j : ℕ) (lt : n < j) : Disjoint (T n) (T j) := by
    apply disjoint_left.mpr
    intro z hz gz
    have e : b n + 2*w ≤ b j := by
      have y : (n:ℝ)+1 ≤ j := by exact_mod_cast lt
      unfold b; linarith only [mul_le_mul_of_nonneg_right y (by positivity : 0 ≤ 2*w)]
    linarith only [(bounds n z hz).1,(bounds j z gz).2,e]
  have pd : PairwiseDisjoint (↑(Finset.range k)) T := by
    intro n _ j _ hj
    rcases lt_or_gt_of_ne hj with l|l
    · exact dis n j l
    exact (dis j n l).symm
  have u : (⋃ n ∈ Finset.range k, T n) ⊆ blob d 1 :=
    iUnion₂_subset inc
  have a := measureReal_mono u (blob_fin d 1)
  rw [measureReal_biUnion_finset pd (fun n _ => mt n)
    (fun n hn => measure_ne_top_of_subset (inc n hn) (blob_fin d 1))] at a
  simp only [vol,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at a
  exact a
end

section
variable {d : ℕ}

lemma neg_disk (f : Space d → ℝ) : avgDisk d (fun z => f (-z)) = avgDisk d f := by
  have eq : (blob d 1).indicator (fun z => f (-z)) =
      fun z => (blob d 1).indicator f (-z) := by
    funext z
    have m : -z ∈ blob d 1 ↔ z ∈ blob d 1 := by simp [blob,Metric.mem_ball]
    by_cases h : z ∈ blob d 1
    · rw [indicator_of_mem h,indicator_of_mem (m.mpr h)]
    rw [indicator_of_notMem h,indicator_of_notMem (mt m.mp h)]
  have mb : MeasurableSet (blob d 1) := Metric.isOpen_ball.measurableSet
  rw [avgDisk,avgDisk,← integral_indicator mb,← integral_indicator mb,eq,integral_neg_eq_self]

lemma pair_disk {f g : Space d → ℝ} (i : IntegrableOn f (blob d 1))
    (j : IntegrableOn g (blob d 1)) (k : IntegrableOn (fun z => g (-z)) (blob d 1))
    (b : ∀ z ∈ blob d 1, f z ≤ g z + g (-z)) :
    avgDisk d f ≤ 2 * avgDisk d g := by
  apply (disk_mono i (j.add k) b).trans_eq
  rw [disk_sum j k,neg_disk,two_mul]
end

section
variable {n : ℕ} {Ω E : Set (Space n)} {a : Space n} {t P : ℝ}

def above (Ω : Set (Space n)) (a : Space n) (t : ℝ) :=
  Ω ∩ {x | t < inner ℝ a x}

def below (Ω : Set (Space n)) (a : Space n) (t : ℝ) :=
  Ω ∩ {x | inner ℝ a x < -t}

structure Guard (Ω E : Set (Space n)) (a : Space n) (t : ℝ) : Prop where
  meas : MeasurableSet E
  yes : ∀ x ∈ Ω, t < inner ℝ a x → x ∈ E
  no : ∀ x ∈ Ω, inner ℝ a x < -t → x ∉ E

lemma above_meas (m : MeasurableSet Ω) (a : Space n) (t : ℝ) :
    MeasurableSet (above Ω a t) :=
  m.inter (isOpen_lt continuous_const (continuous_const.inner continuous_id')).measurableSet

lemma make_guard (D : Body Ω) (H : Best Ω E P) (tp : 0 ≤ t)
    (l : above Ω a t ⊆ openPhase Ω E)
    (r : below Ω a t ⊆ openPhase Ω (Ω \ E)) :
    ∃ F, Best Ω F P ∧ Guard Ω F a t := by
  have me := H.half.1
  have se := H.half.2.1
  have mb : MeasurableSet (below Ω a t) :=
    D.op.measurableSet.inter (isOpen_lt (continuous_const.inner continuous_id') continuous_const).measurableSet
  let F := (E ∪ above Ω a t) \ below Ω a t
  have m : MeasurableSet F := (me.union (above_meas D.op.measurableSet a t)).diff mb
  have i : F ⊆ Ω := sdiff_subset.trans (union_subset se inter_subset_left)
  have eq : F =ᵐ[volume] E := by
    have y : ∀ᵐ x ∂volume, x ∈ Ω \ E → x ∈ (volume.restrict (Ω \ E)).support :=
      (ae_restrict_iff' (D.op.measurableSet.diff me)).mp Measure.support_mem_ae
    have z : ∀ᵐ x ∂volume, x ∈ Ω \ (Ω \ E) → x ∈ (volume.restrict (Ω \ (Ω \ E))).support :=
      (ae_restrict_iff' (D.op.measurableSet.diff (D.op.measurableSet.diff me))).mp Measure.support_mem_ae
    filter_upwards [y,z] with x hy hz
    apply propext
    refine ⟨fun hx => ?_,fun h => ⟨Or.inl h,fun b => (r b).2
      (hz ⟨se h,fun k => k.2 h⟩)⟩⟩
    rcases hx.1 with h|h
    · exact h
    by_contra e
    exact (l h).2 (hy ⟨h.1,e⟩)
  refine ⟨F,H.congr m i eq,m,?_,fun _ hx e h => h.2 ⟨hx,e⟩⟩
  exact fun x hx e => ⟨Or.inr ⟨hx,e⟩,fun b => by linarith [show inner ℝ a x < -t from b.2]⟩
end

section
variable {d : ℕ} {s r θ t : ℝ} {a : Space (d+2)} {E : Set (Space (d+2))}
  {u : Space (d+2) → ℝ}

lemma loc_mem (hd : 0 < d) (sp : 0 < s) (hr : r ∈ Ico (0:ℝ) d)
    (θ : ℝ) {z : Space d} (hz : z ∈ blob d 1) : location d s r θ z ∈ cone d s := by
  rw [location,cone_slice sp,norm_ray,abs_of_nonneg hr.1,norm_smul,Real.norm_eq_abs,
    abs_of_pos (width_pos hd sp hr.2)]
  exact mul_lt_of_lt_one_right (width_pos hd sp hr.2)
    (by simpa [blob,Metric.mem_ball] using hz)

lemma loc_inner (a : Space (d+2)) (s r θ : ℝ) (z : Space d) :
    inner ℝ a (location d s r θ z) = inner ℝ (base d a) (ray r θ) +
      inner ℝ (width d s r • fibre d a) z := by
  rw [location,split_inner,real_inner_smul_left,real_inner_smul_right]

lemma neg_dev_int (hu : Test u) (s : ℝ) (m : MeasurableSet E) (p : ℝ × ℝ) :
    IntegrableOn (fun z => dev d s u E p (-z)) (blob d 1) :=
  (((tame_dev hu s m).comp ((continuous_const (y:=p)).prodMk continuous_neg)).int
    (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall

lemma dev_cap (hu : Test u) (hd : 0 < d) (sp : 0 < s) (hr : r ∈ Ico (0:ℝ) d)
    (G : Guard (cone d s) E a t) (θ : ℝ) :
    (t < inner ℝ (base d a) (ray r θ) → 1-orbit d s u (r,θ) ≤ 2 * off d s u E (r,θ)) ∧
    (inner ℝ (base d a) (ray r θ) < -t → orbit d s u (r,θ) ≤ 2 * off d s u E (r,θ)) := by
  have b (c : ℝ) (h : ∀ z ∈ blob d 1, 0 ≤ inner ℝ (width d s r • fibre d a) z →
      c ≤ dev d s u E (r,θ) z + dev d s u E (r,θ) (-z)) :
      c ≤ 2 * off d s u E (r,θ) := by
    rw [← disk_const d c]
    apply pair_disk (integrableOn_const (blob_fin d 1)) (dev_int hu s G.meas (r,θ))
      (neg_dev_int hu s G.meas (r,θ))
    intro z hz
    rcases le_total 0 (inner ℝ (width d s r • fibre d a) z) with l|l
    · exact h z hz l
    have k := h (-z) (by simpa [blob,Metric.mem_ball] using hz)
      (by rw [inner_neg_right]; exact neg_nonneg.mpr l)
    rwa [neg_neg,add_comm] at k
  constructor
  · intro e
    apply b
    intro z hz l
    have y := G.yes _ (loc_mem hd sp hr θ hz) (by rw [loc_inner]; linarith)
    apply le_add_of_le_of_nonneg _ (abs_nonneg _)
    rw [dev,phase,indicator_of_mem y,abs_sub_comm]
    exact le_abs_self _
  intro e
  apply b
  intro z hz l
  have y := G.no _ (loc_mem hd sp hr θ (z:=-z) (by simpa [blob,Metric.mem_ball] using hz))
    (by rw [loc_inner,inner_neg_right]; linarith)
  apply le_add_of_nonneg_of_le (abs_nonneg _) _
  rw [dev,phase,indicator_of_notMem y,sub_zero]
  exact le_abs_self _
end

section
variable {d k : ℕ} {s r L t : ℝ} {a : Space (d+2)} {E : Set (Space (d+2))}
  {u : Space (d+2) → ℝ}

def truncated (d : ℕ) (s L : ℝ) (a : Space (d+2)) (t : ℝ) :=
  above (core d s L) a t

lemma disk_phase {S : Set (Space d)} (m : MeasurableSet S) (i : S ⊆ blob d 1) :
    avgDisk d (phase S) = (bv d 1)⁻¹ * volume.real S := by
  rw [avgDisk,phase_vol m i]

lemma slab_cap (hu : Test u) (hd : 0 < d) (sp : 0 < s) (lp : 0 < L)
    (G : Guard (cone d s) E a t) (kp : 0 < k)
    (big : (k:ℝ)*(2*(L*‖base d a‖)) ≤ t-L*‖base d a‖)
    (hr : r ∈ Icc (0:ℝ) d) (θ : ℝ) :
    orbit d s (phase (truncated d s L a t)) (r,θ) ≤
      2 * off d s u E (r,θ) + (1:ℝ)/k := by
  let w := L*‖base d a‖
  let v := width d s r • fibre d a
  let S := blob d 1 ∩ {z | inner ℝ v z ∈ Ioc (t-w) (t+w)}
  have m : MeasurableSet S := Metric.isOpen_ball.measurableSet.inter
    (measurableSet_Ioc.preimage (continuous_const.inner continuous_id').measurable)
  have i : S ⊆ blob d 1 := inter_subset_left
  have l : avgDisk d (phase S) ≤ (1:ℝ)/k := by
    rw [disk_phase m i,inv_mul_le_iff₀ (bv_pos zero_lt_one d),← mul_div_assoc,mul_one,
      le_div_iff₀ (by positivity),mul_comm]
    exact pack_slab m i v (by positivity) big (fun _ h => h.2)
  let F := truncated d s L a t
  have mf : MeasurableSet F := above_meas (core_meas hd sp L) a t
  have fi : IntegrableOn (fun z => phase F (location d s r θ z)) (blob d 1) :=
    (((tame_phase mf).comp (location_ct d s r θ)).int (isCompact_closedBall _ _)).mono_set
      Metric.ball_subset_closedBall
  have j := dev_int hu s G.meas (r,θ)
  have j' := neg_dev_int hu s G.meas (r,θ)
  have isdisk := (unit_body d).phase_int m
  have b (z : Space d) (hz : z ∈ blob d 1) :
      phase F (location d s r θ z) ≤
        (dev d s u E (r,θ) z + dev d s u E (r,θ) (-z)) + phase S z := by
    have nn : 0 ≤ phase S z := indicator_nonneg (fun _ _ => zero_le_one) _
    have dn : 0 ≤ dev d s u E (r,θ) z + dev d s u E (r,θ) (-z) :=
      add_nonneg (abs_nonneg _) (abs_nonneg _)
    by_cases y : location d s r θ z ∈ F
    · rw [phase,indicator_of_mem y]
      have q : r < L := by
        simpa only [location,base_join,norm_ray,abs_of_nonneg hr.1] using
          (show ‖base d (location d s r θ z)‖ < L from y.1.2)
      have p : inner ℝ (base d a) (ray r θ) ≤ w := by
        apply (real_inner_le_norm _ _).trans
        rw [norm_ray,abs_of_nonneg hr.1,mul_comm]
        exact mul_le_mul_of_nonneg_right q.le (norm_nonneg _)
      have e : t < inner ℝ (base d a) (ray r θ) + inner ℝ v z := by
        unfold v; rw [← loc_inner]; exact y.2
      by_cases h : inner ℝ v z ≤ t+w
      · have ys : z ∈ S := ⟨hz,by linarith only [h,p,e],h⟩
        rw [phase,indicator_of_mem ys]
        exact le_add_of_nonneg_left dn
      have rlt := (cone_bound hd sp y.1.1).1
      rw [location,base_join,norm_ray,abs_of_nonneg hr.1] at rlt
      have y' := G.no _ (loc_mem hd sp ⟨hr.1,rlt⟩ θ (z:=-z)
        (by simpa [blob,Metric.mem_ball] using hz)) (by
          rw [loc_inner,inner_neg_right]
          change inner ℝ (base d a) (ray r θ) + -inner ℝ v z < -t
          linarith)
      apply le_add_of_le_of_nonneg _ nn
      rw [dev,dev,phase,indicator_of_mem (G.yes _ y.1.1 y.2),indicator_of_notMem y']
      linarith only [neg_le_abs (orbit d s u (r,θ)-1),le_abs_self (orbit d s u (r,θ)-0)]
    rw [phase,indicator_of_notMem y]
    exact add_nonneg dn nn
  apply (disk_mono fi ((j.add j').add isdisk) b).trans
  rw [disk_sum (j.add j') isdisk,disk_sum j j',neg_disk,← two_mul]
  exact add_le_add_right l _
end

section
variable {d : ℕ} {s L c t : ℝ}

lemma cap_scale (hd : 1000 ≤ d) : 1 ≤ π * Q d 0 := by
  have a : (1000:ℝ) ≤ d := by exact_mod_cast hd
  have l : (0.9:ℝ) ≤ d/(d+1:ℝ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have m : (0.9:ℝ) ≤ d/(d+2:ℝ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  rw [Q_zero,mul_div_assoc]
  exact (show (1:ℝ) ≤ 3*(0.9*0.9) by norm_num).trans
    (mul_le_mul Real.pi_gt_three.le (mul_le_mul l m (by norm_num) (by positivity))
      (by norm_num) pi_pos.le)

lemma tail_cap (hd : 0 < d) (lp : 2 ≤ L) (ld : L ≤ d) (cp : 0 < c) (cl : 32 ≤ L*c) :
    Q d L ≤ c/4 * Q d 0 := by
  have a : 0 < L := by linarith
  have b : 0 < (d:ℝ) := by positivity
  have q : 0 < Q d 0 := by rw [Q_zero]; positivity
  have jl : L/(d:ℝ) ≤ 1 := (div_le_one b).mpr ld
  have m : 0 ≤ 1-L/(d:ℝ) := sub_nonneg.mpr jl
  have z : L*L/4 ≤ exp L := by
    have h := Real.add_one_le_exp (L/2)
    have h' := pow_le_pow_left₀ (by positivity) h 2
    rw [show L = L/2+L/2 by ring,Real.exp_add]
    nlinarith
  rw [← div_le_iff₀ q,Q_ratio hd]
  have k := (mul_le_of_le_one_right (W_nn hd ld)
    (sub_le_self (1:ℝ) (by positivity : 0 ≤ L/(d:ℝ)))).trans (W_le ld)
  apply (mul_le_mul k (show 1+L+L/(d:ℝ) ≤ 2*L by linarith)
    (by positivity) (exp_pos _).le).trans
  rw [Real.exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_right z cp.le,mul_le_mul_of_nonneg_left cl a.le]

lemma truncated_vol (hd : 0 < d) (sp : 0 < s) (lp : 0 < L) (ld : L ≤ d)
    (a : Space (d+2)) (t : ℝ) :
    volume.real (above (cone d s) a t) ≤ volume.real (truncated d s L a t) +
      2*bv d s * (π * Q d L) := by
  let U := above (cone d s) a t
  let Y := core d s L
  have D := cone_body hd sp
  have i : U ⊆ cone d s := inter_subset_left
  have j : Y ⊆ cone d s := inter_subset_left
  have m := core_meas hd sp L
  have e : U ∩ Y = truncated d s L a t := by
    ext x
    simp only [U,Y,core,truncated,above,mem_inter_iff]
    tauto
  have u := measureReal_sdiff_add_inter (s:=U) m (measure_ne_top_of_subset i D.fin)
  rw [e] at u
  have sub : U \ Y ⊆ cone d s \ Y := fun _ h => ⟨i h.1,h.2⟩
  have l := measureReal_mono sub
    (measure_ne_top_of_subset sdiff_subset D.fin)
  rw [measureReal_sdiff j m D.fin] at l
  unfold Y at l
  rw [cone_vol hd sp,core_vol hd sp lp ld,rW_integral hd,rW_integral hd,Q_end hd] at l
  change volume.real U ≤ _
  linarith only [u,l]
end

section
variable {d k : ℕ} {s L c t : ℝ} {a : Space (d+2)} {E : Set (Space (d+2))}
  {u : Space (d+2) → ℝ}

def threshold (k : ℕ) (L : ℝ) := (2*k+1:ℝ) * L

lemma threshold_bound (hd : 1000 ≤ d) (sp : 0 < s) (cp : 0 < c) (lp : 2 ≤ L)
    (ld : L ≤ d) (cl : 32 ≤ L*c) (kp : 0 < k) (kc : (1:ℝ)/k ≤ c/4)
    (hu : Test u) (G : Guard (cone d s) E a t)
    (small : totalMass d (off d s u E) ≤ c/10)
    (large : ENNReal.ofReal c * volume (cone d s) ≤ volume (above (cone d s) a t)) :
    t < threshold k L * ‖base d a‖ := by
  have dp : 0 < d := by omega
  have l : 0 < L := by linarith
  have D := cone_body dp sp
  have v := bv_pos sp d
  have corem : MeasurableSet (truncated d s L a t) := above_meas (core_meas dp sp L) a t
  have sub : truncated d s L a t ⊆ cone d s := fun _ hx => hx.1.1
  by_contra! bad
  unfold threshold at bad
  have b := total_compare (f:=orbit d s (phase (truncated d s L a t)))
    (g:=off d s u E) (k:=fun _ => 1/(k:ℝ)) (a:=2)
    dp (orbit_tame (tame_phase corem) s) (tame_off hu s G.meas) (tame_cont continuous_const)
    (fun _ hr θ => slab_cap hu dp sp l G kp (by linarith only [bad]) hr θ)
  rw [total_set corem sub dp sp,total_const d dp] at b
  have top := truncated_vol dp sp l ld a t
  have lo := ENNReal.toReal_mono
    (measure_ne_top_of_subset (show above (cone d s) a t ⊆ cone d s from inter_subset_left) D.fin)
    large
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal cp.le,← measureReal_def,← measureReal_def,
    cone_vol dp sp,rW_integral dp,Q_end dp] at lo
  have q := cap_scale hd
  have cut : c * (π*Q d 0) ≤ volume.real (truncated d s L a t) / (2*bv d s) + π * Q d L := by
    rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
    linarith only [lo,top]
  linarith only [cut,b,small,mul_le_mul_of_nonneg_right kc
    (show 0 ≤ π*Q d 0 by linarith),mul_le_mul_of_nonneg_left
    (tail_cap dp lp ld cp cl) pi_pos.le,mul_le_mul_of_nonneg_left q cp.le,cp]
end

section
variable {f g : ℝ × ℝ → ℝ} {r t : ℝ}

lemma Tame.plus (a : Tame f) (b : Tame g) : Tame (fun p => f p + g p) := by
  refine ⟨a.meas.add b.meas,fun K hk => ?_⟩
  obtain ⟨U,u⟩ := a.bound K hk
  obtain ⟨V,v⟩ := b.bound K hk
  exact ⟨U+V,fun p hp => (norm_add_le _ _).trans (add_le_add (u p hp) (v p hp))⟩

lemma Tame.flip01 (a : Tame f) : Tame (fun p => 1-f p) := by
  refine ⟨measurable_const.sub a.meas,fun K hk => ?_⟩
  obtain ⟨U,u⟩ := a.bound K hk
  exact ⟨‖(1:ℝ)‖+U,fun p hp => (norm_sub_le _ _).trans (add_le_add_right (u p hp) _)⟩

lemma circle_band (a : Tame f) (p : Function.Periodic (fun θ => f (r,θ)) (2*π))
    (n : ∀ θ, 0 ≤ f (r,θ)) (t : ℝ)
    (b : ∀ θ ∈ Icc (t-1.4) (t+1.4), 1 ≤ f (r,θ)) :
    1.4 ≤ az f r := by
  have it (x y : ℝ) (hxy : x ≤ y) : IntervalIntegrable (fun θ => f (r,θ)) volume x y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr
      ((((a.comp ((continuous_const (y:=r)).prodMk continuous_id')).int isCompact_Icc)).mono_set
       Ioc_subset_Icc_self)
  have e := p.intervalIntegral_add_eq (-π) (t-1.4)
  rw [show -π+2*π = π by ring] at e
  rw [az,setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),e]
  have g : t-1.4 ≤ t+1.4 := by linarith
  have w : t+1.4 ≤ t-1.4+2*π := by linarith [Real.pi_gt_three]
  have j := intervalIntegral.integral_mono_interval (f:=fun θ => f (r,θ)) le_rfl g w
    (.of_forall n) (it _ _ (g.trans w))
  have k := intervalIntegral.integral_mono_on (f:=fun _ => (1:ℝ)) g
    intervalIntegrable_const (it _ _ g) b
  rw [intervalIntegral.integral_const,smul_eq_mul] at k
  linarith only [j,k]

lemma wing (a : Tame f) (b : Tame g)
    (p : Function.Periodic (fun θ => f (r,θ)) (2*π))
    (q : Function.Periodic (fun θ => g (r,θ)) (2*π))
    (n : ∀ θ, 0 ≤ f (r,θ)) (m : ∀ θ, 0 ≤ g (r,θ)) (t : ℝ)
    (e : ∀ θ ∈ Icc (t-1.4) (t+1.4), 1 - f (r,θ) ≤ 2*g (r,θ)) :
    1.4 ≤ az f r + 2*az g r := by
  have tg : Tame (fun p => 2*g p) := (tame_cont continuous_const).mul b
  rw [← az_mul,← az_add (a.ring _) (tg.ring _)]
  apply circle_band (a.plus tg) _ (fun θ => add_nonneg (n θ) (by have := m θ; positivity)) t
  · intro θ ht
    linarith [e θ ht]
  · intro θ
    simp only [show f (r,θ+2*π) = f (r,θ) from p θ,show g (r,θ+2*π) = g (r,θ) from q θ]

lemma dir_inner (x y : ℝ) : inner ℝ (direction x) (direction y) = Real.cos (y-x) := by
  simp [Complex.inner,direction,Real.cos_sub,-Complex.ofReal_cos,-Complex.ofReal_sin]

lemma wing_pos {z : ℂ} (rp : 0 ≤ r) (bound : t < (r*cos 1.4)*‖z‖)
    (θ : ℝ) (ht : θ ∈ Icc (z.arg-1.4) (z.arg+1.4)) :
    t < inner ℝ z (ray r θ) := by
  have u : z = ‖z‖ • direction z.arg := by
    rw [direction_eq,Complex.real_smul,Complex.norm_mul_exp_arg_mul_I]
  have c := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (θ-z.arg))
    (by linarith [pi_gt_three] : (1.4:ℝ) ≤ π)
    (abs_le.mpr (by constructor <;> linarith [ht.1,ht.2]))
  rw [cos_abs] at c
  apply bound.trans_le
  conv_rhs => lhs; rw [u]
  rw [ray,real_inner_smul_left,real_inner_smul_right,dir_inner,mul_comm ‖z‖]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c rp) (norm_nonneg _)
end

section
variable {d : ℕ} {s r t h : ℝ} {a : Space (d+2)} {E : Set (Space (d+2))}
  {u : Space (d+2) → ℝ}

lemma location_turn (d : ℕ) (s r θ : ℝ) (z : Space d) :
    location d s r (θ+2*π) z = location d s r θ z := by
  simp [location,ray,direction]

lemma orbit_turn (d : ℕ) (s r : ℝ) (u : Space (d+2) → ℝ) :
    Function.Periodic (fun θ => orbit d s u (r,θ)) (2*π) := by
  intro θ
  simp only [orbit,fibreMean,location_turn]

lemma off_turn (d : ℕ) (s r : ℝ) (u : Space (d+2) → ℝ) (E : Set (Space (d+2))) :
    Function.Periodic (fun θ => off d s u E (r,θ)) (2*π) := by
  intro θ
  have e : orbit d s u (r,θ+2*π) = orbit d s u (r,θ) := orbit_turn d s r u θ
  unfold off dev
  simp only [location_turn,e]

lemma wings (hu : Test u) (hd : 0 < d) (sp : 0 < s) (hr : r ∈ Ico (0:ℝ) d)
    (G : Guard (cone d s) E a t) (b : t < r*cos 1.4*‖base d a‖)
    (bad : az (orbit d s u) r ∉ Icc 1.3 (π-1.3)) :
    0.1 ≤ 2 * az (off d s u E) r := by
  have i := orbit_tame (tame_cont hu.smooth.continuous) s
  have j := tame_off hu s G.meas
  have p := orbit_turn d s r u
  have q := off_turn d s r u E
  have nn (θ : ℝ) := off_nn d s u E (r,θ)
  by_cases e : az (orbit d s u) r < 1.3
  · have pos := wing i j p q (fun _ => (orbit_range hu s _).1) nn (base d a).arg
      (fun θ ht => (dev_cap hu hd sp hr G θ).1 (wing_pos hr.1 b θ ht))
    linarith
  have up : π-1.3 < az (orbit d s u) r :=
    lt_of_not_ge fun k => bad ⟨not_lt.mp e,k⟩
  have ne : t < r*cos 1.4*‖-base d a‖ := by rwa [norm_neg]
  have neg := wing i.flip01 j (fun θ => congrArg (fun x => 1-x) (p θ)) q
    (fun _ => sub_nonneg.mpr (orbit_range hu s _).2) nn (-base d a).arg
    (fun θ ht => by
      have l := wing_pos hr.1 ne θ ht
      rw [inner_neg_left] at l
      rw [sub_sub_cancel]
      exact (dev_cap hu hd sp hr G θ).2 (by linarith))
  have o : RingInt (fun _ => 1) r := (tame_cont continuous_const).ring _
  rw [az_sub o (i.ring _),az_const] at neg
  linarith

lemma cap_charge (hu : Test u) (hd : 0 < d) (sp : 0 < s) (hr : r ∈ Ico (0:ℝ) d)
    (G : Guard (cone d s) E a t) (b : t < r*cos 1.4*‖base d a‖) (rp : 1 ≤ r)
    (h : ℝ) (bad : az (orbit d s u) r ∉ Icc 1.3 (π-1.3)) :
    (1+r)*W d r ≤ charge d h (off d s u E) r := by
  have l := wings hu hd sp hr G b bad
  have k := W_nn hd hr.2.le
  have a := circle_nn (f:=off d s u E) hd (Ico_subset_Icc_self hr) (fun _ => off_nn _ _ _ _ _)
  have c : 40 ≤ costFactor h := by unfold costFactor; nlinarith [sq_nonneg (2/h)]
  have m := mul_le_mul_of_nonneg_right c a
  unfold charge circleMass
  unfold circleMass at m
  linarith only [m,start_nn h r,mul_le_mul_of_nonneg_right l (mul_nonneg hr.1 k),
    mul_le_mul_of_nonneg_right rp k]
end

section
variable {d : ℕ} {s P : ℝ} {E : Set (Space (d+2))} {u : Space (d+2) → ℝ}

lemma off_integral (hu : Test u) (m : MeasurableSet E) (hd : 0 < d) (sp : 0 < s) :
    totalMass d (off d s u E) ≤ amp d * s * (energy (cone d s) u / (2*bv d s)) +
      err (cone d s) E u / (2*bv d s) := by
  have j := orbit_tame (f:=speedNorm u) (tame_cont hu.cgrad) s
  have k := orbit_tame (tame_miss hu m) s
  have b := total_compare (a:=amp d*s) hd (tame_off hu s m) j k
    (fun _ hr θ => off_upper hu m hd sp hr θ)
  rw [total_norm (u:=speedNorm u) (tame_cont hu.cgrad) hd sp,
    total_norm (tame_miss hu m) hd sp] at b
  exact b

lemma mass_control (hu : Test u) (m : IsBisection (cone d s) E) (hd : 0 < d) (sp : 0 < s) :
    |totalMass d (orbit d s u) - π / 2 * (∫ r in (0:ℝ)..d, r * W d r)| ≤
      err (cone d s) E u / (2*bv d s) := by
  have D := cone_body hd sp
  have v := bv_pos sp d
  have k := (D.half_iff m.1 m.2.1).mp m
  have eq : π / 2 * (∫ r in (0:ℝ)..d, r * W d r) =
      (∫ x in cone d s, phase E x) / (2*bv d s) := by
    rw [phase_vol m.1 m.2.1,k,cone_vol hd sp,eq_div_iff (by positivity)]; ring
  rw [total_norm (tame_cont hu.smooth.continuous) hd sp,eq,← sub_div,
    ← integral_sub (D.int hu.smooth.continuous) (D.phase_int m.1),
    abs_div,abs_of_pos (by positivity : 0 < 2*bv d s)]
  exact div_le_div_of_nonneg_right abs_integral_le_integral_abs (by positivity)

lemma small_test (_hd : 0 < d) (sp : 0 < s) (h : Best (cone d s) E P)
    {δ : ℝ} (dp : 0 < δ) :
    ∃ u, Test u ∧ err (cone d s) E u / (2*bv d s) ≤ δ ∧
      energy (cone d s) u / (2*bv d s) ≤ P / (2*bv d s) + δ := by
  have v := bv_pos sp d
  obtain ⟨u,t,b,e⟩ := h.relax (δ * (2*bv d s)) (by positivity)
  refine ⟨u,t,(div_le_iff₀ (by positivity)).mpr b.le,?_⟩
  rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  exact e.le
end

section
variable {d : ℕ} {s c h δ P : ℝ} {E : Set (Space (d+2))} {u : Space (d+2) → ℝ}

def angularEnergy (d : ℕ) (s : ℝ) (u : Space (d+2) → ℝ) (r : ℝ) :=
  (1+s) * circleMass d (orbit d s (speedNorm u)) r

lemma ang_int (hu : Test u) (s : ℝ) :
    IntervalIntegrable (angularEnergy d s u) volume 0 d :=
  (circle_int (orbit_tame (f:=speedNorm u) (tame_cont hu.cgrad) s) d).const_mul _

lemma ang_energy (hd : 0 < d) (sp : 0 < s) (hu : Test u)
    (eh : energy (cone d s) u / (2*bv d s) ≤ P + δ) (p : P ≤ 0.994)
    (dp : δ ≤ h/4) (hh : h ≤ 0.01) (sh : s ≤ h/4) :
    (∫ r in (0:ℝ)..d, angularEnergy d s u r) ≤ P + h := by
  unfold angularEnergy
  rw [intervalIntegral.integral_const_mul]
  change (1+s)*totalMass d (orbit d s (speedNorm u)) ≤ _
  rw [total_norm (u:=speedNorm u) (tame_cont hu.cgrad) hd sp]
  apply (mul_le_mul_of_nonneg_left eh (by positivity : 0 ≤ 1+s)).trans
  linarith only [dp,sh,sp,mul_le_mul_of_nonneg_left (show P+δ ≤ 1 by linarith) sp.le]

lemma choose_thin (d : ℕ) (cp : 0 < c) (hp : 0 < h) :
    ∃ δ s : ℝ, 0 < δ ∧ 0 < s ∧ δ ≤ h/4 ∧ s ≤ h/4 ∧ amp d * s ≤ δ ∧
      2*δ ≤ c/10 ∧ costFactor h * (2*δ) ≤ h/2 := by
  have kp : 0 < costFactor h := by unfold costFactor; positivity
  let δ := min (h/4) (min (c/20) (h/(4*costFactor h)))
  have dp : 0 < δ := by unfold δ; positivity
  have k := amp_pos d
  refine ⟨δ,min (h/4) (δ/amp d),dp,by positivity,min_le_left _ _,min_le_left _ _,?_,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ k).mp (min_le_right _ _)
  · have b : δ ≤ c/20 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have b : δ ≤ h/(4*costFactor h) := (min_le_right _ _).trans (min_le_right _ _)
  linarith only [(le_div_iff₀ (by positivity)).mp b]

lemma off_control (hd : 0 < d) (sp : 0 < s) (hu : Test u) (m : MeasurableSet E)
    (eh : energy (cone d s) u / (2*bv d s) ≤ P + δ) (p : P ≤ 0.994)
    (ep : err (cone d s) E u / (2*bv d s) ≤ δ)
    (dp : δ ≤ h/4) (hh : h ≤ 0.01) (sh : amp d * s ≤ δ) :
    totalMass d (off d s u E) ≤ 2*δ := by
  apply (off_integral hu m hd sp).trans
  have l := mul_le_mul_of_nonneg_left (eh.trans (show P+δ ≤ 1 by linarith))
    (mul_pos (amp_pos d) sp).le
  linarith only [l,ep,sh]
end

/-- Data extracted from a proposed pair of caps for a minimizing bisection. -/
structure Matched (d : ℕ) (s c : ℝ) (E : Set (Space (d+2))) (P : ℝ) (a : Space (d+2)) (t : ℝ) :
    Prop where
  best : Best (cone d s) E P
  low : P ≤ 2 * bv d s * 0.994
  guard : Guard (cone d s) E a t
  large : ENNReal.ofReal c * volume (cone d s) ≤ volume (above (cone d s) a t)
  compare : ∀ g, Profile d g → P / (2*bv d s) ≤ J d g

section
variable {d k : ℕ} {c h L A B : ℝ}

lemma produce (hd : 1000 ≤ d) (cp : 0 < c) (lp : 2 ≤ L)
    (ld : L ≤ d) (cl : 32 ≤ L*c) (kp : 0 < k) (kc : (1:ℝ)/k ≤ c/4)
    (ap : 11 ≤ A) (atop : threshold k L ≤ (A-2)*cos 1.4) (bd : B+2 < d)
    (hp : 0 < h) (hh : h ≤ 0.01)
    (family : ∀ s : ℝ, 0 < s → ∃ E P a t, Matched d s c E P a t) :
    ∃ P F M D E, Raw d A B h P F M D E := by
  obtain ⟨δ,s,dp,sp,dh,sh,sm,dc,dk⟩ := choose_thin d cp hp
  obtain ⟨E,P,a,t,H⟩ := family s sp
  have dn : 0 < d := by omega
  have vp := bv_pos sp d
  have low : P / (2*bv d s) ≤ 0.994 := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact H.low
  obtain ⟨u,hu,er,en⟩ := small_test dn sp H.best dp
  have m := H.guard.meas
  have offb := off_control dn sp hu m en low er dh hh sm
  have tb := threshold_bound hd sp cp lp ld cl kp kc hu H.guard (offb.trans dc) H.large
  obtain ⟨ci,cb⟩ := charge_int (tame_off hu s m) d hp
  have ck : (∫ r in (0:ℝ)..d, charge d h (off d s u E) r) ≤ h := by
    apply cb.trans
    linarith only [dk,mul_le_mul_of_nonneg_left offb
      (show 0 ≤ costFactor h by unfold costFactor; positivity)]
  have cf := (orbit_C1 hu s).1
  refine ⟨P / (2*bv d s),az (orbit d s u),angularEnergy d s u,charge d h (off d s u E),
    charge d h (off d s u E),(az_C1 cf).1,fun r => az_range ((tame_cont cf.continuous).ring r)
    (fun _ => orbit_range hu s _),?_,H.compare,low,ang_int hu s,ci,ci,
    ang_energy dn sp hu en low dh hh sh,ck,ck,?_,?_,?_⟩
  · exact (mass_control hu H.best.half dn sp).trans (er.trans (by linarith))
  · intro r hr
    have j := charge_nn (f:=off d s u E) dn hp hr (fun _ => off_nn _ _ _ _ _)
    refine ⟨mul_nonneg (by positivity) (circle_nn dn hr ?_),j,j⟩
    intro θ
    exact mul_nonneg (inv_pos.mpr (bv_pos zero_lt_one d)).le (integral_nonneg fun _ => norm_nonneg _)
  · intro r hr e
    exact grad_comparison dn sp hp hu m hr e
  intro r hr bad
  have y : 1 ≤ r := by linarith [hr.1]
  have rd : r < d := hr.2.trans_lt bd
  have cospos := Real.cos_pos_of_mem_Ioo
    (show (1.4:ℝ) ∈ Ioo (-(π/2)) (π/2) by constructor <;> linarith [pi_gt_three])
  apply cap_charge hu dn sp ⟨by linarith,rd⟩ H.guard _ y h bad
  exact tb.trans_le (mul_le_mul_of_nonneg_right
    (atop.trans (mul_le_mul_of_nonneg_right hr.1 cospos.le)) (norm_nonneg _))

lemma from_examples (cp : 0 < c)
    (family : ∀ d : ℕ, 1000 ≤ d → ∀ s : ℝ, 0 < s → ∃ E P a t, Matched d s c E P a t) :
    Averaged := by
  let L := max 2 (32/c)
  have lp : 2 ≤ L := le_max_left _ _
  have cl : 32 ≤ L*c := (div_le_iff₀ cp).mp (le_max_right _ _)
  obtain ⟨k,bk⟩ := exists_nat_gt (4/c)
  have kp : 0 < k := by exact_mod_cast (show (0:ℝ) < k from (by positivity : 0 < 4/c).trans bk)
  have kc : (1:ℝ)/k ≤ c/4 := (div_le_iff₀ (by positivity)).mpr
    (by linarith only [(div_lt_iff₀ cp).mp bk])
  have co := Real.cos_pos_of_mem_Ioo
    (show (1.4:ℝ) ∈ Ioo (-(π/2)) (π/2) by constructor <;> linarith [pi_gt_three])
  let A := max 11 (2 + threshold k L / cos 1.4)
  have ap : 11 ≤ A := le_max_left _ _
  have ab : threshold k L ≤ (A-2)*cos 1.4 := by
    rw [← div_le_iff₀ co]
    linarith only [show 2 + threshold k L / cos 1.4 ≤ A from le_max_right _ _]
  refine ⟨A,ap,?_⟩
  intro B _ h hp hh N
  obtain ⟨d,b⟩ := exists_nat_gt (max (max (1000:ℝ) N) (max L (B+2)))
  obtain ⟨j,l⟩ := max_lt_iff.mp b
  have hd : 1000 ≤ d := by exact_mod_cast ((max_lt_iff.mp j).1.le)
  have nd : N ≤ d := by exact_mod_cast ((max_lt_iff.mp j).2.le)
  exact ⟨d,nd,produce hd cp lp (max_lt_iff.mp l).1.le cl kp kc ap ab (max_lt_iff.mp l).2
    hp hh (family d hd)⟩
end

end Jerison
end

open Jerison in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1809_10759.main) := by
  rintro ⟨c,cp,caps⟩
  apply incompatible
  apply from_examples cp
  intro d hd s sp
  have dp : 0 < d := by omega
  have D := cone_body dp sp
  obtain ⟨E,P,H,m,low⟩ := cone_best hd sp
  obtain ⟨a,t,_,tp,l,r,v⟩ := caps (d+2) (by omega) _ E ⟨0,D.pos⟩ D.op D.bd D.cv
    (cone_symm d s) m
  obtain ⟨F,b,g⟩ := make_guard (a:=a) (t:=t) D H tp l r
  exact ⟨F,P,a,t,b,low,g,v,cone_min b dp sp⟩

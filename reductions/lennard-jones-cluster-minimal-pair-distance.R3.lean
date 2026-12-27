import OMAStatements.S_lennard_jones_cluster_minimal_pair_distance

-- Credit: @drdedge
-- Source: https://github.com/bigdog69-lab/open-math-agents/blob/8ede9e1b6b8698614200f8037f4e22609429ccd8/research/chemistry/lennard-jones/Eight.md
-- Source: https://github.com/DelicateNorman/pc-90225-contact/blob/092b156f2ac7e49d48ef57785c4a7576e072077b/submission/proof.md
-- uses note #3163129

/-!
Minimal separation for Lennard-Jones clusters, in units with zero potential at 1.

For N ≤ 9 the force balance on each atom excludes a shortest bond of
length ≤ 1. Project the remaining atoms onto the axis of this bond and
give them velocities nondecreasing with the projection. A rational table of
16 depth intervals certifies a bound on each atom's share of the work.
The sum is strictly below the work required to balance the shortest bond.
The table was found by linear programming. Lean verifies its inequalities
using only natural arithmetic and proves the estimates between breakpoints.

For every N ≥ 2 a global trial on a 3 by 3 FCC strip gives score at least (25N−98)/6.
An exterior trial gives a further energy constraint at every site. Inversion
of disjoint balls bounds the attraction outside one shortest bond and excludes
distances ≤ 39/50. The volume of a lens is proved by integrating disk areas.

H1 asks for a two-site trial in the range (39/50, 22/25]. In the comparison
of Zhang and Cui the two-contact reinsertion uses connectivity. Here an
inverse-sixth-power tail bound supplies the required nearby centers directly.
The hypotheses involve just the two axial equations and local geometry.

The remaining comparison H2 uses coordinates scaled by the smallest distance.
The score B²/A is invariant under dilation. The shape has a unit contact at
the origin, satisfies the variational and trial inequalities, and has bounded
diameter since an empty projected gap cannot exceed the optimal bond length.
A strict score improvement gives an injective competitor of lower energy.
-/

namespace OMA.R_lennard_jones_cluster_minimal_pair_distance_R3
open OMA.S_lennard_jones_cluster_minimal_pair_distance
open scoped RealInnerProductSpace

/-- A two-site comparison in the range of the Zhang–Cui three-contact
estimate. Only the axial force equations at the two endpoints are needed.
Both have a third site within 12d/5. After an inward move by 9d/64
this site remains within two optimal bond lengths. -/
def H1 : Prop :=
  ∀ N : ℕ, 10 ≤ N → ∀ x : Fin N → EuclideanSpace ℝ (Fin 3),
    ∀ i j, i ≠ j →
    let d := dist (x i) (x j)
    39/50 < d → d ≤ 22/25 →
    (∀ a b, a ≠ b → d ≤ dist (x a) (x b)) →
    (∀ a, a = i ∨ a = j →
      (∑ b, (dist (x a) (x b)^6-2) * ⟪x b-x a, x j-x i⟫ / dist (x a) (x b)^14) = 0 ∧
      ∃ c, c ≠ i ∧ c ≠ j ∧ dist (x a) (x c) < (12/5)*d) →
    ∃ p q : EuclideanSpace ℝ (Fin 3),
      let z := fun a => if a = i then p else if a = j then q else x a
      Function.Injective z ∧ energy z < energy x

/-- A global improvement problem in a bounded set of normalized shapes.
The hypotheses include force balance, a sitewise comparison with an
exterior trial, and a score lower bound from a finite-width FCC strip.
The conclusion asks for a global score comparison. -/
def H2 : Prop :=
  ∀ N : ℕ, 10 ≤ N → ∀ y : Fin N → EuclideanSpace ℝ (Fin 3),
    (∀ a b, a ≠ b → 1 ≤ dist (y a) (y b)) →
    (∃ i j, y i = 0 ∧ dist (y i) (y j) = 1) →
    let A := ∑ a, ∑ b ∈ Finset.Ioi a, (dist (y a) (y b)^12)⁻¹
    let B := ∑ a, ∑ b ∈ Finset.Ioi a, (dist (y a) (y b)^6)⁻¹
    let q := 2*A / B
    (22/25:ℝ)^6 < q → q < 1 →
    (25*(N:ℝ)-98)/6 ≤ B^2 / A →
    (∀ a b, A*dist (y a) (y b)^6 ≤ B*(N-1:ℝ)^6) →
    (∀ a, q^2/4 ≤ ∑ b ∈ Finset.univ.erase a,
      (q*(dist (y a) (y b)^6)⁻¹ - (dist (y a) (y b)^12)⁻¹)) →
    (∀ u : Fin N → EuclideanSpace ℝ (Fin 3), (∑ a, ∑ b ∈ Finset.Ioi a,
      (A * dist (y a) (y b)^6 - B) * ⟪y a - y b, u a - u b⟫ / dist (y a) (y b)^14) = 0) →
    ∃ z : Fin N → EuclideanSpace ℝ (Fin 3), Function.Injective z ∧
      B^2 / A < (∑ a, ∑ b ∈ Finset.Ioi a, (dist (z a) (z b)^6)⁻¹)^2 /
        (∑ a, ∑ b ∈ Finset.Ioi a, (dist (z a) (z b)^12)⁻¹)

/-- Derivative of one interaction under arbitrary velocities at both endpoints.
Computing with the squared distance avoids differentiating the square root. -/
theorem pair_deriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b u v : E) (hab : a ≠ b) :
    HasDerivAt (fun t : ℝ => pairEnergy (dist (a + t • u) (b + t • v)))
      (6 * ((dist a b ^ 6 - 2) * ⟪a - b, u - v⟫ / dist a b ^ 14)) 0 := by
  have hr : 0 < dist a b := dist_pos.mpr hab
  have hdiff : HasDerivAt (fun t : ℝ => a - b + t • (u - v)) (u - v) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (u - v)).const_add (a - b)
  let s := fun t : ℝ => dist (a + t • u) (b + t • v) ^ 2
  have hs : HasDerivAt s (2 * ⟪a - b, u - v⟫) 0 := by
    simpa only [s, dist_eq_norm, add_sub_add_comm, ← smul_sub, zero_smul, add_zero] using hdiff.norm_sq
  have hz : s 0 = dist a b ^ 2 := by simp [s]
  have hp : 0 < s 0 := hz.symm ▸ pow_pos hr 2
  have h6 := (hs.fun_pow 6).fun_inv (pow_pos hp _).ne'
  have h3 := (hs.fun_pow 3).fun_inv (pow_pos hp _).ne'
  have h := h6.sub h3
  have hfunc : (fun t : ℝ => pairEnergy (dist (a + t • u) (b + t • v))) =
      fun t => (s t ^ 6)⁻¹ - (s t ^ 3)⁻¹ := by
    funext t
    simp [s, pairEnergy, ← pow_mul]
  rw [hfunc]
  convert h using 1 <;> try rfl
  rw [hz]
  norm_num
  field_simp
  ring

section
open Filter Topology

/-- For finitely many distinct sites, assigning any velocities keeps
the sites distinct on some open time interval about zero. -/
theorem injective_near_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (x u : Fin N → E)
    (hx : Function.Injective x) :
    ∀ᶠ t : ℝ in 𝓝 0, Function.Injective (fun i => x i + t • u i) := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, i ≠ j → x i + t • u i ≠ x j + t • u j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hc : ContinuousAt (fun t : ℝ => (x i + t • u i) - (x j + t • u j)) 0 := by
      fun_prop
    have h0 : (x i + (0 : ℝ) • u i) - (x j + (0 : ℝ) • u j) ≠ 0 := by
      simpa [sub_ne_zero] using hx.ne hij
    filter_upwards [hc.eventually_ne h0] with t ht _
    exact sub_ne_zero.mp ht
  filter_upwards [he] with t ht
  intro i j h
  exact Classical.byContradiction fun hne => ht i j hne h

/-- The first variation vanishes for every velocity field. -/
theorem directional_force {N : ℕ} (x u : Fin N → EuclideanSpace ℝ (Fin 3))
    (hx : IsOptimal x) :
    (∑ i, ∑ j ∈ Finset.Ioi i,
      (dist (x i) (x j) ^ 6 - 2) * ⟪x i - x j, u i - u j⟫ / dist (x i) (x j) ^ 14) = 0 := by
  let f := fun t : ℝ => energy (fun i => x i + t • u i)
  have hl : IsLocalMin f 0 := by
    filter_upwards [injective_near_zero x u hx.1] with t ht
    simpa only [f, zero_smul, add_zero] using hx.2 _ ht
  have hd : HasDerivAt f
      (6 * ∑ i, ∑ j ∈ Finset.Ioi i,
        (dist (x i) (x j) ^ 6 - 2) * ⟪x i - x j, u i - u j⟫ / dist (x i) (x j) ^ 14) 0 := by
    simp only [f, energy, Finset.mul_sum]
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j hj => ?_
    exact pair_deriv _ _ _ _ (hx.1.ne (Finset.mem_Ioi.mp hj).ne)
  exact (mul_eq_zero.mp (hl.hasDerivAt_eq_zero hd)).resolve_left (by norm_num)

end

theorem pair_sum {N : ℕ} (f : Fin N → Fin N → ℝ) (hd : ∀ i, f i i = 0) :
    (∑ i, ∑ j ∈ Finset.Ioi i, (f i j + f j i)) = ∑ i, ∑ j, f i j := by
  have hi : ∀ i : Fin N, Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by
    intro i
    ext j
    simp
  have hs : (∑ i, ∑ j, if i < j then f j i else 0) =
      ∑ i, ∑ j, if j < i then f i j else 0 := by rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, hi, Finset.sum_filter]
  rw [hs]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt]
  · subst j
    simp [hd]
  · simp [h, h.not_gt]

/-- Projection identity for the coordinate based on two squared distances. -/
theorem projection_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p q a b : E) (h : p ≠ q) :
    ⟪b - a, q - p⟫ = dist p q *
      ((dist p b ^ 2 - dist q b ^ 2) / (2 * dist p q) -
       (dist p a ^ 2 - dist q a ^ 2) / (2 * dist p q)) := by
  have hd : 0 < dist p q := dist_pos.mpr h
  have he : (dist p b ^ 2 - dist q b ^ 2) - (dist p a ^ 2 - dist q a ^ 2) =
       2 * ⟪b - a, q - p⟫ := by
    simp only [dist_eq_norm, norm_sub_sq_real, inner_sub_right, inner_sub_left]
    rw [real_inner_comm b q, real_inner_comm b p, real_inner_comm a q, real_inner_comm a p]
    ring
  rw [← sub_div, he]
  field_simp

/-- Balance across any fixed partition by an axial cut. -/
theorem cut_force {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (hx : IsOptimal x) (v : EuclideanSpace ℝ (Fin 3)) (z : Fin N → ℝ) (d : ℝ) (hd : 0 < d)
    (hp : ∀ a b, ⟪x b - x a, v⟫ = d * (z b - z a)) :
    (∑ a, ∑ b, if z a ≤ 0 ∧ 0 < z b then
        (dist (x a) (x b) ^ 6 - 2) * (z b - z a) / dist (x a) (x b) ^ 14 else 0) = 0 := by
  let u := fun a => if 0 < z a then v else 0
  let F := fun a b => if z a ≤ 0 ∧ 0 < z b then
        (dist (x a) (x b) ^ 6 - 2) * (z b - z a) / dist (x a) (x b) ^ 14 else 0
  have hz : ∀ a, F a a = 0 := by simp [F]
  change (∑ a, ∑ b, F a b) = 0
  apply eq_zero_of_ne_zero_of_mul_left_eq_zero hd.ne'
  rw [← pair_sum F hz, ← directional_force x u hx]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : 0 < z a <;> by_cases hb : 0 < z b
  · simp [F, u, ha, hb, ha.not_ge, hb.not_ge]
  · simp only [F, u, ha, hb, ha.not_ge, le_of_not_gt hb, and_self, if_true, if_false,
        zero_add, sub_zero, hp, dist_comm (x b) (x a)]
    ring
  · simp only [F, u, ha, hb, hb.not_ge, le_of_not_gt ha, and_self, if_true, if_false,
        add_zero, zero_sub, inner_neg_right, hp]
    ring
  · simp [F, u, ha, hb]

theorem optimal_virial {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x) :
    2 * (∑ i, ∑ j ∈ Finset.Ioi i, (dist (x i) (x j) ^ 12)⁻¹) =
      ∑ i, ∑ j ∈ Finset.Ioi i, (dist (x i) (x j) ^ 6)⁻¹ := by
  refine (sub_eq_zero.mp ?_).symm
  rw [← directional_force x x hx]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hr : 0 < dist (x i) (x j) := dist_pos.mpr (hx.1.ne (Finset.mem_Ioi.mp hj).ne)
  rw [real_inner_self_eq_norm_sq, ← dist_eq_norm]
  field_simp

/-- The radial and axial maxima use two instances of this weighted
arithmetic-geometric mean inequality. -/
theorem weighted_powers {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {j k n : ℕ}
    (hjk : j+k = n) (hn : 0 < n) :
    n*a^j*b^k ≤ j*a^n+k*b^n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs : (j:ℝ)/n + k/n = 1 := by
    rw [← add_div,← Nat.cast_add,hjk,div_self hn'.ne']
  have h := Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity)
    (pow_nonneg ha n) (pow_nonneg hb n) hs
  rw [← Real.rpow_natCast_mul ha,← Real.rpow_natCast_mul hb,
    mul_div_cancel₀ _ hn'.ne',mul_div_cancel₀ _ hn'.ne',
    Real.rpow_natCast,Real.rpow_natCast] at h
  have he := mul_le_mul_of_nonneg_left h hn'.le
  rwa [mul_add,← mul_assoc,← mul_assoc,← mul_assoc,
    mul_div_cancel₀ _ hn'.ne',mul_div_cancel₀ _ hn'.ne'] at he

theorem young_13_6 (r a : ℝ) (hr : 0 ≤ r) (ha : 0 ≤ a) :
    13 * a ^ 7 * r ^ 6 ≤ 6 * r ^ 13 + 7 * a ^ 13 := by
  simpa only [Nat.cast_ofNat, add_comm] using
    weighted_powers ha hr (show 7+6 = 13 by decide) (by decide)

theorem peak {r : ℝ} (hr : 0 < r) : (r ^ 6 - 2) / r ^ 13 ≤ 1/10 := by
  let a : ℝ := 591/475
  have h1 : 60 ≤ 13 * a ^ 7 := by norm_num [a]
  have h2 : 7 * a ^ 13 ≤ 120 := by norm_num [a]
  have h3 := young_13_6 r a hr.le (by norm_num [a])
  have h4 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr.le 6)
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 10)]
  linarith only [h2, h3, h4]

theorem ray_bound {r z : ℝ} (hr : 0 < r) (hz : 0 ≤ z) (hzr : z ≤ r) :
    (r ^ 6 - 2) * z / r ^ 14 ≤ 1/10 := by
  rcases le_total (r^6) 2 with h | h
  · exact (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hz) (by positivity)).trans (by norm_num)
  calc
    _ ≤ (r ^ 6 - 2) * r / r ^ 14 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzr (sub_nonneg.mpr h)) (by positivity)
    _ = (r ^ 6 - 2) / r ^ 13 := by field_simp
    _ ≤ 1 / 10 := peak hr

/-- For a minimum distance d at most one, put q = d⁶ and t = r/d.
After normalizing by the repulsion of the closest pair, nonnegative
projection gaps can be bounded by putting q = 1. -/
theorem normalize_positive {q t z : ℝ} (hq : q ≤ 1) (ht : 1 ≤ t) (hz : 0 ≤ z) :
    (q*t^6-2)*z / ((2-q)*t^14) ≤ (t^6-2)*z / t^14 := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hq2 : 0 < 2-q := by linarith only [hq]
  have h : q*t^6-2 ≤ (t^6-2)*(2-q) := by
    have h1 := mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr (one_le_pow₀ ht (n:=6)))
    linear_combination 2*h1
  rw [div_mul_eq_div_div, div_le_div_iff_of_pos_right (by positivity)]
  exact (div_le_iff₀ hq2).mpr (by linear_combination mul_le_mul_of_nonneg_right h hz)

/-- The outward contribution from a site behind an endpoint is bounded
by its axial depth clipped to the unit interval. -/
theorem normalize_negative {q t z : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (ht : 1 ≤ t)
    (hz : z ≤ 0) (hzr : -z ≤ t) :
    (q*t^6-2)*z / ((2-q)*t^14) ≤ min 1 (-z) := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hq2 : 0 < 2-q := by linarith only [hq1]
  have ht6 : 1 ≤ t^6 := one_le_pow₀ ht
  have h : q ≤ q*t^6 := le_mul_of_one_le_right hq ht6
  have hle : (q*t^6-2)*z / ((2-q)*t^14) ≤ (-z) / t^14 := by
    rw [div_mul_eq_div_div, div_le_div_iff_of_pos_right (by positivity), div_le_iff₀ hq2]
    linear_combination mul_le_mul_of_nonpos_right h hz
  apply hle.trans
  refine le_min ?_ ?_
  · exact (div_le_one (by positivity)).mpr (hzr.trans (le_self_pow₀ ht (by decide : (14:ℕ) ≠ 0)))
  · exact div_le_self (neg_nonneg.mpr hz) (one_le_pow₀ ht)

theorem near_endpoint {q t z : ℝ} (hq : q ≤ 1) (ht : 1 ≤ t) (hz : 0 ≤ z)
    (hcos : 2*z ≤ t ^ 2) :
    (q*t^6-2)*z / ((2-q)*t^14) ≤ 1/16 := by
  apply (normalize_positive hq ht hz).trans
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  rcases le_total (t^6) 2 with h | h
  · exact (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hz) (by positivity)).trans (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 16)]
  have h1 := mul_le_mul_of_nonneg_left hcos (sub_nonneg.mpr h)
  have h2 := mul_nonneg (sq_nonneg (t^6-4)) (sq_nonneg t)
  linear_combination 8*h1+h2

/-- Beyond its maximum the radial force is decreasing. This uses the
same power inequality as the global peak estimate. -/
theorem force_tail {a t : ℝ} (ha : 0 < a) (ht : a ≤ t) (hp : 26 ≤ 7*a^6) :
    (t^6-2)/t^13 ≤ (a^6-2)/a^13 := by
  have ht0 := ha.trans_le ht
  let w := a/t
  have hw : 0 < w := by unfold w; positivity
  have hw1 : w ≤ 1 := (div_le_one ht0).mpr ht
  have hy := young_13_6 1 w zero_le_one hw.le
  have hs := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr (pow_le_one₀ (n := 7) hw.le hw1))
  have h : a^6*w^7 - 2*w^13 ≤ a^6-2 := by
    norm_num at hy
    linear_combination hs/7 + 2*hy/7
  calc
    _ = (a^6*w^7 - 2*w^13) / a^13 := by unfold w; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right h (by positivity)

theorem across_bound {q t z : ℝ} (hq : q ≤ 1) (ht : 1 ≤ t) (hz : 0 ≤ z) (hzr : z ≤ t) :
    (q*t^6-2)*z / ((2-q)*t^14) ≤ 1/10 :=
  (normalize_positive hq ht hz).trans (ray_bound (lt_of_lt_of_le zero_lt_one ht) hz hzr)

/-- The antisymmetry of the matrix means that the internal work of
a weighted cut only depends on its row sums. -/
theorem internal_work {ι : Type*} (s : Finset ι) (F : ι → ι → ℝ) (w f g : ι → ℝ)
    (hanti : ∀ a b, F a b = -F b a)
    (hrow : ∀ a ∈ s, ∑ b ∈ s, F a b = f a - g a)
    (hg : ∑ a ∈ s, g a = 1) :
    2 = 2 * (∑ a ∈ s, (w a * f a + (1-w a) * g a)) +
          ∑ a ∈ s, ∑ b ∈ s, (w b - w a) * F a b := by
  have hs : (∑ a ∈ s, ∑ b ∈ s, w b * F a b) =
      -∑ a ∈ s, ∑ b ∈ s, w a * F a b := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hanti b a, mul_neg]
  have hw : (∑ a ∈ s, ∑ b ∈ s, (w b - w a) * F a b) =
      ∑ a ∈ s, -2 * w a * (f a - g a) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hs, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.mul_sum, hrow a ha]
    ring
  rw [hw]
  have htwo : (2:ℝ) = ∑ a ∈ s, 2 * g a := by rw [← Finset.mul_sum, hg, mul_one]
  conv_lhs => rw [htwo]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring


/-- Linear control at small projection gaps, by Young's inequality at
the rational tangent point 1517/1000 for t². -/
theorem slope_bound {q t z : ℝ} (hq : q ≤ 1) (ht : 1 ≤ t) (hz : 0 ≤ z) :
    (q*t^6-2)*z / ((2-q)*t^14) ≤ 81/1000 * z := by
  let a : ℝ := 1517/1000
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have ha : 0 < a := by norm_num [a]
  have h1 : 1 ≤ 189/1000 * a^4 := by norm_num [a]
  have h2 : 108/1000 * a^7 ≤ 2 := by norm_num [a]
  have hy : 7*a^4*t^6 ≤ 4*a^7+3*t^14 := by
    simpa only [Nat.cast_ofNat,← pow_mul] using
      weighted_powers ha.le (sq_nonneg t) (show 4+3 = 7 by decide) (by decide)
  have h : t^6-2 ≤ 81/1000*t^14 := by
    linear_combination 27/1000 * hy + mul_le_mul_of_nonneg_right h1 (pow_nonneg ht0.le 6) + h2
  apply (normalize_positive hq ht hz).trans
  rw [div_le_iff₀ (by positivity)]
  linear_combination mul_le_mul_of_nonneg_right h hz

/-- The opposite endpoint is at squared distance at least twice the
projected distance. Its contribution decreases with the lower depth D. -/
theorem remote_bound {q t z D G : ℝ} (hq : q ≤ 1) (ht : 1 ≤ t)
    (hD : 0 ≤ D) (hz : 1+D ≤ z) (hcos : 2*z ≤ t^2)
    (hG : (2*(1+D))^3 ≤ 2 + 2*G*(2*(1+D))^6) :
    (q*t^6-2)*z / ((2-q)*t^14) ≤ G := by
  let s := (2*(1+D))^3
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hs : 8 ≤ s := by
    exact (show (8:ℝ) = 2^3 by norm_num).le.trans
      (pow_le_pow_left₀ (by norm_num) (by linarith only [hD] : 2 ≤ 2*(1+D)) 3)
  have hst : s ≤ t^6 := by
    rw [show t^6 = (t^2)^3 by ring]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hz,hcos]) _
  have hg : s ≤ 2 + 2*G*s^2 := by simpa only [s,← pow_mul] using hG
  have hss : 0 ≤ (s-2)*t^6-2*s := by
    have h := mul_le_mul_of_nonneg_left hst (by linarith only [hs] : 0 ≤ s-2)
    linear_combination h + mul_nonneg (show 0 ≤ s by linarith only [hs]) (show 0 ≤ s-4 by linarith only [hs])
  have he : t^6-2 ≤ 2*G*t^12 := by
    apply le_of_mul_le_mul_left _ (show 0 < s^2 by positivity)
    linear_combination mul_nonneg (sub_nonneg.mpr hst) hss +
      mul_le_mul_of_nonneg_right hg (pow_nonneg ht0.le 12)
  apply (normalize_positive hq ht (by linarith only [hD,hz])).trans
  rw [div_le_iff₀ (by positivity)]
  linear_combination mul_le_mul_of_nonneg_left hcos (show 0 ≤ t^6-2 by linarith only [hst,hs])/2 +
    mul_le_mul_of_nonneg_right he (sq_nonneg t)/2

theorem opposite_bound {q t z d w v : ℝ} (hq : q ≤ 1) (ht : 1 ≤ t)
    (hd : 0 ≤ d) (hz : d ≤ z) (hzr : z ≤ t) (hw : w ≤ 1)
    (hc : 1 ≤ w+10*v ∨ (5/4 ≤ d ∧ (1-w)*(d^6-2) ≤ v*d^13)) :
    (1-w)*((q*t^6-2)*z / ((2-q)*t^14)) ≤ v := by
  have hz0 := hd.trans hz
  have hw0 := sub_nonneg.mpr hw
  rcases hc with hc | ⟨hd',hc⟩
  · have h := mul_le_mul_of_nonneg_left (across_bound hq ht hz0 hzr) hw0
    linarith only [hc,h]
  have ht0 := zero_lt_one.trans_le ht
  have hd0 : 0 < d := by linarith only [hd']
  have hd6 : 26 ≤ 7*d^6 := by
    linarith only [pow_le_pow_left₀ (by norm_num) hd' 6]
  have ht6 : 2 ≤ t^6 := by
    linarith only [hd6,pow_le_pow_left₀ hd (hz.trans hzr) 6]
  have h : (q*t^6-2)*z / ((2-q)*t^14) ≤ (d^6-2)/d^13 := by
    apply (normalize_positive hq ht hz0).trans
    calc
      _ ≤ (t^6-2)*t/t^14 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzr (sub_nonneg.mpr ht6)) (by positivity)
      _ = (t^6-2)/t^13 := by field_simp
      _ ≤ _ := force_tail hd0 (hz.trans hzr) hd6
  apply (mul_le_mul_of_nonneg_left h hw0).trans
  rwa [← mul_div_assoc,div_le_iff₀ (by positivity)]

/-- Rational dual certificate for seven sites. Depth endpoints D, H have
denominator 1000. The far-end force bound G, cut velocity W and the two
payments U, V have denominator 100000. The cap K has denominator 10¹⁰.
The checks involve only natural numbers, including the tail estimates. -/
theorem depth_table {l r : ℕ} (hn : l+r ≤ 7)
    (hl : 1000 ≤ 600*l + 47*(l+r) + 63*(7-l-r))
    (hr : 1000 ≤ 600*r + 47*(l+r) + 63*(7-l-r)) :
    ∃ D H G W U V : Fin 16 → ℕ, ∃ A B : ℕ,
      D 0 = 0 ∧ H 15 = 1000 ∧
      (∀ i, W i ≤ 50000 ∧
        100000 * (2*(1000+D i))^3 * 1000^3 ≤ 200000 * 1000^6 + 2 * G i * (2*(1000+D i))^6) ∧
      (∀ i j, i < j → W j ≤ W i ∧ (j.val = i.val+1 → D j = H i) ∧
        (W i ≤ W j + 10*(U i+U j) ∨
          (j < 15 ∧ 81*(W i-W j)*(H j-D i) ≤ 1000000*(U i+U j)))) ∧
      (∀ i j, let d := 1000+D i+D j
        100000 ≤ W i+W j+10*(V i+V j) ∨
        (1250 ≤ d ∧ (100000-(W i+W j))*1000^7*(d^6-2*1000^6) ≤ (V i+V j)*d^13)) ∧
      l*A + r*B + 410000000*(7-l-r) < 10000000000 ∧
      (∀ i, 100*H i*W i + G i*(100000-W i) + 100000*(U i*l+V i*r) +
         (7-l-r)*10000*(50000-W i) ≤ A + 100000*U i) ∧
      (∀ i, 100*H i*W i + G i*(100000-W i) + 100000*(U i*r+V i*l) +
         (7-l-r)*10000*(50000-W i) ≤ B + 100000*U i) := by
  let D : Fin 16 → ℕ := ![0,43,88,129,164,198,229,254,280,305,330,356,389,436,528,1000]
  let H : Fin 16 → ℕ := ![43,88,129,164,198,229,254,280,305,330,356,389,436,528,1000,1000]
  let G : Fin 16 → ℕ := ![4688,4295,3911,3589,3335,3107,2914,2768,2625,2496,2375,2256,2115,1933,1630,757]
  let W : Fin 16 → ℕ := ![40246,37802,35902,34460,33145,32470,32130,27723,
    27478,27478,27478,23607,18561,11957,1170,0]
  let U : Fin 16 → ℕ := ![872,627,437,293,161,94,60,3,1,2,3,53,177,466,2297,3156]
  let V : Fin 16 → ℕ := ![2182,1937,1747,1603,1472,1292,1124,1307,1134,927,713,763,801,751,360,24]
  let K : Fin 8 → Fin 8 → ℕ :=
    ![fun _ => 0, ![0,2778766719,0,0,0,0,0,0],
      ![0,0,2139606719,1868283085,1722176736,1631384552,0,0],
      ![0,0,1805883085,1594084908,1500384552,0,0,0],
      ![0,0,1527492900,1369384552,0,0,0,0],
      ![0,0,1342900000,0,0,0,0,0], fun _ => 0, fun _ => 0]
  have hcap : ∀ a b : Fin 8, a.val+b.val ≤ 7 →
      1000 ≤ 600*a.val + 47*(a.val+b.val) + 63*(7-a.val-b.val) →
      1000 ≤ 600*b.val + 47*(a.val+b.val) + 63*(7-a.val-b.val) →
      a.val*K a b + b.val*K b a + 410000000*(7-a.val-b.val) < 10000000000 ∧
      ∀ i, 100*H i*W i + G i*(100000-W i) + 100000*(U i*a.val+V i*b.val) +
         (7-a.val-b.val)*10000*(50000-W i) ≤ K a b + 100000*U i := by
    unfold K H G W U V
    decide
  let a : Fin 8 := ⟨l, by omega⟩
  let b : Fin 8 := ⟨r, by omega⟩
  have ha := hcap a b hn hl hr
  have hb := hcap b a (by simp [a,b,add_comm r l,hn])
  simp only [a,b,add_comm r l,Nat.sub_sub] at hb
  rw [Nat.sub_sub] at hl hr
  refine ⟨D,H,G,W,U,V,K a b,K b a,rfl,rfl,?_,?_,?_,ha.1,ha.2,?_⟩
  · unfold W D G
    decide
  · unfold W D H U
    decide
  · unfold W V D
    decide
  · simp only [Nat.sub_sub]
    exact (hb hr hl).2

theorem depth_table_real {l r : ℕ} (hn : l+r ≤ 7)
    (hl : 1000 ≤ 600*l + 47*(l+r) + 63*(7-l-r))
    (hr : 1000 ≤ 600*r + 47*(l+r) + 63*(7-l-r)) :
    ∃ D H G W U V : Fin 16 → ℝ, ∃ A B : ℝ,
      D 0 = 0 ∧ H 15 = 1 ∧
      (∀ i, 0 ≤ D i ∧ 0 ≤ W i ∧ W i ≤ 1/2 ∧ 0 ≤ U i ∧
        (2*(1+D i))^3 ≤ 2 + 2*G i*(2*(1+D i))^6) ∧
      (∀ i j, i < j → W j ≤ W i ∧ (j.val = i.val+1 → D j = H i) ∧
        (W i ≤ W j + 10*(U i+U j) ∨
          (j < 15 ∧ 81/1000*(W i-W j)*(H j-D i) ≤ U i+U j))) ∧
      (∀ i j, let d := 1+D i+D j
        1 ≤ W i+W j+10*(V i+V j) ∨
        (5/4 ≤ d ∧ (1-(W i+W j))*(d^6-2) ≤ (V i+V j)*d^13)) ∧
      l*A + r*B + 41/1000*(7-l-r) < 1 ∧
      (∀ i, W i*H i + (1-W i)*G i + (l-1:ℝ)*U i + r*V i +
        (7-l-r)*(1/2-W i)/10 ≤ A) ∧
      (∀ i, W i*H i + (1-W i)*G i + (r-1:ℝ)*U i + l*V i +
        (7-l-r)*(1/2-W i)/10 ≤ B) := by
  obtain ⟨D,H,G,W,U,V,A,B,h0,h15,hone,htwo,hopp,hcap,ha,hb⟩ := depth_table hn hl hr
  let scale := fun f : Fin 16 → ℕ => fun i => (f i:ℝ)/100000
  have hsub (a b : ℕ) (hab : a+b ≤ 7) : ((7-a-b : ℕ):ℝ) = 7-a-b := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
  have hside (i) (a b k : ℕ) (hab : a+b ≤ 7)
      (hs : 100*H i*W i + G i*(100000-W i) + 100000*(U i*a+V i*b) +
        (7-a-b)*10000*(50000-W i) ≤ k + 100000*U i) :
      scale W i*(H i/1000:ℝ) + (1-scale W i)*scale G i +
        (a-1:ℝ)*scale U i + b*scale V i + (7-a-b)*(1/2-scale W i)/10 ≤ (k:ℝ)/10000000000 := by
    have hw := (hone i).1
    have he := Nat.cast_le (α := ℝ) |>.mpr hs
    push_cast [Nat.cast_sub hw, Nat.cast_sub (show W i ≤ 100000 by omega), hsub a b hab] at he
    unfold scale
    linear_combination he/10^10
  refine ⟨fun i => D i/1000,fun i => H i/1000,scale G,scale W,scale U,scale V,
    A/10000000000,B/10000000000,by simp [h0],by norm_num [h15],?_,?_,?_,?_,
    fun i => hside i l r A hn (ha i),?_⟩
  · intro i
    obtain ⟨hw,hg⟩ := hone i
    unfold scale
    refine ⟨by positivity,by positivity,?_,by positivity,?_⟩
    · have hw' : (W i:ℝ) ≤ 50000 := by exact_mod_cast hw
      linarith only [hw']
    · let t := 2*(1000+D i)
      have he : 100000*(t:ℝ)^3*1000^3 ≤ 200000*1000^6 + 2*G i*(t:ℝ)^6 := by
        exact_mod_cast hg
      rw [show 2*(1+(D i:ℝ)/1000) = t/1000 by unfold t; push_cast; ring]
      linear_combination he/10^23
  · intro i j hij
    obtain ⟨hw,hh,hc⟩ := htwo i j hij
    unfold scale
    refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast hw) (by norm_num),fun he => by simp only [hh he],?_⟩
    rcases hc with hc | ⟨hj,hc⟩
    · left
      have he := Nat.cast_le (α := ℝ) |>.mpr hc
      push_cast at he
      linear_combination he/100000
    · refine .inr ⟨hj,?_⟩
      have he := Nat.cast_le (α := ℝ) |>.mpr hc
      push_cast [Nat.cast_sub hw] at he
      have hbase : (H j:ℝ) - D i ≤ ((H j - D i:ℕ):ℝ) := by
        apply sub_le_iff_le_add.mpr
        exact_mod_cast (show H j ≤ H j - D i + D i by omega)
      have hw' : (W j:ℝ) ≤ W i := by exact_mod_cast hw
      linear_combination he/10^11 + 81/10^11 *
        mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr hw')
  · intro i j d
    unfold scale
    rcases hopp i j with hc | ⟨hd,hc⟩
    · left
      have he := Nat.cast_le (α := ℝ) |>.mpr hc
      push_cast at he
      linear_combination he/100000
    · let t := 1000+D i+D j
      have hde : d = (t:ℝ)/1000 := by unfold d t; push_cast; ring
      have ht : 1250 ≤ (t:ℝ) := by exact_mod_cast hd
      have hw : W i + W j ≤ 100000 := Nat.add_le_add (hone i).1 (hone j).1
      have ht6 : 2*1000^6 ≤ t^6 :=
        le_trans (by decide : 2*1000^6 ≤ (1250:ℕ)^6) (Nat.pow_le_pow_left hd 6)
      have he : ((100000-(W i+W j):ℕ):ℝ)*1000^7*((t^6-2*1000^6:ℕ):ℝ) ≤
          (V i+V j:ℝ)*t^13 := by exact_mod_cast hc
      rw [Nat.cast_sub hw,Nat.cast_sub ht6] at he
      push_cast at he
      rw [hde]
      exact .inr ⟨by linarith only [ht],by linear_combination he/10^44⟩
  · have he := Nat.cast_lt (α := ℝ) |>.mpr hcap
    push_cast [hsub l r hn] at he
    linear_combination he/10^10
  · intro i
    rw [sub_right_comm (7:ℝ) (l:ℝ) r]
    apply hside i r l B (by omega)
    simpa only [Nat.sub_sub,add_comm r l] using hb i

/-- Assign each depth to the last admissible bin. The last one is unbounded. -/
theorem depth_index {D H : Fin 16 → ℝ} (h0 : D 0 = 0) (h15 : H 15 = 1)
    (hsucc : ∀ i j : Fin 16, i < j → j.val = i.val+1 → D j = H i) :
    ∃ I : ℝ → Fin 16, Monotone I ∧
      ∀ x, 0 ≤ x → D (I x) ≤ x ∧ min 1 x ≤ H (I x) ∧ (I x < 15 → x ≤ H (I x)) := by
  let S := fun x => Finset.univ.filter (fun i => D i ≤ max 0 x)
  have hs (x) : (S x).Nonempty :=
    ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0.le.trans (le_max_left _ _)⟩⟩
  let I := fun x => (S x).max' (hs x)
  have hmem (x) := (Finset.mem_filter.mp ((S x).max'_mem (hs x))).2
  refine ⟨I, ?_,?_⟩
  · intro x y hxy
    exact Finset.le_max' (S y) (I x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hmem x).trans (max_le_max le_rfl hxy)⟩)
  · intro x hx
    have hupper (h : I x < 15) : x ≤ H (I x) := by
      let j : Fin 16 := ⟨(I x).val+1, by omega⟩
      have hj : I x < j := Nat.lt_succ_self _
      rw [← hsucc (I x) j hj rfl]
      by_contra! he
      exact hj.not_ge (Finset.le_max' (S x) j (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,he.le.trans (le_max_right _ _)⟩))
    refine ⟨by simpa only [max_eq_right hx] using hmem x,?_,hupper⟩
    by_cases h : I x < 15
    · exact (min_le_right _ _).trans (hupper h)
    rw [show I x = 15 by omega, h15]
    exact min_le_left _ _

/-- A monotone velocity profile with budgets for same-side and
opposite-side work. Each pair is paid for by its two endpoints. -/
theorem depth_weights {l r : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hn : l+r ≤ 7)
    (hl : 1000 ≤ 600*l + 47*(l+r) + 63*(7-l-r))
    (hr : 1000 ≤ 600*r + 47*(l+r) + 63*(7-l-r)) :
    ∃ W U V : ℝ → ℝ, ∃ A B : ℝ,
      l*A + r*B + 41/1000*(7-l-r) < 1 ∧
      (∀ x, 0 ≤ x → 0 ≤ W x ∧ W x ≤ 1/2) ∧
      (∀ x u v f g : ℝ, 0 ≤ x → 1 ≤ u → 1 ≤ v → x ≤ u → 2*(1+x) ≤ v^2 →
        f = (q*u^6-2)*(-x) / ((2-q)*u^14) → g = (q*v^6-2)*(1+x) / ((2-q)*v^14) →
        W x*f + (1-W x)*g + (l-1:ℝ)*U x + r*V x + (7-l-r)*(1/2-W x)/10 ≤ A ∧
        W x*f + (1-W x)*g + (r-1:ℝ)*U x + l*V x + (7-l-r)*(1/2-W x)/10 ≤ B) ∧
      (∀ x y t : ℝ, 0 ≤ x → x ≤ y → 1 ≤ t → y-x ≤ t →
        (W x-W y)*((q*t^6-2)*(y-x) / ((2-q)*t^14)) ≤ U x+U y) ∧
      (∀ x y t : ℝ, 0 ≤ x → 0 ≤ y → 1 ≤ t → 1+x+y ≤ t →
        (1-(W x+W y))*((q*t^6-2)*(1+x+y) / ((2-q)*t^14)) ≤ V x+V y) := by
  obtain ⟨D,H,G,W,U,V,A,B,h0,h15,hone,htwo,hopp,hcap,ha,hb⟩ := depth_table_real hn hl hr
  obtain ⟨I,hi,hbin⟩ := depth_index h0 h15 (fun i j hij => (htwo i j hij).2.1)
  have hw (i) : W i ≤ 1/2 := (hone i).2.2.1
  refine ⟨W ∘ I,U ∘ I,V ∘ I,A,B,hcap,fun _ _ => ⟨(hone _).2.1,hw _⟩,?_,?_,?_⟩
  · intro x u v f g hx hu hv hxu hcos hf hg
    obtain ⟨hd,hh,_⟩ := hbin x hx
    obtain ⟨hd0,hw0,hw1,_,hG⟩ := hone (I x)
    have hf' : f ≤ H (I x) := by
      rw [hf]
      apply (normalize_negative hq hq1 hu (neg_nonpos.mpr hx) (by simpa using hxu)).trans
      simpa using hh
    have hg' : g ≤ G (I x) := hg.le.trans
      (remote_bound hq1 hv hd0 (add_le_add_right hd _) hcos hG)
    have he := add_le_add (mul_le_mul_of_nonneg_left hf' hw0)
      (mul_le_mul_of_nonneg_left hg' (show 0 ≤ 1-W (I x) by linarith only [hw1]))
    simp only [Function.comp_apply]
    exact ⟨(add_le_add_left (add_le_add_left (add_le_add_left he _) _) _).trans (ha _),
      (add_le_add_left (add_le_add_left (add_le_add_left he _) _) _).trans (hb _)⟩
  · intro x y t hx hy ht hgap
    simp only [Function.comp_apply]
    rcases (hi hy).eq_or_lt with hij | hij
    · rw [hij,sub_self,zero_mul]
      exact add_nonneg (hone _).2.2.2.1 (hone _).2.2.2.1
    obtain ⟨hw',_,hc⟩ := htwo _ _ hij
    rcases hc with hc | ⟨hj,hc⟩
    · apply (mul_le_mul_of_nonneg_left (across_bound hq1 ht (sub_nonneg.mpr hy) hgap)
        (sub_nonneg.mpr hw')).trans
      linarith only [hc]
    · have hxy := sub_le_sub ((hbin y (hx.trans hy)).2.2 hj) (hbin x hx).1
      have hs := (slope_bound hq1 ht (sub_nonneg.mpr hy)).trans
        (mul_le_mul_of_nonneg_left hxy (by norm_num))
      apply (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hw')).trans
      linear_combination hc
  · intro x y t hx hy ht hgap
    have hdx := (hone (I x)).1
    have hdy := (hone (I y)).1
    apply opposite_bound hq1 ht _ _ hgap _ (hopp (I x) (I y))
    · positivity
    · linarith only [(hbin x hx).1,(hbin y hy).1]
    · linarith only [hw (I x),hw (I y)]

theorem region_sum {ι : Type*} (s : Finset ι) (L R : ι → Prop)
    [DecidablePred L] [DecidablePred R] (hdis : ∀ a, L a → ¬ R a) (u v w : ℝ) :
    (∑ a ∈ s, if L a then u else if R a then v else w) =
      (s.filter L).card*u + (s.filter R).card*v +
        (s.card - (s.filter L).card - (s.filter R).card:ℝ)*w := by
  have h (a) : (if L a then u else if R a then v else w) =
      (if L a then u-w else 0) + (if R a then v-w else 0) + w := by
    by_cases ha : L a
    · simp [ha,hdis a ha]
    · split_ifs <;> first | contradiction | ring
  simp_rw [h]
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  ring

/-- Each endpoint needs substantial outward repulsion. If there is only
one site beyond it, that site itself has at most six other partners. -/
theorem endpoint_pressure {ι : Type*} (s : Finset ι) (L R : ι → Prop)
    [DecidablePred L] [DecidablePred R] (hdis : ∀ a, L a → ¬ R a)
    (hn : s.card ≤ 7) (hc : (s.filter L).card + (s.filter R).card ≤ s.card)
    (F : ι → ι → ℝ) (f g : ι → ℝ)
    (hrow : ∀ a ∈ s, ∑ b ∈ s, F a b = f a - g a)
    (hdiag : ∀ a, F a a = 0) (hforce : ∑ a ∈ s, f a = 1)
    (hl : ∀ a ∈ s, L a → g a ≤ 47/1000)
    (hr : ∀ a ∈ s, R a → f a ≤ 47/1000)
    (hs : ∀ a ∈ s, ¬ L a → f a ≤ 63/1000)
    (hp : ∀ a ∈ s, L a → ∀ b ∈ s, ¬ L b → F a b ≤ 1/10) :
    let l := (s.filter L).card
    let r := (s.filter R).card
    1000 ≤ 600*l + 47*(l+r) + 63*(7-l-r) := by
  classical
  intro l r
  by_cases hsmall : l ≤ 1
  · have h (a) (ha : a ∈ s) :
        f a ≤ if L a then 647/1000 else if R a then 47/1000 else 63/1000 := by
      split_ifs with hL hR
      · have hbound (b) (hb : b ∈ s.erase a) : F a b ≤ 1/10 := by
          obtain ⟨hne,hb'⟩ := Finset.mem_erase.mp hb
          apply hp a ha hL b hb'
          exact fun hbL => hne (Finset.card_le_one_iff.mp hsmall
            (Finset.mem_filter.mpr ⟨hb',hbL⟩) (Finset.mem_filter.mpr ⟨ha,hL⟩))
        have hsum := Finset.sum_le_sum hbound
        rw [Finset.sum_erase_eq_sub ha,hdiag,sub_zero,hrow a ha,Finset.sum_const,nsmul_eq_mul] at hsum
        have ht : (↑(s.erase a).card : ℝ) ≤ 6 := by
          exact_mod_cast (show (s.erase a).card ≤ 6 by rw [Finset.card_erase_of_mem ha]; omega)
        linarith only [hsum,ht,hl a ha hL]
      · exact hr a ha hR
      · exact hs a ha hL
    have he := Finset.sum_le_sum h
    rw [hforce,region_sum s L R hdis] at he
    have hn' : (s.card:ℝ) ≤ 7 := by exact_mod_cast hn
    unfold l r
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    linarith only [he,hn']
  · omega

/-- Charge each site's share of the work to its row. The diagonal is
removed before summing the budgets for left, right and slab sites. -/
theorem payment_exclusion {ι : Type*} (s : Finset ι) (L R : ι → Prop)
    [DecidablePred L] [DecidablePred R] (hdis : ∀ a, L a → ¬ R a) (hn : s.card ≤ 7)
    (F : ι → ι → ℝ) (f g w p q c : ι → ℝ) (A B : ℝ)
    (hanti : ∀ a b, F a b = -F b a)
    (hrow : ∀ a ∈ s, ∑ b ∈ s, F a b = f a - g a) (hg : ∑ a ∈ s, g a = 1)
    (hc : ∀ a ∈ s, 0 ≤ c a) :
    let l : ℝ := (s.filter L).card
    let r : ℝ := (s.filter R).card
    let P := fun a b => if L b then p a else if R b then q a else c a
    l*A + r*B + 41/1000*(7-l-r) < 1 →
    (∀ a ∈ s, w a*f a + (1-w a)*g a + (l*p a+r*q a+(7-l-r)*c a-P a a) ≤
      if L a then A else if R a then B else 41/1000) →
    (∀ a ∈ s, ∀ b ∈ s, a ≠ b → (w b-w a)*F a b ≤ P a b + P b a) → False := by
  classical
  intro l r P hcap hcost hpair
  let Q := fun a b => if a = b then 0 else P a b
  have hn' : (s.card:ℝ) ≤ 7 := by exact_mod_cast hn
  have hq (a) (ha : a ∈ s) : ∑ b ∈ s, Q a b ≤ l*p a+r*q a+(7-l-r)*c a-P a a := by
    have he : ∑ b ∈ s, Q a b = ∑ b ∈ s.erase a, P a b := by
      rw [← Finset.add_sum_erase _ _ ha]
      simp only [Q,if_pos rfl,zero_add]
      refine Finset.sum_congr rfl fun b hb => if_neg (Finset.mem_erase.mp hb).1.symm
    rw [he,Finset.sum_erase_eq_sub ha]
    unfold P
    rw [region_sum s L R hdis]
    change l*p a+r*q a+((s.card:ℝ)-l-r)*c a-P a a ≤ _
    linear_combination mul_le_mul_of_nonneg_right hn' (hc a ha)
  have hqsum : (∑ a ∈ s, (w a*f a + (1-w a)*g a)) + (∑ a ∈ s, ∑ b ∈ s, Q a b) < 1 := by
    rw [← Finset.sum_add_distrib]
    apply lt_of_le_of_lt (Finset.sum_le_sum fun a ha =>
      (add_le_add_right (hq a ha) _).trans (hcost a ha))
    rw [region_sum s L R hdis]
    change l*A+r*B+((s.card:ℝ)-l-r)*(41/1000) < 1
    linarith only [hcap,hn']
  have hp (a) (ha : a ∈ s) (b) (hb : b ∈ s) :
      (w b-w a)*F a b ≤ Q a b + Q b a := by
    by_cases hab : a = b
    · simp [hab,Q]
    simpa only [Q,if_neg hab,if_neg (Ne.symm hab)] using hpair a ha b hb hab
  have hp' := Finset.sum_le_sum fun a ha => Finset.sum_le_sum (hp a ha)
  simp only [Finset.sum_add_distrib] at hp'
  have he := Finset.sum_comm (s := s) (t := s) (f := fun a b => Q b a)
  rw [he] at hp'
  linarith only [hp',hqsum,internal_work s F w f g hanti hrow hg]

/-- Pressure constraints for the two half-spaces beyond the endpoints. -/
theorem count_bounds {ι : Type*} (s : Finset ι) (hn : s.card ≤ 7)
    (F T : ι → ι → ℝ) (f g z u v : ι → ℝ) (q : ℝ) (hq1 : q ≤ 1)
    (hanti : ∀ a b, F a b = -F b a)
    (hrow : ∀ a ∈ s, ∑ b ∈ s, F a b = f a - g a)
    (hf : ∑ a ∈ s, f a = 1) (hg : ∑ a ∈ s, g a = 1)
    (hu : ∀ a ∈ s, 1 ≤ u a) (hv : ∀ a ∈ s, 1 ≤ v a)
    (hcu : ∀ a ∈ s, 2*z a ≤ u a^2) (hcv : ∀ a ∈ s, 2*(1-z a) ≤ v a^2)
    (hfi : ∀ a ∈ s, f a = (q*u a^6-2)*z a / ((2-q)*u a^14))
    (hgj : ∀ a ∈ s, g a = (q*v a^6-2)*(1-z a) / ((2-q)*v a^14))
    (ht : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 1 ≤ T a b)
    (hgap : ∀ a ∈ s, ∀ b ∈ s, z b-z a ≤ T a b)
    (hF : ∀ a ∈ s, ∀ b ∈ s, F a b = (q*T a b^6-2)*(z b-z a)/((2-q)*T a b^14)) :
    let l := (s.filter (fun a => z a ≤ 0)).card
    let r := (s.filter (fun a => 1 ≤ z a)).card
    l+r ≤ 7 ∧ 1000 ≤ 600*l + 47*(l+r) + 63*(7-l-r) ∧
    1000 ≤ 600*r + 47*(l+r) + 63*(7-l-r) := by
  classical
  intro l r
  let L := fun a => z a ≤ 0
  let R := fun a => 1 ≤ z a
  have hdis (a) : L a → ¬ R a := by unfold L R; intro hl hr; linarith only [hl,hr]
  have hc : l+r ≤ s.card := by
    have h : Disjoint (s.filter L) (s.filter R) := Finset.disjoint_left.mpr fun {a} ha hb =>
      hdis a (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    rw [show l+r = _ from (Finset.card_union_of_disjoint h).symm]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hp (a) (ha : a ∈ s) (b) (hb : b ∈ s) (hz : z a < z b) : F a b ≤ 1/10 :=
    (hF a ha b hb).le.trans (across_bound hq1
      (ht a ha b hb (fun he => hz.ne (congrArg z he))) (sub_nonneg.mpr hz.le) (hgap a ha b hb))
  have hL (a) (ha : a ∈ s) (hz : L a) : g a ≤ 47/1000 := by
    unfold L at hz
    exact (hgj a ha).le.trans
      (remote_bound hq1 (hv a ha) le_rfl (by linarith only [hz]) (hcv a ha) (by norm_num))
  have hR (a) (ha : a ∈ s) (hz : R a) : f a ≤ 47/1000 := by
    unfold R at hz
    exact (hfi a ha).le.trans
      (remote_bound hq1 (hu a ha) le_rfl (by linarith only [hz]) (hcu a ha) (by norm_num))
  have hdiag (a) : F a a = 0 := by linarith only [hanti a a]
  refine ⟨hc.trans hn,?_,?_⟩
  · refine endpoint_pressure s L R hdis hn hc F f g hrow hdiag hf hL hR ?_ ?_
    · intro a ha hz
      exact ((hfi a ha).le.trans (near_endpoint hq1 (hu a ha) (not_le.mp hz).le (hcu a ha))).trans
        (by norm_num)
    · exact fun a ha hla b hb hlb => hp a ha b hb (lt_of_le_of_lt hla (not_le.mp hlb))
  · have h : 1000 ≤ 600*r + 47*(r+l) + 63*(7-r-l) := by
      refine endpoint_pressure s R L (fun a => fun hr hl => hdis a hl hr) hn
        (show r+l ≤ s.card by omega) (fun a b => -F a b) g f ?_
        (fun a => neg_eq_zero.mpr (hdiag a)) hg hR hL ?_ ?_
      · intro a ha
        rw [Finset.sum_neg_distrib,hrow a ha,neg_sub]
      · intro a ha hz
        exact ((hgj a ha).le.trans (near_endpoint hq1 (hv a ha)
          (sub_nonneg.mpr (not_le.mp hz).le) (hcv a ha))).trans (by norm_num)
      · intro a ha hra b hb hrb
        rw [← hanti b a]
        exact hp b hb a ha (lt_of_lt_of_le (not_le.mp hrb) hra)
    simpa only [Nat.sub_sub,add_comm r l] using h

/-- Seven auxiliary sites cannot balance a compressed shortest bond.
All the estimates in this step hold in every Euclidean dimension. -/
theorem seven_external {ι : Type*} (s : Finset ι) (hn : s.card ≤ 7)
    (F T : ι → ι → ℝ) (f g z u v : ι → ℝ) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hanti : ∀ a b, F a b = -F b a)
    (hrow : ∀ a ∈ s, ∑ b ∈ s, F a b = f a - g a)
    (hf : ∑ a ∈ s, f a = 1) (hg : ∑ a ∈ s, g a = 1)
    (hu : ∀ a ∈ s, 1 ≤ u a) (hv : ∀ a ∈ s, 1 ≤ v a)
    (hzu : ∀ a ∈ s, -z a ≤ u a) (hzv : ∀ a ∈ s, -(1-z a) ≤ v a)
    (hcu : ∀ a ∈ s, 2*z a ≤ u a^2) (hcv : ∀ a ∈ s, 2*(1-z a) ≤ v a^2)
    (hfi : ∀ a ∈ s, f a = (q*u a^6-2)*z a / ((2-q)*u a^14))
    (hgj : ∀ a ∈ s, g a = (q*v a^6-2)*(1-z a) / ((2-q)*v a^14))
    (ht : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 1 ≤ T a b)
    (hgap : ∀ a ∈ s, ∀ b ∈ s, z b-z a ≤ T a b)
    (hF : ∀ a ∈ s, ∀ b ∈ s, F a b = (q*T a b^6-2)*(z b-z a)/((2-q)*T a b^14)) :
    False := by
  let L := fun a => z a ≤ 0
  let R := fun a => 1 ≤ z a
  let l : ℝ := (s.filter L).card
  let r : ℝ := (s.filter R).card
  have hdis (a) : L a → ¬ R a := by
    unfold L R
    intro hl hr
    linarith only [hl,hr]
  obtain ⟨hcount,hl,hr⟩ := count_bounds s hn F T f g z u v q hq1 hanti hrow hf hg
    hu hv hcu hcv hfi hgj ht hgap hF
  obtain ⟨W,U,V,A,B,hcap,hw,hcost,hsame,hopp⟩ := depth_weights hq hq1 hcount hl hr
  let w := fun a => if L a then W (-z a) else if R a then 1-W (z a-1) else 1/2
  let P := fun a => if L a then U (-z a) else if R a then V (z a-1) else 0
  let Q := fun a => if L a then V (-z a) else if R a then U (z a-1) else 0
  let C := fun a => if L a then (1/2-W (-z a))/10 else if R a then (1/2-W (z a-1))/10 else 0
  let S := fun a b => if L b then P a else if R b then Q a else C a
  refine payment_exclusion s L R hdis hn F f g w P Q C A B hanti hrow hg ?_ hcap ?_ ?_
  · intro a _
    unfold C
    split_ifs with hla hra
    · exact div_nonneg (sub_nonneg.mpr (hw _ (neg_nonneg.mpr hla)).2) (by norm_num)
    · exact div_nonneg (sub_nonneg.mpr (hw _ (sub_nonneg.mpr hra)).2) (by norm_num)
    · exact le_rfl
  · intro a ha
    change w a*f a + (1-w a)*g a + (l*P a+r*Q a+(7-l-r)*C a-S a a) ≤ _
    by_cases hla : L a
    · simp only [w,S,P,Q,C,if_pos hla]
      have he := (hcost (-z a) (u a) (v a) (f a) (g a) (neg_nonneg.mpr hla) (hu a ha) (hv a ha)
        (hzu a ha) (by simpa only [sub_eq_add_neg] using hcv a ha)
        (by simpa only [neg_neg] using hfi a ha)
        (by simpa only [sub_eq_add_neg] using hgj a ha)).1
      unfold l r L R
      linear_combination he
    by_cases hra : R a
    · simp only [w,S,P,Q,C,if_neg hla,if_pos hra]
      have h1 : -(z a-1) = 1-z a := neg_sub _ _
      have h2 : 1+(z a-1) = z a := add_sub_cancel _ _
      have he := (hcost (z a-1) (v a) (u a) (g a) (f a) (sub_nonneg.mpr hra) (hv a ha) (hu a ha)
        (by simpa only [neg_sub] using hzv a ha) (by rw [h2]; exact hcu a ha)
        (by rw [h1]; exact hgj a ha) (by rw [h2]; exact hfi a ha)).2
      unfold l r L R
      linear_combination he
    simp only [w,S,P,Q,C,if_neg hla,if_neg hra]
    have h1 := (hfi a ha).le.trans (slope_bound hq1 (hu a ha) (not_le.mp hla).le)
    have h2 := (hgj a ha).le.trans
      (slope_bound hq1 (hv a ha) (sub_nonneg.mpr (not_le.mp hra).le))
    linarith only [h1,h2]
  · have ho (a) (ha : a ∈ s) (b) (hb : b ∈ s) (hab : a ≠ b) (hz : z a ≤ z b) :
        (w b-w a)*F a b ≤ S a b+S b a := by
      have ht' := ht a ha b hb hab
      have hgap' := hgap a ha b hb
      have hmax := (hF a ha b hb).le.trans (across_bound hq1 ht' (sub_nonneg.mpr hz) hgap')
      by_cases hlb : L b
      · have hla : L a := hz.trans hlb
        simp only [w,S,P,if_pos hla,if_pos hlb]
        have h := hsame (-z b) (-z a) (T a b) (neg_nonneg.mpr hlb)
          (neg_le_neg hz) ht' (by rwa [neg_sub_neg])
        rw [neg_sub_neg,← hF a ha b hb] at h
        exact h.trans_eq (add_comm _ _)
      by_cases hra : R a
      · have hrb : R b := LE.le.trans hra hz
        have hla : ¬ L a := fun h => hdis a h hra
        simp only [w,S,Q,if_neg hla,if_neg hlb,if_pos hra,if_pos hrb]
        have h := hsame (z a-1) (z b-1) (T a b) (sub_nonneg.mpr hra)
          (sub_le_sub hz le_rfl) ht' (by rwa [sub_sub_sub_cancel_right])
        rw [sub_sub_sub_cancel_right,← hF a ha b hb] at h
        linear_combination h
      by_cases hla : L a
      · by_cases hrb : R b
        · simp only [w,S,P,Q,if_pos hla,if_neg hlb,if_pos hrb]
          have he : 1 + -z a + (z b-1) = z b-z a := by ring
          have h := hopp (-z a) (z b-1) (T a b) (neg_nonneg.mpr hla) (sub_nonneg.mpr hrb)
            ht' (by rwa [he])
          rw [he,← hF a ha b hb] at h
          linear_combination h
        · simp only [w,S,P,C,if_pos hla,if_neg hlb,if_neg hrb]
          linear_combination mul_le_mul_of_nonneg_left hmax
            (sub_nonneg.mpr (hw _ (neg_nonneg.mpr hla)).2)
      by_cases hrb : R b
      · simp only [w,S,Q,C,if_neg hla,if_neg hra,if_neg hlb,if_pos hrb]
        linear_combination mul_le_mul_of_nonneg_left hmax
          (sub_nonneg.mpr (hw _ (sub_nonneg.mpr hrb)).2)
      simp [w,S,C,hla,hlb,hra,hrb]
    intro a ha b hb hab
    change (w b-w a)*F a b ≤ S a b+S b a
    rcases le_total (z a) (z b) with hz | hz
    · exact ho a ha b hb hab hz
    rw [hanti a b]
    linear_combination ho b hb a ha hab.symm hz

/-- A velocity supported on one site gives its axial force balance. -/
theorem site_force {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (v : EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    (∑ j, (dist (x i) (x j)^6-2)*⟪x j-x i, v⟫ / dist (x i) (x j)^14) = 0 := by
  let u := fun a : Fin N => if a = i then -v else 0
  let F := fun a b => if a = i then
        (dist (x a) (x b)^6-2)*⟪x b-x a, v⟫ / dist (x a) (x b)^14 else 0
  have hd : ∀ a, F a a = 0 := by simp [F]
  have hs : (∑ a, ∑ b, F a b) = 0 := by
    rw [← pair_sum F hd, ← directional_force x u hx]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => ?_
    have hab : a ≠ b := (Finset.mem_Ioi.mp hb).ne
    by_cases ha : a = i
    · have hbi : b ≠ i := ha ▸ hab.symm
      simp only [F, u, if_pos ha, if_neg hbi, add_zero, sub_zero, inner_neg_right]
      rw [← inner_neg_left, neg_sub]
    by_cases hbi : b = i
    · simp only [F, u, if_pos hbi, if_neg ha, zero_add, zero_sub, neg_neg, dist_comm (x b) (x a)]
    · simp [F, u, ha, hbi]
  simpa only [F, ← Finset.ite_sum_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] using hs

/-- Split the force on the chosen endpoints from the force on other sites. -/
theorem split_balance {N : ℕ} (i j : Fin N) (hij : i ≠ j)
    (F : Fin N → Fin N → ℝ) (hanti : ∀ a b, F a b = -F b a)
    (hrow : ∀ a, ∑ b, F a b = 0) (hij' : F i j = -1) :
    let s := (Finset.univ.erase i).erase j
    (∀ a ∈ s, ∑ b ∈ s, F a b = F i a - F a j) ∧ (∑ a ∈ s, F i a) = 1 ∧
      (∑ a ∈ s, F a j) = 1 := by
  intro s
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  have h (a) : (∑ b ∈ s, F a b) = F i a - F a j := by
    unfold s
    rw [Finset.sum_erase_eq_sub hj, Finset.sum_erase_eq_sub (Finset.mem_univ i), hrow a,
      hanti a i, zero_sub, neg_neg]
  refine ⟨fun a _ => h a, ?_, ?_⟩
  · rw [h i]
    linarith only [hanti i i, hij']
  · have he : (∑ a ∈ s, F a j) = -∑ a ∈ s, F j a := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => hanti a j
    rw [he, h j]
    linarith only [hanti j j, hij']

/-- All distances and projections are now measured in units of the chosen pair. -/
theorem normalized_axis {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (i j : Fin N) (hij : x i ≠ x j) :
    let d := dist (x i) (x j)
    let T := fun a b => dist (x a) (x b) / d
    let z := fun a => (T i a ^ 2 - T a j ^ 2 + 1) / 2
    z i = 0 ∧ z j = 1 ∧
    (∀ a b, ⟪x b - x a, x j - x i⟫ = d^2 * (z b - z a)) ∧
    ∀ a b, z b - z a ≤ T a b := by
  intro d T z
  have hd : 0 < d := dist_pos.mpr hij
  have ht : T i j = 1 := div_self hd.ne'
  have hzero (a) : T a a = 0 := by simp [T]
  have hp (a b) : ⟪x b - x a, x j - x i⟫ = d^2 * (z b - z a) := by
    rw [projection_eq _ _ _ _ hij]
    unfold z T d
    rw [dist_comm (x b) (x j), dist_comm (x a) (x j)]
    have hd' : 0 < dist (x i) (x j) := hd
    field_simp
    ring
  refine ⟨by norm_num [z, hzero, ht], by norm_num [z, hzero, ht], hp, ?_⟩
  intro a b
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  rw [← hp]
  have h := real_inner_le_norm (x b - x a) (x j - x i)
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm (x b), dist_comm (x j)] at h
  apply h.trans
  change dist (x a) (x b)*d ≤ d^2*(dist (x a) (x b)/d)
  field_simp
  exact le_rfl

theorem normalized_force {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i j : Fin N) (z : Fin N → ℝ) (d : ℝ) (hd : 0 < d) (h1 : d ≤ 1)
    (hp : ∀ a b, ⟪x b - x a, x j - x i⟫ = d^2 * (z b - z a)) :
    let T := fun a b => dist (x a) (x b) / d
    let q := d^6
    let F := fun a b => (q*T a b^6-2)*(z b-z a) / ((2-q)*T a b^14)
    ∀ a, ∑ b, F a b = 0 := by
  intro T q F a
  have hq : 0 < 2-q := by
    have : q ≤ 1 := pow_le_one₀ hd.le h1
    linarith
  have h0 := site_force x hx (x j - x i) a
  have hzero := congrArg (fun t : ℝ => d^12/(2-q)*t) h0
  simp only [mul_zero, Finset.mul_sum] at hzero
  apply Eq.trans _ hzero
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hp a b]
  by_cases ha : a = b
  · subst b
    simp [F]
  have hr : 0 < dist (x a) (x b) := dist_pos.mpr (hx.1.ne ha)
  unfold F T
  have ht : q*(dist (x a) (x b)/d)^6 = dist (x a) (x b)^6 := by
    unfold q
    field_simp
  rw [ht]
  field_simp

/-- At most seven sites can lie off the closest pair when N ≤ 9.
The seven-site obstruction then rules out d ≤ 1. -/
theorem shortest_nine {N : ℕ} (hn : N ≤ 9) (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (hx : IsOptimal x) (i j : Fin N) (hij : i ≠ j)
    (hmin : ∀ a b, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b)) :
    1 < dist (x i) (x j) := by
  by_contra! h1
  let d := dist (x i) (x j)
  let T := fun a b => dist (x a) (x b) / d
  let z := fun a => (T i a ^ 2 - T a j ^ 2 + 1) / 2
  let q := d^6
  let F := fun a b => (q*T a b^6-2)*(z b-z a) / ((2-q)*T a b^14)
  let s := (Finset.univ.erase i).erase j
  have hd : 0 < d := dist_pos.mpr (hx.1.ne hij)
  have hq : q ≤ 1 := pow_le_one₀ hd.le h1
  have hax : z i = 0 ∧ z j = 1 ∧
      (∀ a b, ⟪x b - x a, x j - x i⟫ = d^2*(z b-z a)) ∧
      ∀ a b, z b-z a ≤ T a b :=
    normalized_axis x i j (hx.1.ne hij)
  obtain ⟨hi, hj, hp, hgap⟩ := hax
  have ht (a b) (hab : a ≠ b) : 1 ≤ T a b := (one_le_div hd).mpr (hmin a b hab)
  have hanti (a b) : F a b = -F b a := by
    unfold F
    have hs : T b a = T a b := by unfold T; rw [dist_comm]
    rw [hs, ← neg_div, ← mul_neg, neg_sub]
  have hsum : ∀ a, ∑ b, F a b = 0 := normalized_force x hx i j z d hd h1 hp
  have hij' : F i j = -1 := by
    have ht1 : T i j = 1 := div_self hd.ne'
    have hpos : 0 < 2-q := by linarith
    unfold F
    rw [hi, hj, ht1]
    field_simp
    ring
  have hbal := split_balance i j hij F hanti hsum hij'
  have huv (a) (ha : a ∈ s) : 1 ≤ T i a ∧ 1 ≤ T a j :=
    ⟨ht _ _ (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1.symm,
     ht _ _ (Finset.mem_erase.mp ha).1⟩
  have hs : s.card ≤ 7 := by
    have hj' : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
    unfold s
    rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  refine seven_external s hs F T (F i) (fun a => F a j) z (T i) (fun a => T a j)
    q (pow_nonneg hd.le _) hq hanti hbal.1 hbal.2.1 hbal.2.2
    (fun a ha => (huv a ha).1) (fun a ha => (huv a ha).2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun a _ b _ => hgap a b) (fun _ _ _ _ => rfl)
  · intro a _
    have h := hgap a i
    rw [hi, zero_sub, show T a i = T i a by unfold T; rw [dist_comm]] at h
    exact h
  · intro a _
    have h := hgap j a
    rw [hj, show T j a = T a j by unfold T; rw [dist_comm]] at h
    rwa [neg_sub]
  · intro a ha
    have h : 1 ≤ T a j ^ 2 := one_le_pow₀ (huv a ha).2
    unfold z
    linarith only [h]
  · intro a ha
    have h : 1 ≤ T i a ^ 2 := one_le_pow₀ (huv a ha).1
    unfold z
    linarith only [h]
  · intro a _
    unfold F
    rw [hi, sub_zero]
  · intro a _
    unfold F
    rw [hj]
  · exact fun a _ b _ => ht a b

/-- If there is no projected gap wider than L, the two ends are at
most N-1 such gaps apart. Strict upper sets allow ties in the ordering. -/
theorem projected_span {N : ℕ} (z : Fin N → ℝ) (i : Fin N) (hi : z i = 0)
    {D L : ℝ} (hd : 0 < D) (hl : 0 < L)
    (step : ∀ a, z a < 1 → ∃ b, z a < z b ∧ D * (z b - z a) ≤ L) :
    D ≤ (N-1:ℝ) * L := by
  let G := fun a => Finset.univ.filter (fun b => z a < z b)
  have reach (a) : D * (1-z a) ≤ (G a).card * L := by
    generalize hk : (G a).card = k
    induction k using Nat.strong_induction_on generalizing a with
    | h k ih =>
      rcases le_or_gt 1 (z a) with ha | ha
      · exact (mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr ha)).trans (by positivity)
      obtain ⟨b,hab,hgap⟩ := step a ha
      have hsub : G b ⊆ G a := by
        intro c hc
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, hab.trans (Finset.mem_filter.mp hc).2⟩
      have hcard : (G b).card < k := by
        rw [← hk]
        apply Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ?_)
        exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩, by simp [G]⟩
      have hr := ih _ hcard b rfl
      have hc : ((G b).card:ℝ) + 1 ≤ k := by exact_mod_cast hcard
      linear_combination hgap + hr + mul_le_mul_of_nonneg_right hc hl.le
  have hcard : (G i).card < N := by
    conv_rhs => rw [← Fintype.card_fin N, ← Finset.card_univ]
    apply Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr ?_)
    exact ⟨i, Finset.mem_univ _, by simp [G]⟩
  have hc : ((G i).card:ℝ) + 1 ≤ N := by exact_mod_cast hcard
  have h := reach i
  rw [hi, sub_zero, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr hc) hl.le)

/-- An empty projected interval of width greater than the optimal
bond would make every interaction across its cut strictly attractive. -/
theorem no_gap {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i j : Fin N) (z : Fin N → ℝ) {D L : ℝ} (hd : 0 < D) (hl : 0 < L) (hl6 : L^6 = 2)
    (hj : z j = 1) (hp : ∀ a b, ⟪x b - x a, x j - x i⟫ = D^2 * (z b - z a))
    (hgap : ∀ a b, z b - z a ≤ dist (x a) (x b) / D) (a) (ha : z a < 1) :
    ∃ b, z a < z b ∧ D * (z b - z a) ≤ L := by
  by_contra! h
  let Z := fun b => z b - z a
  let F := fun b c => if Z b ≤ 0 ∧ 0 < Z c then
      (dist (x b) (x c)^6-2) * (Z c - Z b) / dist (x b) (x c)^14 else 0
  have hs : (∑ b, ∑ c, F b c) = 0 := by
    refine cut_force x hx (x j-x i) Z (D^2) (sq_pos_of_pos hd) ?_
    intro b c
    rw [hp]
    simp only [Z, sub_sub_sub_cancel_right]
  have hp' (b c) (hb : Z b ≤ 0) (hc : 0 < Z c) : 0 < F b c := by
    have hd' : L < dist (x b) (x c) := by
      have h1 := h c (sub_pos.mp hc)
      have h2 := (le_div_iff₀' hd).mp (hgap b c)
      exact (h1.trans_le (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (sub_nonpos.mp hb) _) hd.le)).trans_le h2
    have h6 := pow_lt_pow_left₀ hd' hl.le (by decide : (6:ℕ) ≠ 0)
    rw [hl6] at h6
    unfold F
    rw [if_pos ⟨hb, hc⟩]
    exact div_pos (mul_pos (sub_pos.mpr h6) (sub_pos.mpr (hb.trans_lt hc))) (pow_pos (hl.trans hd') _)
  have hn (b c) : 0 ≤ F b c := by
    by_cases hb : Z b ≤ 0 ∧ 0 < Z c
    · exact (hp' b c hb.1 hb.2).le
    · simp only [F, if_neg hb, le_refl]
  apply hs.not_gt
  refine Finset.sum_pos' (fun b _ => Finset.sum_nonneg fun c _ => hn b c)
    ⟨a, Finset.mem_univ _, Finset.sum_pos' (fun c _ => hn a c) ⟨j, Finset.mem_univ _, ?_⟩⟩
  exact hp' a j (sub_nonpos.mpr le_rfl) (sub_pos.mpr (ha.trans_eq hj.symm))

theorem diameter {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i j : Fin N) : dist (x i) (x j)^6 ≤ 2 * (N-1:ℝ)^6 := by
  by_cases hij : x i = x j
  · rw [hij, dist_self, zero_pow (by decide : (6:ℕ) ≠ 0)]
    positivity
  let D := dist (x i) (x j)
  let L := (2:ℝ) ^ ((↑(6:ℕ) : ℝ)⁻¹)
  have hd : 0 < D := dist_pos.mpr hij
  have hl : 0 < L := Real.rpow_pos_of_pos (by norm_num) _
  have hl6 : L^6 = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by decide)
  let z := fun a => ((dist (x i) (x a) / D)^2 - (dist (x a) (x j) / D)^2 + 1) / 2
  obtain ⟨hi,hj,hp,hgap⟩ := normalized_axis x i j hij
  have hs := projected_span z i hi hd hl (no_gap x hx i j z hd hl hl6 hj hp hgap)
  apply (pow_le_pow_left₀ hd.le hs 6).trans
  rw [mul_pow, hl6, mul_comm]

theorem shape_diameter {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i : Fin N) (d A B : ℝ) (hd : 0 < d) (hb : 0 < B) (h : 2*A = d^6*B) :
    let y := fun a => d⁻¹ • (x a - x i)
    ∀ a b, A*dist (y a) (y b)^6 ≤ B*(N-1:ℝ)^6 := by
  intro y a b
  unfold y
  rw [dist_smul₀, dist_sub_right, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd),
    show A = d^6*B/2 by linarith only [h]]
  field_simp
  linarith only [diameter x hx a b]

/-- For a fixed shape, A and B are the sums of inverse twelfth and
sixth powers. A dilation with sixth power c changes the energy
to A / c² - B / c. -/
theorem scale_sum {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (c : ℝ) (hc : 0 < c) (k : ℕ) :
    (∑ i, ∑ j ∈ Finset.Ioi i, (dist (c • x i) (c • x j) ^ k)⁻¹) =
      (∑ i, ∑ j ∈ Finset.Ioi i, (dist (x i) (x j) ^ k)⁻¹) / c^k := by
  simp only [dist_smul₀, Real.norm_eq_abs, abs_of_pos hc, mul_pow, mul_inv,
    ← Finset.mul_sum, div_eq_inv_mul]

theorem sum_pos {N : ℕ} (hn : 2 ≤ N) (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (hx : Function.Injective x) (k : ℕ) :
    0 < ∑ i, ∑ j ∈ Finset.Ioi i, (dist (x i) (x j) ^ k)⁻¹ := by
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨1, by omega⟩
  have hij : i < j := Nat.zero_lt_one
  refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    ⟨i, Finset.mem_univ _, ?_⟩
  exact Finset.sum_pos' (fun _ _ => by positivity)
    ⟨j, Finset.mem_Ioi.mpr hij, inv_pos.mpr (pow_pos (dist_pos.mpr (hx.ne hij.ne)) _)⟩

/-- The best dilation has sixth power 2A/B. It realizes energy
minus one quarter of the scale invariant score B²/A. -/
theorem realize_score {N : ℕ} (hn : 2 ≤ N) (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (hx : Function.Injective x) :
    let A := ∑ i, ∑ j ∈ Finset.Ioi i, (dist (x i) (x j) ^ 12)⁻¹
    let B := ∑ i, ∑ j ∈ Finset.Ioi i, (dist (x i) (x j) ^ 6)⁻¹
    ∃ y : Fin N → EuclideanSpace ℝ (Fin 3), Function.Injective y ∧ energy y = -(B^2 / A)/4 := by
  intro A B
  have ha : 0 < A := sum_pos hn x hx _
  have hb : 0 < B := sum_pos hn x hx _
  let c := (2*A/B) ^ ((↑(6:ℕ) : ℝ)⁻¹)
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hc6 : c^6 = 2*A/B := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  refine ⟨fun i => c • x i, (smul_right_injective _ hc.ne').comp hx, ?_⟩
  simp only [energy, pairEnergy, Finset.sum_sub_distrib]
  rw [scale_sum _ _ hc, scale_sum _ _ hc]
  change A / c^12 - B / c^6 = _
  rw [show c^12 = (c^6)^2 by rw [← pow_mul], hc6]
  field_simp
  ring

/-- Global optimality bounds the score of every injective trial shape. -/
theorem score_bound {N : ℕ} (hn : 2 ≤ N) (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (hx : IsOptimal x) (y : Fin N → EuclideanSpace ℝ (Fin 3)) (hy : Function.Injective y) :
    let A := ∑ i, ∑ j ∈ Finset.Ioi i, (dist (y i) (y j) ^ 12)⁻¹
    let B := ∑ i, ∑ j ∈ Finset.Ioi i, (dist (y i) (y j) ^ 6)⁻¹
    B^2 / A ≤ -4 * energy x := by
  intro A B
  obtain ⟨z,hz,he⟩ := realize_score hn y hy
  have h := hx.2 z hz
  rw [he] at h
  change energy x ≤ -(B^2 / A)/4 at h
  linarith

/-- Centering one vertex and normalizing the shortest bond removes
translations and dilations. The score is unchanged and its maximization
now involves only distances at least one. -/
theorem scale_optimum {N : ℕ} (hn : 2 ≤ N) (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (hx : IsOptimal x) (i : Fin N) (d : ℝ) (hd : 0 < d) :
    let y := fun a => d⁻¹ • (x a - x i)
    let A := ∑ a, ∑ b ∈ Finset.Ioi a, (dist (y a) (y b) ^ 12)⁻¹
    let B := ∑ a, ∑ b ∈ Finset.Ioi a, (dist (y a) (y b) ^ 6)⁻¹
    0 < A ∧ 0 < B ∧ 2*A = d^6*B ∧ B^2 / A = -4 * energy x := by
  intro y A B
  let U := ∑ a, ∑ b ∈ Finset.Ioi a, (dist (x a) (x b) ^ 12)⁻¹
  let V := ∑ a, ∑ b ∈ Finset.Ioi a, (dist (x a) (x b) ^ 6)⁻¹
  have hu : 0 < U := sum_pos hn x hx.1 _
  have hv : 2*U = V := optimal_virial x hx
  have he : energy x = U - V := by simp only [energy, pairEnergy, Finset.sum_sub_distrib, U, V]
  have ha : A = U*d^12 := by
    unfold A y U
    rw [scale_sum (fun a => x a - x i) _ (inv_pos.mpr hd)]
    simp only [dist_sub_right, inv_pow, div_inv_eq_mul]
  have hb : B = V*d^6 := by
    unfold B y V
    rw [scale_sum (fun a => x a - x i) _ (inv_pos.mpr hd)]
    simp only [dist_sub_right, inv_pow, div_inv_eq_mul]
  rw [ha, hb, he, ← hv]
  refine ⟨by positivity, by positivity, by ring, ?_⟩
  field_simp
  ring

/-- Vanishing first variation for the scale invariant optimization,
written solely in normalized coordinates. -/
theorem scale_force {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (hx : IsOptimal x) (i : Fin N) (d A B : ℝ) (hd : 0 < d) (h : 2*A = d^6*B) :
    let y := fun a => d⁻¹ • (x a - x i)
    ∀ u : Fin N → EuclideanSpace ℝ (Fin 3), (∑ a, ∑ b ∈ Finset.Ioi a,
      (A * dist (y a) (y b)^6 - B) * ⟪y a - y b, u a - u b⟫ / dist (y a) (y b)^14) = 0 := by
  intro y u
  have hs := congrArg (fun r : ℝ => (B*d^13/2)*r) (directional_force x u hx)
  simp only [mul_zero, Finset.mul_sum] at hs
  apply Eq.trans _ hs
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hab => ?_
  have hr : 0 < dist (x a) (x b) := dist_pos.mpr (hx.1.ne (Finset.mem_Ioi.mp hab).ne)
  unfold y
  rw [dist_smul₀, dist_sub_right, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), ← smul_sub,
    sub_sub_sub_cancel_right, real_inner_smul_left, show A = d^6*B/2 by linarith only [h]]
  field_simp

/-- Integer certificate for the first two periods of a 3 by 3 FCC strip.
C is carried credit, in units of 1/30. The nearest three shells contribute
at least 30, 7, 2 units per pair, respectively. -/
theorem strip_certificate :
    ∃ X Y Z : ℕ → ℤ,
      let D := fun i j => (X i-X j)^2 + (Y i-Y j)^2 + (Z i-Z j)^2
      let W := fun d : ℤ => if d = 2 then 30 else if d = 4 then 7 else if d = 6 then 2 else 0
      (∀ i j, i < j → 2 ≤ D i j) ∧
        ∀ N, 125*N ≤ 490 + ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, W (D i j) := by
  let X := fun n : ℕ => (![1,0,-1,0,0,1,-1,-1,1] : Fin 9 → ℤ) ⟨n%9, by omega⟩
  let Y := fun n : ℕ => (![0,1,0,-1,0,1,1,-1,-1] : Fin 9 → ℤ) ⟨n%9, by omega⟩
  let Z := fun n : ℕ => (2:ℤ)*(n/9:ℕ) + if n%9 < 4 then 0 else 1
  let D := fun i j => (X i-X j)^2 + (Y i-Y j)^2 + (Z i-Z j)^2
  let W := fun d : ℤ => if d = 2 then 30 else if d = 4 then 7 else if d = 6 then 2 else 0
  let C := fun n : ℕ =>
    (if n < 9 then ![490,365,270,182,124,119,88,64,40]
     else ![23,3,13,30,77,87,65,50,35] : Fin 9 → ℕ) ⟨n%9, by omega⟩
  have hfinite : ∀ i : Fin 18, (∀ j : Fin 18, j < i → 2 ≤ D j.val i.val) ∧
      125 + C (i.val+1) ≤ C i.val + ∑ j ∈ Finset.range i.val, W (D j i.val) := by
    unfold C W D X Y Z
    decide
  have hz (n) : Z (9+n) = 2+Z n := by
    unfold Z
    have h : (9+n)%9 = n%9 := by omega
    rw [h]
    omega
  have hper (i j) : D (9+i) (9+j) = D i j := by
    unfold D X Y
    rw [hz, hz, add_sub_add_left_eq_sub]
    have h (n : ℕ) : (9+n)%9 = n%9 := by omega
    simp only [h]
  have hc (n : ℕ) (hn : 9 ≤ n) : C (9+n) = C n := by
    have h : (9+n)%9 = n%9 := by omega
    simp only [C, if_neg (by omega : ¬ 9+n < 9), if_neg (not_lt.mpr hn), h]
  have hrow (j : ℕ) : (∀ i, i < j → 2 ≤ D i j) ∧
      125+C (j+1) ≤ C j + ∑ i ∈ Finset.range j, W (D i j) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hj : j < 18
      · have h := hfinite ⟨j,hj⟩
        exact ⟨fun i hi => h.1 ⟨i,by omega⟩ hi, h.2⟩
      obtain ⟨k,hk,rfl⟩ : ∃ k, 9 ≤ k ∧ j = 9+k := ⟨j-9, by omega, by omega⟩
      obtain ⟨hsep,hbound⟩ := ih k (by omega)
      constructor
      · intro i hi
        by_cases hi' : i < 9
        · have hi0 : Z i ≤ 1 := by unfold Z; omega
          have hj0 : 4 ≤ Z (9+k) := by unfold Z; omega
          have hsq : (3:ℤ)^2 ≤ (Z (9+k) - Z i)^2 :=
            pow_le_pow_left₀ (by decide) (by omega) _
          unfold D
          linarith only [hsq, sq_nonneg (X i-X (9+k)), sq_nonneg (Y i-Y (9+k))]
        obtain ⟨l,rfl⟩ : ∃ l, i = 9+l := ⟨i-9, by omega⟩
        rw [hper]
        exact hsep l (by omega)
      · rw [add_assoc, hc _ (by omega), hc _ hk, Finset.sum_range_add]
        simp only [hper]
        omega
  refine ⟨X,Y,Z,fun i j hij => (hrow j).1 i hij, ?_⟩
  have hsum (N : ℕ) : 125*N + C N ≤
      490 + ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, W (D i j) := by
    induction N with
    | zero => rw [Finset.range_zero, Finset.sum_empty]; exact le_rfl
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h := (hrow n).2
      omega
  exact fun N => (Nat.le_add_right _ _).trans (hsum N)

theorem shell_value {r : ℝ} {d : ℤ} (h : 2 ≤ d) (hr : r^2 = d) :
    let W : ℤ → ℕ := fun t : ℤ => if t = 2 then 30 else if t = 4 then 7 else if t = 6 then 2 else 0
    (W d : ℝ) ≤ 30*(16*(r^6)⁻¹-64*(r^12)⁻¹) := by
  intro W
  rw [show r^6 = (r^2)^3 by rw [← pow_mul], show r^12 = (r^2)^6 by rw [← pow_mul], hr]
  by_cases h2 : d = 2
  · norm_num [h2, W]
  by_cases h4 : d = 4
  · norm_num [h4, W]
  by_cases h6 : d = 6
  · norm_num [h6, W]
  have hd : 2 ≤ (d:ℝ) := by exact_mod_cast h
  have hp : 0 < (d:ℝ) := by linarith
  have h3 := pow_le_pow_left₀ (by norm_num) hd 3
  simp only [W, if_neg h2, if_neg h4, if_neg h6, Nat.cast_zero]
  apply mul_nonneg (by norm_num)
  field_simp
  linarith

theorem pairs_range (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, f i.val j.val) =
      ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, f i j := by
  have hi (i : Fin N) : Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by
    ext j
    simp
  simp only [hi, Finset.sum_filter, Fin.lt_def]
  rw [Finset.sum_comm]
  rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ Finset.range j, f i j) N]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < j.val then f i j.val else 0) N, ← Finset.sum_filter]
  have he : (Finset.range N).filter (fun i => i < j.val) = Finset.range j.val := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_iff_right_of_imp fun h => h.trans j.isLt
  rw [he]

/-- A concrete lower bound on the optimal score. The square
(B-8A)² makes 16B-64A a lower bound on B²/A, so only three
neighbor shells are needed for the trial shape. -/
theorem strip_bound {N : ℕ} (hn : 2 ≤ N) (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (hx : IsOptimal x) : (25*(N:ℝ)-98)/6 ≤ -4 * energy x := by
  obtain ⟨X,Y,Z,hstrip⟩ := strip_certificate
  let D := fun i j => (X i-X j)^2 + (Y i-Y j)^2 + (Z i-Z j)^2
  let W : ℤ → ℕ := fun d : ℤ => if d = 2 then 30 else if d = 4 then 7 else if d = 6 then 2 else 0
  let y := fun i : Fin N => (WithLp.toLp 2 ![(X i.val:ℝ),(Y i.val:ℝ),(Z i.val:ℝ)] :
    EuclideanSpace ℝ (Fin 3))
  have hd (i j) : dist (y i) (y j)^2 = (D i.val j.val : ℝ) := by
    simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, y, Real.dist_eq, sq_abs, D]
  have hne (i j : Fin N) (hij : i < j) : y i ≠ y j := by
    intro h
    have hzero := hd i j
    rw [h, dist_self] at hzero
    have h2 : (2:ℝ) ≤ (D i.val j.val:ℝ) := by exact_mod_cast hstrip.1 i.val j.val hij
    linarith
  have hy : Function.Injective y := by
    intro i j h
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact (hne i j h1 h).elim
    · exact h1
    · exact (hne j i h1 h.symm).elim
  let A := ∑ i, ∑ j ∈ Finset.Ioi i, (dist (y i) (y j)^12)⁻¹
  let B := ∑ i, ∑ j ∈ Finset.Ioi i, (dist (y i) (y j)^6)⁻¹
  have ha : 0 < A := sum_pos hn y hy _
  have hlow : 125*(N:ℝ) ≤
      490 + ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, (W (D i j):ℝ) := by
    exact_mod_cast hstrip.2 N
  rw [← pairs_range N (fun i j => (W (D i j):ℝ))] at hlow
  have hs : (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (W (D i.val j.val):ℝ)) ≤ 30*(16*B-64*A) := by
    simp only [A, B, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
    exact shell_value (hstrip.1 i.val j.val (show i < j from Finset.mem_Ioi.mp hj)) (hd i j)
  apply le_trans _ (score_bound hn x hx y hy)
  change (25*(N:ℝ)-98)/6 ≤ B^2 / A
  apply le_trans (b := 16*B-64*A) (by linarith only [hlow, hs])
  exact (le_div_iff₀ ha).mpr (by linarith only [sq_nonneg (B-8*A)])

section
open MeasureTheory Metric

section
open Submodule

/-- Align the axis of the two balls with the first coordinate by a
linear isometry. The remaining two coordinates carry plane volume. -/
theorem axis (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ f : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
      MeasurePreserving f ∧ ∀ t w,
        dist (f (t,w)) x ^ 2 = (t-‖x‖)^2 + ‖w‖^2 ∧
        dist (f (t,w)) 0 ^ 2 = t^2 + ‖w‖^2 := by
  let U := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))
  have hr : Module.finrank ℝ U = 3 := by
    unfold U
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod,
      finrank_euclideanSpace_fin, Module.finrank_self]
  let e := ((stdOrthonormalBasis ℝ U).reindex (finCongr hr)).repr
  let p : U := WithLp.toLp 2 (‖x‖, (0 : EuclideanSpace ℝ (Fin 2)))
  have he : ‖e p‖ = ‖x‖ := by
    rw [e.norm_map]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [p]
  let g := e.trans (reflection (ℝ ∙ (e p - x))ᗮ)
  have hg : g p = x := reflection_sub he
  refine ⟨fun z => g (WithLp.toLp 2 z), g.measurePreserving.comp
    (WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin 2))), ?_⟩
  intro t w
  constructor
  · conv_lhs => rw [← hg]
    rw [g.isometry.dist_eq, WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity)]
    simp [p, Real.dist_eq, sq_abs]
  · rw [dist_zero_right, g.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]

end

theorem fubini (s : Set (ℝ × EuclideanSpace ℝ (Fin 2))) (hs : MeasurableSet s)
    (hf : volume s ≠ ⊤) :
    let A := fun t : ℝ => volume.real ((fun w => (t,w)) ⁻¹' s)
    Integrable A ∧ volume.real s = ∫ t, A t := by
  intro A
  let g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := s.indicator 1
  have hi : Integrable g := integrable_indicator_iff hs |>.mpr (integrableOn_const hf)
  have ha : A = fun t => ∫ w, g (t,w) := by
    funext t
    have hm : MeasurableSet ((fun w => (t,w)) ⁻¹' s) := hs.preimage (by fun_prop)
    unfold A
    rw [← integral_indicator_one hm]
    rfl
  rw [ha]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [← integral_indicator_one hs]
  exact integral_prod g hi

theorem disk_integral (a d l r : ℝ) :
    ∫ t in l..r, Real.pi * (a^2-(t-d)^2) =
      Real.pi * ((r-l)*a^2 - ((r-d)^3-(l-d)^3)/3) := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ => (t-d)^2).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_comp_sub_right (fun t => t^2) d,
    integral_pow]
  norm_num

/-- Split at the common plane of the two spheres. Integrate the
smaller circular section on each of the two resulting intervals. -/
theorem lens_integral {R a d : ℝ} (hR : a < R)
    (h1 : R-a < d) (h2 : d < R+a) (g : ℝ → ℝ) (hi : Integrable g)
    (hn : ∀ t, 0 ≤ g t) (h : ∀ t c, c ≤ a^2-(t-d)^2 → c ≤ R^2-t^2 → Real.pi*c ≤ g t) :
    (R+a-d)^2 * (d^2+2*d*(R+a)-3*(R-a)^2) / (2*d) ≤
      6 / Real.pi * ∫ t, g t := by
  let m := (d^2+R^2-a^2)/(2*d)
  have hd : 0 < d := (sub_pos.mpr hR).trans h1
  have hm : 2*d*m = d^2+R^2-a^2 := mul_div_cancel₀ _ (by positivity)
  have hl : d-a ≤ m := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*d)
    rw [hm]
    linarith only [sq_le_sq' (by linarith : -R ≤ d-a) (by linarith : d-a ≤ R)]
  have hr : m ≤ R := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*d)
    rw [hm]
    linarith only [sq_le_sq' (by linarith : -a ≤ d-R) (by linarith : d-R ≤ a)]
  have ha' : ∫ t in (d-a)..m, Real.pi*(a^2-(t-d)^2) ≤ ∫ t in (d-a)..m, g t := by
    apply intervalIntegral.integral_mono_on hl (Continuous.intervalIntegrable (by fun_prop) _ _)
      hi.intervalIntegrable
    intro t ht
    apply h t _ le_rfl
    linarith only [hm, mul_le_mul_of_nonneg_left ht.2 hd.le]
  have hR' : ∫ t in m..R, Real.pi*(R^2-(t-0)^2) ≤ ∫ t in m..R, g t := by
    apply intervalIntegral.integral_mono_on hr (Continuous.intervalIntegrable (by fun_prop) _ _)
      hi.intervalIntegrable
    intro t ht
    rw [sub_zero]
    apply h t _ _ le_rfl
    linarith only [hm, mul_le_mul_of_nonneg_left ht.1 hd.le]
  have hs := add_le_add ha' hR'
  rw [intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable,
    intervalIntegral.integral_of_le (hl.trans hr), disk_integral, disk_integral] at hs
  have hp := Real.pi_pos
  apply le_trans _ (mul_le_mul_of_nonneg_left (hs.trans
    (setIntegral_le_integral hi (Filter.Eventually.of_forall hn))) (by positivity : 0 ≤ 6 / Real.pi))
  apply le_of_eq
  unfold m
  field_simp
  ring

theorem disk_lower (T : Set (EuclideanSpace ℝ (Fin 2))) (hf : volume T ≠ ⊤)
    (c : ℝ) (h : ∀ w, ‖w‖^2 < c → w ∈ T) : Real.pi*c ≤ volume.real T := by
  rcases le_or_gt c 0 with hc | hc
  · exact (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hc).trans measureReal_nonneg
  have hs : ball 0 (Real.sqrt c) ⊆ T := by
    intro w hw
    rw [mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg _)] at hw
    exact h w hw
  apply le_trans _ (measureReal_mono hs hf)
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt hc.le,
    ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]

/-- The lower bound side of the usual volume formula for the
intersection of two overlapping balls in three dimensions. -/
theorem lens :
  ∀ (x : EuclideanSpace ℝ (Fin 3)) (R a : ℝ), 0 < a → a < R →
    R - a < ‖x‖ → ‖x‖ < R + a →
    (R + a - ‖x‖)^2 * (‖x‖^2 + 2*‖x‖*(R+a) - 3*(R-a)^2) / (2*‖x‖) ≤
      6 / Real.pi * volume.real (ball x a ∩ ball 0 R) := by
  intro x R a ha hR h1 h2
  obtain ⟨f,hf,hd⟩ := axis x
  let S := ball x a ∩ ball 0 R
  let s := f ⁻¹' S
  let T := fun t : ℝ => (fun w => (t,w)) ⁻¹' s
  have hm : MeasurableSet S := measurableSet_ball.inter measurableSet_ball
  have hs : volume s ≠ ⊤ :=
    (hf.measure_preimage hm.nullMeasurableSet).trans_ne
      (measure_ne_top_of_subset Set.inter_subset_left measure_ball_ne_top)
  have hv := fubini s (hm.preimage hf.measurable) hs
  have hp := ha.trans hR
  rw [← hf.measureReal_preimage hm.nullMeasurableSet, hv.2]
  apply lens_integral hR h1 h2 _ hv.1 (fun _ => measureReal_nonneg)
  intro t c hc hc'
  have ht : volume (T t) ≠ ⊤ := by
    apply measure_ne_top_of_subset _ (measure_ball_ne_top (x := 0) (r := R))
    intro w hw
    have h : dist (f (t,w)) 0 < R := hw.2
    rw [mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hp.le]
    have hsq := (sq_lt_sq₀ dist_nonneg hp.le).mpr h
    rw [(hd t w).2] at hsq
    exact (le_add_of_nonneg_left (sq_nonneg t)).trans_lt hsq
  apply disk_lower _ ht
  intro w hw
  change f (t,w) ∈ S
  constructor
  · rw [mem_ball, ← sq_lt_sq₀ dist_nonneg ha.le, (hd t w).1]
    linarith only [hc, hw]
  · rw [mem_ball, ← sq_lt_sq₀ dist_nonneg hp.le, (hd t w).2]
    linarith only [hc', hw]

/-- The two substitutions parametrize the intervals on each side
of 1.431. After clearing denominators all coefficients are positive. -/
theorem cap_polynomial {r : ℝ} (hr : 1 < r) (hs : r < 73/40) :
    let q := (39/50:ℝ)^6
    0 ≤ (2*r+1)^3*(1-q*r^6)*53^4 +
      2*q*r^11*(40*r-33)^2*(15987+24978*r+3680*r^2-9600*r^3) := by
  intro q
  rcases le_total r (1431/1000) with h | h
  · let z := (1431/1000-r)/(r-1)
    have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hr.le)
    have he : r = (1431/1000+z)/(1+z) := by
      rw [eq_div_iff (by positivity)]
      have ht : z*(r-1) = 1431/1000-r := div_mul_cancel₀ _ (sub_pos.mpr hr).ne'
      linear_combination ht
    rw [he]
    unfold q
    field_simp
    ring_nf
    positivity
  · let z := (r-1431/1000)/(73/40-r)
    have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hs.le)
    have he : r = (1431/1000+(73/40)*z)/(1+z) := by
      rw [eq_div_iff (by positivity)]
      have ht : z*(73/40-r) = r-1431/1000 := div_mul_cancel₀ _ (sub_pos.mpr hs).ne'
      linear_combination -ht
    rw [he]
    unfold q
    field_simp
    ring_nf
    positivity

/-- After inversion, intersect the ball of radius u/2 at distance u*r
with a fixed ball of radius 40/53. The lens volume divided by π/6
controls the attractive part of the rescaled interaction. -/
theorem lens_estimate {r : ℝ} (hr : 1 ≤ r) (hs : r < 73/40) :
    let q := (39/50:ℝ)^6
    let R := (40/53:ℝ)
    let u := (r^2-1/4)⁻¹
    let d := u*r
    let a := u/2
    q*(r^6)⁻¹ - (r^12)⁻¹ ≤ q*((R+a-d)^2*(d^2+2*d*(R+a)-3*(R-a)^2)/(2*d)) := by
  rcases hr.eq_or_lt with rfl | hr
  · norm_num
  intro q R u d a
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hp : 0 < r^2-1/4 := by linarith only [one_le_pow₀ hr.le (n := 2)]
  have he : (R+a-d)^2*(d^2+2*d*(R+a)-3*(R-a)^2)/(2*d) =
      2*(40*r-33)^2*(15987+24978*r+3680*r^2-9600*r^3)/(53^4*r*(2*r+1)^3) := by
    unfold R a d u
    generalize hl : r^2-1/4 = l at hp ⊢
    field_simp
    subst l
    ring
  rw [he]
  field_simp
  have h : 0 ≤ (2*r+1)^3*(1-q*r^6)*53^4 +
      2*q*r^11*(40*r-33)^2*(15987+24978*r+3680*r^2-9600*r^3) := cap_polynomial hr hs
  linear_combination h

/-- With volume measured in half-unit balls, the volume of a ball
of radius r is 8r³. -/
theorem ball_vol (x : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    6 / Real.pi * volume.real (ball x r) = 8*r^3 := by
  have hp := Real.pi_pos
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal (by positivity)]
  field_simp
  norm_num

/-- Inversion takes disjoint half-unit balls to disjoint balls. -/
theorem inverted_disjoint (x y : EuclideanSpace ℝ (Fin 3)) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hx : u*(‖x‖^2-1/4) = 1) (hy : v*(‖y‖^2-1/4) = 1)
    (h : 1 ≤ dist x y) : Disjoint (ball (u • x) (u/2)) (ball (v • y) (v/2)) := by
  apply ball_disjoint_ball
  apply (sq_le_sq₀ (by positivity) dist_nonneg).mp
  have h2 : 1 ≤ dist x y ^ 2 := one_le_pow₀ h
  rw [dist_eq_norm, norm_sub_sq_real] at h2
  rw [dist_eq_norm, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu, abs_of_pos hv]
  linear_combination u*v*h2 - (u-v)*hx + (u-v)*hy

theorem inverted_extent {r : ℝ} (hr : 1 ≤ r) :
    let u := (r^2-1/4)⁻¹
    u/2 + u*r = (r-1/2)⁻¹ := by
  intro u
  have hp : 0 < r^2-1/4 := by linarith only [one_le_pow₀ hr (n := 2)]
  have ha : 0 < r-1/2 := by linarith
  unfold u
  generalize ht : r^2-1/4 = t at hp ⊢
  generalize hs : r-1/2 = s at ha ⊢
  field_simp
  subst t s
  ring

/-- When a whole inverted ball lies inside the cutoff, its normalized
volume dominates the inverse sixth power directly. -/
theorem whole_ball (x : EuclideanSpace ℝ (Fin 3)) (hr : 1 ≤ ‖x‖)
    {R : ℝ} (hR : (‖x‖-1/2)⁻¹ ≤ R) :
    let u := (‖x‖^2-1/4)⁻¹
    (‖x‖^6)⁻¹ ≤ 6 / Real.pi * volume.real (ball (u • x) (u/2) ∩ ball 0 R) := by
  intro u
  have hp : 0 < ‖x‖^2-1/4 := by linarith only [one_le_pow₀ hr (n := 2)]
  have hu : 0 < u := inv_pos.mpr hp
  have hsub : ball (u • x) (u/2) ⊆ ball 0 R := by
    apply ball_subset_ball'
    rwa [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hu, inverted_extent hr]
  rw [Set.inter_eq_self_of_subset_left hsub, ball_vol _ (by positivity)]
  have ht : (‖x‖^2)⁻¹ ≤ u := inv_anti₀ hp (by linarith)
  have h3 := pow_le_pow_left₀ (by positivity) ht 3
  rw [inv_pow, ← pow_mul] at h3
  exact h3.trans_eq (by ring)

/-- The attraction of one site is bounded by its clipped inverted volume. -/
theorem lens_majorant (x : EuclideanSpace ℝ (Fin 3)) (hr : 1 ≤ ‖x‖) :
    let q := (39/50:ℝ)^6
    let R := (40/53:ℝ)
    let u := (‖x‖^2-1/4)⁻¹
    q*(‖x‖^6)⁻¹ - (‖x‖^12)⁻¹ ≤
      q*(6 / Real.pi * volume.real (ball (u • x) (u/2) ∩ ball 0 R)) := by
  intro q R u
  have hq : 0 < q := by norm_num [q]
  have hr2 : 1 ≤ ‖x‖^2 := one_le_pow₀ hr
  have hp : 0 < ‖x‖^2-1/4 := by linarith only [hr2]
  have hu : 0 < u := inv_pos.mpr hp
  have he : ‖u • x‖ = u*‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu]
  rcases le_or_gt (73/40) ‖x‖ with hfar | hnear
  · apply (sub_le_self _ (by positivity : 0 ≤ (‖x‖^12)⁻¹)).trans
    apply mul_le_mul_of_nonneg_left _ hq.le
    exact whole_ball x hr ((inv_le_comm₀ (by linarith only [hr]) (by norm_num [R])).mpr
      (by norm_num [R]; linarith only [hfar]))
  have ha : u/2 < R := by
    have ht : u ≤ (3/4:ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith only [hr2] : 3/4 ≤ ‖x‖^2-1/4)
    norm_num [R] at ht ⊢
    linarith only [ht]
  have h1 : R - u/2 < ‖u • x‖ := by
    rw [he, sub_lt_iff_lt_add', inverted_extent hr]
    exact (lt_inv_comm₀ (by norm_num [R]) (by linarith only [hr])).mpr
      (by norm_num [R]; linarith only [hnear])
  have h2 : ‖u • x‖ < R + u/2 := by
    have hdiff : u*‖x‖ - u/2 = (‖x‖+1/2)⁻¹ := by
      unfold u
      generalize ht : ‖x‖^2-1/4 = t at hp ⊢
      field_simp
      subst t
      ring
    rw [he, ← sub_lt_iff_lt_add, hdiff]
    exact (inv_lt_comm₀ (by positivity) (by norm_num [R])).mpr (by norm_num [R]; linarith only [hr])
  have h := lens (u • x) R (u/2) (by positivity) ha h1 h2
  rw [he] at h
  exact (lens_estimate hr hnear).trans (mul_le_mul_of_nonneg_left h hq.le)

theorem inverted_budget {N : ℕ}
    (s : Finset (Fin N)) (y : Fin N → EuclideanSpace ℝ (Fin 3))
    (hr : ∀ i ∈ s, 1 ≤ ‖y i‖)
    (hsep : ∀ i j, i ≠ j → 1 ≤ dist (y i) (y j)) {R : ℝ} (hR : 0 < R) :
    let u := fun i => (‖y i‖^2-1/4)⁻¹
    let B := fun i => ball (u i • y i) (u i/2) ∩ ball 0 R
    (∑ i ∈ s, 6 / Real.pi * volume.real (B i)) ≤ 8*R^3 := by
  intro u B
  have ht (i) (hi : i ∈ s) : 0 < ‖y i‖^2-1/4 := by
    linarith only [one_le_pow₀ (hr i hi) (n := 2)]
  have hd : (↑s : Set (Fin N)).PairwiseDisjoint B := by
    intro i hi j hj hij
    apply Set.disjoint_of_subset Set.inter_subset_left Set.inter_subset_left
    exact inverted_disjoint (y i) (y j) (inv_pos.mpr (ht i hi)) (inv_pos.mpr (ht j hj))
      (inv_mul_cancel₀ (ht i hi).ne') (inv_mul_cancel₀ (ht j hj).ne') (hsep i j hij)
  have hs : (⋃ i ∈ s, B i) ⊆ ball 0 R :=
    Set.iUnion_subset fun _ => Set.iUnion_subset fun _ => Set.inter_subset_right
  have hv : (∑ i ∈ s, volume.real (B i)) ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) R) := by
    rw [← measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball.inter measurableSet_ball)
      (fun _ _ => measure_ne_top_of_subset Set.inter_subset_right measure_ball_ne_top)]
    exact measureReal_mono hs measure_ball_ne_top
  rw [← Finset.mul_sum, ← ball_vol (0 : EuclideanSpace ℝ (Fin 3)) hR]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

/-- Weighted packing outside one contact. No stationarity or
optimality assumption enters this estimate. -/
theorem packed_attraction {N : ℕ}
    (s : Finset (Fin N)) (y : Fin N → EuclideanSpace ℝ (Fin 3))
    (hr : ∀ i ∈ s, 1 ≤ ‖y i‖)
    (hsep : ∀ i j, i ≠ j → 1 ≤ dist (y i) (y j)) :
    let q := (39/50:ℝ)^6
    (∑ i ∈ s, (q*(‖y i‖^6)⁻¹ - (‖y i‖^12)⁻¹)) < 1 - q := by
  intro q
  let R := (40/53:ℝ)
  let u := fun i => (‖y i‖^2-1/4)⁻¹
  let B := fun i => ball (u i • y i) (u i/2) ∩ ball 0 R
  apply lt_of_le_of_lt (Finset.sum_le_sum (fun i hi => lens_majorant (y i) (hr i hi)))
  change (∑ i ∈ s, q*(6 / Real.pi * volume.real (B i))) < 1-q
  rw [← Finset.mul_sum]
  have hq : 0 < q := by norm_num [q]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (inverted_budget s y hr hsep (by norm_num [R] : 0 < R)) hq.le)
  norm_num [q, R]

/-- The exterior of a ball of radius 12/5 maps inside a ball of
radius 10/19 even after allowing for the half-unit packing radius. -/
theorem far_sum {N : ℕ} (s : Finset (Fin N)) (y : Fin N → EuclideanSpace ℝ (Fin 3))
    (hr : ∀ i ∈ s, 12/5 ≤ ‖y i‖)
    (hsep : ∀ i j, i ≠ j → 1 ≤ dist (y i) (y j)) :
    (∑ i ∈ s, (‖y i‖^6)⁻¹) ≤ 8*(10/19:ℝ)^3 := by
  have hr' (i) (hi : i ∈ s) : 1 ≤ ‖y i‖ := (by norm_num : (1:ℝ) ≤ 12/5).trans (hr i hi)
  apply le_trans _ (inverted_budget s y hr' hsep (by norm_num : 0 < (10/19:ℝ)))
  refine Finset.sum_le_sum fun i hi => ?_
  apply whole_ball (y i) (hr' i hi)
  exact (inv_le_comm₀ (by linarith only [hr i hi]) (by norm_num)).mpr
    (by norm_num; linarith only [hr i hi])

end

/-- Only the interactions incident to the moving site change. -/
theorem replacement {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i : Fin N) (p : EuclideanSpace ℝ (Fin 3)) (hp : ∀ b, b ≠ i → p ≠ x b) :
    (∑ b ∈ Finset.univ.erase i, pairEnergy (dist (x i) (x b))) ≤
      ∑ b ∈ Finset.univ.erase i, pairEnergy (dist p (x b)) := by
  let y := fun a => if a = i then p else x a
  have hy : Function.Injective y := by
    intro a b h
    by_cases ha : a = i <;> by_cases hb : b = i
    · exact ha.trans hb.symm
    · simp only [y, if_pos ha, if_neg hb] at h
      exact (hp b hb h).elim
    · simp only [y, if_pos hb, if_neg ha] at h
      exact (hp a ha h.symm).elim
    · simp only [y, if_neg ha, if_neg hb] at h
      exact hx.1 h
  let F := fun a b => if a = i then
      pairEnergy (dist (x a) (x b)) - pairEnergy (dist (y a) (y b)) else 0
  have hd (a) : F a a = 0 := by simp [F]
  have hs : (∑ a, ∑ b, F a b) = energy x - energy y := by
    rw [← pair_sum F hd]
    simp only [energy, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => ?_
    have h : a ≠ b := (Finset.mem_Ioi.mp hb).ne
    by_cases ha : a = i
    · have hb' : b ≠ i := ha ▸ h.symm
      simp only [F, if_pos ha, if_neg hb', add_zero]
    by_cases hb' : b = i
    · simp only [F, if_pos hb', if_neg ha, zero_add, dist_comm (x b) (x a), dist_comm (y b) (y a)]
    · simp [F, y, ha, hb']
  have hs' : ∑ b, F i b = energy x - energy y := by
    simpa only [F, ← Finset.ite_sum_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] using hs
  apply sub_nonpos.mp
  rw [← Finset.sum_sub_distrib]
  apply le_trans _ (sub_nonpos.mpr (hx.2 y hy))
  rw [← hs', ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hd, zero_add]
  exact le_of_eq (Finset.sum_congr rfl fun b hb => by simp [F, y, (Finset.mem_erase.mp hb).1])

/-- From the farthest site, step directly away from the deleted site
by one optimal bond. Every remaining site is at least this far away. -/
theorem exterior_site {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : Function.Injective x)
    (i j : Fin N) (hij : i ≠ j) {s : ℝ} (hs : 0 < s) :
    ∃ p : EuclideanSpace ℝ (Fin 3), (∀ b, s ≤ dist p (x b)) ∧
      ∃ a, a ≠ i ∧ dist p (x a) = s := by
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ
    (fun b => dist (x b) (x i)) ⟨j, Finset.mem_univ _⟩
  let r := dist (x a) (x i)
  have hr : 0 < r := (dist_pos.mpr (hx.ne hij.symm)).trans_le (ha j (Finset.mem_univ _))
  have hai : a ≠ i := fun h => (dist_pos.mp hr) (congrArg x h)
  let p := x a + (s/r) • (x a - x i)
  have hp : dist p (x a) = s := by
    unfold p
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      ← dist_eq_norm]
    exact div_mul_cancel₀ _ hr.ne'
  have hi : dist p (x i) = r+s := by
    have he : p - x i = (1 + s/r) • (x a - x i) := by
      unfold p
      rw [add_smul, one_smul]
      abel
    rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← dist_eq_norm,
      add_mul, one_mul, div_mul_cancel₀ _ hr.ne']
  refine ⟨p, ?_, a, hai, hp⟩
  intro b
  have hba : dist (x b) (x i) ≤ r := ha b (Finset.mem_univ _)
  linarith only [hi, hba, dist_triangle p (x b) (x i)]

/-- A necessary global comparison at every site, independent of N. -/
theorem site_energy {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i j : Fin N) (hij : i ≠ j) :
    (∑ b ∈ Finset.univ.erase i, pairEnergy (dist (x i) (x b))) ≤ -1/4 := by
  let s := (2:ℝ) ^ ((↑(6:ℕ) : ℝ)⁻¹)
  have hs : 0 < s := Real.rpow_pos_of_pos (by norm_num) _
  have hs6 : s^6 = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by decide)
  obtain ⟨p,hp,a,hai,ha⟩ := exterior_site x hx.1 i j hij hs
  apply (replacement x hx i p (fun b _ => dist_pos.mp (hs.trans_le (hp b)))).trans
  have hmem : a ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hai, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hmem, ha]
  have he : pairEnergy s = -1/4 := by
    unfold pairEnergy
    rw [show s^12 = (s^6)^2 by rw [← pow_mul], hs6]
    norm_num
  rw [he]
  apply add_le_of_nonpos_right
  refine Finset.sum_nonpos fun b _ => ?_
  have h : 1 ≤ dist p (x b)^6 :=
    (by linarith only [hs6] : 1 ≤ s^6).trans (pow_le_pow_left₀ hs.le (hp b) _)
  apply sub_nonpos.mpr
  apply inv_anti₀ (zero_lt_one.trans_le h)
  rw [show dist p (x b)^12 = (dist p (x b)^6)^2 by rw [← pow_mul]]
  exact le_self_pow₀ h (by decide)

theorem scale_sites {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i j : Fin N) (hij : i ≠ j) (d : ℝ) (hd : 0 < d) :
    let y := fun a => d⁻¹ • (x a-x i)
    let q := d^6
    ∀ a, q^2/4 ≤ ∑ b ∈ Finset.univ.erase a,
      (q*(dist (y a) (y b)^6)⁻¹ - (dist (y a) (y b)^12)⁻¹) := by
  intro y q a
  have h : (∑ b ∈ Finset.univ.erase a, pairEnergy (dist (x a) (x b))) ≤ -1/4 := by
    by_cases ha : a = i
    · subst a
      exact site_energy x hx i j hij
    · exact site_energy x hx a i ha
  have he : (∑ b ∈ Finset.univ.erase a, (q*(dist (y a) (y b)^6)⁻¹ -
      (dist (y a) (y b)^12)⁻¹)) =
      (-q^2) * ∑ b ∈ Finset.univ.erase a, pairEnergy (dist (x a) (x b)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hr := dist_pos.mpr (hx.1.ne (Finset.mem_erase.mp hb).1.symm)
    unfold y q pairEnergy
    rw [dist_smul₀, dist_sub_right, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
    field_simp
    ring
  rw [he]
  linear_combination mul_le_mul_of_nonpos_left h (neg_nonpos.mpr (sq_nonneg q))

/-- The packing bound and a single-site exchange exclude the strongly
compressed regime without any restriction on the number of sites. -/
theorem compression_band {N : ℕ} (y : Fin N → EuclideanSpace ℝ (Fin 3))
    (i j : Fin N) (hij : i ≠ j) (hi : y i = 0) (hu : dist (y i) (y j) = 1)
    (hsep : ∀ a b, a ≠ b → 1 ≤ dist (y a) (y b)) {q : ℝ}
    (h : q^2/4 ≤ ∑ b ∈ Finset.univ.erase i,
      (q*(dist (y i) (y b)^6)⁻¹ - (dist (y i) (y b)^12)⁻¹)) :
    (39/50:ℝ)^6 < q := by
  let Q := (39/50:ℝ)^6
  let s := (Finset.univ.erase i).erase j
  have hr (a) (ha : a ∈ s) : 1 ≤ ‖y a‖ := by
    have h1 := hsep i a (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1.symm
    rwa [hi, dist_zero_left] at h1
  have hpack : (∑ a ∈ s, (Q*(‖y a‖^6)⁻¹ - (‖y a‖^12)⁻¹)) < 1-Q :=
    packed_attraction s y hr hsep
  by_contra! hq
  have hm : (∑ a ∈ s, (q*(dist (y i) (y a)^6)⁻¹ - (dist (y i) (y a)^12)⁻¹)) ≤
      ∑ a ∈ s, (Q*(‖y a‖^6)⁻¹ - (‖y a‖^12)⁻¹) := by
    refine Finset.sum_le_sum fun a _ => ?_
    rw [hi, dist_zero_left]
    exact sub_le_sub (mul_le_mul_of_nonneg_right hq (by positivity)) le_rfl
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hj, hu, one_pow, one_pow, inv_one, mul_one] at h
  change q ≤ Q at hq
  have hc := h.trans_lt (add_lt_add_of_le_of_lt (sub_le_sub hq (le_refl (1:ℝ))) (hm.trans_lt hpack))
  linarith only [hc, sq_nonneg q]

/-- There is a third site close enough for a two-contact reinsertion
after moving the surviving endpoint by 9/64 of the shortest bond. -/
theorem near_site {N : ℕ} (y : Fin N → EuclideanSpace ℝ (Fin 3))
    (i j : Fin N) (hij : i ≠ j) (hu : dist (y i) (y j) = 1)
    (hsep : ∀ a b, a ≠ b → 1 ≤ dist (y a) (y b)) {q : ℝ} (hq : 0 < q)
    (hmax : q ≤ (22/25:ℝ)^6)
    (h : q^2/4 ≤ ∑ b ∈ Finset.univ.erase i,
      (q*(dist (y i) (y b)^6)⁻¹ - (dist (y i) (y b)^12)⁻¹)) :
    ∃ c, c ≠ i ∧ c ≠ j ∧ dist (y i) (y c) < 12/5 := by
  by_contra! hfar
  let s := (Finset.univ.erase i).erase j
  let z := fun a => y a-y i
  have he (a) : ‖z a‖ = dist (y i) (y a) := by rw [dist_comm, dist_eq_norm]
  have hr (a) (ha : a ∈ s) : 12/5 ≤ ‖z a‖ := by
    rw [he]
    exact hfar a (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Finset.mem_erase.mp ha).1
  have hs (a b) (hab : a ≠ b) : 1 ≤ dist (z a) (z b) := by
    unfold z
    rw [dist_sub_right]
    exact hsep _ _ hab
  have hsum : (∑ a ∈ s, (q*(dist (y i) (y a)^6)⁻¹ - (dist (y i) (y a)^12)⁻¹)) ≤
      q*(8*(10/19:ℝ)^3) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (far_sum s z hr hs) hq.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [he]
    exact sub_le_self _ (by positivity)
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hj, hu, one_pow, one_pow, inv_one, mul_one] at h
  have hle := h.trans (add_le_add le_rfl hsum)
  linarith only [hle, hmax, sq_nonneg (q-1/2)]

/-- Eliminate the intermediate range using a two-site trial. -/
theorem beyond_exchange (hm : H1) {N : ℕ} (hn : 10 ≤ N)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i j : Fin N) (hij : i ≠ j)
    (hmin : ∀ a b, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b)) :
    let d := dist (x i) (x j)
    let y := fun a => d⁻¹ • (x a - x i)
    (∀ a b, a ≠ b → 1 ≤ dist (y a) (y b)) → dist (y i) (y j) = 1 →
    (∀ a, (d^6)^2/4 ≤ ∑ b ∈ Finset.univ.erase a,
      (d^6*(dist (y a) (y b)^6)⁻¹ - (dist (y a) (y b)^12)⁻¹)) →
    (22/25:ℝ)^6 < d^6 := by
  intro d y hsep hu hs
  have hd : 0 < d := dist_pos.mpr (hx.1.ne hij)
  have hi : y i = 0 := by simp [y]
  have hlow := compression_band y i j hij hi hu hsep (hs i)
  have hl : 39/50 < d := lt_of_not_ge fun h =>
    hlow.not_ge (pow_le_pow_left₀ hd.le h 6)
  by_contra! hmax
  have ht : d ≤ 22/25 := (pow_le_pow_iff_left₀ hd.le (by norm_num) (by decide : (6:ℕ) ≠ 0)).mp hmax
  have hnear (a b) (h : dist (y a) (y b) = 1) (hab : a ≠ b) :
      ∃ c, c ≠ a ∧ c ≠ b ∧ dist (x a) (x c) < (12/5)*d := by
    obtain ⟨c,hca,hcb,hc⟩ := near_site y a b hab h hsep (pow_pos hd 6) hmax (hs a)
    unfold y at hc
    rw [dist_smul₀, dist_sub_right, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd),
      ← div_eq_inv_mul] at hc
    exact ⟨c,hca,hcb,(div_lt_iff₀ hd).mp hc⟩
  have hh (a) (ha : a = i ∨ a = j) : ∃ c, c ≠ i ∧ c ≠ j ∧ dist (x a) (x c) < (12/5)*d := by
    rcases ha with rfl | rfl
    · exact hnear _ _ hu hij
    · obtain ⟨c,hcj,hci,hc⟩ := hnear _ _ ((dist_comm _ _).trans hu) hij.symm
      exact ⟨c,hci,hcj,hc⟩
  obtain ⟨p,q,hz,hz'⟩ := hm N hn x i j hij hl ht hmin
    (fun a ha => ⟨site_force x hx (x j-x i) a, hh a ha⟩)
  exact hz'.not_ge (hx.2 _ hz)

theorem large_clusters (hm : H1) (hbetter : H2) {N : ℕ} (hn : 10 ≤ N)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i j : Fin N) (hij : i ≠ j)
    (hmin : ∀ a b, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b)) :
    1 ≤ dist (x i) (x j) := by
  by_contra! h1
  let d := dist (x i) (x j)
  have hd : 0 < d := dist_pos.mpr (hx.1.ne hij)
  let y := fun a => d⁻¹ • (x a - x i)
  have hi : y i = 0 := by simp [y]
  have hdist (a b) : dist (y a) (y b) = dist (x a) (x b)/d := by
    unfold y
    rw [dist_smul₀, dist_sub_right, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), div_eq_inv_mul]
  have hsep (a b) (h : a ≠ b) : 1 ≤ dist (y a) (y b) := by
    rw [hdist]
    exact (one_le_div hd).mpr (hmin a b h)
  have hu : dist (y i) (y j) = 1 := (hdist _ _).trans (div_self hd.ne')
  have hn' : 2 ≤ N := by omega
  let A := ∑ a, ∑ b ∈ Finset.Ioi a, (dist (y a) (y b)^12)⁻¹
  let B := ∑ a, ∑ b ∈ Finset.Ioi a, (dist (y a) (y b)^6)⁻¹
  have hshape : 0 < A ∧ 0 < B ∧ 2*A = d^6*B ∧ B^2 / A = -4 * energy x :=
    scale_optimum hn' x hx i d hd
  obtain ⟨_,hb,hv,he⟩ := hshape
  have hq : 2*A / B = d^6 := (div_eq_iff hb.ne').mpr hv
  have hs := scale_sites x hx i j hij d hd
  have hlow := beyond_exchange hm hn x hx i j hij hmin hsep hu hs
  have hhigh : d^6 < 1 := pow_lt_one₀ hd.le h1 (by decide)
  have hscore : (25*(N:ℝ)-98)/6 ≤ B^2 / A := (strip_bound hn' x hx).trans_eq he.symm
  obtain ⟨z,hz,hz'⟩ := hbetter N hn y hsep ⟨i,j,hi,hu⟩
    (hlow.trans_eq hq.symm) (hq.trans_lt hhigh) hscore (shape_diameter x hx i d A B hd hb hv)
    (by rw [hq]; exact hs) (scale_force x hx i d A B hd hv)
  exact (hz'.trans_le (score_bound hn' x hx z hz)).ne he

theorem main : H1 → H2 → type_of% @OMA.S_lennard_jones_cluster_minimal_pair_distance.main := by
  intro hm hbetter N _ x hx i j hij
  let P := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2)
  have hmem (a b) (h : a ≠ b) : (a,b) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  obtain ⟨p,hp,hshort⟩ := Finset.exists_min_image P
    (fun p => dist (x p.1) (x p.2)) ⟨(i,j), hmem i j hij⟩
  have hne := (Finset.mem_filter.mp hp).2
  have hmin (a b) (h : a ≠ b) : dist (x p.1) (x p.2) ≤ dist (x a) (x b) :=
    hshort (a,b) (hmem a b h)
  apply le_trans _ (hmin i j hij)
  by_cases hn : N ≤ 9
  · exact (shortest_nine hn x hx p.1 p.2 hne hmin).le
  · exact large_clusters hm hbetter (by omega) x hx p.1 p.2 hne hmin

end OMA.R_lennard_jones_cluster_minimal_pair_distance_R3

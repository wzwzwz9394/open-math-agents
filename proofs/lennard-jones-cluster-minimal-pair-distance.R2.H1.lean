import OMAReductions.R_lennard_jones_cluster_minimal_pair_distance_R2

-- Credit: @bigdog69-lab
-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/371363
-- uses note #3163129

/-!
Balance across perpendicular bisectors. The first variation is taken for
arbitrary velocities, then specialized to a translation of the positive
half-space. The squared distance is smooth even when the velocity vanishes.
The cut is fixed at time zero, including any ties on the bisector.
-/

namespace LJBalance
open OMA.S_lennard_jones_cluster_minimal_pair_distance
open Filter Topology
open scoped RealInnerProductSpace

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
  have hz : s 0 = dist a b ^ 2 := by simp only [s, zero_smul, add_zero]
  have hp : 0 < s 0 := hz.symm ▸ pow_pos hr 2
  have h6 := (hs.fun_pow 6).fun_inv (pow_pos hp _).ne'
  have h3 := (hs.fun_pow 3).fun_inv (pow_pos hp _).ne'
  have h := h6.sub h3
  have hfunc : (fun t : ℝ => pairEnergy (dist (a + t • u) (b + t • v))) =
      fun t => (s t ^ 6)⁻¹ - (s t ^ 3)⁻¹ := by
    funext t
    simp only [s, pairEnergy, ← pow_mul]
  rw [hfunc]
  convert h using 1 <;> try rfl
  rw [hz]
  norm_num
  field_simp
  ring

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
      simpa only [zero_smul, add_zero, sub_ne_zero] using hx.ne hij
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

theorem pair_sum {N : ℕ} (f : Fin N → Fin N → ℝ) (hd : ∀ i, f i i = 0) :
    (∑ i, ∑ j ∈ Finset.Ioi i, (f i j + f j i)) = ∑ i, ∑ j, f i j := by
  have hi : ∀ i : Fin N, Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by
    exact fun i => Finset.ext fun j => by simp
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
  have hz (a) : F a a = 0 := if_neg fun h => h.2.not_ge h.1
  change (∑ a, ∑ b, F a b) = 0
  apply eq_zero_of_ne_zero_of_mul_left_eq_zero hd.ne'
  rw [← pair_sum F hz, ← directional_force x u hx]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : 0 < z a <;> by_cases hb : 0 < z b
  · simp only [F, u, ha, hb, ha.not_ge, hb.not_ge, false_and, if_true, if_false,
      sub_self, inner_zero_right, mul_zero, zero_div, zero_add]
  · simp only [F, u, ha, hb, ha.not_ge, le_of_not_gt hb, and_self, if_true, if_false,
        zero_add, sub_zero, hp, dist_comm (x b) (x a)]
    ring
  · simp only [F, u, ha, hb, hb.not_ge, le_of_not_gt ha, and_self, if_true, if_false,
        add_zero, zero_sub, inner_neg_right, hp]
    ring
  · simp only [F, u, ha, hb, and_false, if_false, sub_self, inner_zero_right,
      mul_zero, zero_div, zero_add]

theorem project_ends {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin N)
    (h : x i ≠ x j) :
    let d := dist (x i) (x j)
    let z := fun a : Fin N => (dist (x i) (x a) ^ 2 - dist (x j) (x a) ^ 2) / (2 * d)
    z i = -d / 2 ∧ z j = d / 2 := by
  have hd : 0 < dist (x i) (x j) := dist_pos.mpr h
  dsimp
  rw [dist_self, dist_self, dist_comm (x j) (x i)]
  constructor <;> field_simp <;> ring

/-- The distinguished pair contributes exactly (d^6 - 2) / d^13. -/
theorem cut_remainder {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (hx : IsOptimal x) (i j : Fin N) (hij : i ≠ j) :
    let d := dist (x i) (x j)
    let z := fun a : Fin N => (dist (x i) (x a) ^ 2 - dist (x j) (x a) ^ 2) / (2 * d)
    let R := ∑ a : Fin N, ∑ b : Fin N,
      if z a ≤ 0 ∧ 0 < z b ∧ (a ≠ i ∨ b ≠ j) then
        let r := dist (x a) (x b)
        (r ^ 6 - 2) * (z b - z a) / r ^ 14
      else 0
    R * d ^ 13 = 2 - d ^ 6 := by
  intro d z R
  have hd : 0 < d := dist_pos.mpr (hx.1.ne hij)
  have h : z i = -d / 2 ∧ z j = d / 2 := project_ends x i j (hx.1.ne hij)
  have hi : z i ≤ 0 := by
    rw [h.1]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (by norm_num)
  have hj : 0 < z j := by rw [h.2]; positivity
  have hs := cut_force x hx (x j - x i) z d hd
    (fun a b => projection_eq _ _ _ _ (hx.1.ne hij))
  let e := (d ^ 6 - 2) * (z j - z i) / d ^ 14
  have he : e = (d ^ 6 - 2) / d ^ 13 := by
    unfold e
    rw [h.1, h.2]
    field_simp
    ring
  have hd2 : R + e = 0 := by
    have hite : e = ∑ a : Fin N, ∑ b : Fin N, if a = i then
        (if b = j then e else 0) else 0 := by
      simp_rw [← Finset.ite_sum_zero]
      simp
    apply Eq.trans _ hs
    rw [hite]
    unfold R
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases ha : a = i
    · subst a
      by_cases hb : b = j
      · subst b
        simp [hi, hj, e, d]
      · simp only [if_true, if_false, ne_eq, hb, not_false_eq_true, or_true, and_true, add_zero]
    · simp only [if_false, ne_eq, ha, not_false_eq_true, true_or, and_true, add_zero]
  rw [he] at hd2
  apply (eq_div_iff (pow_ne_zero 13 hd.ne')).mp
  rw [← neg_sub, neg_div]
  exact eq_neg_of_add_eq_zero_left hd2

end LJBalance

theorem OMA.solution : OMA.R_lennard_jones_cluster_minimal_pair_distance_R2.H1 := by
  intro N _ x hx i j hij
  exact LJBalance.cut_remainder x hx i j hij

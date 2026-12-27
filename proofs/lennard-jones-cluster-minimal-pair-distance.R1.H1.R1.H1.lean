-- Credit: @longvvy
import OMAReductions.R_lennard_jones_cluster_minimal_pair_distance_R1_H1_R1

/-!
At the best scale, a maximizer of the shape quotient would minimize energy.
The virial identity then fixes the sum of the squares (3u - 1)², where
u = r⁻⁶. An edge of length at most one uses at least four units of this
sum. At each of its endpoints, force balance requires more than 47/20
additional units on the other incident edges. The two sets of edges are
disjoint, and the trial configurations give a smaller total.
-/

open Finset Filter Topology
open OMA.S_lennard_jones_cluster_minimal_pair_distance
open OMA.R_lennard_jones_cluster_minimal_pair_distance_R1_H1_R1

namespace LJSmall

private abbrev Point := EuclideanSpace ℝ (Fin 3)
variable {n : ℕ}

private def edges (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1 < p.2

private def edge (i j : Fin n) : Fin n × Fin n := (min i j, max i j)

private lemma edge_inj (i : Fin n) : Function.Injective (edge i) := by
  intro a b h
  simp only [edge, min_def, max_def, Prod.mk.injEq] at h
  split_ifs at h <;> grind

private lemma edge_mem {i j : Fin n} (h : j ≠ i) : edge i j ∈ edges n := by
  simp only [edges, mem_filter, mem_univ, true_and, edge, min_def, max_def]
  split_ifs <;> omega

private lemma edge_dist (x : Fin n → Point) (i j : Fin n) :
    dist (x (edge i j).1) (x (edge i j).2) = dist (x i) (x j) := by
  rcases le_total i j with h | h
  · simp [edge, min_eq_left h, max_eq_right h]
  · simp [edge, min_eq_right h, max_eq_left h, dist_comm]

private noncomputable def potential (r : ℝ) : ℝ :=
  ((r ^ 6)⁻¹) ^ 2 - (r ^ 6)⁻¹

private noncomputable def cost (r : ℝ) : ℝ :=
  (3 * (r ^ 6)⁻¹ - 1) ^ 2

private lemma cost_nonneg (r : ℝ) : 0 ≤ cost r := sq_nonneg _

/-- Moving one point changes just the terms on the incident edges. -/
private lemma energy_diff (x y : Fin n → Point) (i : Fin n)
    (he : ∀ k, k ≠ i → y k = x k) :
    energy y - energy x = ∑ k ∈ univ.erase i,
      (potential (dist (y i) (x k)) - potential (dist (x i) (x k))) := by
  let f := fun p : Fin n × Fin n =>
    potential (dist (y p.1) (y p.2)) - potential (dist (x p.1) (x p.2))
  have hs : (univ.erase i).image (edge i) ⊆ edges n := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hp
    exact edge_mem (mem_erase.mp hk).1
  rw [flat_energy, flat_energy, ← sum_sub_distrib]
  change (∑ p ∈ edges n, f p) = _
  rw [← sum_subset (f := f) hs, sum_image (edge_inj i).injOn]
  · refine sum_congr rfl fun k hk => ?_
    dsimp only [f]
    rw [edge_dist, edge_dist, he k (mem_erase.mp hk).1]
  · rintro ⟨a,b⟩ hp hn
    have hab : a < b := (mem_filter.mp hp).2
    have ha : a ≠ i := by
      rintro rfl
      exact hn (mem_image.mpr ⟨b, by simp [hab.ne'], by
        simp [edge, min_eq_left hab.le, max_eq_right hab.le]⟩)
    have hb : b ≠ i := by
      rintro rfl
      exact hn (mem_image.mpr ⟨a, by simp [hab.ne], by
        simp [edge, min_eq_right hab.le, max_eq_left hab.le]⟩)
    simp [f, he a ha, he b hb]

/-- Directional derivative of the pair potential, divided by six. -/
private noncomputable def slope (a b v : Point) : ℝ :=
  let r := dist a b
  let u := (r ^ 6)⁻¹
  u * (1 - 2 * u) * (inner ℝ (a - b) v / r ^ 2)

private lemma pair_deriv (a b v : Point) (h : a ≠ b) :
    HasDerivAt (fun t : ℝ => potential (dist (a + t • v) b)) (6 * slope a b v) 0 := by
  have hp : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hd : HasDerivAt (fun t : ℝ => a + t • v - b) v 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add a).sub_const b)
  have hd2 := hd.norm_sq
  have hu := (hd2.pow 3).inv (by simp [hp.ne'])
  have hv := (hu.pow 2).sub hu
  simp only [Pi.pow_apply, Pi.inv_apply, zero_smul, add_zero,
    ← pow_mul, Nat.reduceMul, Nat.reduceSub, Nat.cast_ofNat] at hv
  simp only [potential, slope, dist_eq_norm]
  convert! hv using 1
  · funext t
    simp only [Pi.sub_apply, Pi.pow_apply, Pi.inv_apply, ← pow_mul, Nat.reduceMul]
  · field_simp
    ring

private lemma balance (x : Fin n → Point) (hx : IsOptimal x) (i : Fin n) (v : Point) :
    ∑ k ∈ univ.erase i, slope (x i) (x k) v = 0 := by
  let a := fun t : ℝ => x i + t • v
  let F := fun t : ℝ => ∑ k ∈ univ.erase i, potential (dist (a t) (x k))
  have hmin : IsLocalMin F 0 := by
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k, k ≠ i → a t ≠ x k := by
      refine eventually_all.mpr fun k => ?_
      by_cases h : k = i
      · simp [h]
      · have hc : ContinuousAt a 0 := by unfold a; fun_prop
        exact (hc.eventually_ne (show a 0 ≠ x k by simpa [a] using hx.1.ne (Ne.symm h))).mono
          fun _ ht _ => ht
    filter_upwards [hnear] with t ht
    let y := fun k => if k = i then a t else x k
    have hy : Function.Injective y := by
      intro j k hjk
      unfold y at hjk
      split_ifs at hjk with hj hk hk
      · exact hj.trans hk.symm
      · exact (ht k hk hjk).elim
      · exact (ht j hj hjk.symm).elim
      · exact hx.1 hjk
    have hd := energy_diff x y i (fun k hk => if_neg hk)
    rw [sum_sub_distrib, show y i = a t from if_pos rfl] at hd
    have h0 : a 0 = x i := by simp [a]
    change F 0 ≤ F t
    unfold F
    rw [h0]
    apply sub_nonneg.mp
    rw [← hd]
    exact sub_nonneg.mpr (hx.2 y hy)
  have hf : HasDerivAt F (∑ k ∈ univ.erase i, 6 * slope (x i) (x k) v) 0 :=
    HasDerivAt.fun_sum (A := fun k t => potential (dist (a t) (x k)))
      fun k hk => pair_deriv _ _ _ (hx.1.ne (mem_erase.mp hk).1.symm)
  rw [← mul_sum] at hf
  exact (mul_eq_zero.mp (hmin.hasDerivAt_eq_zero hf)).resolve_left (by norm_num)

/-- A bound for the radial factor. For u ≤ 1/2 split at r⁻¹ = 0.85.
For larger u the hypothesis on the cost gives u < 0.845. -/
private lemma radial_bound (r : ℝ) (hr : 0 < r) (hc : cost r ≤ 2.35) :
    let u := (r ^ 6)⁻¹
    |u * (1 - 2 * u)| * r⁻¹ ≤ 0.102 + 0.207 * cost r := by
  intro u
  have hu : 0 < u := by unfold u; positivity
  have ht : (r⁻¹) ^ 6 = u := inv_pow _ _
  change (3 * u - 1) ^ 2 ≤ 2.35 at hc
  change _ ≤ 0.102 + 0.207 * (3 * u - 1) ^ 2
  have hsmall : u ≤ 0.845 := by
    by_contra! h
    nlinarith only [hc, h, sq_nonneg (u - 0.845)]
  have ht1 : r⁻¹ ≤ 1 := by
    by_contra! h
    have h6 := one_lt_pow₀ h (by decide : (6 : ℕ) ≠ 0)
    rw [ht] at h6
    linarith
  rcases le_or_gt u (1/2) with ha | ha
  · have hpos : 0 ≤ u * (1 - 2 * u) := mul_nonneg hu.le (by linarith)
    rw [abs_of_nonneg hpos]
    rcases le_or_gt r⁻¹ 0.85 with hb | hb
    · nlinarith only [mul_le_mul_of_nonneg_left hb hpos, sq_nonneg (3563 * u - 1046)]
    · have h38 : 3/8 ≤ u := by
        have h6 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.85) hb.le 6
        rw [ht] at h6
        norm_num at h6
        linarith
      nlinarith only [mul_le_mul_of_nonneg_left ht1 hpos, h38, sq_nonneg (u - 3/8),
        sq_nonneg (3 * u - 1)]
  · have hneg : u * (1 - 2 * u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu.le (by linarith)
    have hb := mul_le_mul_of_nonneg_left ht1 (abs_nonneg (u * (1 - 2 * u)))
    rw [abs_of_nonpos hneg] at hb ⊢
    nlinarith only [hb, hsmall, mul_le_mul_of_nonneg_left hsmall hu.le]

private lemma slope_bound (a b v : Point) (h : a ≠ b) (hv : ‖v‖ ≤ 1)
    (hc : cost (dist a b) ≤ 2.35) :
    slope a b v ≤ 0.102 + 0.207 * cost (dist a b) := by
  have hr := dist_pos.mpr h
  have hdir : |inner ℝ (a - b) v / dist a b ^ 2| ≤ (dist a b)⁻¹ := by
    rw [abs_div, abs_of_pos (pow_pos hr 2), div_le_iff₀ (pow_pos hr 2)]
    calc
      _ ≤ ‖a - b‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖a - b‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ = _ := by rw [← dist_eq_norm]; field_simp
  refine (le_abs_self _).trans ?_
  dsimp only [slope]
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hdir (abs_nonneg _)).trans (radial_bound _ hr hc)

private lemma short_edge (a b : Point) (h : a ≠ b) (hd : dist a b ≤ 1) :
    4 ≤ cost (dist a b) ∧ slope a b (a - b) ≤ -1 := by
  have hp := dist_pos.mpr h
  have hu : 1 ≤ (dist a b ^ 6)⁻¹ :=
    (one_le_inv₀ (pow_pos hp 6)).mpr (pow_le_one₀ hp.le hd)
  constructor
  · unfold cost
    nlinarith
  · dsimp only [slope]
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, div_self (pow_pos hp 2).ne']
    nlinarith

private def others (i j : Fin n) := (univ.erase i).erase j

/-- Each endpoint needs more than 47/20 on edges other than the short one. -/
private lemma endpoint (x : Fin n → Point) (hx : IsOptimal x) (hn : n ≤ 7)
    (i j : Fin n) (hij : i ≠ j) (hd : dist (x i) (x j) ≤ 1) :
    2.35 < ∑ k ∈ others i j, cost (dist (x i) (x k)) := by
  by_contra! hc
  let v := x i - x j
  have hv : ‖v‖ ≤ 1 := by rw [dist_eq_norm] at hd; exact hd
  have hb := balance x hx i v
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
  rw [← sum_erase_add _ _ hj] at hb
  have hshort : slope (x i) (x j) v ≤ -1 := (short_edge _ _ (hx.1.ne hij) hd).2
  have hs : (∑ k ∈ others i j, slope (x i) (x k) v) ≤
      ∑ k ∈ others i j, (0.102 + 0.207 * cost (dist (x i) (x k))) := by
    refine sum_le_sum fun k hk => ?_
    have hki := (mem_erase.mp (mem_erase.mp hk).2).1
    exact slope_bound _ _ _ (hx.1.ne hki.symm) hv
      ((single_le_sum (f := fun l => cost (dist (x i) (x l)))
        (fun _ _ => cost_nonneg _) hk).trans hc)
  have hcard : (others i j).card ≤ 5 := by
    rw [others, card_erase_of_mem hj, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
    omega
  have hcard' : ((others i j).card : ℝ) ≤ 5 := by exact_mod_cast hcard
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hs
  change (∑ k ∈ others i j, slope (x i) (x k) v) + slope (x i) (x j) v = 0 at hb
  linarith only [hs, hc, hcard', hshort, hb]

private noncomputable def total (x : Fin n → Point) : ℝ :=
  ∑ p ∈ edges n, cost (dist (x p.1) (x p.2))

private lemma total_eq (x : Fin n → Point) (hx : IsOptimal x) (hn : 3 ≤ n) :
    total x = ((edges n).card : ℝ) + 3 * energy x := by
  let u := fun p : Fin n × Fin n => (dist (x p.1) (x p.2) ^ 6)⁻¹
  have hv : (∑ p ∈ edges n, u p) = 2 * ∑ p ∈ edges n, (u p)^2 := virial x hx hn
  have he : energy x = (∑ p ∈ edges n, (u p)^2) - ∑ p ∈ edges n, u p := by
    rw [flat_energy, sum_sub_distrib]
    rfl
  have ht : total x = ∑ p ∈ edges n, (9 * (u p)^2 - 6 * u p + 1) := by
    refine sum_congr rfl fun p _ => ?_
    unfold cost u
    ring
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul] at ht
  linarith only [ht, he, hv]

private lemma total_lower (x : Fin n → Point) (hx : IsOptimal x) (hn : n ≤ 7)
    (i j : Fin n) (hij : i ≠ j) (hd : dist (x i) (x j) ≤ 1) :
    8.7 < total x := by
  let f := fun p : Fin n × Fin n => cost (dist (x p.1) (x p.2))
  let s := (univ.erase i).image (edge i)
  let t := (others j i).image (edge j)
  have hdj : Disjoint s t := by
    refine disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨a, _, rfl⟩ := mem_image.mp hp
    obtain ⟨b, hb, he⟩ := mem_image.mp hq
    have hbi := (mem_erase.mp hb).1
    simp only [edge, min_def, max_def, Prod.mk.injEq] at he
    split_ifs at he <;> grind
  have hsub : s ∪ t ⊆ edges n := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp h
      exact edge_mem (mem_erase.mp hk).1
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp h
      exact edge_mem (mem_erase.mp (mem_erase.mp hk).2).1
  have hle : (∑ p ∈ s ∪ t, f p) ≤ total x :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => cost_nonneg _)
  rw [sum_union hdj] at hle
  have hf (a b : Fin n) : f (edge a b) = cost (dist (x a) (x b)) := by
    dsimp only [f]
    rw [edge_dist]
  unfold s t at hle
  rw [sum_image (edge_inj i).injOn, sum_image (edge_inj j).injOn] at hle
  simp only [hf] at hle
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
  rw [← sum_erase_add _ _ hj] at hle
  have hi := endpoint x hx hn i j hij hd
  have hj' := endpoint x hx hn j i hij.symm (by rw [dist_comm]; exact hd)
  unfold others at hi
  linarith only [hle, hi, hj', (short_edge _ _ (hx.1.ne hij) hd).1]

-- A regular octahedron and a rational approximation to a pentagonal bipyramid.
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private lemma trial6 :
    ∃ y : Fin 6 → Point, Function.Injective y ∧ energy y < -3 := by
  let y : Fin 6 → Point :=
    ![WithLp.toLp 2 ![4/5, 0, 0],
      WithLp.toLp 2 ![-4/5, 0, 0],
      WithLp.toLp 2 ![0, 4/5, 0],
      WithLp.toLp 2 ![0, -4/5, 0],
      WithLp.toLp 2 ![0, 0, 4/5],
      WithLp.toLp 2 ![0, 0, -4/5]]
  refine ⟨y, ?_, ?_⟩
  · intro i j hij
    have h := congrArg (fun v : Point => v.ofLp) hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | norm_num [y, funext_iff, Fin.forall_fin_succ] at h
  · have pairs : ((univ : Finset (Fin 6 × Fin 6)).filter fun p => p.1 < p.2) =
        {(0,1),(0,2),(0,3),(0,4),(0,5),
         (1,2),(1,3),(1,4),(1,5),
         (2,3),(2,4),(2,5),
         (3,4),(3,5),
         (4,5)} := by decide
    rw [flat_energy, pairs]
    have e (r : ℝ) : r ^ 6 = (r ^ 2) ^ 3 := by ring
    simp only [e, EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs]
    simp (disch := decide) only [sum_insert, sum_singleton]
    have h2 : y 2 = WithLp.toLp 2 ![0, 4/5, 0] := rfl
    have h3 : y 3 = WithLp.toLp 2 ![0, -4/5, 0] := rfl
    have h4 : y 4 = WithLp.toLp 2 ![0, 0, 4/5] := rfl
    have h5 : y 5 = WithLp.toLp 2 ![0, 0, -4/5] := rfl
    simp only [h2, h3, h4, h5]
    norm_num [Fin.sum_univ_succ, y]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private lemma trial7 :
    ∃ y : Fin 7 → Point, Function.Injective y ∧ energy y < -4.1 := by
  let y : Fin 7 → Point :=
    ![WithLp.toLp 2 ![22/23, 0, 0],
      WithLp.toLp 2 ![7/23, 21/23, 0],
      WithLp.toLp 2 ![7/23, -21/23, 0],
      WithLp.toLp 2 ![-18/23, 13/23, 0],
      WithLp.toLp 2 ![-18/23, -13/23, 0],
      WithLp.toLp 2 ![0, 0, 13/23],
      WithLp.toLp 2 ![0, 0, -13/23]]
  refine ⟨y, ?_, ?_⟩
  · intro i j hij
    have h := congrArg (fun v : Point => v.ofLp) hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | norm_num [y, funext_iff, Fin.forall_fin_succ] at h
  · have pairs : ((univ : Finset (Fin 7 × Fin 7)).filter fun p => p.1 < p.2) =
        {(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),
         (1,2),(1,3),(1,4),(1,5),(1,6),
         (2,3),(2,4),(2,5),(2,6),
         (3,4),(3,5),(3,6),
         (4,5),(4,6),
         (5,6)} := by decide
    rw [flat_energy, pairs]
    have e (r : ℝ) : r ^ 6 = (r ^ 2) ^ 3 := by ring
    simp only [e, EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs]
    simp (disch := decide) only [sum_insert, sum_singleton]
    have h2 : y 2 = WithLp.toLp 2 ![7/23, -21/23, 0] := rfl
    have h3 : y 3 = WithLp.toLp 2 ![-18/23, 13/23, 0] := rfl
    have h4 : y 4 = WithLp.toLp 2 ![-18/23, -13/23, 0] := rfl
    have h5 : y 5 = WithLp.toLp 2 ![0, 0, 13/23] := rfl
    have h6 : y 6 = WithLp.toLp 2 ![0, 0, -13/23] := rfl
    simp only [h2, h3, h4, h5, h6]
    norm_num [Fin.sum_univ_succ, y]

private lemma total_upper (x : Fin n → Point) (hx : IsOptimal x)
    (hn : 6 ≤ n) (hn' : n ≤ 7) : total x < 8.7 := by
  rw [total_eq x hx (by omega)]
  rcases (show n = 6 ∨ n = 7 by omega) with h | h
  · subst n
    obtain ⟨y, hy, he⟩ := trial6
    rw [show (edges 6).card = 15 by decide]
    norm_num
    linarith only [hx.2 y hy, he]
  · subst n
    obtain ⟨y, hy, he⟩ := trial7
    rw [show (edges 7).card = 21 by decide]
    norm_num
    linarith only [hx.2 y hy, he]

end LJSmall

open LJSmall

theorem OMA.solution : OMA.R_lennard_jones_cluster_minimal_pair_distance_R1_H1_R1.H1 := by
  intro n hn hn' S A B z hz _ hit hcrit
  by_contra! hmax
  have hn3 : 3 ≤ n := by omega
  have ha : 0 < A z := (best_scale z hz hn3).1
  have hb : 0 < B z := (best_scale z hz hn3).2.1
  let c := (2 * B z / A z) ^ ((1 : ℝ) / 6)
  have hc : 0 < c := by unfold c; positivity
  have hc6 : c ^ 6 = 2 * B z / A z := by
    unfold c
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 2 * B z / A z)]
    norm_num
  have hc1 : c ≤ 1 := by
    by_contra! h
    have hlt := one_lt_pow₀ h (by decide : (6 : ℕ) ≠ 0)
    rw [hc6, lt_div_iff₀ ha] at hlt
    linarith
  let x := fun i => c • z i
  have he : energy x = -((A z)^2 / B z) / 4 := by
    rw [scaling z c hc]
    change ((c ^ 6)⁻¹)^2 * B z - (c ^ 6)⁻¹ * A z = _
    rw [hc6]
    field_simp
    ring
  have hx : IsOptimal x := by
    refine ⟨(smul_right_injective _ hc.ne').comp hz, fun y hy => ?_⟩
    have hby : 0 < B y := (best_scale y hy hn3).2.1
    have hey : energy y = B y - A y := by
      rw [flat_energy, sum_sub_distrib]
    have hbest : -((A y)^2 / B y) / 4 ≤ B y - A y := by
      field_simp
      nlinarith only [sq_nonneg (A y - 2 * B y)]
    rw [he, hey]
    linarith only [hmax y hy, hbest]
  obtain ⟨p, hp, hp1⟩ := hit
  have hd : dist (x p.1) (x p.2) ≤ 1 := by
    rw [show x p.1 = c • z p.1 from rfl, show x p.2 = c • z p.2 from rfl,
      dist_smul₀, Real.norm_eq_abs, abs_of_pos hc, hp1, mul_one]
    exact hc1
  exact (total_upper x hx hn hn').not_ge
    (total_lower x hx hn' p.1 p.2 (mem_filter.mp hp).2.ne hd).le

import OMAReductions.R_Borsuk_borsuk_conjecture_four_R2
import Mathlib

/-!
# Four dimensions: two finite lattice certificates in the remaining radius band

Credit: @Antimony67. The parent split is due to @zxcipo753.

The two hypotheses have only an existential resolution parameter outside
finite integer tests. They may use different resolutions. Split at the
circumradius of a unit equilateral triangle. In the normalized box [0,2N]^4
let L be integer squared distance and P squared distance from its center.
Each test needs only color a vertex-critical candidate V on a shell of the
ball. All points have five far neighbors, and no open neighborhood contains
another. In addition the candidate must be compatible with at most five
near-contact points of the ball and integral approximate barycentric weights.
Keep the pairwise diameter restrictions including contacts throughout.

A displacement in each coordinate is rounded down with error in [0,1).
The difference of two such errors has magnitude at most one, so even for
a pair the distance error is at most two. This leaves a uniform unit gap
after lifting the threshold N-3. The additional moment condition comes
from rounding the contact weights as well as their positions.

The converse theorem certificates below deduces both finite tests from
the four-dimensional conjecture by a Hausdorff limit. Thus once the other
two radius regimes of the parent reduction are available, these finite
certificate problems together are equivalent to the full conjecture.
-/

namespace OMA.R_Borsuk_borsuk_conjecture_four_R2_H3_R2

open Metric Filter Topology
open scoped RealInnerProductSpace

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/Borsuk.borsuk_conjecture.four.R2.H3.R1.lean#L37-L67 (via LTS Wiki)
/-- Use four dimensions only for the five-point Helly witness. A closed ball
of radius 0.5549d would have squared radius strictly below 0.308d². -/
lemma support_points {s : Set (EuclideanSpace ℝ (Fin 4))} {d : ℝ} (hd : 0 < d)
    (hlo : ∀ (c : EuclideanSpace ℝ (Fin 4)) (q : ℝ), (∀ x ∈ s, dist x c ^ 2 ≤ q) →
      308 / 1000 * d ^ 2 ≤ q) :
    ∃ W : Finset (EuclideanSpace ℝ (Fin 4)), (↑W : Set _) ⊆ s ∧ W.card ≤ 5 ∧
      ∀ z, ∃ w ∈ W, 0.5549 * d < dist w z := by
  classical
  by_contra! h
  let F : s → Set (EuclideanSpace ℝ (Fin 4)) := fun x => closedBall x.val (0.5549*d)
  have hi : (⋂ x, F x).Nonempty := by
    apply Convex.helly_theorem_compact' (𝕜 := ℝ)
      (fun x => convex_closedBall _ _) (fun x => isCompact_closedBall _ _)
    intro I hI
    have hcard : I.card ≤ 5 := by simpa using hI
    let W := I.image (fun x => x.val)
    have hw : (↑W : Set _) ⊆ s := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact y.property
    obtain ⟨z, hz⟩ := h W hw (Finset.card_image_le.trans hcard)
    refine ⟨z, Set.mem_iInter.mpr fun x => Set.mem_iInter.mpr fun hx => ?_⟩
    rw [mem_closedBall, dist_comm]
    exact hz x.val (Finset.mem_image_of_mem _ hx)
  obtain ⟨z, hz⟩ := hi
  have hq := hlo z ((0.5549*d)^2) (by
    intro x hx
    have hxz : z ∈ closedBall x (0.5549*d) := Set.mem_iInter.mp hz ⟨x, hx⟩
    rw [mem_closedBall, dist_comm] at hxz
    exact pow_le_pow_left₀ dist_nonneg hxz 2)
  nlinarith [sq_pos_of_pos hd]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/Borsuk.borsuk_conjecture.four.R2.H3.R1.lean#L69-L98 (via LTS Wiki)
/-- A uniform bound on monochromatic distances for every finite subset
extends to a strict cover, even when the set is neither closed nor finite. -/
lemma finite_lift {s : Set (EuclideanSpace ℝ (Fin 4))} (hb : Bornology.IsBounded s)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < diam s)
    (test : ∀ t : Finset (EuclideanSpace ℝ (Fin 4)), (↑t : Set _) ⊆ s →
      ∃ f : EuclideanSpace ℝ (Fin 4) → Fin 5,
        ∀ x ∈ t, ∀ y ∈ t, f x = f y → dist x y ≤ r) :
    Borsuk.HasBorsukCover 5 s := by
  classical
  let η := (diam s - r) / 3
  have he : 0 < η := by unfold η; linarith
  obtain ⟨N, hN, hf, hcover⟩ :=
    exists_finite_cover_balls_of_isCompact_closure hb.isCompact_closure he
  obtain ⟨f, hcol⟩ := test hf.toFinset (by simpa using hN)
  let C := fun i => {x | ∃ y ∈ N, f y = i ∧ dist x y < η}
  refine ⟨C, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hcover hx)
    obtain ⟨hyn, hy'⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨f y, y, hyn, rfl, hy'⟩
  intro i
  have hp : ∀ x ∈ C i, ∀ y ∈ C i, dist x y ≤ r + 2*η := by
    rintro x ⟨a, ha, hai, hxa⟩ y ⟨b, hb', hbi, hyb⟩
    have hab := hcol a (hf.mem_toFinset.mpr ha) b (hf.mem_toFinset.mpr hb') (hai.trans hbi.symm)
    linarith [dist_triangle x a y, dist_triangle a b y, dist_comm b y]
  apply lt_of_le_of_lt (ediam_le_of_forall_dist_le hp)
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (show 0 ≤ r + 2*η by positivity) |>.mpr
    (show r + 2*η < diam s by unfold η; linarith) |>.trans_le (by
      rw [diam]
      exact ENNReal.ofReal_toReal_le)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/Borsuk.borsuk_conjecture.four.R2.H3.R1.lean#L214-L267 (via LTS Wiki)
theorem min_ball (s : Finset (EuclideanSpace ℝ (Fin 4))) (hs : s.Nonempty) :
    ∃ c : (EuclideanSpace ℝ (Fin 4)), ∃ R : ℝ, (∀ x ∈ s, dist x c ≤ R) ∧
      (∀ y : (EuclideanSpace ℝ (Fin 4)), ∃ x ∈ s, R ≤ dist x y) ∧
      c ∈ convexHull ℝ {x | x ∈ s ∧ dist x c = R} := by
  let f (z : (EuclideanSpace ℝ (Fin 4))) := s.sup' hs (fun x => dist x z)
  have hc : Continuous f :=
    Continuous.finset_sup'_apply (f := fun x z : (EuclideanSpace ℝ (Fin 4)) => dist x z) hs
      (fun _ _ => continuous_const.dist continuous_id)
  have ge (x) (hx : x ∈ s) (z : (EuclideanSpace ℝ (Fin 4))) : dist x z ≤ f z :=
    Finset.le_sup' (fun x => dist x z) hx
  obtain ⟨a,ha⟩ := hs
  have hn : a ∈ closedBall a (f a) := mem_closedBall.mpr (ge a ha a)
  obtain ⟨c,_,hm⟩ := (isCompact_closedBall a (f a)).exists_isMinOn ⟨a,hn⟩ hc.continuousOn
  have opt (y : (EuclideanSpace ℝ (Fin 4))) : ∃ x ∈ s, f c ≤ dist x y := by
    by_cases hy : y ∈ closedBall a (f a)
    · obtain ⟨x,hx,he⟩ := Finset.exists_mem_eq_sup' (show s.Nonempty from ⟨a,ha⟩) (fun x => dist x y)
      exact ⟨x,hx,(hm hy).trans_eq he⟩
    · rw [mem_closedBall, dist_comm] at hy
      exact ⟨a,ha,(hm hn).trans (le_of_not_ge hy)⟩
  refine ⟨c,f c,fun x hx => ge x hx c,opt,?_⟩
  let T : Set (EuclideanSpace ℝ (Fin 4)) := {x | x ∈ s ∧ dist x c = f c}
  obtain ⟨b,hb,he⟩ := opt c
  have hbT : b ∈ T := ⟨hb,le_antisymm (ge b hb c) he⟩
  have fin : T.Finite := s.finite_toSet.subset fun _ hx => hx.1
  have cv := convex_convexHull ℝ T
  obtain ⟨p,hp,hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨b,subset_convexHull ℝ T hbT⟩ (fin.isCompact_convexHull ℝ).isComplete cv c
  by_contra bad
  have hcp : 0 < ‖c-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by rintro rfl; exact bad hp))
  let y (t : ℝ) := (1-t) • c + t • p
  have shrink : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ (s : Set (EuclideanSpace ℝ (Fin 4))), dist x (y t) < f c := by
    refine s.finite_toSet.eventually_all.mpr fun x hx => ?_
    rcases (ge x hx c).lt_or_eq with lt|eq
    · have hc' : Continuous (fun t => dist x (y t)) := by unfold y; fun_prop
      exact (hc'.continuousWithinAt.eventually (gt_mem_nhds (by simpa [y] using lt)))
    have proj := (norm_eq_iInf_iff_real_inner_le_zero cv hp).mp hmin x
      (subset_convexHull ℝ T ⟨hx,eq⟩)
    have smaller : dist x p < f c := by
      have he : ‖c-x‖^2 = ‖c-p‖^2 - 2 * ⟪c-p,x-p⟫ + ‖x-p‖^2 := by
        rw [← norm_sub_sq_real, sub_sub_sub_cancel_right]
      rw [← eq, dist_comm x c, dist_eq_norm, dist_eq_norm]
      nlinarith [norm_nonneg (c-x)]
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht hu
    change 0 < t at ht
    change t < 1 at hu
    rw [dist_eq_norm, show x-y t = (1-t) • (x-c) + t • (x-p) by unfold y; module]
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (sub_nonneg.mpr hu.le),
      ← dist_eq_norm, ← dist_eq_norm, eq]
    nlinarith
  obtain ⟨t,ht⟩ := shrink.exists
  obtain ⟨x,hx,le⟩ := opt (y t)
  exact (ht x hx).not_ge le

-- Generic integer version of the deletion argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/Borsuk.borsuk_conjecture.four.R2.H3.R1.lean#L132-L190 (via LTS Wiki)

section Graph
variable {E : Type*} {s : Finset E} {r : ℤ} {D : E → E → ℤ}

/-- If a five-coloring of a vertex deletion omits a color on the neighbors,
it extends over the deleted vertex. -/
lemma forced_colors (hr : 0 ≤ r) (hself : ∀ x, D x x = 0) (hsymm : ∀ x y, D x y = D y x)
    (bad : ¬ ∃ f : E → Fin 5, ∀ x ∈ s, ∀ y ∈ s, f x = f y → D x y ≤ r)
    (x : E) (f : E → Fin 5)
    (hf : ∀ u ∈ s, ∀ v ∈ s, u ≠ x → v ≠ x → f u = f v → D u v ≤ r) :
    ∀ i, ∃ y ∈ s, r < D x y ∧ f y = i := by
  classical
  intro i
  by_contra h
  have hs : ∀ y ∈ s, f y = i → D x y ≤ r := by
    intro y hy hi
    exact le_of_not_gt fun hy' => h ⟨y, hy, hy', hi⟩
  apply bad
  refine ⟨fun z => if z = x then i else f z, ?_⟩
  intro u hu v hv heq
  by_cases hux : u = x
  · subst u
    by_cases hvx : v = x
    · simpa [hvx, hself]
    · exact hs v hv (by simpa [hvx, hself] using heq.symm)
  by_cases hvx : v = x
  · subst v
    rw [hsymm]
    exact hs u hu (by simpa [hux] using heq)
  exact hf u hu v hv hux hvx (by simpa [hux, hvx] using heq)

/-- A vertex-critical obstruction has at least five neighbors at every
vertex, and its open neighborhoods form an antichain. -/
lemma critical_graph (hr : 0 ≤ r) (hself : ∀ x, D x x = 0) (hsymm : ∀ x y, D x y = D y x)
    (bad : ¬ ∃ f : E → Fin 5, ∀ x ∈ s, ∀ y ∈ s, f x = f y → D x y ≤ r)
    (minimal : ∀ t ⊂ s, ∃ f : E → Fin 5, ∀ x ∈ t, ∀ y ∈ t, f x = f y → D x y ≤ r) :
    ∀ x ∈ s,
      (∃ g : Fin 5 → E, Function.Injective g ∧ ∀ i, g i ∈ s ∧ r < D x (g i)) ∧
      (∀ y ∈ s, x ≠ y → ∃ z ∈ s, r < D x z ∧ D y z ≤ r) := by
  classical
  intro x hx
  obtain ⟨f, hf⟩ := minimal (s.erase x) (Finset.erase_ssubset hx)
  have hcol := forced_colors hr hself hsymm bad x f (fun u hu v hv hu' hv' =>
    hf u (Finset.mem_erase.mpr ⟨hu', hu⟩) v (Finset.mem_erase.mpr ⟨hv', hv⟩))
  constructor
  · choose g hg hgf using hcol
    refine ⟨g, ?_, fun i => ⟨hg i, (hgf i).1⟩⟩
    intro i j hij
    exact (hgf i).2.symm.trans ((congrArg f hij).trans (hgf j).2)
  · intro y hy hne
    obtain ⟨z, hz, hxz, hzy⟩ := hcol (f y)
    have hzx : z ≠ x := by
      intro h
      rw [h, hself] at hxz
      linarith
    exact ⟨z, hz, hxz, hf y (Finset.mem_erase.mpr ⟨hne.symm, hy⟩)
      z (Finset.mem_erase.mpr ⟨hzx, hz⟩) hzy.symm⟩

end Graph



/-- A critical obstruction can be sought on a subset of the image,
without ever enlarging any pairwise distance. -/
theorem use_critical {E : Type*} (D : E → E → ℤ) (r : ℤ)
    (hr : 0 ≤ r) (hself : ∀ x, D x x = 0) (hsymm : ∀ x y, D x y = D y x)
    (A : Finset E) (test : ∀ V ⊆ A,
      (∀ T ⊂ V, ∃ c : E → Fin 5, ∀ x ∈ T, ∀ y ∈ T, c x = c y → D x y ≤ r) →
      (∀ x ∈ V,
        (∃ g : Fin 5 → E, Function.Injective g ∧ ∀ i, g i ∈ V ∧ r < D x (g i)) ∧
        (∀ y ∈ V, x ≠ y → ∃ z ∈ V, r < D x z ∧ D y z ≤ r)) →
      ∃ c : E → Fin 5, ∀ x ∈ V, ∀ y ∈ V, c x = c y → D x y ≤ r) :
    ∃ c : E → Fin 5, ∀ x ∈ A, ∀ y ∈ A, c x = c y → D x y ≤ r := by
  classical
  suffices h : ∀ V ⊆ A, ∃ c : E → Fin 5,
      ∀ x ∈ V, ∀ y ∈ V, c x = c y → D x y ≤ r from h A (Finset.Subset.refl _)
  intro V
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    intro hv
    have hm : ∀ T ⊂ V, ∃ c : E → Fin 5, ∀ x ∈ T, ∀ y ∈ T, c x = c y → D x y ≤ r :=
      fun T hT => ih T hT (Finset.Subset.trans hT.1 hv)
    by_contra h
    exact h (test V hv hm (critical_graph hr hself hsymm h hm))

section Moments

variable {N m n : ℕ}

set_option maxHeartbeats 500000 in
/-- In scaled coordinates every individual contact weight satisfies a
distance moment bound. Here the diameter bound is N, not necessarily one.
Compare BorsukSix.ContactSimplex.contact_radius_sq_le_weight_bound.
-/
theorem weight_bound {p : Fin n → EuclideanSpace ℝ (Fin 4)} {w : Fin n → ℝ} {r : ℝ}
    (hp : ∀ i, ‖p i‖ = r) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (hc : ∑ i, w i • p i = 0)
    (hdiam : ∀ i j, dist (p i) (p j) ≤ (N : ℝ)) (i : Fin n) :
    2 * r^2 + w i * (N : ℝ)^2 ≤ (N : ℝ)^2 := by
  have h0 : ∑ j, w j * ⟪p i, p j⟫ = 0 := by
    have h' := congrArg (fun y => ⟪p i, y⟫) hc
    simpa only [inner_sum, real_inner_smul_right, inner_zero_right] using h'
  have he : ∑ j, w j * dist (p i) (p j)^2 = 2*r^2 := by
    calc
      _ = ∑ j, (w j * (2*r^2) - 2 * (w j * ⟪p i, p j⟫)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [dist_eq_norm, norm_sub_sq_real, hp, hp]
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hs, h0]; ring
  have hu : ∑ j, w j * dist (p i) (p j)^2 ≤
      ∑ j, (w j * (N : ℝ)^2 - if j = i then w i * (N : ℝ)^2 else 0) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : j = i
    · simp [hij]
    rw [if_neg hij, sub_zero]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hdiam i j) 2) (hw j)
  rw [he, Finset.sum_sub_distrib, ← Finset.sum_mul, hs] at hu
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, one_mul] at hu
  linarith

set_option maxHeartbeats 500000 in
/-- The sum deficit is at most the number of anchors. -/
theorem round_mass (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (N : ℕ) :
    (∑ i, ⌊(N : ℝ)*w i⌋₊) ≤ N ∧ N ≤ (∑ i, ⌊(N : ℝ)*w i⌋₊) + n := by
  have he : (∑ i, (N : ℝ)*w i) = N := by rw [← Finset.mul_sum, hs, mul_one]
  have hu : ∑ i, (⌊(N : ℝ)*w i⌋₊ : ℝ) ≤ N :=
    (Finset.sum_le_sum fun i _ => Nat.floor_le
      (mul_nonneg (Nat.cast_nonneg N) (hw i))).trans_eq he
  have hl : (N : ℝ) ≤ (∑ i, (⌊(N : ℝ)*w i⌋₊ : ℝ)) + n := by
    calc
      _ = _ := he.symm
      _ ≤ ∑ i : Fin n, ((⌊(N : ℝ)*w i⌋₊ : ℝ) + 1) :=
        Finset.sum_le_sum fun i _ => (Nat.lt_floor_add_one _).le
      _ = _ := by simp [Finset.sum_add_distrib]
  exact ⟨by exact_mod_cast hu, by exact_mod_cast hl⟩

set_option maxHeartbeats 600000 in
/-- Coordinate form of first-moment control. We pay at most N for
rounding all positions and at most nN for rounding the masses. -/
theorem round_moment (p w : Fin n → ℝ) (a : Fin n → ℤ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hc : ∑ i, w i * p i = 0)
    (hround : ∀ i, (a i : ℝ) ≤ p i ∧ p i < (a i : ℝ) + 1)
    (hbox : ∀ i, |p i| ≤ (N : ℝ)) (hn : n ≤ 5) :
    |∑ i, (⌊(N : ℝ)*w i⌋₊ : ℤ) * a i| ≤ 6 * (N : ℤ) := by
  let u (i) : ℝ := ⌊(N : ℝ)*w i⌋₊
  have hx (i) : 0 ≤ u i := Nat.cast_nonneg _
  have h₁ (i) : u i ≤ N*w i := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hw i))
  have h₂ (i) : N*w i < u i + 1 := Nat.lt_floor_add_one _
  have hp (i) : |u i * (a i : ℝ) - N * (w i * p i)| ≤ u i + N := by
    have ha : |(a i : ℝ) - p i| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(hround i).1, (hround i).2]
    have hb : |u i - N * w i| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [h₁ i, h₂ i]
    calc
      _ = |u i * ((a i : ℝ) - p i) + (u i - N * w i) * p i| := by congr 1; ring
      _ ≤ |u i * ((a i : ℝ) - p i)| + |(u i - N * w i) * p i| := abs_add_le _ _
      _ ≤ u i * 1 + 1 * (N : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hx i)]
        exact add_le_add (mul_le_mul_of_nonneg_left ha (hx i))
          (mul_le_mul hb (hbox i) (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  have hu : (∑ i, u i) ≤ (N : ℝ) := by
    refine (Finset.sum_le_sum (fun i _ => h₁ i)).trans ?_
    rw [← Finset.mul_sum, hs, mul_one]
  have h : |∑ i, u i * (a i : ℝ)| ≤ 6*(N : ℝ) := by
    have h' := (Finset.abs_sum_le_sum_abs
      (fun i => u i * (a i : ℝ) - N * (w i * p i)) Finset.univ).trans
      (Finset.sum_le_sum fun i _ => hp i)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hc, mul_zero, sub_zero,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h'
    have hn' : (n : ℝ) ≤ 5 := by exact_mod_cast hn
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  dsimp only [u] at h
  exact_mod_cast h

end Moments


section Box

variable {N m n : ℕ}

-- Pairwise rounding estimate from our general cardinality test, specialized to dimension four.
-- Source: https://github.com/Antimony67/open-math-agents/blob/b61c0c475eaf7bf0eaf57f4d2aa33467a86f3d95/reductions/mo-196319.R2.lean
theorem rounding_dist (x y a b : EuclideanSpace ℝ (Fin 4))
    (hx : ∀ i, a i ≤ x i ∧ x i < a i + 1)
    (hy : ∀ i, b i ≤ y i ∧ y i < b i + 1) :
    |dist x y - dist a b| ≤ 2 := by
  have h : dist (x-a) (y-b) ^ 2 ≤ (2 : ℝ)^2 := by
    rw [EuclideanSpace.dist_sq_eq]
    calc
      _ ≤ ∑ _i : Fin 4, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        change dist (x i - a i) (y i - b i) ^ 2 ≤ 1
        rw [Real.dist_eq, sq_abs]
        have h₁ : -1 ≤ (x i - a i) - (y i - b i) := by linarith [(hx i).1, (hy i).2]
        have h₂ : (x i - a i) - (y i - b i) ≤ 1 := by linarith [(hx i).2, (hy i).1]
        nlinarith
      _ ≤ (2 : ℝ)^2 := by norm_num
  have h' : |dist x y - dist a b| ≤ dist (x-a) (y-b) := by
    simpa only [sub_eq_add_neg, dist_neg_neg] using abs_dist_sub_le_dist_add_add x (-a) y (-b)
  exact h'.trans (le_of_sq_le_sq h (by norm_num))

theorem box_sq (x y : Fin 4 → Fin (2*N+1)) :
    dist (WithLp.toLp 2 (fun i => ((x i).val : ℝ) - N) : EuclideanSpace ℝ (Fin 4))
      (WithLp.toLp 2 (fun i => ((y i).val : ℝ) - N)) ^ 2 =
    ((∑ i, (((x i).val : ℤ) - (y i).val)^2 : ℤ) : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  change dist (((x i).val : ℝ) - N) (((y i).val : ℝ) - N) ^ 2 = _
  rw [dist_sub_right, Real.dist_eq, sq_abs]
  simp only [Int.cast_pow, Int.cast_sub, Int.cast_natCast]

theorem box_norm (x : Fin 4 → Fin (2*N+1)) :
    ‖(WithLp.toLp 2 (fun i => ((x i).val : ℝ) - N) : EuclideanSpace ℝ (Fin 4))‖ ^ 2 =
    ((∑ i, (((x i).val : ℤ) - N)^2 : ℤ) : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (((x i).val : ℝ) - N) ^ 2 = _
  simp only [Int.cast_pow, Int.cast_sub, Int.cast_natCast]

theorem round_point (x : EuclideanSpace ℝ (Fin 4)) (hx : ‖x‖ ≤ (N : ℝ)) :
    ∃ g : Fin 4 → Fin (2*N+1),
      ∀ j, ((g j).val : ℝ) - N ≤ x j ∧ x j < ((g j).val : ℝ) - N + 1 := by
  have hb (j) : 0 ≤ x j + N ∧ x j + N ≤ (↑(2*N : ℕ) : ℝ) := by
    have h := (PiLp.norm_apply_le x j).trans hx
    rw [Real.norm_eq_abs, abs_le] at h
    push_cast
    constructor <;> linarith [h.1,h.2]
  refine ⟨fun j => ⟨⌊x j + N⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (hb j).2)⟩, ?_⟩
  intro j
  change (⌊x j + N⌋₊ : ℝ) - N ≤ x j ∧ x j < (⌊x j + N⌋₊ : ℝ) - N + 1
  constructor <;> linarith [Nat.floor_le (hb j).1, Nat.lt_floor_add_one (x j + N)]

theorem anchor_data {p : Fin n → EuclideanSpace ℝ (Fin 4)} {w : Fin n → ℝ}
    {r : ℝ} (hn : n ≤ 5) (hr : r ≤ N) (hm : (m : ℝ) ≤ r)
    (hp : ∀ i, ‖p i‖ = r) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (hc : ∑ i, w i • p i = 0)
    (hd : ∀ i j, dist (p i) (p j) ≤ (N : ℝ))
    (a : Fin n → Fin 4 → Fin (2*N+1))
    (ha : ∀ i j, ((a i j).val : ℝ) - N ≤ p i j ∧ p i j < ((a i j).val : ℝ) - N + 1) :
    ∃ u : Fin n → ℕ,
      (∑ i, u i) ≤ N ∧ N ≤ (∑ i, u i) + n ∧
      (∀ i, 2*m^2 + N*u i ≤ N^2) ∧
      ∀ j : Fin 4, |∑ i, (u i : ℤ) * (((a i j).val : ℤ) - N)| ≤ 6*(N : ℤ) := by
  refine ⟨fun i => ⌊(N : ℝ)*w i⌋₊, (round_mass w hw hs N).1,
    (round_mass w hw hs N).2, ?_, ?_⟩
  · intro i
    have hwi := weight_bound hp hw hs hc hd i
    have hm' := pow_le_pow_left₀ (Nat.cast_nonneg m) hm 2
    have hu := mul_le_mul_of_nonneg_left
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (hw i))) (Nat.cast_nonneg N)
    have hg : 2*(m : ℝ)^2 + N * (⌊(N : ℝ)*w i⌋₊ : ℝ) ≤ (N : ℝ)^2 := by
      linarith only [hwi, hm', hu]
    exact_mod_cast hg
  · intro j
    have hz : (∑ i, w i * p i j) = 0 := by
      have h' := congrArg (EuclideanSpace.projₗ (𝕜 := ℝ) j) hc
      rw [map_sum, map_zero] at h'
      exact h'
    refine round_moment (fun i => p i j) w (fun i => ((a i j).val : ℤ) - N)
      hw hs hz ?_ ?_ hn
    · intro i
      simpa only [Int.cast_sub, Int.cast_natCast] using ha i j
    · intro i
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (p i) j).trans ((hp i).le.trans hr)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
/-- At a prescribed resolution, the critical lattice test gives a
five-coloring on all normalized points with a gap of one. -/
theorem shell_color (hN : 1000 ≤ N) (hm : 2 ≤ m) (hu : m+6 ≤ N)
    (s : Finset (EuclideanSpace ℝ (Fin 4))) (r : ℝ)
    (h₁ : (m : ℝ) ≤ r) (h₂ : r < (m : ℝ)+1)
    (hb : ∀ x ∈ s, ‖x‖ ≤ r)
    (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ (N : ℝ))
    (p : Fin n → EuclideanSpace ℝ (Fin 4)) (w : Fin n → ℝ)
    (hn : n ≤ 5) (hp : ∀ i, p i ∈ s ∧ ‖p i‖ = r)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hc : ∑ i, w i • p i = 0)
    (paint :
      let G := Fin 4 → Fin (2*N+1)
      let L : G → G → ℤ := fun x y => ∑ j, (((x j).val : ℤ) - (y j).val)^2
      let P : G → ℤ := fun x => ∑ j, (((x j).val : ℤ) - N)^2
      let b := ((N : ℤ)-3)^2
      ∀ n : ℕ, n ≤ 5 → ∀ a : Fin n → G, ∀ u : Fin n → ℕ,
        (∑ i, u i) ≤ N → N ≤ (∑ i, u i) + n →
        (∀ i, 2*m^2 + N*u i ≤ N^2) →
        (∀ j : Fin 4, |∑ i, (u i : ℤ) * (((a i j).val : ℤ) - N)| ≤ 6*(N : ℤ)) →
        (∀ i, ((m : ℤ)-2)^2 ≤ P (a i)) →
        ∀ V : Finset G,
          let S := V ∪ Finset.univ.image a
          (∀ x ∈ S, P x ≤ ((m : ℤ)+3)^2) →
          (∀ x ∈ S, ∀ y ∈ S, L x y ≤ ((N : ℤ)+2)^2) →
          (∀ x ∈ V, ((N : ℤ)-m-6)^2 ≤ P x) →
          (∀ T ⊂ V, ∃ c : G → Fin 5, ∀ x ∈ T, ∀ y ∈ T, c x = c y → L x y ≤ b) →
          (∀ x ∈ V,
            (∃ g : Fin 5 → G, Function.Injective g ∧ ∀ i, g i ∈ V ∧ b < L x (g i)) ∧
            (∀ y ∈ V, x ≠ y → ∃ z ∈ V, b < L x z ∧ L y z ≤ b)) →
          ∃ c : G → Fin 5, ∀ x ∈ V, ∀ y ∈ V, c x = c y → L x y ≤ b) :
    ∃ c : EuclideanSpace ℝ (Fin 4) → Fin 5,
      ∀ x ∈ s, ∀ y ∈ s, c x = c y → dist x y ≤ (N : ℝ)-1 := by
  classical
  let G := Fin 4 → Fin (2*N+1)
  let L : G → G → ℤ := fun x y => ∑ j, (((x j).val : ℤ) - (y j).val)^2
  let P : G → ℤ := fun x => ∑ j, (((x j).val : ℤ) - N)^2
  let b := ((N : ℤ)-3)^2
  let g : G → EuclideanSpace ℝ (Fin 4) :=
    fun u => WithLp.toLp 2 fun j => ((u j).val : ℝ) - N
  have hL (x y : G) : dist (g x) (g y)^2 = (L x y : ℝ) := box_sq x y
  have hP (x : G) : ‖g x‖^2 = (P x : ℝ) := box_norm x
  have hmb : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hmu : (m : ℝ)+6 ≤ N := by exact_mod_cast hu
  have hN' : (1000 : ℝ) ≤ N := by exact_mod_cast hN
  have hr : r ≤ (N : ℝ) := by linarith
  choose! q hq using fun x (hx : x ∈ s) => round_point x ((hb x hx).trans hr)
  have hdist (x) (hx : x ∈ s) (y) (hy : y ∈ s) :
      |dist x y - dist (g (q x)) (g (q y))| ≤ 2 :=
    rounding_dist _ _ _ _ (hq x hx) (hq y hy)
  have hnorm (x) (hx : x ∈ s) : |‖x‖ - ‖g (q x)‖| ≤ 2 := by
    simpa only [dist_zero_right] using
      rounding_dist x 0 (g (q x)) 0 (hq x hx) (by intro i; simp)
  let a : Fin n → G := q ∘ p
  obtain ⟨u, hus, hul, huw, hum⟩ := anchor_data hn hr h₁ (p := p) (w := w)
    (fun i => (hp i).2) hw hs hc (fun i j => hd _ (hp i).1 _ (hp j).1)
    a (fun i => hq (p i) (hp i).1)
  have hac (i) : ((m : ℤ)-2)^2 ≤ P (a i) := by
    have hx := (abs_le.mp (hnorm _ (hp i).1)).2
    rw [(hp i).2] at hx
    have hy : (m : ℝ)-2 ≤ ‖g (a i)‖ := by change _ ≤ ‖g (q (p i))‖; linarith
    have he := pow_le_pow_left₀ (sub_nonneg.mpr hmb) hy 2
    rw [hP] at he
    exact_mod_cast he
  let A := s.image q
  have hbound (x) (hx : x ∈ A) : ‖g x‖ ≤ (m : ℝ)+3 := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    linarith [(abs_le.mp (hnorm _ hy)).1, hb _ hy]
  have hub (x) (hx : x ∈ A) : P x ≤ ((m : ℤ)+3)^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hbound x hx) 2
    rw [hP] at h
    exact_mod_cast h
  have hd' (x) (hx : x ∈ A) (y) (hy : y ∈ A) : L x y ≤ ((N : ℤ)+2)^2 := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    have h : dist (g (q v)) (g (q z)) ≤ (N : ℝ)+2 := by
      linarith [(abs_le.mp (hdist v hv z hz)).1,hd v hv z hz]
    have h' := pow_le_pow_left₀ dist_nonneg h 2
    rw [hL] at h'
    exact_mod_cast h'
  have hself (x) : L x x = 0 := by simp [L]
  have hsymm (x y) : L x y = L y x := by
    simp only [L]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hpaint : ∃ c : G → Fin 5, ∀ x ∈ A, ∀ y ∈ A, c x = c y → L x y ≤ b := by
    apply use_critical L b (sq_nonneg _) hself hsymm
    intro V hv hmin hcrit
    have hsub : V ∪ Finset.univ.image a ⊆ A := by
      apply Finset.union_subset hv
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image_of_mem q (hp i).1
    refine paint n hn a u hus hul huw hum hac V
      (fun x hx => hub _ (hsub hx))
      (fun x hx y hy => hd' _ (hsub hx) _ (hsub hy)) ?_ hmin hcrit
    intro x hx
    obtain ⟨f, _, hf⟩ := (hcrit x hx).1
    obtain ⟨hy, he⟩ := hf 0
    have hfar : ((N : ℝ)-3)^2 < (L x (f 0) : ℝ) := by
      dsimp only [b] at he
      exact_mod_cast he
    rw [← hL] at hfar
    have hfar' : (N : ℝ)-3 < dist (g x) (g (f 0)) := by
      by_contra! hn'
      exact hfar.not_ge (pow_le_pow_left₀ dist_nonneg hn' 2)
    have htri : dist (g x) (g (f 0)) ≤ ‖g x‖ + ‖g (f 0)‖ := by
      simpa only [dist_zero_right] using dist_triangle_right (g x) (g (f 0)) 0
    have hh : (N : ℝ)-m-6 ≤ ‖g x‖ := by linarith [hbound _ (hv hy)]
    have he' := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ (N : ℝ)-m-6) hh 2
    rw [hP] at he'
    change ((N : ℤ)-m-6)^2 ≤ P x
    exact_mod_cast he'
  obtain ⟨c, hcol⟩ := hpaint
  refine ⟨c ∘ q, ?_⟩
  intro x hx y hy he
  have hl := hcol _ (Finset.mem_image_of_mem q hx) _ (Finset.mem_image_of_mem q hy) he
  dsimp only [b] at hl
  have hl' : (L (q x) (q y) : ℝ) ≤ ((N : ℝ)-3)^2 := by exact_mod_cast hl
  rw [← hL] at hl'
  have hlen := le_of_sq_le_sq hl' (show (0 : ℝ) ≤ (N : ℝ)-3 by linarith)
  linarith [(abs_le.mp (hdist x hx y hy)).2]

end Box


set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
/-- Convert a real minimum ball with its contacts into one instance of
the integer test. The side of the split is decided before choosing N. -/
theorem anchored_lift {N : ℕ} {d r : ℝ} (hd : 0 < d) (hN : 1000 ≤ N)
    (s : Finset (EuclideanSpace ℝ (Fin 4))) (c : EuclideanSpace ℝ (Fin 4))
    (hlo : 0.5549 * d < r) (hhi : 1000*r^2 < 381*d^2)
    (hcover : ∀ x ∈ s, dist x c ≤ r)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ d)
    (hcontact : c ∈ convexHull ℝ {x | x ∈ s ∧ dist x c = r})
    (test :
      ∀ m : ℕ, 5549*N < 10000*(m+1) → 1000*m^2 < 381*N^2 →
        (3*r^2 ≤ d^2 ∧ 3*m^2 ≤ N^2 ∨ d^2 < 3*r^2 ∧ N^2 < 3*(m+1)^2) →
        let G := Fin 4 → Fin (2*N+1)
        let L : G → G → ℤ := fun x y => ∑ j, (((x j).val : ℤ) - (y j).val)^2
        let P : G → ℤ := fun x => ∑ j, (((x j).val : ℤ) - N)^2
        let b := ((N : ℤ)-3)^2
        ∀ n : ℕ, n ≤ 5 → ∀ a : Fin n → G, ∀ u : Fin n → ℕ,
          (∑ i, u i) ≤ N → N ≤ (∑ i, u i) + n →
          (∀ i, 2*m^2 + N*u i ≤ N^2) →
          (∀ j : Fin 4, |∑ i, (u i : ℤ) * (((a i j).val : ℤ) - N)| ≤ 6*(N : ℤ)) →
          (∀ i, ((m : ℤ)-2)^2 ≤ P (a i)) →
          ∀ V : Finset G,
            let S := V ∪ Finset.univ.image a
            (∀ x ∈ S, P x ≤ ((m : ℤ)+3)^2) →
            (∀ x ∈ S, ∀ y ∈ S, L x y ≤ ((N : ℤ)+2)^2) →
            (∀ x ∈ V, ((N : ℤ)-m-6)^2 ≤ P x) →
            (∀ T ⊂ V, ∃ c : G → Fin 5, ∀ x ∈ T, ∀ y ∈ T, c x = c y → L x y ≤ b) →
            (∀ x ∈ V,
              (∃ g : Fin 5 → G, Function.Injective g ∧ ∀ i, g i ∈ V ∧ b < L x (g i)) ∧
              (∀ y ∈ V, x ≠ y → ∃ z ∈ V, b < L x z ∧ L y z ≤ b)) →
            ∃ c : G → Fin 5, ∀ x ∈ V, ∀ y ∈ V, c x = c y → L x y ≤ b) :
    ∃ f : EuclideanSpace ℝ (Fin 4) → Fin 5,
      ∀ x ∈ s, ∀ y ∈ s, f x = f y → dist x y ≤ ((N : ℝ)-1)/(N/d) := by
  classical
  obtain ⟨ι,fi,p₀,w₀,hp₀,hi,hpos,hsm,hbar⟩ := eq_pos_convex_span_of_mem_convexHull hcontact
  let n := Fintype.card ι
  have hn : n ≤ 5 := by
    apply hi.card_le_finrank_succ.trans
    simpa using Nat.succ_le_succ (Submodule.finrank_le (vectorSpan ℝ (Set.range p₀)))
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let p := p₀ ∘ e
  let w := w₀ ∘ e
  have he : ∀ i, p i ∈ s ∧ dist (p i) c = r := fun i => hp₀ ⟨e i, rfl⟩
  have hw : ∀ i, 0 ≤ w i := fun i => (hpos (e i)).le
  have hs : ∑ i, w i = 1 := (e.sum_comp w₀).trans hsm
  have hc : ∑ i, w i • p i = c := (e.sum_comp (fun i => w₀ i • p₀ i)).trans hbar
  let l := (N : ℝ)/d
  have hN' : (1000 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 < l := div_pos (by linarith) hd
  have hld : l*d = N := div_mul_cancel₀ _ hd.ne'
  have hld₂ : l^2*d^2 = (N : ℝ)^2 := by rw [← mul_pow,hld]
  let ρ := l*r
  let m := ⌊ρ⌋₊
  have hρ : 0.5549 * N < ρ := by
    dsimp only [ρ]
    linarith only [mul_lt_mul_of_pos_left hlo hl,hld]
  have hρ' : 1000*ρ^2 < 381*(N : ℝ)^2 := by
    dsimp only [ρ]
    linarith only [mul_lt_mul_of_pos_left hhi (sq_pos_of_pos hl), hld₂]
  have hpρ : 0 ≤ ρ := by linarith
  have h₁ : (m : ℝ) ≤ ρ := Nat.floor_le hpρ
  have h₂ : ρ < (m : ℝ)+1 := Nat.lt_floor_add_one _
  have hm₁ : 5549*N < 10000*(m+1) := by
    have : 5549*(N : ℝ) < 10000*((m : ℝ)+1) := by linarith
    exact_mod_cast this
  have hm2 : (m : ℝ)^2 ≤ ρ^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2
  have hm₂ : 1000*m^2 < 381*N^2 := by
    have : 1000*(m : ℝ)^2 < 381*(N : ℝ)^2 := by linarith
    exact_mod_cast this
  have hmc : 3*r^2 ≤ d^2 ∧ 3*m^2 ≤ N^2 ∨ d^2 < 3*r^2 ∧ N^2 < 3*(m+1)^2 := by
    rcases le_or_gt (3*r^2) (d^2) with le | lt
    · left
      refine ⟨le, ?_⟩
      have h : 3*(m : ℝ)^2 ≤ (N : ℝ)^2 := by
        dsimp only [ρ] at hm2
        linarith only [hm2, mul_le_mul_of_nonneg_left le (sq_nonneg l),hld₂]
      exact_mod_cast h
    · right
      refine ⟨lt, ?_⟩
      have h : (N : ℝ)^2 < 3*((m : ℝ)+1)^2 := by
        have hu := pow_le_pow_left₀ hpρ h₂.le 2
        dsimp only [ρ] at hu
        linarith only [hu, mul_lt_mul_of_pos_left lt (sq_pos_of_pos hl),hld₂]
      exact_mod_cast h
  have hm₃ : m+6 ≤ N := by
    have : (m : ℝ)+6 ≤ N := by
      by_contra! h
      nlinarith only [hρ',hm2, hN',mul_pos (sub_pos.mpr h)
        (show 0 < (m : ℝ)+(N : ℝ)-6 by linarith [Nat.cast_nonneg (α := ℝ) m]),
        sq_nonneg ((N : ℝ)-1000)]
    exact_mod_cast this
  let F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun x => l • (x-c)
  have hdist (x y) : dist (F x) (F y) = l*dist x y := by
    simp only [F, dist_smul₀, dist_sub_right, Real.norm_of_nonneg hl.le]
  have hnorm (x) : ‖F x‖ = l*dist x c := by
    simp only [F,norm_smul,Real.norm_of_nonneg hl.le,dist_eq_norm]
  have hnorm' (x) (hx : x ∈ s.image F) : ‖x‖ ≤ ρ := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left (hcover _ hy) hl.le
  have hd' (x) (hx : x ∈ s.image F) (y) (hy : y ∈ s.image F) : dist x y ≤ (N : ℝ) := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    rw [hdist]
    exact (mul_le_mul_of_nonneg_left (hdiam _ hu _ hv) hl.le).trans_eq hld
  have hp' (i) : F (p i) ∈ s.image F ∧ ‖F (p i)‖ = ρ := by
    refine ⟨Finset.mem_image_of_mem _ (he i).1, ?_⟩
    rw [hnorm,(he i).2]
  have hc' : ∑ i, w i • F (p i) = 0 := by
    calc
      _ = l • ∑ i, w i • (p i-c) := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact smul_comm _ _ _
      _ = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib, hc, ← Finset.sum_smul, hs, one_smul,
          sub_self, smul_zero]
  obtain ⟨f, hf⟩ := shell_color hN (show 2 ≤ m by omega) hm₃ (s.image F) ρ h₁ h₂ hnorm' hd'
    (F ∘ p) w hn hp' hw hs hc' (test m hm₁ hm₂ hmc)
  refine ⟨f ∘ F, ?_⟩
  intro x hx y hy heq
  have hab := hf _ (Finset.mem_image_of_mem F hx) _ (Finset.mem_image_of_mem F hy) heq
  rw [hdist] at hab
  exact (le_div_iff₀' hl).2 hab


/-- The minimum radius is at most the equilateral triangle radius. -/
def H1 : Prop :=
  ∃ N : ℕ, 1000 ≤ N ∧
    ∀ m : ℕ, 5549*N < 10000*(m+1) → 1000*m^2 < 381*N^2 →
      3*m^2 ≤ N^2 →
      let G := Fin 4 → Fin (2*N+1)
      let L : G → G → ℤ := fun x y => ∑ j, (((x j).val : ℤ) - (y j).val)^2
      let P : G → ℤ := fun x => ∑ j, (((x j).val : ℤ) - N)^2
      let b := ((N : ℤ)-3)^2
      ∀ n : ℕ, n ≤ 5 → ∀ a : Fin n → G, ∀ u : Fin n → ℕ,
        (∑ i, u i) ≤ N → N ≤ (∑ i, u i) + n →
        (∀ i, 2*m^2 + N*u i ≤ N^2) →
        (∀ j : Fin 4, |∑ i, (u i : ℤ) * (((a i j).val : ℤ) - N)| ≤ 6*(N : ℤ)) →
        (∀ i, ((m : ℤ)-2)^2 ≤ P (a i)) →
        ∀ V : Finset G,
          let S := V ∪ Finset.univ.image a
          (∀ x ∈ S, P x ≤ ((m : ℤ)+3)^2) →
          (∀ x ∈ S, ∀ y ∈ S, L x y ≤ ((N : ℤ)+2)^2) →
          (∀ x ∈ V, ((N : ℤ)-m-6)^2 ≤ P x) →
          (∀ T ⊂ V, ∃ c : G → Fin 5, ∀ x ∈ T, ∀ y ∈ T, c x = c y → L x y ≤ b) →
          (∀ x ∈ V,
            (∃ g : Fin 5 → G, Function.Injective g ∧ ∀ i, g i ∈ V ∧ b < L x (g i)) ∧
            (∀ y ∈ V, x ≠ y → ∃ z ∈ V, b < L x z ∧ L y z ≤ b)) →
          ∃ c : G → Fin 5, ∀ x ∈ V, ∀ y ∈ V, c x = c y → L x y ≤ b

/-- The minimum radius is above the equilateral triangle radius. -/
def H2 : Prop :=
  ∃ N : ℕ, 1000 ≤ N ∧
    ∀ m : ℕ, 5549*N < 10000*(m+1) → 1000*m^2 < 381*N^2 →
      N^2 < 3*(m+1)^2 →
      let G := Fin 4 → Fin (2*N+1)
      let L : G → G → ℤ := fun x y => ∑ j, (((x j).val : ℤ) - (y j).val)^2
      let P : G → ℤ := fun x => ∑ j, (((x j).val : ℤ) - N)^2
      let b := ((N : ℤ)-3)^2
      ∀ n : ℕ, n ≤ 5 → ∀ a : Fin n → G, ∀ u : Fin n → ℕ,
        (∑ i, u i) ≤ N → N ≤ (∑ i, u i) + n →
        (∀ i, 2*m^2 + N*u i ≤ N^2) →
        (∀ j : Fin 4, |∑ i, (u i : ℤ) * (((a i j).val : ℤ) - N)| ≤ 6*(N : ℤ)) →
        (∀ i, ((m : ℤ)-2)^2 ≤ P (a i)) →
        ∀ V : Finset G,
          let S := V ∪ Finset.univ.image a
          (∀ x ∈ S, P x ≤ ((m : ℤ)+3)^2) →
          (∀ x ∈ S, ∀ y ∈ S, L x y ≤ ((N : ℤ)+2)^2) →
          (∀ x ∈ V, ((N : ℤ)-m-6)^2 ≤ P x) →
          (∀ T ⊂ V, ∃ c : G → Fin 5, ∀ x ∈ T, ∀ y ∈ T, c x = c y → L x y ≤ b) →
          (∀ x ∈ V,
            (∃ g : Fin 5 → G, Function.Injective g ∧ ∀ i, g i ∈ V ∧ b < L x (g i)) ∧
            (∀ y ∈ V, x ≠ y → ∃ z ∈ V, b < L x z ∧ L y z ≤ b)) →
          ∃ c : G → Fin 5, ∀ x ∈ V, ∀ y ∈ V, c x = c y → L x y ≤ b

theorem gap_scale {N : ℕ} (hN : 1000 ≤ N) {d : ℝ} (hd : 0 < d) :
    0 ≤ ((N : ℝ)-1)/(N/d) ∧ ((N : ℝ)-1)/(N/d) < d := by
  have hN' : (1000 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 < (N : ℝ)/d := div_pos (by linarith) hd
  refine ⟨div_nonneg (by linarith) hl.le, (div_lt_iff₀' hl).2 ?_⟩
  rw [div_mul_cancel₀ _ hd.ne']
  linarith

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem main : H1 → H2 → OMA.R_Borsuk_borsuk_conjecture_four_R2.H3 := by
  classical
  rintro ⟨N, hN, lower⟩ ⟨M, hM, upper⟩ S hb hn hlo ⟨z, q, hq, hu⟩
  let d := diam S
  have hd : 0 < d := diam_pos hn hb
  obtain ⟨W, hW, _, hres⟩ := support_points hd hlo
  obtain ⟨u, hu', _⟩ := hres z
  obtain ⟨hl₁,hl₂⟩ := gap_scale hN hd
  obtain ⟨hr₁,hr₂⟩ := gap_scale hM hd
  apply finite_lift hb (hl₁.trans (le_max_left _ _)) (max_lt hl₂ hr₂)
  intro T hT
  have hsub (x) (hx : x ∈ T ∪ W) : x ∈ S :=
    (Finset.mem_union.mp hx).elim (fun h => hT h) (fun h => hW h)
  have hdiam (x) (hx : x ∈ T ∪ W) (y) (hy : y ∈ T ∪ W) : dist x y ≤ d :=
    dist_le_diam_of_mem hb (hsub x hx) (hsub y hy)
  obtain ⟨c,r,hball,hopt,hct⟩ := min_ball (T ∪ W) ⟨u, Finset.mem_union_right _ hu'⟩
  have hL : 0.5549*d < r := by
    obtain ⟨v,hv,hv'⟩ := hres c
    exact hv'.trans_le (hball v (Finset.mem_union_right _ hv))
  have hU : 1000*r^2 < 381*d^2 := by
    obtain ⟨x,hx,he⟩ := hopt z
    have hpos : 0 ≤ r := by linarith
    have h := (pow_le_pow_left₀ hpos he 2).trans (hu x (hsub x hx))
    unfold d
    linarith only [h,hq]
  rcases le_or_gt (3*r^2) (d^2) with he | he
  · obtain ⟨f,hf⟩ := anchored_lift hd hN _ c hL hU hball hdiam hct (by
      intro m hm hmh hcut
      exact lower m hm hmh (hcut.elim And.right (fun t => (he.not_gt t.1).elim)))
    exact ⟨f, fun x hx y hy eq =>
      (hf x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy) eq).trans
        (le_max_left _ _)⟩
  · obtain ⟨f,hf⟩ := anchored_lift hd hM _ c hL hU hball hdiam hct (by
      intro m hm hmh hcut
      exact upper m hm hmh (hcut.elim (fun t => (he.not_ge t.1).elim) And.right))
    exact ⟨f, fun x hx y hy eq =>
      (hf x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy) eq).trans
        (le_max_right _ _)⟩

open Set TopologicalSpace

-- Adapted from our simultaneous grid tests.
-- Source: https://github.com/Antimony67/open-math-agents/blob/b61c0c475eaf7bf0eaf57f4d2aa33467a86f3d95/reductions/mo-196319.R2.lean
/-- There is one upper bound strictly below the diameter for all the parts of a cover. -/
theorem cover_gap {S : Set (EuclideanSpace ℝ (Fin 4))} (hD : Metric.ediam S ≠ ⊤)
    (h : Borsuk.HasBorsukCover 5 S) :
    ∃ c : EuclideanSpace ℝ (Fin 4) → Fin 5, ∃ t : ℝ, t < Metric.diam S ∧
      ∀ x ∈ S, ∀ y ∈ S, c x = c y → dist x y ≤ t := by
  classical
  obtain ⟨U, hu, hd⟩ := h
  have hm : ∀ x ∈ S, ∃ i, x ∈ U i := by
    intro x hx
    exact Set.mem_iUnion.mp (hu hx)
  choose! c hc using hm
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => Metric.diam (U j)) Finset.univ_nonempty
  have hf (j) : Metric.ediam (U j) ≠ ⊤ := ((hd j).trans (lt_top_iff_ne_top.mpr hD)).ne
  refine ⟨c, Metric.diam (U i), ?_, ?_⟩
  · exact (ENNReal.toReal_lt_toReal (hf i) hD).2 (hd i)
  · intro x hx y hy he
    exact (Metric.dist_le_diam_of_mem' (hf (c x)) (hc x hx)
      (he.symm ▸ hc y hy : y ∈ U (c x))).trans (hi (c x) (Finset.mem_univ _))

/-- A Hausdorff cluster set is simultaneously approximated in both
directions with arbitrarily small error, at arbitrarily late stages. -/
theorem extract_limit (T : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (hf : ∀ n, (T n).Finite) (hne : ∀ n, (T n).Nonempty)
    (hb : ∀ n, T n ⊆ Metric.closedBall 0 2) :
    ∃ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K ∧
      ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 1 / ((n : ℝ)+1) < ε ∧
        (∀ x ∈ T n, ∃ y ∈ K, dist x y < ε) ∧
        (∀ y ∈ K, ∃ x ∈ T n, dist y x < ε) := by
  let F : ℕ → NonemptyCompacts (EuclideanSpace ℝ (Fin 4)) := fun n =>
    ⟨⟨T n, (hf n).isCompact⟩, hne n⟩
  have hc := NonemptyCompacts.isCompact_subsets_of_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2)
  obtain ⟨K, _, φ, hφ, ht⟩ := hc.tendsto_subseq (x := F) hb
  refine ⟨K, K.isCompact, ?_⟩
  intro ε hε
  have h₁ : Tendsto (fun n => 1 / ((φ n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  obtain ⟨n, hn, hdist⟩ := ((h₁.eventually (gt_mem_nhds hε)).and
    ((Metric.tendsto_nhds.mp ht) ε hε)).exists
  have hfin : Metric.hausdorffEDist (T (φ n)) K ≠ ⊤ := edist_ne_top (F (φ n)) K
  have hd : Metric.hausdorffDist (T (φ n)) K < ε := hdist
  refine ⟨φ n, hn, ?_, ?_⟩
  · exact fun _ hx => Metric.exists_dist_lt_of_hausdorffDist_lt hx hd hfin
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hy hd hfin
    exact ⟨x, hx, (dist_comm y x).trans_lt hxy⟩

set_option maxHeartbeats 1100000 in
/-- Near-obstructions at arbitrarily small tolerances have a compact,
unit-diameter limiting obstruction. -/
theorem compact_obstruction (h : ∀ ε : ℝ, 0 < ε →
    ∃ T : Set (EuclideanSpace ℝ (Fin 4)), T.Finite ∧ T.Nonempty ∧
      T ⊆ Metric.closedBall 0 2 ∧
      (∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 1 + ε) ∧
      (∀ c : EuclideanSpace ℝ (Fin 4) → Fin 5, ∃ x ∈ T, ∃ y ∈ T, c x = c y ∧ 1 - ε ≤ dist x y)) :
    ∃ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K ∧
      Metric.ediam K = 1 ∧ ¬ Borsuk.HasBorsukCover 5 K := by
  classical
  choose T hf hne hb hup hlo using
    fun n : ℕ => h (1 / ((n : ℝ)+1)) (by positivity)
  obtain ⟨K, hk, happ⟩ := extract_limit T hf hne hb
  have hd : Metric.ediam K ≤ 1 := by
    suffices h' : Metric.ediam K ≤ ENNReal.ofReal 1 by simpa using h'
    apply Metric.ediam_le_of_forall_dist_le
    intro x hx y hy
    by_contra! hxy
    obtain ⟨n, hn, _, hnear⟩ := happ ((dist x y - 1) / 4) (by linarith)
    obtain ⟨a, ha, hxa⟩ := hnear x hx
    obtain ⟨b, hb', hyb⟩ := hnear y hy
    linarith [dist_triangle4_right x y a b, hup n a ha b hb']
  have hfar : ∀ c : EuclideanSpace ℝ (Fin 4) → Fin 5, ∀ t : ℝ, t < 1 →
      ∃ x ∈ K, ∃ y ∈ K, c x = c y ∧ t < dist x y := by
    intro c t ht
    obtain ⟨n, hn, hnear, _⟩ := happ ((1-t)/4) (by linarith)
    choose! f hfk hfd using hnear
    obtain ⟨a, ha, b, hb', he, hl⟩ := hlo n (c ∘ f)
    refine ⟨f a, hfk a ha, f b, hfk b hb', he, ?_⟩
    linarith [dist_triangle4_right a b (f a) (f b), hfd a ha, hfd b hb']
  refine ⟨K, hk, le_antisymm hd ?_, ?_⟩
  · by_contra! ht
    have ht' : Metric.diam K < 1 := by
      simpa only [Metric.diam, ENNReal.toReal_one] using
        (ENNReal.toReal_lt_toReal hk.isBounded.ediam_ne_top ENNReal.one_ne_top).2 ht
    obtain ⟨x, hx, y, hy, _, hxy⟩ := hfar (fun _ => 0) _ ht'
    exact hxy.not_ge (Metric.dist_le_diam_of_mem hk.isBounded hx hy)
  · intro hc
    obtain ⟨c, t, ht, hcol⟩ := cover_gap hk.isBounded.ediam_ne_top hc
    have hle : Metric.diam K ≤ 1 := by
      simpa only [Metric.diam, ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hd
    obtain ⟨x, hx, y, hy, hxy, hf'⟩ := hfar c t (ht.trans_le hle)
    exact hf'.not_ge (hcol x hx y hy hxy)


set_option maxHeartbeats 1000000 in
/-- In the other direction the full four-dimensional conjecture forces
a single scale working even without the contact or criticality tests. -/
theorem full_box (hall : Borsuk.BorsukConjecture 4) :
    ∃ N : ℕ, 1000 ≤ N ∧ ∀ A : Finset (Fin 4 → Fin (2*N+1)),
      (∀ x ∈ A, ∀ y ∈ A,
        (∑ i, (((x i).val : ℤ)-(y i).val)^2) ≤ ((N : ℤ)+2)^2) →
      ∃ c : (Fin 4 → Fin (2*N+1)) → Fin 5,
        ∀ x ∈ A, ∀ y ∈ A, c x = c y →
        (∑ i, (((x i).val : ℤ)-(y i).val)^2) ≤ ((N : ℤ)-3)^2 := by
  classical
  by_contra! h
  have H (ε : ℝ) (hε : 0 < ε) :
      ∃ T : Set (EuclideanSpace ℝ (Fin 4)), T.Finite ∧ T.Nonempty ∧
        T ⊆ Metric.closedBall 0 2 ∧
        (∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 1 + ε) ∧
        (∀ c : EuclideanSpace ℝ (Fin 4) → Fin 5,
          ∃ x ∈ T, ∃ y ∈ T, c x = c y ∧ 1 - ε ≤ dist x y) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1000 + 3 / ε)
    have h3 : 0 < 3 / ε := by positivity
    have hn : (1000 : ℝ) ≤ N := by linarith
    have hn₀ : 0 < (N : ℝ) := by linarith
    have he : 3 / (N : ℝ) ≤ ε := by
      apply (div_le_iff₀' hn₀).mpr
      exact ((div_lt_iff₀ hε).mp (by linarith : 3 / ε < N)).le
    obtain ⟨A, hu, hl⟩ := h N (by exact_mod_cast hn)
    obtain ⟨a, ha, _⟩ := hl (fun _ => 0)
    let g : (Fin 4 → Fin (2*N+1)) → EuclideanSpace ℝ (Fin 4) :=
      fun x => WithLp.toLp 2 fun i => ((x i).val : ℝ) - N
    let f := fun x => (N : ℝ)⁻¹ • (g x - g a)
    have hd (x y) : dist (f x) (f y) = dist (g x) (g y) / N := by
      simp only [f, dist_smul₀, dist_sub_right, Real.norm_of_nonneg (inv_nonneg.mpr hn₀.le),
        div_eq_inv_mul]
    have hub (x) (hx : x ∈ A) (y) (hy : y ∈ A) :
        dist (f x) (f y) ≤ 1 + 3/(N : ℝ) := by
      have hu' : dist (g x) (g y) ^ 2 ≤ ((N : ℝ) + 2)^2 := by
        dsimp only [g]
        rw [box_sq]
        exact_mod_cast hu x hx y hy
      have h' := div_le_div_of_nonneg_right (show dist (g x) (g y) ≤ (N : ℝ)+3 from
        (le_of_sq_le_sq hu' (by positivity)).trans (by linarith)) hn₀.le
      rw [add_div, div_self hn₀.ne'] at h'
      rw [hd]
      exact h'
    refine ⟨f '' (A : Set _), A.finite_toSet.image f, ⟨f a, a, ha, rfl⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      have h' := hub x hx a ha
      have hfa : f a = 0 := by simp [f]
      rw [hfa] at h'
      exact Metric.mem_closedBall.mpr (by linarith [(div_lt_one hn₀).2 (by linarith : (3 : ℝ) < N)])
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact (hub x hx y hy).trans (by linarith)
    · intro c
      obtain ⟨x, hx, y, hy, hc, hxy⟩ := hl (c ∘ f)
      refine ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, hc, ?_⟩
      have h' : ((N : ℝ) - 3)^2 < dist (g x) (g y)^2 := by
        dsimp only [g]
        rw [box_sq]
        exact_mod_cast hxy
      have h'' := div_le_div_of_nonneg_right (le_of_sq_le_sq h'.le dist_nonneg) hn₀.le
      rw [sub_div, div_self hn₀.ne'] at h''
      rw [hd]
      linarith
  obtain ⟨K, hk, he, hb⟩ := compact_obstruction H
  exact hb (hall K hk.isBounded (Metric.ediam_pos_iff.mp (by rw [he]; exact zero_lt_one)))


set_option maxHeartbeats 800000 in
/-- Necessity. The full conjecture forces both integer certificates. -/
theorem certificates (hall : Borsuk.BorsukConjecture 4) : H1 ∧ H2 := by
  obtain ⟨N, hn, hgrid⟩ := full_box hall
  constructor
  · refine ⟨N, hn, ?_⟩
    intro m _ _ _
    dsimp only
    intro n _ a u _ _ _ _ _ V _ hd _ _ _
    apply hgrid V
    intro x hx y hy
    exact hd x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy)
  · refine ⟨N, hn, ?_⟩
    intro m _ _ _
    dsimp only
    intro n _ a u _ _ _ _ _ V _ hd _ _ _
    apply hgrid V
    intro x hx y hy
    exact hd x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy)


end OMA.R_Borsuk_borsuk_conjecture_four_R2_H3_R2

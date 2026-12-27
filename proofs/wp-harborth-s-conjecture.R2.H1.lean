import OMAReductions.R_wp_harborth_s_conjecture_R2
import Mathlib

-- Credit: @jmillertasirio
/-!
Extend a drawing from the complement of a leaf. Choose a fresh slope at its
parent and a short edge of reciprocal integer length. Nonincident closed
edges stay away by compactness. A final dilation clears the denominator.
-/

open SimpleGraph Filter Set Metric OMA.S_wp_harborth_s_conjecture
open scoped Topology

private noncomputable def leafSlope (x : Plane) : ℝ := x 1 / x 0

private lemma leafSlope_scale (x : Plane) {t : ℝ} (ht : 0 < t) :
    leafSlope (t • x) = leafSlope x := by
  simp only [leafSlope, PiLp.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht.ne']

private lemma grow {W : Type} [Finite W] (G : SimpleGraph W) (p : W → Plane)
    (h : IsPlaneStraightLineDrawing G p) (b : W) :
    ∃ (q : Plane) (m : ℕ), 0 < m ∧ (m : ℝ) * dist q (p b) = 1 ∧
      (∀ w, q ≠ p w) ∧ (∀ x y, G.Adj x y → q ∉ openSegment ℝ (p x) (p y)) ∧
      (∀ w, p w ∉ openSegment ℝ (p b) q) ∧ q ∉ openSegment ℝ (p b) q ∧
      ∀ x y, G.Adj x y → Disjoint (openSegment ℝ (p b) q) (openSegment ℝ (p x) (p y)) := by
  obtain ⟨s, hs⟩ := (finite_range fun w => leafSlope (p w - p b)).exists_notMem
  let d : Plane := WithLp.toLp 2 ![1, s]
  have d0 : d 0 = 1 := rfl
  have dn : d ≠ 0 := by
    intro e
    rw [e] at d0
    exact zero_ne_one d0
  have sd : leafSlope d = s := div_one s
  have avoid (x : W) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
      (e : p b + r • (p x - p b) = p b + t • d) : False := by
    apply hs
    refine ⟨x, ?_⟩
    change leafSlope (p x - p b) = s
    rw [← leafSlope_scale _ hr, add_left_cancel e, leafSlope_scale _ ht, sd]
  have near : ∀ᶠ z in 𝓝 (p b), ∀ x y, G.Adj x y → p b ≠ p x → p b ≠ p y →
      z ∉ segment ℝ (p x) (p y) := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y =>
      eventually_all.mpr fun a => eventually_all.mpr fun hx => eventually_all.mpr fun hy => ?_
    have cl : IsClosed (segment ℝ (p x) (p y)) := by
      rw [segment_eq_image]
      exact (isCompact_Icc.image (by fun_prop)).isClosed
    apply cl.isOpen_compl.mem_nhds
    simpa [← insert_endpoints_openSegment, hx, hy] using h.2.1 x y a b
  obtain ⟨ε, hε, free⟩ := eventually_nhds_iff_ball.mp near
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let t : ℝ := 1 / (n + 1 : ℝ) / ‖d‖
  have hd := norm_pos_iff.mpr dn
  have ht : 0 < t := by unfold t; positivity
  have length : dist (p b + t • d) (p b) = 1 / (n + 1 : ℝ) := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    exact div_mul_cancel₀ _ hd.ne'
  have miss (r : ℝ) (hr : 0 < r) (le : r ≤ t) (x y : W) (a : G.Adj x y) :
      p b + r • d ∉ openSegment ℝ (p x) (p y) := by
    intro hz
    by_cases hx : p b = p x
    · rw [← hx, openSegment_eq_image'] at hz
      obtain ⟨u, hu, e⟩ := hz
      exact avoid y hu.1 hr e
    by_cases hy : p b = p y
    · rw [openSegment_symm, ← hy, openSegment_eq_image'] at hz
      obtain ⟨u, hu, e⟩ := hz
      exact avoid x hu.1 hr e
    apply free _ _ x y a hx hy (openSegment_subset_segment ℝ _ _ hz)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right le hd.le)
      (by rwa [show t * ‖d‖ = _ from div_mul_cancel₀ (1 / (n + 1 : ℝ)) hd.ne'])
  have ray {z : Plane} (hz : z ∈ openSegment ℝ (p b) (p b + t • d)) :
      ∃ r : ℝ, 0 < r ∧ r < t ∧ p b + r • d = z := by
    rw [openSegment_eq_image'] at hz
    obtain ⟨u, hu, e⟩ := hz
    simp only [add_sub_cancel_left, smul_smul] at e
    exact ⟨_, mul_pos hu.1 ht, mul_lt_of_lt_one_left ht hu.2, e⟩
  refine ⟨_, n+1, Nat.succ_pos _, ?_, ?_, miss t ht le_rfl, ?_, ?_, ?_⟩
  · rw [length, Nat.cast_add, Nat.cast_one, one_div, mul_inv_cancel₀ (by positivity)]
  · intro w e
    exact avoid w zero_lt_one ht (by rw [one_smul, add_sub_cancel, e])
  · intro w hw
    obtain ⟨r, hr, _, e⟩ := ray hw
    exact avoid w zero_lt_one hr (by rw [one_smul, add_sub_cancel, e])
  · intro hz
    obtain ⟨r, _, lr, e⟩ := ray hz
    exact lr.ne ((smul_left_inj dn).mp (add_left_cancel e))
  · intro x y a
    apply Set.disjoint_left.mpr
    intro z hz
    obtain ⟨r, hr, lr, rfl⟩ := ray hz
    exact miss r hr lr.le x y a

private lemma dilate {V : Type} {G : SimpleGraph V} {p : V → Plane}
    (h : IsPlaneStraightLineDrawing G p) {t : ℝ} (ht : 0 < t) :
    IsPlaneStraightLineDrawing G (fun v => t • p v) := by
  have inj := smul_right_injective Plane ht.ne'
  have pull {x y z : Plane} (hz : z ∈ openSegment ℝ (t • x) (t • y)) :
      ∃ w ∈ openSegment ℝ x y, t • w = z := by
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    exact ⟨_, ⟨a,b,ha,hb,hab,rfl⟩, by rw [smul_add, smul_comm t a, smul_comm t b]⟩
  refine ⟨inj.comp h.1, ?_, ?_⟩
  · intro u v a w hw
    obtain ⟨z, hz, e⟩ := pull hw
    exact h.2.1 u v a w (inj e ▸ hz)
  · intro u v x y a b ne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨w, hw, rfl⟩ := pull hz
    obtain ⟨w', hw', e⟩ := pull hz'
    exact Set.disjoint_left.mp (h.2.2 u v x y a b ne) hw (inj e ▸ hw')

private lemma extendDrawing {V : Type} [Finite V] (G : SimpleGraph V) (v : V)
    (b : {x : V // x ≠ v}) (leaf : ∀ x, G.Adj v x → x = b.val)
    (p : {x : V // x ≠ v} → Plane)
    (h : IsPlaneStraightLineDrawing (G.induce {x | x ≠ v}) p)
    (integers : ∀ x y, (G.induce {x | x ≠ v}).Adj x y →
      ∃ n : ℕ, dist (p x) (p y) = (n : ℝ)) :
    ∃ f : V → Plane, IsPlaneStraightLineDrawing G f ∧
      ∀ x y, G.Adj x y → ∃ n : ℕ, dist (f x) (f y) = (n : ℝ) := by
  classical
  let W := {x : V // x ≠ v}
  let H := G.induce {x | x ≠ v}
  obtain ⟨q, m, hm, len, fresh, miss, avoid, endpoint, clear⟩ := grow H p h b
  let f (x : V) := if e : x ≠ v then p ⟨x,e⟩ else q
  have fv : f v = q := by simp [f]
  have old (x : W) : f x.val = p x := by simp [f, x.property]
  have vertex (x : V) : f x = q ∨ ∃ w, f x = p w := by
    by_cases e : x = v
    · exact .inl (e ▸ fv)
    · exact .inr ⟨⟨x,e⟩, old ⟨x,e⟩⟩
  have edge (x y : V) (a : G.Adj x y) :
      (s(x,y) = s(v,b.val) ∧ openSegment ℝ (f x) (f y) = openSegment ℝ (p b) q ∧
        (m : ℝ) * dist (f x) (f y) = 1) ∨
      ∃ i j : W, H.Adj i j ∧ x = i.val ∧ y = j.val := by
    by_cases ex : x = v
    · subst x
      rw [leaf y a, fv, old b]
      exact .inl ⟨rfl, openSegment_symm _ _ _, len⟩
    by_cases ey : y = v
    · subst y
      rw [leaf x a.symm, fv, old b, _root_.dist_comm (p b) q]
      exact .inl ⟨Sym2.eq_swap, rfl, len⟩
    exact .inr ⟨⟨x,ex⟩,⟨y,ey⟩,a,rfl,rfl⟩
  have plane : IsPlaneStraightLineDrawing G f := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y e
      by_cases ex : x ≠ v <;> by_cases ey : y ≠ v
      · simp only [f, dif_pos ex, dif_pos ey] at e
        exact congrArg Subtype.val (h.1 e)
      · simp only [f, dif_pos ex, dif_neg ey] at e
        exact (fresh _ e.symm).elim
      · simp only [f, dif_neg ex, dif_pos ey] at e
        exact (fresh _ e).elim
      · exact (not_not.mp ex).trans (not_not.mp ey).symm
    · intro x y a w
      rcases edge x y a with ⟨_, e, _⟩ | ⟨i,j,adj,rfl,rfl⟩
      · rw [e]
        rcases vertex w with hw | ⟨z, hw⟩
        · rwa [hw]
        · rw [hw]
          exact avoid z
      · rw [old, old]
        rcases vertex w with hw | ⟨z, hw⟩
        · rw [hw]
          exact miss i j adj
        · rw [hw]
          exact h.2.1 i j adj z
    · intro x y u w a c ne
      rcases edge x y a with ⟨e, e', _⟩ | ⟨i,j,ij,rfl,rfl⟩ <;>
        rcases edge u w c with ⟨g, g', _⟩ | ⟨k,l,kl,rfl,rfl⟩
      · exact (ne (e.trans g.symm)).elim
      · rw [e', old, old]
        exact clear k l kl
      · rw [g', old, old]
        exact (clear i j ij).symm
      · rw [old, old, old, old]
        exact h.2.2 i j k l ij kl fun eq => ne (congrArg (Sym2.map Subtype.val) eq)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  refine ⟨_, dilate plane hm', ?_⟩
  intro x y a
  rw [dist_smul₀, Real.norm_of_nonneg hm'.le]
  rcases edge x y a with ⟨_, _, e⟩ | ⟨i,j,ij,rfl,rfl⟩
  · exact ⟨1, by simpa using e⟩
  obtain ⟨n, hn⟩ := integers i j ij
  exact ⟨m*n, by rw [old, old, hn, Nat.cast_mul]⟩

private theorem drawForest (V : Type) [Fintype V] (G : SimpleGraph V) (hg : G.IsAcyclic) :
    ∃ f : V → Plane, IsPlaneStraightLineDrawing G f ∧
      ∀ x y, G.Adj x y → ∃ n : ℕ, dist (f x) (f y) = (n : ℝ) := by
  classical
  cases subsingleton_or_nontrivial V with
  | inl h =>
    have no (x y : V) (a : G.Adj x y) : False := a.ne (h.elim _ _)
    exact ⟨fun _ => 0, ⟨fun _ _ _ => h.elim _ _, fun x y a => (no x y a).elim,
      fun x y _ _ a => (no x y a).elim⟩, fun x y a => (no x y a).elim⟩
  | inr h =>
    obtain ⟨T, le, _, tree⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic le_top hg
    obtain ⟨v, hv⟩ := tree.exists_vert_degree_one_of_nontrivial
    obtain ⟨b, adj, unique⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
    obtain ⟨p, good, len⟩ := drawForest _ _ (hg.induce {x | x ≠ v})
    exact extendDrawing G v ⟨b, adj.ne.symm⟩ (fun x a => unique x (le a)) p good len
termination_by Fintype.card V
decreasing_by
  classical
  exact Fintype.card_subtype_lt (x := v) (fun ne => ne rfl)

theorem OMA.solution : OMA.R_wp_harborth_s_conjecture_R2.H1 := by
  intro V _ G _ hg
  let _ := Fintype.ofFinite V
  exact drawForest V G hg

import OMAReductions.R_BabaiSeressConjectures_babai_seress_conjecture_R3

/-!
# A small conjugacy class criterion for the balanced-set cover

H1 asks for a short nonidentity word in any generating set larger than
the square root of the group order. Its class size should be bounded by
a fixed power of the smallest nonidentity class size.

H2 asks for a diameter bound when one such element is already available
as a generator. The exponent may depend on the fixed class-size power.

The proof appends the short word, then charges each occurrence its original
cost. In the balanced-set problem the right almost periods either fit in
the trivial-subgroup cover, generate a proper subgroup, or generate the
whole group. In the last case a short word must move at least half the set.
Both class-size hypotheses are left open here.
-/

namespace OMA.R_BabaiSeressConjectures_babai_seress_conjecture_R3_H2_R1

open BabaiSeressConjectures
open scoped ENat

def H1 : Prop :=
  ∃ u a : ℕ, ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
    (∃ g h : G, g * h ≠ h * g) →
    ∃ r : ℕ, 0 < r ∧ (r : ℝ) ≤ Real.log (Fintype.card G) ^ a ∧
      ∀ P : Finset G, Subgroup.closure (P : Set G) = ⊤ →
        Fintype.card G < P.card ^ 2 → ∃ x : G, x ≠ 1 ∧
          (cayleyGraph (P : Set G)).edist 1 x ≤ r ∧
          ∀ y : G, y ≠ 1 →
            (Set.range fun g : G => g * x * g⁻¹).ncard ≤
              (Set.range fun g : G => g * y * g⁻¹).ncard ^ u

def H2 : Prop :=
  ∀ u : ℕ, ∃ b : ℕ, ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
    (∃ g h : G, g * h ≠ h * g) →
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ Real.log (Fintype.card G) ^ b ∧
      ∀ S : Set G, Subgroup.closure S = ⊤ →
        (∃ x ∈ S, x ≠ 1 ∧ ∀ y : G, y ≠ 1 →
          (Set.range fun g : G => g * x * g⁻¹).ncard ≤
            (Set.range fun g : G => g * y * g⁻¹).ncard ^ u) →
          ∀ g : G, (cayleyGraph S).edist 1 g ≤ k

lemma substitute {G : Type} [Group G] (S : Set G) (x : G) (r : ℕ)
    (hr : 0 < r) (hx : (cayleyGraph S).edist 1 x ≤ r)
    {u v : G} (p : (cayleyGraph (insert x S)).Walk u v) :
    (cayleyGraph S).edist u v ≤ (↑(r * p.length) : ℕ∞) := by
  have cost (i j : G) (h : i⁻¹ * j ∈ insert x S) :
      (cayleyGraph S).edist i j ≤ r := by
    rcases Set.mem_insert_iff.mp h with eq|old
    · have move := OMA.R_BabaiSeressConjectures_babai_seress_conjecture_R3.shift S i x r hx
      rwa [← eq, mul_inv_cancel_left] at move
    · have b : (cayleyGraph S).edist i j ≤ 1 := by
        apply SimpleGraph.edist_le_one_iff_adj_or_eq.mpr
        by_cases h' : i = j
        · exact Or.inr h'
        exact Or.inl (by simp only [cayleyGraph,SimpleGraph.fromRel_adj]; exact ⟨h',Or.inl old⟩)
      exact b.trans (by exact_mod_cast hr)
  induction p with
  | nil => simp
  | @cons i j k adj p ih =>
    have step : (cayleyGraph S).edist i j ≤ r := by
      simp only [cayleyGraph,SimpleGraph.fromRel_adj] at adj
      rcases adj.2 with fwd|rev
      · exact cost i j fwd
      rw [SimpleGraph.edist_comm]
      exact cost j i rev
    rw [SimpleGraph.Walk.length_cons, Nat.mul_succ, Nat.cast_add, add_comm]
    exact SimpleGraph.edist_triangle.trans (add_le_add step ih)

variable {G : Type} [Group G] [DecidableEq G]

lemma inverse_loss (X : Finset G) (g : G) : (X.filter fun x => x * g⁻¹ ∉ X).card ≤ (X.filter fun x => x * g ∉ X).card := by
  have cmp : (X.filter fun x => x * g ∈ X).card ≤
      (X.filter fun x => x * g⁻¹ ∈ X).card := by
    refine Finset.card_le_card_of_injOn (fun x => x * g) ?_ ?_
    · intro x hx
      obtain ⟨hx,h⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨h,by simpa using hx⟩
    · intro x _ y _ h
      exact mul_right_cancel h
  have h1 := Finset.card_filter_add_card_filter_not (s := X) (fun x => x * g ∈ X)
  have h2 := Finset.card_filter_add_card_filter_not (s := X) (fun x => x * g⁻¹ ∈ X)
  omega

lemma subadd (X : Finset G) (g h : G) : (X.filter fun x => x * (g*h) ∉ X).card ≤ (X.filter fun x => x * g ∉ X).card + (X.filter fun x => x * h ∉ X).card := by
  let A := X.filter fun x => x * g ∉ X
  let B := X.filter fun x => x * h ∉ X
  have sub : (X.filter fun x => x * (g*h) ∉ X) ⊆ A ∪ B.image (fun y => y * g⁻¹) := by
    intro x hx
    obtain ⟨hx, hbad⟩ := Finset.mem_filter.mp hx
    by_cases hmem : x * g ∈ X
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨x * g, Finset.mem_filter.mpr ⟨hmem, by rwa [mul_assoc]⟩, mul_inv_cancel_right _ _⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hx,hmem⟩))
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le _))

lemma walk_bound (X : Finset G) (P : Finset G) (k : ℕ)
    (hP : ∀ s ∈ P, 2 * k * (X.filter fun x => x * s ∉ X).card < X.card) {u v : G}
    (p : (cayleyGraph (P : Set G)).Walk u v) :
    2 * k * (X.filter fun x => x * (u⁻¹ * v) ∉ X).card ≤ p.length * (X.card - 1) := by
  induction p with
  | nil => simp
  | @cons a b c adj p ih =>
    have step : 2 * k * (X.filter fun x => x * (a⁻¹ * b) ∉ X).card ≤ X.card - 1 := by
      simp only [cayleyGraph, SimpleGraph.fromRel_adj, Finset.mem_coe] at adj
      rcases adj.2 with good | rev
      · have := hP _ good
        omega
      · have hrev := hP _ rev
        have h := inverse_loss X (b⁻¹ * a)
        simp only [mul_inv_rev, inv_inv] at h
        have := Nat.mul_le_mul_left (2*k) h
        omega
    have hh := Nat.mul_le_mul_left (2*k) (subadd X (a⁻¹*b) (b⁻¹*c))
    rw [mul_assoc a⁻¹ b, mul_inv_cancel_left, Nat.mul_add] at hh
    rw [SimpleGraph.Walk.length_cons, Nat.succ_mul p.length, Nat.add_comm (p.length * _)]
    exact hh.trans (Nat.add_le_add step ih)

lemma pick_right {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (X Y : Finset G) (hy : 2 * Y.card ≤ Fintype.card G) :
    ∃ a : G, X.card ≤ 2 * (X.filter fun x => x * a ∉ Y).card := by
  classical
  have count (x : G) : (∑ a : G, if x * a ∉ Y then 1 else 0 : ℕ) =
      Fintype.card G - Y.card := by
    calc
      _ = ∑ a : G, if a ∉ Y then 1 else 0 :=
        Equiv.sum_comp (Equiv.mulLeft x) (fun a => if a ∉ Y then 1 else 0)
      _ = (Finset.univ \ Y).card := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1
        ext
        simp
      _ = _ := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  by_contra! h
  have bad := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun a (_ : a ∈ Finset.univ) => h a)
  have heq : ∑ a : G, 2 * (X.filter fun x => x * a ∉ Y).card =
      X.card * (2 * (Fintype.card G - Y.card)) := by
    simp_rw [Finset.card_filter, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [count]
    simp
    ring
  rw [heq, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm (Fintype.card G)] at bad
  exact bad.not_ge (Nat.mul_le_mul_left _ (by omega))


/-- A diameter bound confined to generating sets larger than the square
root of the group order suffices for the covering conclusion. -/
lemma cover_of_large_generators [Fintype G] [Nontrivial G] (k : ℕ) (hk : 0 < k)
    (short : ∀ P : Finset G, Subgroup.closure (P : Set G) = ⊤ →
      Fintype.card G < P.card ^ 2 → ∀ g : G,
      (cayleyGraph (P : Set G)).edist 1 g ≤ k)
    (X : Finset G) (hx : 0 < X.card) (hy : 2 * X.card ≤ Fintype.card G) :
    ∃ (H : Subgroup G) (T : Finset G), H ≠ ⊤ ∧ T.card ^ 2 * Nat.card H ≤ Fintype.card G ∧
      ∀ g : G, (∀ t ∈ T, t⁻¹ * g ∉ H) → X.card ≤ 2 * k * (X.filter fun x => x * g ∉ X).card := by
  let P := Finset.univ.filter fun s => 2 * k * (X.filter fun x => x * s ∉ X).card < X.card
  have mem (s : G) : s ∈ P ↔ 2 * k * (X.filter fun x => x * s ∉ X).card < X.card := by simp [P]
  by_cases small : P.card ^ 2 ≤ Fintype.card G
  · refine ⟨⊥,P,bot_ne_top,by simpa using small,?_⟩
    intro g out
    by_contra! h
    exact out g ((mem g).mpr h) (by simp)
  let H := Subgroup.closure (P : Set G)
  by_cases proper : H ≠ ⊤
  · refine ⟨H,{1},proper,?_,?_⟩
    · simpa [Nat.card_eq_fintype_card] using H.card_le_card_group
    intro g out
    by_contra! h
    have hg : g ∈ H := Subgroup.subset_closure (show g ∈ (P : Set G) from (mem g).mpr h)
    exact out 1 (by simp) (by simpa using hg)
  obtain ⟨g,bad⟩ := pick_right X X hy
  change X.card ≤ 2 * (X.filter fun x => x * g ∉ X).card at bad
  have b := short P (not_ne_iff.mp proper) (by omega) g
  obtain ⟨p,hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (ne_of_lt (lt_of_le_of_lt b (ENat.natCast_lt_top _)))
  have hlen : p.length ≤ k := by rw [← hp] at b; exact_mod_cast b
  have h := walk_bound X P k (fun s hs => (mem s).mp hs) p
  rw [inv_one, one_mul, Nat.mul_comm 2 k, Nat.mul_assoc] at h
  have h' := Nat.le_of_mul_le_mul_left (h.trans (Nat.mul_le_mul_right _ hlen)) hk
  omega

theorem main : H1 → H2 → OMA.R_BabaiSeressConjectures_babai_seress_conjecture_R3.H2 := by
  rintro ⟨u,a,ha⟩ hb
  obtain ⟨b,hb⟩ := hb u
  refine ⟨a+b+9,?_⟩
  intro G _ _ _ _ hnon
  obtain ⟨r,hr,hra,find⟩ := ha G hnon
  obtain ⟨k,hk,hkb,complete⟩ := hb G hnon
  have hn : 3 ≤ Fintype.card G := by
    obtain ⟨x,y,hxy⟩ := hnon
    have hx : x ≠ 1 := by rintro rfl; simp at hxy
    have hy : y ≠ 1 := by rintro rfl; simp at hxy
    have hne : x ≠ y := by rintro rfl; simp at hxy
    have h := Finset.card_le_univ ({x,y,1} : Finset G)
    simpa [hx,hy,hne] using h
  have hL : 1.09 ≤ Real.log (Fintype.card G) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (show (3 : ℝ) ≤ Fintype.card G by exact_mod_cast hn)
    linarith [Real.log_three_gt_d9]
  refine ⟨2*(r*k),by positivity,?_,?_⟩
  · have h2 : (2 : ℝ) ≤ Real.log (Fintype.card G)^9 :=
      le_trans (by norm_num : (2 : ℝ) ≤ 1.09^9) (by gcongr)
    rw [Nat.cast_mul, Nat.cast_ofNat, pow_add, mul_comm (2 : ℝ)]
    have hm : ((r*k : ℕ) : ℝ) ≤ Real.log (Fintype.card G)^(a+b) := by
      rw [Nat.cast_mul,pow_add]
      exact mul_le_mul hra hkb (Nat.cast_nonneg k) ((Nat.cast_nonneg r).trans hra)
    exact mul_le_mul hm h2 (by norm_num) ((Nat.cast_nonneg _).trans hm)
  · intro X hX hY
    refine cover_of_large_generators (r*k) (by positivity) ?_ X (by omega) hY
    intro P gen large g
    obtain ⟨x,hx,rx,small⟩ := find P gen large
    have gen' : Subgroup.closure (insert x (P : Set G)) = ⊤ :=
      top_unique (gen ▸ Subgroup.closure_mono (Set.subset_insert x (P : Set G)))
    have bound := complete _ gen' ⟨x, Set.mem_insert _ _, hx, small⟩ g
    obtain ⟨p,hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_of_lt (lt_of_le_of_lt bound (ENat.natCast_lt_top _)))
    have len : p.length ≤ k := by rw [← hp] at bound; exact_mod_cast bound
    exact (substitute _ x r hr rx p).trans (by exact_mod_cast Nat.mul_le_mul_left r len)

end OMA.R_BabaiSeressConjectures_babai_seress_conjecture_R3_H2_R1

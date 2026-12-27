import OMAReductions.R_Erdos151_erdos_151_R3_H4_R2

-- Reduction Erdos151.erdos_151.R3.H4.R2.H2.R1 of step Erdos151.erdos_151.R3.H4.R2.H2
-- Credit: @ThatServerGuy

/-!
# Two exterior labels and a third root for the independent-block test

We use the neighbourhood construction of B. D. McKay and Zhang Ke Min,
J. Graph Theory 16 (1992), 99–105, doi:10.1002/jgt.3190160111.
A related two-root approach by @ipt01titus in the project reduction
RamseyNumbers.ramsey_number_three_eight.R3.H1.R2 keeps twenty vertices
and a sparse subgraph. Here the two roots are selected together by
counting common neighbours from a minimum-degree vertex.

In each test only the graph on C matters. The two labels A and B denote
neighbourhoods of distinct nonadjacent roots. Each exterior row i has a
block M i of neighbours in C. Two rows with a common label or intersecting
blocks can be taken together, since a common neighbour forbids an edge.
Once S is chosen, a set of rows T may be taken if its blocks avoid S and
its pairs satisfy this test. A root can also be taken if its label misses T.

The two-root count leaves at least fifteen vertices in C. Taking a third
root z of minimum degree there leaves its non-neighbours K, of orders ten
through thirteen. The other vertices in C besides z form one independent
neighbourhood of size at most five. Thus a search can begin with a
triangle-free graph on K with no independent five, attach this independent
neighbourhood and z, and test the two labels. No edges between exterior
rows need be supplied.
-/

namespace OMA.R_Erdos151_erdos_151_R3_H4_R2_H2_R1

open Finset SimpleGraph
open scoped Classical

/-- After the third root is removed, its non-neighbour core has order 10. -/
def H1 : Prop := ∀ {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (C A B : Finset (Fin n)) (z : Fin n) (M : Fin n → Finset (Fin n)),
    F.CliqueFree 3 → 15 ≤ C.card → C.card + (A ∪ B).card = 26 →
    A.card ≤ 7 → B.card ≤ 7 → Disjoint C (A ∪ B) →
    (∀ S ⊆ C, F.IsIndepSet (S : Set (Fin n)) → S.card ≤ 5) →
    z ∈ C → (∀ w ∈ C, (C.filter (F.Adj z)).card ≤ (C.filter (F.Adj w)).card) →
    (let K := (C.erase z).filter fun u => ¬ F.Adj z u
     K.card = 10 ∧ ∀ S ⊆ K, F.IsIndepSet (S : Set (Fin n)) → S.card ≤ 4) →
    (∀ i ∈ A ∪ B, M i ⊆ C ∧ F.IsIndepSet (M i : Set (Fin n))) →
    (∀ v ∈ C, (C.filter (F.Adj v)).card +
      ((A ∪ B).filter fun i => v ∈ M i).card ≤ 7) →
    ∃ S ⊆ C, F.IsIndepSet (S : Set (Fin n)) ∧
    ∃ T ⊆ A ∪ B, (∀ i ∈ T, Disjoint S (M i)) ∧
      (∀ i ∈ T, ∀ j ∈ T, (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B) ∨ ¬ Disjoint (M i) (M j)) ∧
      8 ≤ S.card + T.card + (if Disjoint T A then 1 else 0) +
        (if Disjoint T B then 1 else 0)

/-- After the third root is removed, its non-neighbour core has order 11. -/
def H2 : Prop := ∀ {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (C A B : Finset (Fin n)) (z : Fin n) (M : Fin n → Finset (Fin n)),
    F.CliqueFree 3 → 15 ≤ C.card → C.card + (A ∪ B).card = 26 →
    A.card ≤ 7 → B.card ≤ 7 → Disjoint C (A ∪ B) →
    (∀ S ⊆ C, F.IsIndepSet (S : Set (Fin n)) → S.card ≤ 5) →
    z ∈ C → (∀ w ∈ C, (C.filter (F.Adj z)).card ≤ (C.filter (F.Adj w)).card) →
    (let K := (C.erase z).filter fun u => ¬ F.Adj z u
     K.card = 11 ∧ ∀ S ⊆ K, F.IsIndepSet (S : Set (Fin n)) → S.card ≤ 4) →
    (∀ i ∈ A ∪ B, M i ⊆ C ∧ F.IsIndepSet (M i : Set (Fin n))) →
    (∀ v ∈ C, (C.filter (F.Adj v)).card +
      ((A ∪ B).filter fun i => v ∈ M i).card ≤ 7) →
    ∃ S ⊆ C, F.IsIndepSet (S : Set (Fin n)) ∧
    ∃ T ⊆ A ∪ B, (∀ i ∈ T, Disjoint S (M i)) ∧
      (∀ i ∈ T, ∀ j ∈ T, (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B) ∨ ¬ Disjoint (M i) (M j)) ∧
      8 ≤ S.card + T.card + (if Disjoint T A then 1 else 0) +
        (if Disjoint T B then 1 else 0)

/-- After the third root is removed, its non-neighbour core has order 12. -/
def H3 : Prop := ∀ {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (C A B : Finset (Fin n)) (z : Fin n) (M : Fin n → Finset (Fin n)),
    F.CliqueFree 3 → 15 ≤ C.card → C.card + (A ∪ B).card = 26 →
    A.card ≤ 7 → B.card ≤ 7 → Disjoint C (A ∪ B) →
    (∀ S ⊆ C, F.IsIndepSet (S : Set (Fin n)) → S.card ≤ 5) →
    z ∈ C → (∀ w ∈ C, (C.filter (F.Adj z)).card ≤ (C.filter (F.Adj w)).card) →
    (let K := (C.erase z).filter fun u => ¬ F.Adj z u
     K.card = 12 ∧ ∀ S ⊆ K, F.IsIndepSet (S : Set (Fin n)) → S.card ≤ 4) →
    (∀ i ∈ A ∪ B, M i ⊆ C ∧ F.IsIndepSet (M i : Set (Fin n))) →
    (∀ v ∈ C, (C.filter (F.Adj v)).card +
      ((A ∪ B).filter fun i => v ∈ M i).card ≤ 7) →
    ∃ S ⊆ C, F.IsIndepSet (S : Set (Fin n)) ∧
    ∃ T ⊆ A ∪ B, (∀ i ∈ T, Disjoint S (M i)) ∧
      (∀ i ∈ T, ∀ j ∈ T, (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B) ∨ ¬ Disjoint (M i) (M j)) ∧
      8 ≤ S.card + T.card + (if Disjoint T A then 1 else 0) +
        (if Disjoint T B then 1 else 0)

/-- After the third root is removed, its non-neighbour core has order 13. -/
def H4 : Prop := ∀ {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (C A B : Finset (Fin n)) (z : Fin n) (M : Fin n → Finset (Fin n)),
    F.CliqueFree 3 → 15 ≤ C.card → C.card + (A ∪ B).card = 26 →
    A.card ≤ 7 → B.card ≤ 7 → Disjoint C (A ∪ B) →
    (∀ S ⊆ C, F.IsIndepSet (S : Set (Fin n)) → S.card ≤ 5) →
    z ∈ C → (∀ w ∈ C, (C.filter (F.Adj z)).card ≤ (C.filter (F.Adj w)).card) →
    (let K := (C.erase z).filter fun u => ¬ F.Adj z u
     K.card = 13 ∧ ∀ S ⊆ K, F.IsIndepSet (S : Set (Fin n)) → S.card ≤ 4) →
    (∀ i ∈ A ∪ B, M i ⊆ C ∧ F.IsIndepSet (M i : Set (Fin n))) →
    (∀ v ∈ C, (C.filter (F.Adj v)).card +
      ((A ∪ B).filter fun i => v ∈ M i).card ≤ 7) →
    ∃ S ⊆ C, F.IsIndepSet (S : Set (Fin n)) ∧
    ∃ T ⊆ A ∪ B, (∀ i ∈ T, Disjoint S (M i)) ∧
      (∀ i ∈ T, ∀ j ∈ T, (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B) ∨ ¬ Disjoint (M i) (M j)) ∧
      8 ≤ S.card + T.card + (if Disjoint T A then 1 else 0) +
        (if Disjoint T B then 1 else 0)

section
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

lemma peel {C : Finset (Fin n)} {k : ℕ} (ht : G.CliqueFree 3)
    (cap : ∀ S ⊆ C, G.IsIndepSet (S : Set (Fin n)) → S.card ≤ k+1)
    (z : Fin n) (hz : z ∈ C) :
    let U := (C.erase z).filter fun x => ¬ G.Adj z x
    (C.filter (G.Adj z)).card ≤ k+1 ∧
    U.card + (C.filter (G.Adj z)).card + 1 = C.card ∧
    ∀ S ⊆ U, G.IsIndepSet (S : Set (Fin n)) → S.card ≤ k := by
  intro U
  have hne : 0 < C.card := card_pos.mpr ⟨z, hz⟩
  refine ⟨cap _ (filter_subset _ _) ?_, ?_, ?_⟩
  · exact (G.isIndepSet_neighborSet_of_triangleFree ht z).mono (fun _ h => (mem_filter.mp h).2)
  · have he : (C.erase z).filter (G.Adj z) = C.filter (G.Adj z) := by
      ext x
      simp only [mem_filter, mem_erase]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩⟩
    have eq := card_filter_add_card_filter_not (s := C.erase z) (G.Adj z)
    rw [he, card_erase_of_mem hz] at eq
    dsimp only [U]
    omega
  · intro S hS hi
    have sub : insert z S ⊆ C := insert_subset hz
      (fun x hx => (mem_erase.mp (mem_filter.mp (hS hx)).1).2)
    have hn : z ∉ S := fun h => (mem_erase.mp (mem_filter.mp (hS h)).1).1 rfl
    have hind : G.IsIndepSet (insert z S : Finset (Fin n)) := by
      intro a ha0 b hb0 hab
      rcases mem_insert.mp ha0 with rfl|ha <;> rcases mem_insert.mp hb0 with rfl|hb
      · exact (hab rfl).elim
      · exact (mem_filter.mp (hS hb)).2
      · exact fun e => (mem_filter.mp (hS ha)).2 e.symm
      · exact hi ha hb hab
    have e := cap _ sub hind
    rw [card_insert_of_notMem hn] at e
    omega

lemma local_even (C : Finset (Fin n)) (k : ℕ)
    (eq : ∀ v ∈ C, (C.filter (G.Adj v)).card = k) : Even (C.card * k) := by
  let H := G.induce (C : Set (Fin n))
  have he (v : C) : H.degree v = k := by
    rw [← H.card_neighborFinset_eq_degree]
    rw [← eq v v.property]
    refine card_bij (fun y _ => y.val) ?_ ?_ ?_
    · exact fun y hy => mem_filter.mpr ⟨y.property, (H.mem_neighborFinset _ _).mp hy⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · exact fun y hy => ⟨⟨y, (mem_filter.mp hy).1⟩,
        (H.mem_neighborFinset _ _).mpr (mem_filter.mp hy).2, rfl⟩
  have hs : Fintype.card (C : Set (Fin n)) = C.card :=
    (Fintype.card_congr (show (C : Set (Fin n)) ≃ C from Equiv.refl _)).trans
      (Fintype.card_coe C)
  have h := H.sum_degrees_eq_twice_card_edges
  simp only [he, sum_const, card_univ, hs, smul_eq_mul] at h
  exact ⟨H.edgeFinset.card, h.trans (two_mul _ )⟩

lemma six {C : Finset (Fin n)} (ht : G.CliqueFree 3)
    (cap : ∀ S ⊆ C, G.IsIndepSet (S : Set (Fin n)) → S.card ≤ 2) :
    C.card ≤ 5 := by
  by_contra! big
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨d,e,c⟩ := peel G (k := 1) ht cap z hz
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < ((C.erase z).filter fun x => ¬G.Adj z x).card by omega)
  obtain ⟨d',e',c'⟩ := peel G (k := 0) ht c a ha
  let U := (((C.erase z).filter fun x => ¬G.Adj z x).erase a).filter fun x => ¬G.Adj a x
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < U.card by dsimp only [U]; omega)
  have h := c' {b} (singleton_subset_iff.mpr hb) (by
    intro x hx y hy hxy
    exact (hxy ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim)
  simp at h

lemma nine {C : Finset (Fin n)} (ht : G.CliqueFree 3)
    (cap : ∀ S ⊆ C, G.IsIndepSet (S : Set (Fin n)) → S.card ≤ 3) :
    C.card ≤ 8 := by
  by_contra! big
  have h (z : Fin n) (hz : z ∈ C) : (C.filter (G.Adj z)).card = 3 ∧ C.card = 9 := by
    obtain ⟨d,e,c⟩ := peel G (k := 2) ht cap z hz
    have := six G ht c
    omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < C.card by omega)
  have p := local_even G C 3 (fun x hx => (h x hx).1)
  rw [(h z hz).2] at p
  exact (by decide : ¬ Even (9*3 : ℕ)) p

lemma fourteen {C : Finset (Fin n)} (ht : G.CliqueFree 3)
    (cap : ∀ S ⊆ C, G.IsIndepSet (S : Set (Fin n)) → S.card ≤ 4) :
    C.card ≤ 13 := by
  by_contra! big
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨d,e,c⟩ := peel G (k := 3) ht cap z hz
  have := nine G ht c
  omega
end

lemma pair (G : SimpleGraph (Fin 28)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (cap : ∀ x, G.degree x ≤ 7) :
    ∃ x y, x ≠ y ∧ ¬ G.Adj x y ∧
      (G.neighborFinset x ∪ G.neighborFinset y).card ≤ 11 := by
  obtain ⟨x, _, hx⟩ := exists_min_image univ (fun v => G.degree v) univ_nonempty
  let A := G.neighborFinset x
  let c := fun y => (A ∩ G.neighborFinset y).card
  let U := Gᶜ.neighborFinset x
  have ha : A.card = G.degree x := G.card_neighborFinset_eq_degree x
  have hu : U.card + G.degree x + 1 = 28 := by
    have b := G.degree_lt_card_verts x
    dsimp only [U]
    rw [card_neighborFinset_eq_degree, degree_compl, Fintype.card_fin]
    rw [Fintype.card_fin] at b
    omega
  have eq : (∑ y, c y) = ∑ z ∈ A, G.degree z := by
    have f (y) : c y = ∑ z ∈ A, if G.Adj z y then 1 else 0 := by
      rw [← card_filter]
      apply congrArg Finset.card
      ext z
      simp only [mem_inter, mem_neighborFinset, mem_filter, adj_comm]
    simp_rw [f]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [← card_filter, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have low : G.degree x ^ 2 ≤ ∑ y, c y := by
    rw [eq, sq, ← ha]
    have h : (∑ _z ∈ A, A.card) = A.card * A.card := by simp
    rw [← h]
    exact sum_le_sum fun z _ => ha.le.trans (hx z (mem_univ _))
  have out : (∑ y, c y) = (∑ y ∈ U, c y) + G.degree x := by
    have hsub : U ⊆ univ.erase x := by
      intro y hy
      exact mem_erase.mpr ⟨((Gᶜ.mem_neighborFinset _ _).mp hy).ne.symm,mem_univ _⟩
    have h0 : (∑ y ∈ univ.erase x \ U, c y) = 0 := by
      apply sum_eq_zero
      intro y hy
      obtain ⟨he,hn⟩ := mem_sdiff.mp hy
      have hxy : G.Adj x y := by
        by_contra h
        exact hn ((Gᶜ.mem_neighborFinset _ _).mpr ⟨(mem_erase.mp he).1.symm, h⟩)
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨ha',hb'⟩ := mem_inter.mp hz
      exact ht _ (is3Clique_triple_iff.mpr ⟨hxy, (G.mem_neighborFinset _ _).mp ha',
        (G.mem_neighborFinset _ _).mp hb'⟩)
    have h1 : c x = G.degree x := by simp [c,A]
    rw [← sum_erase_add univ c (mem_univ x), ← sum_sdiff hsub, h0, zero_add, h1]
  by_contra! no
  have up : (∑ y ∈ U, c y) + U.card * 5 ≤ U.card * G.degree x := by
    have h : ∀ y ∈ U, c y + 5 ≤ G.degree x := by
      intro y hy
      obtain ⟨hxy,hne⟩ := (Gᶜ.mem_neighborFinset _ _).mp hy
      have nb := no x y hxy hne
      have card := card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
      rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at card
      have := cap y
      dsimp only [c,A]
      omega
    have hb := sum_le_sum h
    simpa only [sum_add_distrib,sum_const,smul_eq_mul] using hb
  rw [out] at low
  have := cap x
  interval_cases G.degree x <;> omega

lemma choose (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (C A B : Finset (Fin n)) (M : Fin n → Finset (Fin n))
    (ht : F.CliqueFree 3) (low : 15 ≤ C.card) (tot : C.card + (A ∪ B).card = 26)
    (a : A.card ≤ 7) (b : B.card ≤ 7) (apart : Disjoint C (A ∪ B))
    (cap : ∀ S ⊆ C, F.IsIndepSet (S : Set (Fin n)) → S.card ≤ 5)
    (hm : ∀ i ∈ A ∪ B, M i ⊆ C ∧ F.IsIndepSet (M i : Set (Fin n)))
    (hd : ∀ v ∈ C, (C.filter (F.Adj v)).card +
      ((A ∪ B).filter fun i => v ∈ M i).card ≤ 7) :
    ∃ S ⊆ C, F.IsIndepSet (S : Set (Fin n)) ∧
    ∃ T ⊆ A ∪ B, (∀ i ∈ T, Disjoint S (M i)) ∧
      (∀ i ∈ T, ∀ j ∈ T, (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B) ∨ ¬ Disjoint (M i) (M j)) ∧
      8 ≤ S.card + T.card + (if Disjoint T A then 1 else 0) +
        (if Disjoint T B then 1 else 0) := by
  obtain ⟨z,hz,hmin⟩ := exists_min_image C (fun z => (C.filter (F.Adj z)).card)
    (card_pos.mp (by omega))
  let K := (C.erase z).filter fun v => ¬ F.Adj z v
  obtain ⟨deg,order,hk⟩ := peel F (k := 4) ht cap z hz
  have small : K.card ≤ 13 := fourteen F ht hk
  have large : 10 ≤ K.card := by
    change K.card + _ + 1 = _ at order
    by_contra! short
    have he : C.card = 15 := by omega
    have d : (C.filter (F.Adj z)).card = 5 := by omega
    have all5 (v : Fin n) (hv : v ∈ C) : (C.filter (F.Adj v)).card = 5 := by
      have up := (peel F (k := 4) ht cap v hv).1
      have down := hmin v hv
      omega
    have p := local_even F C 5 all5
    rw [he] at p
    exact (by decide : ¬ Even (15*5 : ℕ)) p
  have bound : K.card = 10 ∨ K.card = 11 ∨ K.card = 12 ∨ K.card = 13 := by omega
  rcases bound with h|h|h|h
  · exact h1 F C A B z M ht low tot a b apart cap hz hmin ⟨h,hk⟩ hm hd
  · exact h2 F C A B z M ht low tot a b apart cap hz hmin ⟨h,hk⟩ hm hd
  · exact h3 F C A B z M ht low tot a b apart cap hz hmin ⟨h,hk⟩ hm hd
  · exact h4 F C A B z M ht low tot a b apart cap hz hmin ⟨h,hk⟩ hm hd

lemma together {n : ℕ} (G : SimpleGraph (Fin n)) (S T : Finset (Fin n))
    (hs : G.IsIndepSet (S : Set (Fin n))) (ht : G.IsIndepSet (T : Set (Fin n)))
    (cross : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) :
    G.IsIndepSet ((S ∪ T : Finset (Fin n)) : Set (Fin n)) := by
  intro a ha b hb hab
  rcases mem_union.mp ha with ha'|ha' <;> rcases mem_union.mp hb with hb'|hb'
  · exact hs ha' hb' hab
  · exact cross a ha' b hb'
  · exact fun h => cross b hb' a ha' h.symm
  · exact ht ha' hb' hab

lemma bonus {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cap : ∀ U : Finset (Fin n), G.IsIndepSet (U : Set (Fin n)) → U.card ≤ 7)
    (S : Finset (Fin n)) (hs : G.IsIndepSet (S : Set (Fin n)))
    (x y : Fin n) (ne : x ≠ y) (h : ¬ G.Adj x y) (nx : x ∉ S) (ny : y ∉ S) :
    S.card + (if Disjoint S (G.neighborFinset x) then 1 else 0) +
      (if Disjoint S (G.neighborFinset y) then 1 else 0) ≤ 7 := by
  let W := ({x,y} : Finset (Fin n)).filter fun z => Disjoint S (G.neighborFinset z)
  have sub : W ⊆ ({x,y} : Finset (Fin n)) := filter_subset _ _
  have sep : Disjoint S W := by
    apply Finset.disjoint_left.mpr
    intro z hz hw
    rcases mem_insert.mp (sub hw) with rfl|hy
    · exact nx hz
    · exact ny ((mem_singleton.mp hy) ▸ hz)
  have hw : G.IsIndepSet (W : Set (Fin n)) := by
    intro a ha b hb hab
    have ha' := sub ha
    have hb' := sub hb
    simp only [mem_insert,mem_singleton] at ha' hb'
    rcases ha' with rfl|rfl <;> rcases hb' with rfl|rfl <;>
      first | exact h | exact fun e => h e.symm | exact (hab rfl).elim
  have cross : ∀ a ∈ S, ∀ b ∈ W, ¬ G.Adj a b := by
    intro a ha b hb e
    exact Finset.disjoint_left.mp (mem_filter.mp hb).2 ha ((G.mem_neighborFinset _ _).mpr e.symm)
  have bd := cap _ (together G S W hs hw cross)
  rw [card_union_of_disjoint sep] at bd
  dsimp only [W] at bd
  rw [card_filter, sum_pair ne] at bd
  rwa [Nat.add_assoc]

theorem upper (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (G : SimpleGraph (Fin 28)) (ht : G.CliqueFree 3) : ∃ I, G.IsNIndepSet 8 I := by
  classical
  by_contra no
  have cap (U : Finset (Fin 28)) (h : G.IsIndepSet (U : Set (Fin 28))) : U.card ≤ 7 := by
    by_contra! big
    obtain ⟨I,sub,hI⟩ := exists_subset_card_eq (show 8 ≤ U.card by omega)
    exact no ⟨I,h.mono (coe_subset.mpr sub),hI⟩
  have bd (x : Fin 28) : G.degree x ≤ 7 := by
    rw [← card_neighborFinset_eq_degree]
    exact cap _ (by rw [coe_neighborFinset]; exact G.isIndepSet_neighborSet_of_triangleFree ht x)
  obtain ⟨x,y,ne,na,limit⟩ := pair G ht bd
  let A := G.neighborFinset x
  let B := G.neighborFinset y
  let X := A ∪ B
  let C := univ \ insert x (insert y X)
  let M := fun i => C.filter (G.Adj i)
  have nx : x ∉ X := by simp [X,A,B,adj_comm,na]
  have ny : y ∉ X := by simp [X,A,B,na]
  have xc : x ∉ C := by simp [C]
  have yc : y ∉ C := by simp [C]
  have tot : C.card + X.card = 26 := by
    have e := card_sdiff_add_card_eq_card (subset_univ (insert x (insert y X)))
    rw [card_insert_of_notMem (by simp [ne,nx]), card_insert_of_notMem ny, card_univ,
      Fintype.card_fin] at e
    dsimp only [C]
    omega
  have low : 15 ≤ C.card := by
    change X.card ≤ 11 at limit
    omega
  have apart : Disjoint C X := by
    apply Finset.disjoint_left.mpr
    intro v h hv
    exact (mem_sdiff.mp h).2 (by simp [hv])
  have small (S : Finset (Fin 28)) (sub : S ⊆ C) (hi : G.IsIndepSet (S : Set (Fin 28))) :
      S.card ≤ 5 := by
    have p := bonus G cap S hi x y ne na (fun h => xc (sub h)) (fun h => yc (sub h))
    have sa : Disjoint S A := apart.mono sub subset_union_left
    have sb : Disjoint S B := apart.mono sub subset_union_right
    rw [if_pos sa, if_pos sb] at p
    omega
  have hm (i : Fin 28) (_ : i ∈ X) : M i ⊆ C ∧ G.IsIndepSet (M i : Set (Fin 28)) :=
    ⟨filter_subset _ _, (G.isIndepSet_neighborSet_of_triangleFree ht i).mono
      (fun _ h => (mem_filter.mp h).2)⟩
  have hd (v : Fin 28) (_ : v ∈ C) :
      (C.filter (G.Adj v)).card + (X.filter fun i => v ∈ M i).card ≤ 7 := by
    rw [← card_union_of_disjoint (apart.mono (filter_subset _ _) (filter_subset _ _))]
    refine le_trans (card_le_card (t := G.neighborFinset v) ?_) ?_
    · intro w hw
      apply (G.mem_neighborFinset _ _).mpr
      rcases mem_union.mp hw with h|h
      · exact (mem_filter.mp h).2
      · exact (mem_filter.mp (mem_filter.mp h).2).2.symm
    · rw [card_neighborFinset_eq_degree]
      exact bd v
  have a : A.card ≤ 7 := by simpa [A] using bd x
  have b : B.card ≤ 7 := by simpa [B] using bd y
  obtain ⟨S,hs,hi,T,ht',skip,mix,big⟩ :=
    choose h1 h2 h3 h4 G C A B M ht low tot a b apart small hm hd
  have it : G.IsIndepSet (T : Set (Fin 28)) := by
    intro i hti j htj hij
    rcases mix i hti j htj with ⟨u,v⟩ | ⟨u,v⟩ | ov
    · exact G.isIndepSet_neighborSet_of_triangleFree ht x ((G.mem_neighborFinset _ _).mp u)
        ((G.mem_neighborFinset _ _).mp v) hij
    · exact G.isIndepSet_neighborSet_of_triangleFree ht y ((G.mem_neighborFinset _ _).mp u)
        ((G.mem_neighborFinset _ _).mp v) hij
    · obtain ⟨z,hz⟩ := Finset.not_disjoint_iff_nonempty_inter.mp ov
      obtain ⟨hiz,hjz⟩ := mem_inter.mp hz
      exact G.isIndepSet_neighborSet_of_triangleFree ht z (mem_filter.mp hiz).2.symm
        (mem_filter.mp hjz).2.symm hij
  have cross : ∀ u ∈ S, ∀ i ∈ T, ¬ G.Adj u i := by
    intro u hu i hv e
    exact Finset.disjoint_left.mp (skip i hv) hu (mem_filter.mpr ⟨hs hu,e.symm⟩)
  have hU := together G S T hi it cross
  have nx' : x ∉ S ∪ T := fun h => (mem_union.mp h).elim
    (fun h => xc (hs h)) (fun h => nx (ht' h))
  have ny' : y ∉ S ∪ T := fun h => (mem_union.mp h).elim
    (fun h => yc (hs h)) (fun h => ny (ht' h))
  have small' := bonus G cap _ hU x y ne na nx' ny'
  have sa : Disjoint S A := apart.mono hs subset_union_left
  have sb : Disjoint S B := apart.mono hs subset_union_right
  change S.card + T.card + (if Disjoint T (G.neighborFinset x) then 1 else 0) +
    (if Disjoint T (G.neighborFinset y) then 1 else 0) ≥ 8 at big
  change Disjoint S (G.neighborFinset x) at sa
  change Disjoint S (G.neighborFinset y) at sb
  simp only [card_union_of_disjoint (apart.mono hs ht'), Finset.disjoint_union_left,
    sa, sb, true_and] at small'
  exact (by decide : ¬ (8 ≤ (7:ℕ))) (big.trans small')

theorem lift28 (h : ∀ G : SimpleGraph (Fin 28), G.CliqueFree 3 → ∃ S, G.IsNIndepSet 8 S)
    {V : Type} [Fintype V] (H : SimpleGraph V)
    (hV : Fintype.card V = 28) (ht : H.CliqueFree 3) : ∃ I, H.IsNIndepSet 8 I := by
  let e := (Fintype.equivFinOfCardEq hV).symm
  have hh : (H.comap e).CliqueFree 3 := ht.comap ⟨⟨⟨e, fun {_ _} p => p⟩, e.injective⟩⟩
  obtain ⟨S, hs⟩ := h _ hh
  refine ⟨S.image e, ?_, by rw [card_image_of_injective S e.injective, hs.card_eq]⟩
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  exact hs.isIndepSet ha hb (fun h => hxy (congrArg e h))

theorem extension (h : ∀ G : SimpleGraph (Fin 28), G.CliqueFree 3 → ∃ S, G.IsNIndepSet 8 S) :
    OMA.R_Erdos151_erdos_151_R3_H4_R2.H2 := by
  intro n G C D hg _ _ hcd hc B hb
  let L : C → C ⊕ Option D := Sum.inl
  let R : D → C ⊕ Option D := fun i => .inr (some i)
  let v : C ⊕ Option D := .inr none
  have hn : Fintype.card (C ⊕ Option D) = 28 := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_coe, Fintype.card_coe]
    omega
  let H : SimpleGraph (C ⊕ Option D) := {
    Adj := fun a b => match a, b with
      | .inl x, .inl y => G.Adj x.1 y.1
      | .inl x, .inr (some i) => x.1 ∈ B i.1
      | .inr (some i), .inl x => x.1 ∈ B i.1
      | .inr none, .inr (some _) => True
      | .inr (some _), .inr none => True
      | _, _ => False
    symm := by
      constructor
      rintro (x | _ | i) (y | _ | j) h <;> first | exact h | exact G.adj_symm h
    loopless := by
      constructor
      rintro (x | _ | i) <;> first | exact G.loopless.irrefl _ | exact id }
  have htri : H.CliqueFree 3 := by
    intro t ht
    obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := is3Clique_iff.mp ht
    have sep (i : D) {a b : Fin n} (ha : a ∈ B i.1) (hb' : b ∈ B i.1)
        (e : G.Adj a b) : False := (hb i i.property).2.1 ha hb' e.ne e
    rcases x with x | (_ | i) <;> rcases y with y | (_ | j) <;> rcases z with z | (_ | k) <;>
      simp only [H] at hxy hxz hyz
    · exact hg _ (is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)
    · exact sep k hxz hyz hxy
    · exact sep j hxy hyz hxz
    · exact sep i hxy hxz hyz
  obtain ⟨I, hi, hI⟩ := lift28 h H hn htri
  let A := univ.filter fun x : C => L x ∈ I
  let E := univ.filter fun i : D => R i ∈ I
  let S : Finset (Fin n) := A.image Subtype.val
  have sub : S ⊆ C := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact a.property
  have ind : G.IsIndepSet (S : Set (Fin n)) := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb', rfl⟩ := mem_image.mp hy
    have hne : L a ≠ L b := fun h => hxy (congrArg Subtype.val (Sum.inl.inj h))
    exact hi (mem_filter.mp ha).2 (mem_filter.mp hb').2 hne
  have ha : S.card = A.card := card_image_of_injective A Subtype.val_injective
  have hv : v ∉ I := by
    intro hv
    have ht : I ⊆ insert v (A.image L) := by
      rintro (x | (_ | i)) hu
      · exact mem_insert_of_mem (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hu⟩, rfl⟩)
      · exact mem_insert_self _ _
      · exact (hi hv hu (by simp [v]) True.intro).elim
    have h₁ := card_le_card ht
    have h₂ := card_insert_le v (A.image L)
    have h₃ : (A.image L).card ≤ A.card := card_image_le
    have h₄ := hc S sub ind
    omega
  have ht : I ⊆ A.image L ∪ E.image R := by
    rintro (x | (_ | i)) hu
    · exact mem_union_left _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hu⟩, rfl⟩)
    · exact (hv hu).elim
    · exact mem_union_right _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hu⟩, rfl⟩)
  refine ⟨S, sub, ind, ?_⟩
  have he : E.card ≤ (D.filter fun i => Disjoint S (B i)).card := by
    apply card_le_card_of_injOn Subtype.val
    · intro i hi'
      refine mem_filter.mpr ⟨i.property, disjoint_left.mpr ?_⟩
      intro x hx hxB
      obtain ⟨a, ha', rfl⟩ := mem_image.mp hx
      exact hi (mem_filter.mp ha').2 (mem_filter.mp hi').2 (by simp [L,R]) hxB
    · exact Subtype.val_injective.injOn
  rw [← hI]
  exact (card_le_card ht).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans ha.ge) (card_image_le.trans he)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos151_erdos_151_R3_H4_R2.H2 := by
  intro h1 h2 h3 h4
  exact extension (upper h1 h2 h3 h4)

end OMA.R_Erdos151_erdos_151_R3_H4_R2_H2_R1

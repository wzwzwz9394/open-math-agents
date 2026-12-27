import OMAReductions.R_opg_kriesells_conjecture_R2

/-!
# Packing Steiner trees using minimal terminal cuts

A terminal cut consists of all edges crossing some partition of the vertices
with terminals on both sides. Keep only the inclusion-minimal terminal cuts B.
Packing k trees is equivalent to assigning k colors so that every member
of B receives every color. Nonedges and diagonal pairs are colored freely.
The sum in H2 counts such extended colorings by inclusion-exclusion.
For a set A of forbidden cut-color pairs each edge contributes exactly the
number of colors still available to it.

The path assumption gives H1 by selecting a distinct crossing edge from
each path. Hall matching then proves the packing whenever every subfamily
of B has at least k times as many edges in its union as it has members.
In particular this handles graphs where each edge is in at most two minimal
terminal cuts. When the Hall inequality fails, a smallest deficient
subfamily has fewer than k private edges per member and some edge occurs
at least three times.

The outstanding assertion H2 is positivity for graphs with this obstruction.
The converse in packing_iff is pointwise and does not require a path theorem.
-/

-- Reduction opg-kriesells-conjecture.R2.H2.R1 of step opg-kriesells-conjecture.R2.H2
-- Credit: @kumagi

namespace OMA.R_opg_kriesells_conjecture_R2_H2_R1

open scoped Classical
open SimpleGraph Finset OMA.S_opg_kriesells_conjecture

def H1 : Prop := ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (T : Finset (Fin n)),
  (∀ u ∈ T, ∀ v ∈ T, HasEdgeDisjointPaths G u v (2*k)) →
  let C := univ.filter fun D : Finset (Sym2 (Fin n)) =>
    ∃ S : Set (Fin n), (∃ u ∈ T, u ∈ S) ∧ (∃ v ∈ T, v ∉ S) ∧
      ∀ e, e ∈ D ↔ ∃ x ∈ S, ∃ y ∉ S, G.Adj x y ∧ e = s(x,y)
  ∀ D ∈ C, 2*k ≤ D.card

def H2 : Prop := ∀ (n k : ℕ) (G : SimpleGraph (Fin n))
    (T : Finset (Fin n)), 2 ≤ k → 5 ≤ T.card → T.card < n → 2*k+1 ≤ n →
  G.Connected →
  let C := univ.filter fun D : Finset (Sym2 (Fin n)) =>
    ∃ S : Set (Fin n), (∃ u ∈ T, u ∈ S) ∧ (∃ v ∈ T, v ∉ S) ∧
      ∀ e, e ∈ D ↔ ∃ x ∈ S, ∃ y ∉ S, G.Adj x y ∧ e = s(x,y)
  let B := C.filter fun D => ∀ F ∈ C, F ⊆ D → F = D
  (∀ D ∈ B, 2*k ≤ D.card) →
  (∃ A ⊆ B, (A.biUnion id).card < k * A.card ∧
    (∀ D ∈ A, (D \ ((A.erase D).biUnion id)).card < k) ∧
    ∃ e ∈ A.biUnion id, 3 ≤ (A.filter fun D => e ∈ D).card) →
  0 < ∑ A ∈ (B ×ˢ (univ : Finset (Fin k))).powerset, (-1 : ℤ)^A.card *
    (∏ e : Sym2 (Fin n), (univ.filter fun i : Fin k =>
      ∀ z ∈ A, e ∈ z.1 → i ≠ z.2).card : ℕ)

/-- A product formula for an arbitrary finite hypergraph. A forbidden event
specifies a hyperedge and a color absent from it. -/
theorem color_count {E : Type} [Fintype E] [DecidableEq E] (B : Finset (Finset E)) (k : ℕ) :
    0 < ∑ A ∈ (B ×ˢ (univ : Finset (Fin k))).powerset, (-1 : ℤ)^A.card *
    (∏ e : E, (univ.filter fun i : Fin k =>
      ∀ z ∈ A, e ∈ z.1 → i ≠ z.2).card : ℕ) ↔
    ∃ c : E → Fin k, ∀ D ∈ B, ∀ i, ∃ e ∈ D, c e = i := by
  let J := B ×ˢ (univ : Finset (Fin k))
  let bad (z : Finset E × Fin k) :=
    univ.filter fun c : E → Fin k => ∀ e ∈ z.1, c e ≠ z.2
  let allow (A : Finset (Finset E × Fin k)) (e : E) :=
    univ.filter fun i : Fin k => ∀ z ∈ A, e ∈ z.1 → i ≠ z.2
  have inter (A : Finset (Finset E × Fin k)) :
      A.inf bad = Fintype.piFinset (allow A) := by
    ext c
    simp only [mem_inf, bad, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, allow]
    exact ⟨fun h e z hz he => h z hz e he, fun h z hz e he => h e z hz he⟩
  have ie := inclusion_exclusion_card_inf_compl J bad
  simp_rw [inter, Fintype.card_piFinset] at ie
  change 0 < ∑ A ∈ J.powerset, (-1 : ℤ)^A.card * (∏ e, (allow A e).card : ℕ) ↔ _
  rw [← ie, Nat.cast_pos, card_pos]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c, fun D hD i => ?_⟩
    by_contra! miss
    exact mem_compl.mp (mem_inf.mp hc (D,i) (mem_product.mpr ⟨hD,mem_univ i⟩))
      (mem_filter.mpr ⟨mem_univ _,miss⟩)
  · rintro ⟨c,hc⟩
    refine ⟨c,mem_inf.mpr ?_⟩
    rintro ⟨D,i⟩ hi
    obtain ⟨e,he,eq⟩ := hc D (mem_product.mp hi).1 i
    exact mem_compl.mpr fun badc => (mem_filter.mp badc).2 e he eq

theorem minimal_test {E : Type} (C : Finset (Finset E)) (k : ℕ) (c : E → Fin k) :
    (∀ D ∈ C, (∀ F ∈ C, F ⊆ D → F = D) → ∀ i, ∃ e ∈ D, c e = i) →
    ∀ D ∈ C, ∀ i, ∃ e ∈ D, c e = i := by
  intro h D hD i
  obtain ⟨F,hF,least⟩ := exists_min_image (C.filter (· ⊆ D)) Finset.card
    ⟨D, mem_filter.mpr ⟨hD, Subset.rfl⟩⟩
  obtain ⟨hFC,sub⟩ := mem_filter.mp hF
  have m : ∀ A ∈ C, A ⊆ F → A = F := fun A hA hs =>
    eq_of_subset_of_card_le hs (least A (mem_filter.mpr ⟨hA,hs.trans sub⟩))
  obtain ⟨e,he,eq⟩ := h F hFC m i
  exact ⟨e,sub he,eq⟩

private lemma crossing {V : Type} {G : SimpleGraph V} {u v : V}
    (S : Set V) (p : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y ∧ s(x,y) ∈ p.edges := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons x y z h q ih =>
    by_cases hy : y ∈ S
    · obtain ⟨a,ha,b,hb,adj,e⟩ := ih hy hv
      exact ⟨a,ha,b,hb,adj,by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ e⟩
    · exact ⟨x,hu,y,hy,h,by simp⟩

theorem cut_bound : H1 := by
  intro n k G T paths C D hD
  obtain ⟨S,⟨u,hu,us⟩,⟨v,hv,vs⟩,hd⟩ := (mem_filter.mp hD).2
  obtain ⟨P,_,sep⟩ := paths u hu v hv
  have hit (i : Fin (2*k)) : ∃ e : D, e.val ∈ (P i).edges := by
    obtain ⟨x,hx,y,hy,h,e⟩ := crossing S (P i) us vs
    exact ⟨⟨s(x,y),(hd _).mpr ⟨x,hx,y,hy,h,rfl⟩⟩,e⟩
  choose f hf using hit
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    apply sep i j ne (hf i)
    rw [eq]
    exact hf j
  simpa using Fintype.card_le_of_injective f inj

-- The construction lifting a tree on a subtype follows the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-kriesells-conjecture.R2.lean
-- Credit: @minimumnz
private lemma one_color {n k : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n))
    (ht : T.Nonempty) (c : Sym2 (Fin n) → Fin k) (i : Fin k) :
  let C := univ.filter fun D : Finset (Sym2 (Fin n)) =>
    ∃ S : Set (Fin n), (∃ u ∈ T, u ∈ S) ∧ (∃ v ∈ T, v ∉ S) ∧
      ∀ e, e ∈ D ↔ ∃ x ∈ S, ∃ y ∉ S, G.Adj x y ∧ e = s(x,y)
  (∀ D ∈ C, ∃ e ∈ D, c e = i) →
  ∃ H : G.Subgraph, (H.coe.IsTree ∧ (T : Set (Fin n)) ⊆ H.verts) ∧
    ∀ e ∈ H.edgeSet, c e = i := by
  intro C hit
  obtain ⟨a,ha⟩ := ht
  let L : SimpleGraph (Fin n) :=
    { Adj := fun u v => G.Adj u v ∧ c s(u,v) = i
      symm := ⟨fun u v h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun u h => h.1.ne rfl⟩ }
  let K := L.connectedComponentMk a
  have sub : (T : Set (Fin n)) ⊆ K.supp := by
    intro b hb
    by_contra miss
    let D := univ.filter fun e => ∃ x ∈ K.supp, ∃ y ∉ K.supp, G.Adj x y ∧ e = s(x,y)
    have mem : D ∈ C := mem_filter.mpr ⟨mem_univ _,K.supp,
      ⟨a,ha,(K.mem_supp_iff a).mpr rfl⟩,⟨b,hb,miss⟩,by simp [D]⟩
    obtain ⟨e,he,ci⟩ := hit D mem
    obtain ⟨x,hx,y,hy,adj,rfl⟩ := (mem_filter.mp he).2
    exact hy (K.mem_supp_of_adj_mem_supp hx ⟨adj,ci⟩)
  obtain ⟨F,le,tree⟩ := K.connected_toSimpleGraph.exists_isTree_le
  let H : G.Subgraph :=
    { verts := K.supp
      Adj := fun x y => ∃ (hx : x ∈ K.supp) (hy : y ∈ K.supp), F.Adj ⟨x,hx⟩ ⟨y,hy⟩
      adj_sub := by
        rintro x y ⟨hx,hy,e⟩
        exact ((K.toSimpleGraph_adj hx hy).mp (le e)).1
      edge_vert := by rintro x y ⟨hx,_,_⟩; exact hx
      symm := ⟨by rintro x y ⟨hx,hy,e⟩; exact ⟨hy,hx,e.symm⟩⟩ }
  have coe : H.coe = F := by
    ext ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨fun ⟨_,_,e⟩ => e, fun e => ⟨hx,hy,e⟩⟩
  refine ⟨H,⟨coe.symm ▸ tree,sub⟩,?_⟩
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro he
    obtain ⟨hx,hy,edge⟩ := Subgraph.mem_edgeSet.mp he
    exact ((K.toSimpleGraph_adj hx hy).mp (le edge)).2

/-- Positivity characterizes Steiner tree packing even without the
connectivity or path assumptions of the conjecture. -/
theorem packing_iff {n k : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n))
    (ht : T.Nonempty) (hk : 0 < k) :
  let C := univ.filter fun D : Finset (Sym2 (Fin n)) =>
    ∃ S : Set (Fin n), (∃ u ∈ T, u ∈ S) ∧ (∃ v ∈ T, v ∉ S) ∧
      ∀ e, e ∈ D ↔ ∃ x ∈ S, ∃ y ∉ S, G.Adj x y ∧ e = s(x,y)
  let B := C.filter fun D => ∀ F ∈ C, F ⊆ D → F = D
  0 < ∑ A ∈ (B ×ˢ (univ : Finset (Fin k))).powerset, (-1 : ℤ)^A.card *
    (∏ e : Sym2 (Fin n), (univ.filter fun i : Fin k =>
      ∀ z ∈ A, e ∈ z.1 → i ≠ z.2).card : ℕ) ↔
  ∃ H : Fin k → G.Subgraph,
    (∀ i, (H i).coe.IsTree ∧ (T : Set (Fin n)) ⊆ (H i).verts) ∧
    ∀ i j, i ≠ j → Disjoint (H i).edgeSet (H j).edgeSet := by
  intro C B
  rw [color_count]
  constructor
  · rintro ⟨c,hc⟩
    have all := minimal_test C k c fun D hD m => hc D (mem_filter.mpr ⟨hD,m⟩)
    choose H h using fun i => one_color G T ht c i (fun D hD => all D hD i)
    refine ⟨H,fun i => (h i).1,?_⟩
    intro i j ne
    exact Set.disjoint_left.mpr fun e a b => ne (((h i).2 e a).symm.trans ((h j).2 e b))
  · rintro ⟨H,tree,sep⟩
    let c (e : Sym2 (Fin n)) :=
      if h : ∃ i, e ∈ (H i).edgeSet then h.choose else (⟨0,hk⟩ : Fin k)
    have color (i) (e) (he : e ∈ (H i).edgeSet) : c e = i := by
      have h : ∃ j, e ∈ (H j).edgeSet := ⟨i,he⟩
      unfold c
      rw [dif_pos h]
      by_contra ne
      exact Set.disjoint_left.mp (sep _ _ ne) h.choose_spec he
    refine ⟨c,?_⟩
    intro D hD i
    obtain ⟨S,⟨u,hu,us⟩,⟨v,hv,vs⟩,hd⟩ := (mem_filter.mp (mem_filter.mp hD).1).2
    obtain ⟨p⟩ := (tree i).1.connected.preconnected ⟨u,(tree i).2 hu⟩ ⟨v,(tree i).2 hv⟩
    obtain ⟨x,hx,y,hy,adj,_⟩ := crossing {a : (H i).verts | a.val ∈ S} p us vs
    refine ⟨s(x.val,y.val),(hd _).mpr ⟨x.val,hx,y.val,hy,(H i).coe_adj_sub x y adj,rfl⟩,?_⟩
    exact color i _ (Subgraph.mem_edgeSet.mpr adj)

/-- Hall gives each pair of cut and color its own representative edge. -/
theorem hall_colors {E : Type} [DecidableEq E] (B : Finset (Finset E)) {k : ℕ}
    (hk : 0 < k) (h : ∀ A ⊆ B, k * A.card ≤ (A.biUnion id).card) :
    ∃ c : E → Fin k, ∀ D ∈ B, ∀ i, ∃ e ∈ D, c e = i := by
  let t (x : ↥B × Fin k) := x.1.val
  have ha (s : Finset (↥B × Fin k)) : s.card ≤ (s.biUnion t).card := by
    let A := s.image t
    have sub : A ⊆ B := by
      intro D hd
      obtain ⟨x,_,rfl⟩ := mem_image.mp hd
      exact x.1.property
    have ss : s.image (fun x => (x.2,t x)) ⊆ univ ×ˢ A := by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      exact mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hx⟩
    have inj : Function.Injective (fun x : ↥B × Fin k => (x.2,t x)) := by
      rintro ⟨⟨a,ha⟩,i⟩ ⟨⟨b,hb⟩,j⟩ he
      simp [t] at he
      exact Prod.ext (Subtype.ext he.2) he.1
    have bound := card_le_card ss
    rw [card_image_of_injective _ inj,card_product,card_univ,Fintype.card_fin] at bound
    apply (bound.trans (h A sub)).trans
    apply card_le_card
    intro e he
    obtain ⟨D,hD,ed⟩ := mem_biUnion.mp he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hD
    exact mem_biUnion.mpr ⟨x,hx,ed⟩
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp ha
  let c (e : E) := if h : ∃ x, f x = e then h.choose.2 else (⟨0,hk⟩ : Fin k)
  refine ⟨c,fun D hD i => ?_⟩
  let x : ↥B × Fin k := (⟨D,hD⟩,i)
  refine ⟨f x,mem x,?_⟩
  have hit : ∃ y, f y = f x := ⟨x,rfl⟩
  unfold c
  rw [dif_pos hit,inj hit.choose_spec]

/-- Any failure of the Hall condition has a minimal witness. Each member
contributes fewer than k private edges, and some edge occurs at least three times. -/
theorem obstruction {E : Type} [DecidableEq E] (B : Finset (Finset E)) {k : ℕ}
    (large : ∀ D ∈ B, 2*k ≤ D.card)
    (fail : ¬∀ A ⊆ B, k * A.card ≤ (A.biUnion id).card) :
    ∃ A ⊆ B, (A.biUnion id).card < k * A.card ∧
      (∀ D ∈ A, (D \ ((A.erase D).biUnion id)).card < k) ∧
      ∃ e ∈ A.biUnion id, 3 ≤ (A.filter fun D => e ∈ D).card := by
  push Not at fail
  obtain ⟨W,hw,bad⟩ := fail
  let pool := B.powerset.filter fun A => (A.biUnion id).card < k * A.card
  obtain ⟨A,hA,least⟩ := exists_min_image pool Finset.card
    ⟨W,mem_filter.mpr ⟨mem_powerset.mpr hw,bad⟩⟩
  obtain ⟨mem,lt⟩ := mem_filter.mp hA
  have sub := mem_powerset.mp mem
  refine ⟨A,sub,lt,?_,?_⟩
  · intro D hd
    let U := (A.erase D).biUnion id
    have le : k * (A.erase D).card ≤ U.card := by
      by_contra! miss
      exact (card_erase_lt_of_mem hd).not_ge
        (least _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),miss⟩))
    have eu : A.biUnion id = D ∪ U := by
      conv => lhs; rw [← insert_erase hd,biUnion_insert]
      rfl
    have ct : (D \ U).card + U.card = (A.biUnion id).card := by
      rw [eu,← card_union_of_disjoint sdiff_disjoint,sdiff_union_self_eq_union]
    have er : A.card = (A.erase D).card + 1 := by
      rw [card_erase_of_mem hd,Nat.sub_add_cancel (card_pos.mpr ⟨D,hd⟩)]
    rw [er,mul_add,mul_one] at lt
    change (D \ U).card < k
    omega
  · by_contra! thin
    have cnt : A.card * (2*k) ≤ (A.biUnion id).card * 2 := by
      apply card_mul_le_card_mul (fun D e => e ∈ D)
      · intro D hd
        apply (large D (sub hd)).trans
        apply card_le_card
        intro e he
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨D,hd,he⟩,he⟩
      · intro e he
        exact Nat.le_of_lt_succ (thin e he)
    rw [show A.card * (2*k) = k * A.card * 2 by ring] at cnt
    omega

/-- A sufficient condition requiring only minimal terminal cuts. -/
theorem pack_of_low_incidence {n k : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n))
    (ht : T.Nonempty) (hk : 0 < k) :
  let C := univ.filter fun D : Finset (Sym2 (Fin n)) =>
    ∃ S : Set (Fin n), (∃ u ∈ T, u ∈ S) ∧ (∃ v ∈ T, v ∉ S) ∧
      ∀ e, e ∈ D ↔ ∃ x ∈ S, ∃ y ∉ S, G.Adj x y ∧ e = s(x,y)
  let B := C.filter fun D => ∀ F ∈ C, F ⊆ D → F = D
  (∀ D ∈ B, 2*k ≤ D.card) →
  (∀ e, (B.filter fun D => e ∈ D).card ≤ 2) →
  ∃ H : Fin k → G.Subgraph,
    (∀ i, (H i).coe.IsTree ∧ (T : Set (Fin n)) ⊆ (H i).verts) ∧
    ∀ i j, i ≠ j → Disjoint (H i).edgeSet (H j).edgeSet := by
  intro C B large few
  refine (packing_iff G T ht hk).mp ((color_count B k).mpr (hall_colors B hk ?_))
  by_contra fail
  obtain ⟨A,sub,_,_,e,_,many⟩ := obstruction B large fail
  have small := (card_le_card (filter_subset_filter (fun D => e ∈ D) sub)).trans (few e)
  omega

theorem main : H1 → H2 → OMA.R_opg_kriesells_conjecture_R2.H2 := by
  intro cuts pos n k G inst T hk ht proper size conn deg paths
  clear deg inst
  have hT : T.Nonempty := card_pos.mp (by omega)
  let C := univ.filter fun D : Finset (Sym2 (Fin n)) =>
    ∃ S : Set (Fin n), (∃ u ∈ T, u ∈ S) ∧ (∃ v ∈ T, v ∉ S) ∧
      ∀ e, e ∈ D ↔ ∃ x ∈ S, ∃ y ∉ S, G.Adj x y ∧ e = s(x,y)
  let B := C.filter fun D => ∀ F ∈ C, F ⊆ D → F = D
  have large : ∀ D ∈ B, 2*k ≤ D.card :=
    fun D hD => cuts n k G T paths D (mem_filter.mp hD).1
  refine (packing_iff G T hT (by omega : 0 < k)).mp ?_
  by_cases ha : ∀ A ⊆ B, k * A.card ≤ (A.biUnion id).card
  · exact (color_count B k).mpr (hall_colors B (by omega) ha)
  · exact pos n k G T hk ht proper size conn large (obstruction B large ha)


end OMA.R_opg_kriesells_conjecture_R2_H2_R1

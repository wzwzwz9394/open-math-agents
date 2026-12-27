import OMAReductions.R_Erdos583_erdos_583_R2
import Mathlib

/-!
# Reduction `Erdos583.erdos_583.R2.H2.R1`: Unconditional `|V_E(B)| ≤ 4` Elimination

Unconditionally proves `PTree B` for every 2-connected finite simple graph `B` of arbitrary order
and arbitrary maximum degree with `|V_E(B)| ≤ 4` (specifically covering `|V_E(B)| ∈ {3, 4}` inside
`OMA.R_Erdos583_erdos_583_R2.H2` via distance-induction single-edge absorption, apex-forest clean
decompositions, and pendant augmentation for `K₃` even-vertex subgraphs), and reduces
`OMA.R_Erdos583_erdos_583_R2.H2` cleanly to two remaining hypotheses with `|V_E(B)| ≥ 5`:
- `H1`: 2-connected blocks on `5 ≤ k ≤ 9` vertices with `Δ(B) ≥ 6` and `|V_E(B)| ≥ 5`.
- `H2`: 2-connected blocks on `k ≥ 10` vertices with `Δ(B) ≥ 6` and `|V_E(B)| ≥ 5`.
-/

namespace OMA.R_Erdos583_erdos_583_R2_H2_R1

section Helpers

open SimpleGraph
open scoped Classical

private theorem sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro e₁ e₂ h
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hf h1, hf h2⟩
  · exact Or.inr ⟨hf h1, hf h2⟩

private def indHom {V : Type*} (G : SimpleGraph V) (S : Set V) : G.induce S →g G where
  toFun := Subtype.val
  map_rel' h := h

private lemma indHom_injective {V : Type*} (G : SimpleGraph V) (S : Set V) :
    Function.Injective (indHom G S) := Subtype.val_injective

private theorem isPath_append_of_disjoint {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w}
    (hp : p.IsPath) (hq : q.IsPath)
    (hd : p.support.Disjoint q.support.tail) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  refine List.nodup_append.mpr ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  intro a ha b hb hab
  exact hd ha (hab ▸ hb)

private theorem isPath_concat_of_notMem {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} (hp : p.IsPath) (h : G.Adj v w) (hw : w ∉ p.support) :
    (p.concat h).IsPath := by
  rw [Walk.concat_eq_append]
  apply isPath_append_of_disjoint hp (Walk.IsPath.cons Walk.IsPath.nil (by simp [h.ne]))
  intro x hxp hxq
  simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hxq
  subst hxq
  exact hw hxp

private theorem path_split_at_vertex {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u w) (hp : p.IsPath) (hv : v ∈ p.support) :
    (p.takeUntil v hv).IsPath ∧
    (p.dropUntil v hv).IsPath ∧
    Disjoint (p.takeUntil v hv).toSubgraph.edgeSet (p.dropUntil v hv).toSubgraph.edgeSet ∧
    (p.takeUntil v hv).toSubgraph.edgeSet ∪ (p.dropUntil v hv).toSubgraph.edgeSet =
      p.toSubgraph.edgeSet := by
  refine ⟨hp.takeUntil hv, hp.dropUntil hv, ?_, ?_⟩
  · have hnodup : p.edges.Nodup := hp.isTrail.edges_nodup
    rw [← p.take_spec hv, Walk.edges_append, List.nodup_append] at hnodup
    rw [Set.disjoint_left]
    intro e he1 he2
    rw [Walk.mem_edges_toSubgraph] at he1 he2
    exact hnodup.2.2 e he1 e he2 rfl
  · ext e
    simp only [Set.mem_union, Walk.mem_edges_toSubgraph]
    conv_rhs => rw [← p.take_spec hv, Walk.edges_append, List.mem_append]

private theorem extend_path_by_fresh_vertex {V : Type*} {G : SimpleGraph V} {u v z : V}
    (p : G.Walk u v) (hp : p.IsPath) (h : G.Adj v z) (hz : z ∉ p.support) :
    (p.concat h).IsPath ∧
    s(v, z) ∉ p.toSubgraph.edgeSet ∧
    (p.concat h).toSubgraph.edgeSet = insert s(v, z) p.toSubgraph.edgeSet := by
  refine ⟨isPath_concat_of_notMem hp h hz, ?_, ?_⟩
  · intro hmem
    rw [Walk.mem_edges_toSubgraph] at hmem
    exact hz (Walk.snd_mem_support_of_mem_edges p hmem)
  · ext e
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_concat, List.concat_eq_append,
      List.mem_append, List.mem_singleton, Set.mem_insert_iff]
    tauto

private noncomputable def incEdges {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) (v : V) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter (fun e => e ∈ H.edgeSet ∧ v ∈ e)

private noncomputable def graphIncEdges {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter (fun e => e ∈ G.edgeSet ∧ v ∈ e)

private lemma card_incEdges_eq_ncard_neighborSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) (v : V) :
    (incEdges H v).card = (H.neighborSet v).ncard := by
  classical
  rw [← Set.ncard_coe_finset]
  have hEq : (incEdges H v : Set (Sym2 V)) = (fun w => s(v, w)) '' H.neighborSet v := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [incEdges, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Subgraph.mem_edgeSet, Sym2.mem_iff, Set.mem_image, Subgraph.mem_neighborSet]
    constructor
    · rintro ⟨hab, rfl | rfl⟩
      · exact ⟨b, hab, rfl⟩
      · exact ⟨a, hab.symm, Sym2.eq_swap⟩
    · rintro ⟨w, hvw, hsw⟩
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsw
      rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hvw, Or.inl rfl⟩
      · exact ⟨hvw.symm, Or.inr rfl⟩
  rw [hEq, Set.ncard_image_of_injective]
  intro w₁ w₂ h
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
  rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private lemma card_graphIncEdges_eq_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (graphIncEdges G v).card = G.degree v := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_).symm
  · intro w hw
    simp only [graphIncEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_edgeSet]
    exact ⟨(mem_neighborFinset G v w).mp hw, Sym2.mem_mk_left v w⟩
  · intro w₁ _ w₂ _ h
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro e he
    induction e using Sym2.ind with | _ a b =>
    simp only [graphIncEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_edgeSet, Sym2.mem_iff] at he
    rcases he with ⟨hab, hve⟩
    rcases hve with rfl | rfl
    · exact ⟨b, (mem_neighborFinset G v b).mpr hab, rfl⟩
    · exact ⟨a, (mem_neighborFinset G v a).mpr hab.symm, Sym2.eq_swap⟩

private lemma even_incEdges_of_isCycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) (v : V) :
    Even (incEdges c.toSubgraph v).card := by
  classical
  rw [card_incEdges_eq_ncard_neighborSet]
  by_cases hv : v ∈ c.support
  · let c' := c.rotate v hv
    have hc' : c'.IsCycle := hc.rotate hv
    have hsub : c'.toSubgraph = c.toSubgraph := Walk.toSubgraph_rotate c hv
    rw [← hsub, hc'.neighborSet_toSubgraph_endpoint]
    have hne : c'.snd ≠ c'.penultimate := hc'.snd_ne_penultimate
    rw [Set.ncard_pair hne]
    exact ⟨1, rfl⟩
  · have hemp : c.toSubgraph.neighborSet v = ∅ := by
      ext w
      simp only [Subgraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hadj
      exact hv (Walk.mem_support_of_adj_toSubgraph hadj)
    rw [hemp, Set.ncard_empty]
    exact ⟨0, rfl⟩

private lemma even_incEdges_of_isPath_of_ne_endpoints {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u w : V} {p : G.Walk u w} (hp : p.IsPath) {v : V} (hvu : v ≠ u) (hvw : v ≠ w) :
    Even (incEdges p.toSubgraph v).card := by
  classical
  rw [card_incEdges_eq_ncard_neighborSet]
  by_cases hv : v ∈ p.support
  · rw [Walk.mem_support_iff_exists_getVert] at hv
    rcases hv with ⟨i, rfl, hi⟩
    have hi0 : i ≠ 0 := by
      intro h0; subst h0; simp at hvu
    have hil : i ≠ p.length := by
      intro hl; subst hl; simp at hvw
    have hi_lt : i < p.length := lt_of_le_of_ne hi hil
    rw [hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hi_lt]
    exact ⟨1, rfl⟩
  · have hemp : p.toSubgraph.neighborSet v = ∅ := by
      ext x
      simp only [Subgraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hadj
      exact hv (Walk.mem_support_of_adj_toSubgraph hadj)
    rw [hemp, Set.ncard_empty]
    exact ⟨0, rfl⟩

private lemma card_incEdges_startpoint_of_isPath {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (huv : u ≠ v) :
    (incEdges p.toSubgraph u).card = 1 := by
  rw [card_incEdges_eq_ncard_neighborSet]
  have hnil : ¬p.Nil := fun h => huv (Walk.Nil.eq h)
  rw [hp.neighborSet_toSubgraph_startpoint hnil, Set.ncard_singleton]

private lemma card_incEdges_endpoint_of_isPath {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (huv : u ≠ v) :
    (incEdges p.toSubgraph v).card = 1 := by
  rw [← Walk.toSubgraph_reverse p]
  exact card_incEdges_startpoint_of_isPath hp.reverse (Ne.symm huv)

private def oddVerts {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun v => Odd (G.degree v))

private structure PathPiece {V : Type*} (G : SimpleGraph V) where
  fst : V
  snd : V
  walk : G.Walk fst snd
  isPath : walk.IsPath
  ne_ends : fst ≠ snd

private def PathPiece.map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) (P : PathPiece G) : PathPiece G' where
  fst := f P.fst
  snd := f P.snd
  walk := P.walk.map f
  isPath := P.isPath.map hf
  ne_ends := hf.ne P.ne_ends

private lemma PathPiece.map_edgeSet {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) (P : PathPiece G) :
    (P.map f hf).walk.toSubgraph.edgeSet = Sym2.map f '' P.walk.toSubgraph.edgeSet := by
  change (P.walk.map f).toSubgraph.edgeSet = _
  rw [Walk.toSubgraph_map, Subgraph.edgeSet_map]

private def endCount {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (v : V) : ℕ :=
  L.countP (fun P => decide (v = P.fst ∨ v = P.snd))

@[local simp]
private lemma endCount_nil {V : Type*} [DecidableEq V] {G : SimpleGraph V} (v : V) :
    endCount ([] : List (PathPiece G)) v = 0 := rfl

private lemma endCount_cons {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (L : List (PathPiece G)) (v : V) :
    endCount (P :: L) v = (if v = P.fst ∨ v = P.snd then 1 else 0) + endCount L v := by
  by_cases h : v = P.fst ∨ v = P.snd <;> simp [endCount, h, Nat.add_comm]

private lemma sum_endCount_eq_two_mul_length {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) :
    (∑ v : V, endCount L v) = 2 * L.length := by
  induction L with
  | nil => simp
  | cons P L ih =>
    simp only [endCount_cons, Finset.sum_add_distrib, ih, List.length_cons]
    have hP : (∑ v : V, if v = P.fst ∨ v = P.snd then (1 : ℕ) else 0) = 2 := by
      have hset : (Finset.univ.filter (fun v : V => v = P.fst ∨ v = P.snd)) = {P.fst, P.snd} := by
        ext v; simp
      rw [← Finset.card_filter, hset, Finset.card_pair P.ne_ends]
    omega

private lemma endCount_map_apply {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) (L : List (PathPiece G)) (v : V) :
    endCount (L.map (PathPiece.map f hf)) (f v) = endCount L v := by
  induction L with
  | nil => rfl
  | cons P L ih =>
    simp only [List.map_cons, endCount_cons, PathPiece.map, ih]
    have hiff : (f v = f P.fst ∨ f v = f P.snd) ↔ (v = P.fst ∨ v = P.snd) := by
      simp [hf.eq_iff]
    simp [hiff]

private lemma endCount_map_of_notMem_range {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) (L : List (PathPiece G)) {w : W}
    (hw : w ∉ Set.range f) :
    endCount (L.map (PathPiece.map f hf)) w = 0 := by
  induction L with
  | nil => rfl
  | cons P L ih =>
    simp only [List.map_cons, endCount_cons, PathPiece.map, ih, add_zero]
    have h1 : w ≠ f P.fst := fun h => hw ⟨P.fst, h.symm⟩
    have h2 : w ≠ f P.snd := fun h => hw ⟨P.snd, h.symm⟩
    simp [h1, h2]

private def edgeUnion {V : Type*} {G : SimpleGraph V} (L : List (PathPiece G)) : Set (Sym2 V) :=
  ⋃ P ∈ L, P.walk.toSubgraph.edgeSet

@[local simp]
private lemma edgeUnion_nil {V : Type*} {G : SimpleGraph V} :
    edgeUnion ([] : List (PathPiece G)) = ∅ := by
  simp [edgeUnion]

private lemma edgeUnion_cons {V : Type*} {G : SimpleGraph V} (P : PathPiece G) (L : List (PathPiece G)) :
    edgeUnion (P :: L) = P.walk.toSubgraph.edgeSet ∪ edgeUnion L := by
  ext e; simp [edgeUnion]

private def PairwiseEdgeDisj {V : Type*} {G : SimpleGraph V} (L : List (PathPiece G)) : Prop :=
  L.Pairwise (fun P Q => Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet)

private def IsPathListDecomp {V : Type*} (G : SimpleGraph V) (L : List (PathPiece G)) : Prop :=
  PairwiseEdgeDisj L ∧ edgeUnion L = G.edgeSet

private lemma PairwiseEdgeDisj.map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) {L : List (PathPiece G)}
    (hL : PairwiseEdgeDisj L) :
    PairwiseEdgeDisj (L.map (PathPiece.map f hf)) := by
  rw [PairwiseEdgeDisj, List.pairwise_map]
  refine hL.imp ?_
  intro P Q hd
  rw [PathPiece.map_edgeSet, PathPiece.map_edgeSet]
  exact Set.disjoint_image_of_injective (sym2_map_injective hf) hd

private lemma edgeUnion_map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) (L : List (PathPiece G)) :
    edgeUnion (L.map (PathPiece.map f hf)) = Sym2.map f '' edgeUnion L := by
  ext e
  simp only [edgeUnion, Set.mem_iUnion, List.mem_map, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨_, ⟨P, hPL, rfl⟩, he⟩
    rw [PathPiece.map_edgeSet] at he
    rcases he with ⟨e₀, he₀, rfl⟩
    exact ⟨e₀, ⟨P, hPL, he₀⟩, rfl⟩
  · rintro ⟨e₀, ⟨P, hPL, he₀⟩, rfl⟩
    refine ⟨P.map f hf, ⟨P, hPL, rfl⟩, ?_⟩
    rw [PathPiece.map_edgeSet]
    exact ⟨e₀, he₀, rfl⟩

private lemma extract_piece {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (p : PathPiece G → Bool)
    (hpos : 0 < L.countP p) :
    ∃ (P : PathPiece G) (L' : List (PathPiece G)),
      p P = true ∧
      (∀ Q ∈ L', Q ∈ L) ∧
      P ∈ L ∧
      (PairwiseEdgeDisj L → PairwiseEdgeDisj L' ∧
        Disjoint P.walk.toSubgraph.edgeSet (edgeUnion L')) ∧
      edgeUnion L = P.walk.toSubgraph.edgeSet ∪ edgeUnion L' ∧
      L.length = L'.length + 1 ∧
      ∀ v : V, endCount L v = (if v = P.fst ∨ v = P.snd then 1 else 0) + endCount L' v := by
  induction L with
  | nil => simp at hpos
  | cons A L ih =>
    by_cases hA : p A = true
    · refine ⟨A, L, hA, fun Q hQ => List.mem_cons_of_mem A hQ, List.mem_cons_self, ?_, ?_, ?_, ?_⟩
      · intro hpd
        rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd
        refine ⟨hpd.2, ?_⟩
        rw [Set.disjoint_left]
        intro e heA heL
        simp only [edgeUnion, Set.mem_iUnion] at heL
        rcases heL with ⟨Q, hQL, heQ⟩
        exact Set.disjoint_left.mp (hpd.1 Q hQL) heA heQ
      · exact edgeUnion_cons A L
      · simp
      · intro v; exact endCount_cons A L v
    · have hAfalse : p A = false := Bool.eq_false_iff.mpr hA
      have hpos' : 0 < L.countP p := by
        rw [List.countP_cons, hAfalse] at hpos
        simpa using hpos
      obtain ⟨P, L', hpP, hsub, hPL, hpd_fn, hunion, hlen, hend⟩ := ih hpos'
      refine ⟨P, A :: L', hpP, ?_, List.mem_cons_of_mem A hPL, ?_, ?_, ?_, ?_⟩
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQ'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem A (hsub Q hQ')
      · intro hpd
        rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd
        obtain ⟨hpdL', hdisjPL'⟩ := hpd_fn hpd.2
        refine ⟨?_, ?_⟩
        · rw [PairwiseEdgeDisj, List.pairwise_cons]
          exact ⟨fun Q hQ => hpd.1 Q (hsub Q hQ), hpdL'⟩
        · rw [edgeUnion_cons]
          exact Disjoint.union_right (hpd.1 P hPL).symm hdisjPL'
      · rw [edgeUnion_cons, edgeUnion_cons, hunion]
        ext e; simp only [Set.mem_union]; tauto
      · simp [hlen]
      · intro v
        rw [endCount_cons, endCount_cons, hend v]
        omega

private def PTree {W : Type*} [Fintype W] [DecidableEq W] (B : SimpleGraph W) : Prop :=
  ∀ (y : W) (t : W → ℕ), (∀ v, v ≠ y → t v ≤ 2) →
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card W ∧
      endCount L y + (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) ≤
        Fintype.card W + 1

private def IsTwoConnected {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ G.Connected ∧
  ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected

private lemma exists_split_at_internal {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List (PathPiece G)} (hL : IsPathListDecomp G L)
    {w u : V} (hwu : G.Adj w u) (h0 : endCount L w = 0) :
    ∃ L' : List (PathPiece G),
      IsPathListDecomp G L' ∧
      endCount L' w = 2 ∧
      ∀ v, v ≠ w → endCount L' v = endCount L v := by
  have hmem_e : s(w, u) ∈ edgeUnion L := by rw [hL.2]; exact hwu
  simp only [edgeUnion, Set.mem_iUnion] at hmem_e
  rcases hmem_e with ⟨P₀, hP₀L, heP₀⟩
  have hpos : 0 < L.countP (fun P => decide (s(w, u) ∈ P.walk.edges)) :=
    List.countP_pos_iff.mpr ⟨P₀, hP₀L, by simpa [Walk.mem_edges_toSubgraph] using heP₀⟩
  obtain ⟨P, L_rest, hpP, _, hPL, hpd_fn, hunion, _, hend⟩ := extract_piece L _ hpos
  obtain ⟨hpd_rest, hdisj_P⟩ := hpd_fn hL.1
  have hw_supp : w ∈ P.walk.support := by
    have he : s(w, u) ∈ P.walk.edges := by simpa using hpP
    exact Walk.fst_mem_support_of_mem_edges P.walk he
  have hw_not_ends : ¬ (w = P.fst ∨ w = P.snd) := by
    have h1 := hend w
    rw [h0] at h1
    intro h; simp [h] at h1; omega
  have hwf : P.fst ≠ w := fun h => hw_not_ends (Or.inl h.symm)
  have hws : w ≠ P.snd := fun h => hw_not_ends (Or.inr h)
  obtain ⟨hp1, hp2, hdisj12, hunion12⟩ := path_split_at_vertex P.walk P.isPath hw_supp
  let P₁ : PathPiece G := ⟨P.fst, w, P.walk.takeUntil w hw_supp, hp1, hwf⟩
  let P₂ : PathPiece G := ⟨w, P.snd, P.walk.dropUntil w hw_supp, hp2, hws⟩
  refine ⟨P₁ :: P₂ :: L_rest, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, hpd_rest⟩
    · intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQ'
      · exact hdisj12
      · refine hdisj_P.mono ?_ ?_
        · rw [← hunion12]; exact Set.subset_union_left
        · intro e he; exact Set.mem_iUnion₂.mpr ⟨Q, hQ', he⟩
    · intro Q hQ
      refine hdisj_P.mono ?_ ?_
      · rw [← hunion12]; exact Set.subset_union_right
      · intro e he; exact Set.mem_iUnion₂.mpr ⟨Q, hQ, he⟩
  · rw [edgeUnion_cons, edgeUnion_cons, ← Set.union_assoc, hunion12, ← hunion, hL.2]
  · rw [endCount_cons, endCount_cons]
    have hrest0 : endCount L_rest w = 0 := by
      have h1 := hend w; rw [h0] at h1; simp [hw_not_ends] at h1; exact h1.symm
    simp [P₁, P₂, hrest0]
  · intro v hvw
    rw [endCount_cons, endCount_cons, hend v]
    have h1 : (v = P₁.fst ∨ v = P₁.snd) ↔ v = P.fst := by
      simp [P₁, hvw]
    have h2 : (v = P₂.fst ∨ v = P₂.snd) ↔ v = P.snd := by
      simp [P₂, hvw]
    simp only [h1, h2]
    by_cases hvf : v = P.fst <;> by_cases hvs : v = P.snd
    · exact absurd (hvf.symm.trans hvs) P.ne_ends
    · simp [hvf, P.ne_ends]
    · simp [hvs, P.ne_ends.symm]
    · simp [hvf, hvs]

private def delEdges {V : Type*} (G : SimpleGraph V) (E : Set (Sym2 V)) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ s(a, b) ∉ E
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 (by rwa [Sym2.eq_swap] at h')⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

private def homLe {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) : G₁ →g G₂ where
  toFun := id
  map_rel' hab := h hab

private lemma homLe_injective {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    Function.Injective (homLe h) := Function.injective_id

private lemma delEdges_le {V : Type*} (G : SimpleGraph V) (E : Set (Sym2 V)) :
    delEdges G E ≤ G := fun _ _ h => h.1

private lemma delEdges_edgeSet {V : Type*} (G : SimpleGraph V) (E : Set (Sym2 V)) :
    (delEdges G E).edgeSet = G.edgeSet \ E := by
  ext e
  induction e using Sym2.ind with | _ a b =>
  rfl

private lemma delEdges_isAcyclic {V : Type*} {G : SimpleGraph V} (h : G.IsAcyclic) (E : Set (Sym2 V)) :
    (delEdges G E).IsAcyclic := by
  intro v c hc
  exact h (c.map (homLe (delEdges_le G E))) (hc.map (homLe_injective (delEdges_le G E)))

private lemma degree_delEdges_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : G.Subgraph)
    [DecidableRel (delEdges G H.edgeSet).Adj] (v : V) :
    (delEdges G H.edgeSet).degree v + (incEdges H v).card = G.degree v := by
  classical
  rw [← card_graphIncEdges_eq_degree (delEdges G H.edgeSet) v,
      ← card_graphIncEdges_eq_degree G v]
  have hdisj : Disjoint (graphIncEdges (delEdges G H.edgeSet) v) (incEdges H v) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [graphIncEdges, incEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      delEdges_edgeSet, Set.mem_sdiff] at h1 h2
    exact h1.1.2 h2.1
  have hunion : graphIncEdges (delEdges G H.edgeSet) v ∪ incEdges H v = graphIncEdges G v := by
    ext e
    simp only [Finset.mem_union, graphIncEdges, incEdges, Finset.mem_filter, Finset.mem_univ,
      true_and, delEdges_edgeSet, Set.mem_sdiff]
    constructor
    · rintro (⟨⟨heG, _⟩, hv⟩ | ⟨heH, hv⟩)
      · exact ⟨heG, hv⟩
      · exact ⟨H.edgeSet_subset heH, hv⟩
    · rintro ⟨heG, hv⟩
      by_cases heH : e ∈ H.edgeSet
      · exact Or.inr ⟨heH, hv⟩
      · exact Or.inl ⟨⟨heG, heH⟩, hv⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma card_edgeFinset_delEdges_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : Set (Sym2 V))
    [DecidableRel (delEdges G E).Adj] {e : Sym2 V} (heG : e ∈ G.edgeSet) (heE : e ∈ E) :
    (delEdges G E).edgeFinset.card < G.edgeFinset.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro x hx
    rw [mem_edgeFinset, delEdges_edgeSet] at hx
    exact mem_edgeFinset.mpr hx.1
  · intro hEq
    have : e ∈ (delEdges G E).edgeFinset := by rw [hEq]; exact mem_edgeFinset.mpr heG
    rw [mem_edgeFinset, delEdges_edgeSet] at this
    exact this.2 heE

private lemma endCount_set {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (i : Fin L.length) (Q' : PathPiece G) (v : V) :
    endCount (L.set i.val Q') v + (if v = (L[i.val]).fst ∨ v = (L[i.val]).snd then 1 else 0) =
      endCount L v + (if v = Q'.fst ∨ v = Q'.snd then 1 else 0) := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons P L' ih =>
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      simp only [List.set_cons_zero, endCount_cons, List.getElem_cons_zero]
      omega
    | succ k =>
      simp only [List.set_cons_succ, endCount_cons, List.getElem_cons_succ]
      have hsub := ih ⟨k, Nat.lt_of_succ_lt_succ hidx⟩
      dsimp only at hsub
      omega

private lemma pairwiseEdgeDisj_set {V : Type*} {G : SimpleGraph V}
    {L : List (PathPiece G)} (hL : PairwiseEdgeDisj L) (i : Fin L.length) (Q' : PathPiece G)
    (hdisj : ∀ (j : Fin L.length), j ≠ i →
      Disjoint Q'.walk.toSubgraph.edgeSet (L[j.val]).walk.toSubgraph.edgeSet) :
    PairwiseEdgeDisj (L.set i.val Q') := by
  rw [PairwiseEdgeDisj, List.pairwise_iff_getElem] at hL ⊢
  intro a b ha hb hab
  simp only [List.length_set] at ha hb
  by_cases hai : a = i.val
  · subst hai
    have hbi : b ≠ i.val := Nat.ne_of_gt hab
    rw [List.getElem_set_self, List.getElem_set_ne (Ne.symm hbi)]
    exact hdisj ⟨b, hb⟩ (fun h => hbi (congrArg Fin.val h))
  · by_cases hbi : b = i.val
    · subst hbi
      rw [List.getElem_set_ne (Ne.symm hai), List.getElem_set_self]
      exact (hdisj ⟨a, ha⟩ (fun h => hai (congrArg Fin.val h))).symm
    · rw [List.getElem_set_ne (Ne.symm hai), List.getElem_set_ne (Ne.symm hbi)]
      exact hL a b ha hb hab

private lemma edgeUnion_set {V : Type*} {G : SimpleGraph V}
    (L : List (PathPiece G)) (i : Fin L.length) (Q' : PathPiece G)
    (hL : PairwiseEdgeDisj L) :
    edgeUnion (L.set i.val Q') =
      Q'.walk.toSubgraph.edgeSet ∪ (edgeUnion L \ (L[i.val]).walk.toSubgraph.edgeSet) := by
  ext e
  simp only [edgeUnion, Set.mem_iUnion, Set.mem_union, Set.mem_sdiff, exists_prop]
  constructor
  · rintro ⟨P, hP, he⟩
    rw [List.mem_iff_getElem] at hP
    rcases hP with ⟨j, hj, rfl⟩
    simp only [List.length_set] at hj
    by_cases hji : j = i.val
    · subst hji
      rw [List.getElem_set_self] at he
      exact Or.inl he
    · rw [List.getElem_set_ne (Ne.symm hji)] at he
      right
      refine ⟨⟨L[j], List.getElem_mem hj, he⟩, ?_⟩
      intro hei
      have hd : Disjoint (L[j]).walk.toSubgraph.edgeSet (L[i.val]).walk.toSubgraph.edgeSet := by
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hL j i.val hj i.isLt hlt
        · exact (List.pairwise_iff_getElem.mp hL i.val j i.isLt hj hgt).symm
      exact Set.disjoint_left.mp hd he hei
  · rintro (heQ | ⟨⟨P, hP, heP⟩, heNot⟩)
    · refine ⟨Q', ?_, heQ⟩
      rw [List.mem_iff_getElem]
      exact ⟨i.val, by simp, by simp⟩
    · rw [List.mem_iff_getElem] at hP
      rcases hP with ⟨j, hj, rfl⟩
      have hji : j ≠ i.val := by intro h; subst h; exact heNot heP
      refine ⟨L[j], ?_, heP⟩
      rw [List.mem_iff_getElem]
      exact ⟨j, by simpa using hj, by rw [List.getElem_set_ne (Ne.symm hji)]⟩

private lemma getElem_edges_eq_mk {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (i : ℕ) (hi : i < w.edges.length),
      w.edges[i] = s(w.getVert i, w.getVert (i + 1))
  | _, _, Walk.nil, _, hi => by simp at hi
  | _, _, Walk.cons h w', 0, _ => by simp
  | _, _, Walk.cons h w', i + 1, hi => by
    simp only [Walk.edges_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
    exact getElem_edges_eq_mk w' i (Nat.lt_of_succ_lt_succ hi)

private lemma takeUntil_append_left_end {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {a b c : V} (p : G.Walk a b) (q : G.Walk b c), p.IsPath →
      ∀ (hm : b ∈ (p.append q).support),
      (p.append q).takeUntil b hm = p
  | _, _, _, Walk.nil, _, _, _ => by simp
  | a, b, _, Walk.cons h p', q, hp, _ => by
    have hiff := (Walk.cons_isPath_iff h p').mp hp
    have hab : a ≠ b := fun heq => hiff.2 (heq ▸ Walk.end_mem_support p')
    simp only [Walk.cons_append, Walk.takeUntil, dif_neg hab]
    exact congrArg (Walk.cons h) (takeUntil_append_left_end p' q hiff.1 _)

private theorem forest_path_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hacyc : F.IsAcyclic) :
    ∃ L : List (PathPiece F),
      IsPathListDecomp F L ∧
      (∀ v : V, endCount L v = if Odd (F.degree v) then 1 else 0) ∧
      L.length = (oddVerts F).card / 2 := by
  classical

  have hlen_of : ∀ (F : SimpleGraph V) [DecidableRel F.Adj] (L : List (PathPiece F)),
      (∀ v : V, endCount L v = if Odd (F.degree v) then 1 else 0) →
      L.length = (oddVerts F).card / 2 := by
    intro F _ L hend
    have hsum := sum_endCount_eq_two_mul_length L
    have hrhs : (∑ v : V, endCount L v) = (oddVerts F).card := by
      simp_rw [hend]
      rw [Finset.sum_boole]
      simp [oddVerts]
    omega

  suffices ∀ (m : ℕ) (F : SimpleGraph V) [DecidableRel F.Adj],
      F.edgeFinset.card = m → F.IsAcyclic →
      ∃ L : List (PathPiece F),
        IsPathListDecomp F L ∧
        (∀ v : V, endCount L v = if Odd (F.degree v) then 1 else 0) by
    obtain ⟨L, hL, hend⟩ := this F.edgeFinset.card F rfl hacyc
    exact ⟨L, hL, hend, hlen_of F L hend⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro F _ hm hacyc
    by_cases hemp : F.edgeFinset = ∅
    · refine ⟨[], ⟨List.Pairwise.nil, ?_⟩, ?_⟩
      · ext e
        have : e ∉ F.edgeSet := by
          intro h; have := mem_edgeFinset.mpr h; rw [hemp] at this; exact Finset.notMem_empty e this
        simp [edgeUnion, this]
      · intro v
        have hdeg0 : F.degree v = 0 := by
          rw [← F.card_neighborFinset_eq_degree, Finset.card_eq_zero]
          ext w; simp only [mem_neighborFinset, Finset.notMem_empty, iff_false]
          intro h; have := mem_edgeFinset.mpr (show s(v, w) ∈ F.edgeSet from h)
          rw [hemp] at this; exact Finset.notMem_empty _ this
        simp [hdeg0]
    ·

      obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let Lset : Set ℕ := {k : ℕ | ∃ (u w : V) (p : F.Walk u w), p.IsPath ∧ p.length = k}
      have hne_Lset : Lset.Nonempty := by
        induction e₀ using Sym2.ind with | _ a b =>
        have hab : F.Adj a b := mem_edgeFinset.mp he₀
        exact ⟨1, a, b, Walk.cons hab Walk.nil,
          Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne]), rfl⟩
      have hbdd_Lset : BddAbove Lset := by
        refine ⟨Fintype.card V, ?_⟩
        rintro k ⟨u, w, p, hp, rfl⟩
        exact Nat.le_of_lt hp.length_lt
      let kmax := sSup Lset
      have hkmax_mem : kmax ∈ Lset := Nat.sSup_mem hne_Lset hbdd_Lset
      have hkmax_ge1 : 1 ≤ kmax := by
        induction e₀ using Sym2.ind with | _ a b =>
        have hab : F.Adj a b := mem_edgeFinset.mp he₀
        have h1 : 1 ∈ Lset := ⟨a, b, Walk.cons hab Walk.nil,
          Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne]), rfl⟩
        exact le_csSup hbdd_Lset h1
      rcases hkmax_mem with ⟨u, w, p, hp, hplen⟩
      have huw : u ≠ w := by
        intro h; subst h
        have hnil : p = Walk.nil := by
          cases p with
          | nil => rfl
          | cons h p' => exfalso; exact ((Walk.cons_isPath_iff h p').mp hp).2 (Walk.end_mem_support p')
        subst hnil; simp at hplen; omega

      have hdeg_end : ∀ {a b : V} (q : F.Walk a b), q.IsPath → q.length = kmax → a ≠ b →
          F.degree a = 1 := by
        intro a b q hq hqlen hab
        have hnil : ¬q.Nil := fun h => hab (Walk.Nil.eq h)
        have hsnd_adj : F.Adj a q.snd := q.adj_snd hnil
        have hnbr_eq : F.neighborFinset a = {q.snd} := by
          ext x
          simp only [mem_neighborFinset, Finset.mem_singleton]
          constructor
          · intro hax
            by_contra hx_ne
            by_cases hx_sup : x ∈ q.support
            ·
              let r := (q.takeUntil x hx_sup).reverse
              have hr_path : r.IsPath := (hq.takeUntil hx_sup).reverse
              have hax_not_r : s(a, x) ∉ r.edges := by
                intro hmem
                have hmem' : s(a, x) ∈ (q.takeUntil x hx_sup).edges := by
                  rwa [Walk.edges_reverse, List.mem_reverse] at hmem

                have hsub_adj : (q.takeUntil x hx_sup).toSubgraph.Adj a x :=
                  (Walk.mem_edges_toSubgraph _).mpr hmem'
                have hq_adj : q.toSubgraph.Adj a x := by
                  have hsub := Walk.edges_takeUntil_subset_edges q hx_sup hmem'
                  exact (Walk.mem_edges_toSubgraph q).mpr hsub
                have hx_mem_ns : x ∈ q.toSubgraph.neighborSet a := hq_adj
                rw [hq.neighborSet_toSubgraph_startpoint hnil, Set.mem_singleton_iff] at hx_mem_ns
                exact hx_ne hx_mem_ns
              have hcyc : (Walk.cons hax r).IsCycle :=
                (Walk.cons_isCycle_iff r hax).mpr ⟨hr_path, hax_not_r⟩
              exact hacyc (Walk.cons hax r) hcyc
            ·
              have hlonger : kmax + 1 ∈ Lset :=
                ⟨x, b, Walk.cons hax.symm q, (Walk.cons_isPath_iff hax.symm q).mpr ⟨hq, hx_sup⟩,
                  by simp [hqlen]⟩
              have hle := le_csSup hbdd_Lset hlonger
              omega
          · rintro rfl; exact hsnd_adj
        rw [← F.card_neighborFinset_eq_degree, hnbr_eq, Finset.card_singleton]
      have hdeg_u : F.degree u = 1 := hdeg_end p hp hplen huw
      have hdeg_w : F.degree w = 1 := hdeg_end p.reverse hp.reverse (by simp [hplen]) huw.symm

      let F' := delEdges F p.toSubgraph.edgeSet
      have hF'_le : F' ≤ F := delEdges_le F _
      have hF'_acyc : F'.IsAcyclic := delEdges_isAcyclic hacyc _
      have hF'_lt : F'.edgeFinset.card < m := by
        rw [← hm]
        have hnil : ¬p.Nil := fun h => huw (Walk.Nil.eq h)
        exact card_edgeFinset_delEdges_lt F p.toSubgraph.edgeSet (e := s(u, p.snd))
          (p.adj_snd hnil) (p.toSubgraph_adj_snd hnil)
      obtain ⟨L', hL'_dec, hL'_end⟩ := ih F'.edgeFinset.card hF'_lt F' rfl hF'_acyc
      let P : PathPiece F := ⟨u, w, p, hp, huw⟩
      let L : List (PathPiece F) := P :: L'.map (PathPiece.map (homLe hF'_le) (homLe_injective hF'_le))
      refine ⟨L, ⟨?_, ?_⟩, ?_⟩
      ·
        rw [PairwiseEdgeDisj, List.pairwise_cons]
        refine ⟨?_, hL'_dec.1.map (homLe hF'_le) (homLe_injective hF'_le)⟩
        intro Q hQ
        rw [List.mem_map] at hQ
        rcases hQ with ⟨Q', hQ', rfl⟩
        rw [PathPiece.map_edgeSet, Set.disjoint_left]
        rintro e heP ⟨e₀, he₀, rfl⟩
        have he₀' : e₀ ∈ F'.edgeSet := by
          rw [← hL'_dec.2]
          exact Set.mem_iUnion₂.mpr ⟨Q', hQ', he₀⟩
        rw [delEdges_edgeSet] at he₀'
        have heq : Sym2.map (homLe hF'_le) e₀ = e₀ := by
          induction e₀ using Sym2.ind with | _ a b => rfl
        rw [heq] at heP
        exact he₀'.2 heP
      ·
        ext e
        simp only [L, edgeUnion, List.mem_cons, Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨Q, rfl | hQm, heQ⟩
          · exact p.toSubgraph.edgeSet_subset heQ
          · rw [List.mem_map] at hQm
            rcases hQm with ⟨Q', hQ', rfl⟩
            rw [PathPiece.map_edgeSet] at heQ
            rcases heQ with ⟨e₀, he₀, rfl⟩
            have he₀' : e₀ ∈ F'.edgeSet := by
              rw [← hL'_dec.2]; exact Set.mem_iUnion₂.mpr ⟨Q', hQ', he₀⟩
            have heq : Sym2.map (homLe hF'_le) e₀ = e₀ := by
              induction e₀ using Sym2.ind with | _ a b => rfl
            rw [heq]
            exact (delEdges_edgeSet F _ ▸ he₀').1
        · intro heF
          by_cases hep : e ∈ p.toSubgraph.edgeSet
          · exact ⟨P, Or.inl rfl, hep⟩
          · have heF' : e ∈ F'.edgeSet := by rw [delEdges_edgeSet]; exact ⟨heF, hep⟩
            rw [← hL'_dec.2] at heF'
            rcases Set.mem_iUnion₂.mp heF' with ⟨Q', hQ', heQ'⟩
            refine ⟨Q'.map (homLe hF'_le) (homLe_injective hF'_le),
              Or.inr (List.mem_map.mpr ⟨Q', hQ', rfl⟩), ?_⟩
            rw [PathPiece.map_edgeSet]
            refine ⟨e, heQ', ?_⟩
            induction e using Sym2.ind with | _ a b => rfl
      ·
        intro v
        have hmap_end : endCount (L'.map (PathPiece.map (homLe hF'_le) (homLe_injective hF'_le))) v =
            endCount L' v := by
          have h := endCount_map_apply (homLe hF'_le) (homLe_injective hF'_le) L' v
          exact h
        rw [show L = P :: L'.map (PathPiece.map (homLe hF'_le) (homLe_injective hF'_le)) from rfl,
          endCount_cons, hmap_end, hL'_end v]
        have hdeg_rel : F'.degree v + (incEdges p.toSubgraph v).card = F.degree v :=
          degree_delEdges_subgraph F p.toSubgraph v
        by_cases hvu : v = u
        · subst hvu
          have hinc1 : (incEdges p.toSubgraph v).card = 1 :=
            card_incEdges_startpoint_of_isPath hp huw
          have hF'0 : F'.degree v = 0 := by omega
          simp [P, hdeg_u, hF'0]
        · by_cases hvw : v = w
          · subst hvw
            have hinc1 : (incEdges p.toSubgraph v).card = 1 :=
              card_incEdges_endpoint_of_isPath hp huw
            have hF'0 : F'.degree v = 0 := by omega
            simp [P, hdeg_w, hF'0]
          · have hev_inc : Even (incEdges p.toSubgraph v).card :=
              even_incEdges_of_isPath_of_ne_endpoints hp hvu hvw
            have hodd_iff : Odd (F'.degree v) ↔ Odd (F.degree v) := by
              rcases hev_inc with ⟨r, hr⟩
              constructor <;> rintro ⟨t, ht⟩
              · exact ⟨t + r, by omega⟩
              · exact ⟨t - r, by omega⟩
            simp [P, hvu, hvw, hodd_iff]

private def IsFirstStepFrom {V : Type*} {G : SimpleGraph V}
    (Q : PathPiece G) (p v w : V) : Prop :=
  ∃ (z : V) (qL : G.Walk z p) (h : G.Adj p w) (qR' : G.Walk w v),
    (qL.append (Walk.cons h qR')).IsPath ∧
    ((Q.fst = z ∧ Q.snd = v) ∨ (Q.fst = v ∧ Q.snd = z)) ∧
    Q.walk.toSubgraph.edgeSet = (qL.append (Walk.cons h qR')).toSubgraph.edgeSet ∧
    (∀ u, u ∈ Q.walk.support ↔ u ∈ (qL.append (Walk.cons h qR')).support)

private lemma isFirstStepFrom_edge_mem {V : Type*} {G : SimpleGraph V}
    {Q : PathPiece G} {p v w : V} (h : IsFirstStepFrom Q p v w) :
    s(p, w) ∈ Q.walk.toSubgraph.edgeSet := by
  rcases h with ⟨z, qL, hadj, qR', _, _, hE, _⟩
  rw [hE, Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append]
  right
  simp

private lemma isFirstStepFrom_ne {V : Type*} {G : SimpleGraph V}
    {Q : PathPiece G} {p v w : V} (h : IsFirstStepFrom Q p v w) :
    p ≠ w ∧ p ≠ v := by
  rcases h with ⟨z, qL, hadj, qR', hpath, _, _, _⟩
  refine ⟨hadj.ne, ?_⟩
  have hR : (Walk.cons hadj qR').IsPath := hpath.of_append_right
  intro hpv; subst hpv
  exact ((Walk.cons_isPath_iff hadj qR').mp hR).2 (Walk.end_mem_support qR')

private lemma exists_isFirstStepFrom {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (Q : PathPiece G) {p v : V}
    (hv : v = Q.fst ∨ v = Q.snd) (hp : p ∈ Q.walk.support) (hpv : p ≠ v) :
    ∃ w : V, IsFirstStepFrom Q p v w := by

  have horient : ∃ (z : V) (q : G.Walk z v),
      q.IsPath ∧
      ((Q.fst = z ∧ Q.snd = v) ∨ (Q.fst = v ∧ Q.snd = z)) ∧
      Q.walk.toSubgraph.edgeSet = q.toSubgraph.edgeSet ∧
      (∀ u, u ∈ Q.walk.support ↔ u ∈ q.support) := by
    rcases hv with rfl | rfl
    · exact ⟨Q.snd, Q.walk.reverse, Q.isPath.reverse, Or.inr ⟨rfl, rfl⟩,
        congrArg Subgraph.edgeSet (Walk.toSubgraph_reverse Q.walk).symm, by simp [Walk.support_reverse]⟩
    · exact ⟨Q.fst, Q.walk, Q.isPath, Or.inl ⟨rfl, rfl⟩, rfl, fun _ => Iff.rfl⟩
  rcases horient with ⟨z, q, hq, hends, hE, hS⟩
  have hpq : p ∈ q.support := (hS p).mp hp
  let qL := q.takeUntil p hpq
  let qR := q.dropUntil p hpq
  have hspec : qL.append qR = q := q.take_spec hpq
  cases hqR : qR with
  | nil =>
    exact absurd (Walk.Nil.eq (hqR ▸ Walk.Nil.nil)) hpv
  | @cons _ w _ hadj qR' =>
    refine ⟨w, z, qL, hadj, qR', ?_, hends, ?_, ?_⟩
    · rwa [← hqR, hspec]
    · rw [hE, ← hqR, hspec]
    · intro u; rw [hS u, ← hqR, hspec]

private lemma isFirstStepFrom_same_path_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {Q : PathPiece G} {p v₁ v₂ w : V}
    (h1 : IsFirstStepFrom Q p v₁ w) (h2 : IsFirstStepFrom Q p v₂ w) :
    v₁ = v₂ := by
  by_contra hne
  rcases h1 with ⟨z₁, qL₁, hadj₁, qR₁', hp1, hends1, hE1, _⟩
  rcases h2 with ⟨z₂, qL₂, hadj₂, qR₂', hp2, hends2, hE2, _⟩

  have hz1 : z₁ = v₂ := by
    rcases hends1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hends2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact absurd (h1b.symm.trans h2b) hne
    · exact h1a.symm.trans h2a
    · exact h1b.symm.trans h2b
    · exact absurd (h1a.symm.trans h2a) hne

  let Gq := Q.walk.toSubgraph.coe

  have huniq : ∀ {a b : V} (r₁ r₂ : G.Walk a b), r₁.IsPath → r₂.IsPath →
      r₁.toSubgraph.edgeSet = r₂.toSubgraph.edgeSet → r₁ = r₂ := by
    intro a b r₁
    induction r₁ with
    | @nil a =>
      intro r₂ _ _ hEq
      cases r₂ with
      | nil => rfl
      | @cons _ mid _ h r₂' =>
        exfalso
        have hmem : s(a, mid) ∈ (Walk.cons h r₂').toSubgraph.edgeSet := by
          rw [Walk.mem_edges_toSubgraph, Walk.edges_cons]; exact List.mem_cons_self
        rw [← hEq, Walk.mem_edges_toSubgraph, Walk.edges_nil] at hmem
        exact List.not_mem_nil hmem
    | @cons a mid₁ _ h₁ r₁' ih =>
      intro r₂ hr₁ hr₂ hEq
      cases r₂ with
      | nil =>
        exfalso
        have hmem : s(a, mid₁) ∈ (Walk.cons h₁ r₁').toSubgraph.edgeSet := by
          rw [Walk.mem_edges_toSubgraph, Walk.edges_cons]; exact List.mem_cons_self
        rw [hEq, Walk.mem_edges_toSubgraph, Walk.edges_nil] at hmem
        exact List.not_mem_nil hmem
      | @cons _ mid₂ _ h₂ r₂' =>
        have h1_iff := (Walk.cons_isPath_iff h₁ r₁').mp hr₁
        have h2_iff := (Walk.cons_isPath_iff h₂ r₂').mp hr₂
        have hmem2 : s(a, mid₂) ∈ (Walk.cons h₁ r₁').toSubgraph.edgeSet := by
          rw [hEq, Walk.mem_edges_toSubgraph, Walk.edges_cons]; exact List.mem_cons_self
        rw [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons] at hmem2
        have hmid : mid₁ = mid₂ := by
          rcases hmem2 with heq | hmem_r1'
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            rcases heq with ⟨_, h⟩ | ⟨h, _⟩
            · exact h.symm
            · exact absurd h h₁.ne
          · exfalso; exact h1_iff.2 (Walk.fst_mem_support_of_mem_edges r₁' hmem_r1')
        subst hmid
        have hEq' : r₁'.toSubgraph.edgeSet = r₂'.toSubgraph.edgeSet := by
          ext e
          have hnot1 : s(a, mid₁) ∉ r₁'.toSubgraph.edgeSet := by
            intro hm; rw [Walk.mem_edges_toSubgraph] at hm
            exact h1_iff.2 (Walk.fst_mem_support_of_mem_edges r₁' hm)
          have hnot2 : s(a, mid₁) ∉ r₂'.toSubgraph.edgeSet := by
            intro hm; rw [Walk.mem_edges_toSubgraph] at hm
            exact h2_iff.2 (Walk.fst_mem_support_of_mem_edges r₂' hm)
          have hce1 : (Walk.cons h₁ r₁').toSubgraph.edgeSet = insert s(a, mid₁) r₁'.toSubgraph.edgeSet := by
            ext x; simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]
          have hce2 : (Walk.cons h₂ r₂').toSubgraph.edgeSet = insert s(a, mid₁) r₂'.toSubgraph.edgeSet := by
            ext x; simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]
          have hmem_iff : e ∈ insert s(a, mid₁) r₁'.toSubgraph.edgeSet ↔
              e ∈ insert s(a, mid₁) r₂'.toSubgraph.edgeSet := by
            rw [← hce1, ← hce2, hEq]
          by_cases he : e = s(a, mid₁)
          · subst he; exact iff_of_false hnot1 hnot2
          · simpa [Set.mem_insert_iff, he] using hmem_iff
        exact congrArg (Walk.cons h₁) (ih r₂' h1_iff.1 h2_iff.1 hEq')
  subst hz1
  have hz2 : z₂ = v₁ := by
    rcases hends1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hends2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact absurd (h1b.symm.trans h2b) hne
    · exact h2b.symm.trans h1b
    · exact h2a.symm.trans h1a
    · exact absurd (h1a.symm.trans h2a) hne
  subst hz2
  have hEq_walks : qL₁.append (Walk.cons hadj₁ qR₁') =
      (qL₂.append (Walk.cons hadj₂ qR₂')).reverse := by
    apply huniq _ _ hp1 hp2.reverse
    rw [Walk.toSubgraph_reverse, ← hE1, ← hE2]
  have h1_edges := hp1.isTrail.edges_nodup
  rw [Walk.edges_append, List.nodup_append] at h1_edges
  have hp_in_q1 : p ∈ (qL₁.append (Walk.cons hadj₁ qR₁')).support := by
    rw [Walk.support_append]; exact List.mem_append_left _ (Walk.end_mem_support qL₁)
  have htake1 : (qL₁.append (Walk.cons hadj₁ qR₁')).takeUntil p hp_in_q1 = qL₁ :=
    takeUntil_append_left_end qL₁ (Walk.cons hadj₁ qR₁') (Walk.IsPath.of_append_left hp1) hp_in_q1
  have hp_in_q2r : p ∈ (qL₂.append (Walk.cons hadj₂ qR₂')).reverse.support := by
    rw [← hEq_walks]; exact hp_in_q1
  have htake2 : (qL₂.append (Walk.cons hadj₂ qR₂')).reverse.takeUntil p hp_in_q2r =
      (Walk.cons hadj₂ qR₂').reverse := by
    have hr_eq : (qL₂.append (Walk.cons hadj₂ qR₂')).reverse =
        (Walk.cons hadj₂ qR₂').reverse.append qL₂.reverse := Walk.reverse_append _ _
    have : ∀ (r : G.Walk z₁ z₂) (hr : r = (Walk.cons hadj₂ qR₂').reverse.append qL₂.reverse)
        (hpr : p ∈ r.support), r.takeUntil p hpr = (Walk.cons hadj₂ qR₂').reverse := by
      intro r hr hpr; subst hr
      exact takeUntil_append_left_end _ _ (Walk.IsPath.of_append_right hp2).reverse hpr
    exact this _ hr_eq hp_in_q2r
  have hqL1_eq : qL₁ = (Walk.cons hadj₂ qR₂').reverse := by
    have : ∀ (r₁ r₂ : G.Walk z₁ z₂) (heq : r₁ = r₂) (h1 : p ∈ r₁.support) (h2 : p ∈ r₂.support),
        r₁.takeUntil p h1 = r₂.takeUntil p h2 := by
      intro r₁ r₂ heq h1 h2; subst heq; rfl
    rw [← htake1, ← htake2]
    exact this _ _ hEq_walks hp_in_q1 hp_in_q2r
  have hmem_qL1 : s(p, w) ∈ qL₁.edges := by
    rw [hqL1_eq, Walk.edges_reverse, List.mem_reverse, Walk.edges_cons]
    exact List.mem_cons_self
  have hmem_qR1 : s(p, w) ∈ (Walk.cons hadj₁ qR₁').edges := List.mem_cons_self
  exact h1_edges.2.2 _ hmem_qL1 _ hmem_qR1 rfl

private theorem flip_half_path {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (Q : PathPiece G) {p y w₁ : V}
    (hstep : IsFirstStepFrom Q p y w₁)
    (hpy : G.Adj p y) (hpy_not : s(p, y) ∉ Q.walk.toSubgraph.edgeSet) :
    ∃ (z : V) (Q' : PathPiece G),
      ((Q.fst = z ∧ Q.snd = y) ∨ (Q.fst = y ∧ Q.snd = z)) ∧
      Q'.fst = z ∧ Q'.snd = w₁ ∧
      (∀ u, u ∈ Q'.walk.support ↔ u ∈ Q.walk.support) ∧
      Q'.walk.toSubgraph.edgeSet = insert s(p, y) (Q.walk.toSubgraph.edgeSet \ {s(p, w₁)}) ∧
      (∀ w₂ : V, IsFirstStepFrom Q p z w₂ → IsFirstStepFrom Q' p z w₂) := by
  rcases hstep with ⟨z, qL, h_pw₁, qR', hpath, hends, hE, hS⟩
  have hqL_path : qL.IsPath := hpath.of_append_left
  have hqR_path : (Walk.cons h_pw₁ qR').IsPath := hpath.of_append_right
  have hqR_iff := (Walk.cons_isPath_iff h_pw₁ qR').mp hqR_path
  have hqR'_path : qR'.IsPath := hqR_iff.1
  have hp_not_qR' : p ∉ qR'.support := hqR_iff.2

  let qR_flip : G.Walk p w₁ := Walk.cons hpy qR'.reverse
  have hqR_flip_path : qR_flip.IsPath :=
    (Walk.cons_isPath_iff hpy qR'.reverse).mpr ⟨hqR'_path.reverse, by simpa [Walk.support_reverse] using hp_not_qR'⟩
  have hnd_orig := hpath.support_nodup
  rw [Walk.support_append, List.nodup_append] at hnd_orig
  have hdisj_sup : qL.support.Disjoint qR_flip.support.tail := by
    intro u huL huR
    simp only [qR_flip, Walk.support_cons, List.tail_cons, Walk.support_reverse, List.mem_reverse] at huR
    exact hnd_orig.2.2 u huL u (by simpa [Walk.support_cons] using huR) rfl
  let q' : G.Walk z w₁ := qL.append qR_flip
  have hq'_path : q'.IsPath := isPath_append_of_disjoint hqL_path hqR_flip_path hdisj_sup
  have hzw₁ : z ≠ w₁ := by
    intro h; subst h
    have hw1_in_tail : z ∈ qR_flip.support.tail := by
      simp only [qR_flip, Walk.support_cons, List.tail_cons, Walk.support_reverse, List.mem_reverse]
      exact Walk.start_mem_support qR'
    exact hdisj_sup (Walk.start_mem_support qL) hw1_in_tail
  let Q' : PathPiece G := ⟨z, w₁, q', hq'_path, hzw₁⟩

  have hq'_edges : q'.toSubgraph.edgeSet = insert s(p, y) (Q.walk.toSubgraph.edgeSet \ {s(p, w₁)}) := by
    have hnd_e := hpath.isTrail.edges_nodup
    rw [Walk.edges_append, Walk.edges_cons, List.nodup_append] at hnd_e
    have hpw1_not_qL : s(p, w₁) ∉ qL.edges :=
      fun hm => hnd_e.2.2 _ hm _ List.mem_cons_self rfl
    have hpw1_not_qR' : s(p, w₁) ∉ qR'.edges := (List.nodup_cons.mp hnd_e.2.1).1
    ext e
    rw [hE]
    simp only [q', qR_flip, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons, Walk.edges_reverse,
      List.mem_append, List.mem_cons, List.mem_reverse]
    constructor
    · rintro (hL | rfl | hR)
      · exact Or.inr ⟨Or.inl hL, fun heq => hpw1_not_qL (heq ▸ hL)⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨Or.inr (Or.inr hR), fun heq => hpw1_not_qR' (heq ▸ hR)⟩
    · rintro (rfl | ⟨hL | rfl | hR, hne⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hL
      · exact absurd rfl hne
      · exact Or.inr (Or.inr hR)

  have hq'_sup : ∀ u, u ∈ q'.support ↔ u ∈ Q.walk.support := by
    intro u
    rw [hS u]
    simp only [q', qR_flip, Walk.support_append, Walk.support_cons, List.tail_cons,
      Walk.support_reverse, List.mem_append, List.mem_reverse]
  refine ⟨z, Q', hends, rfl, rfl, hq'_sup, hq'_edges, ?_⟩

  intro w₂ hstep2
  have hpz : p ≠ z := (isFirstStepFrom_ne hstep2).2

  cases hqLr : qL.reverse with
  | nil => exact absurd (Walk.Nil.eq (hqLr ▸ Walk.Nil.nil)) hpz
  | @cons _ z₁ _ h_pz₁ qL' =>

    have hrev_orig : (qL.append (Walk.cons h_pw₁ qR')).reverse =
        (Walk.cons h_pw₁ qR').reverse.append (Walk.cons h_pz₁ qL') := by
      rw [Walk.reverse_append, hqLr]
    have hrev_new : q'.reverse = qR_flip.reverse.append (Walk.cons h_pz₁ qL') := by
      dsimp only [q']; rw [Walk.reverse_append, hqLr]

    have hw2_eq : w₂ = z₁ := by
      have hm2 := isFirstStepFrom_edge_mem hstep2
      rw [hE, Walk.mem_edges_toSubgraph, ← List.mem_reverse, ← Walk.edges_reverse, hrev_orig] at hm2

      have hne_yz : y ≠ z := by
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Q.ne_ends.symm
        · exact Q.ne_ends
      have hw2_ne_w1 : w₂ ≠ w₁ := by
        intro heq; subst heq
        have hstep1 : IsFirstStepFrom Q p y w₂ := ⟨z, qL, h_pw₁, qR', hpath, hends, hE, hS⟩
        exact hne_yz (isFirstStepFrom_same_path_eq hstep1 hstep2)

      rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse,
        Walk.edges_cons, Walk.edges_cons, List.mem_cons, List.mem_cons] at hm2
      rcases hm2 with (heq | hm_qR') | (heq | hm_qL')
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd h hw2_ne_w1
        · exact absurd h h_pw₁.ne
      · exfalso; exact hp_not_qR' (Walk.fst_mem_support_of_mem_edges qR' hm_qR')
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h h_pz₁.ne
      · exfalso
        have hqL_rev_path : (Walk.cons h_pz₁ qL').IsPath := hqLr ▸ hqL_path.reverse
        exact ((Walk.cons_isPath_iff h_pz₁ qL').mp hqL_rev_path).2
          (Walk.fst_mem_support_of_mem_edges qL' hm_qL')
    subst hw2_eq

    refine ⟨w₁, qR_flip.reverse, h_pz₁, qL', ?_, Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩
    · rw [← hrev_new]; exact hq'_path.reverse
    · change q'.toSubgraph.edgeSet = _
      rw [← hrev_new, Walk.toSubgraph_reverse]
    · intro u
      change u ∈ q'.support ↔ _
      rw [← hrev_new, Walk.support_reverse, List.mem_reverse]

private theorem absorb_chain {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (m : ℕ) :
    ∀ (L : List (PathPiece G)) (_hL : PairwiseEdgeDisj L)
      (p : V) (w : Fin (m + 1) → V) (idx : Fin (m + 1) → Fin L.length),
      Function.Injective w →
      (∀ i, w i ≠ p) →
      G.Adj p (w 0) →
      s(p, w 0) ∉ edgeUnion L →
      (∀ i : Fin (m + 1), w i = (L[idx i]).fst ∨ w i = (L[idx i]).snd) →
      (∀ (i : Fin m), IsFirstStepFrom (L[idx i.castSucc]) p (w i.castSucc) (w i.succ)) →
      p ∉ (L[idx (Fin.last m)]).walk.support →
      ∃ L' : List (PathPiece G),
        L'.length = L.length ∧
        PairwiseEdgeDisj L' ∧
        edgeUnion L' = insert s(p, w 0) (edgeUnion L) ∧
        endCount L' p = endCount L p + 1 ∧
        endCount L' (w 0) + 1 = endCount L (w 0) ∧
        (∀ v : V, v ≠ p → v ≠ w 0 → endCount L' v = endCount L v) := by
  induction m with
  | zero =>
    intro L hL p w idx _ hne_p hadj hnot hends _ hp_not

    let i0 : Fin L.length := idx 0
    let Q : PathPiece G := L[i0.val]
    have hQ_end : w 0 = Q.fst ∨ w 0 = Q.snd := hends 0
    have hp_not_Q : p ∉ Q.walk.support := hp_not

    have horient_gen : ∀ (Q : PathPiece G) (x : V), (x = Q.fst ∨ x = Q.snd) → p ∉ Q.walk.support →
        ∃ (z : V) (q : G.Walk z x),
          q.IsPath ∧
          ((Q.fst = z ∧ Q.snd = x) ∨ (Q.fst = x ∧ Q.snd = z)) ∧
          Q.walk.toSubgraph.edgeSet = q.toSubgraph.edgeSet ∧
          p ∉ q.support := by
      intro Q x hx hpnot
      rcases hx with rfl | rfl
      · exact ⟨Q.snd, Q.walk.reverse, Q.isPath.reverse, Or.inr ⟨rfl, rfl⟩,
          congrArg Subgraph.edgeSet (Walk.toSubgraph_reverse Q.walk).symm,
          by simpa [Walk.support_reverse] using hpnot⟩
      · exact ⟨Q.fst, Q.walk, Q.isPath, Or.inl ⟨rfl, rfl⟩, rfl, hpnot⟩
    rcases horient_gen Q (w 0) hQ_end hp_not_Q with ⟨z, q, hq, hQ_ends, hQ_edge, hp_not_q⟩
    have hext := extend_path_by_fresh_vertex q hq hadj.symm hp_not_q
    have hzp : z ≠ p := fun h => hp_not_q (h ▸ Walk.start_mem_support q)
    let Q' : PathPiece G := ⟨z, p, q.concat hadj.symm, hext.1, hzp⟩
    have hQ'_edge : Q'.walk.toSubgraph.edgeSet = insert s(p, w 0) Q.walk.toSubgraph.edgeSet := by
      change (q.concat hadj.symm).toSubgraph.edgeSet = _
      rw [hext.2.2, ← hQ_edge, Sym2.eq_swap]
    let L' := L.set i0.val Q'
    have hL'_disj : PairwiseEdgeDisj L' := by
      apply pairwiseEdgeDisj_set hL i0 Q'
      intro j hji
      rw [hQ'_edge, Set.disjoint_insert_left]
      refine ⟨?_, ?_⟩
      · intro hm
        exact hnot (Set.mem_iUnion₂.mpr ⟨L[j.val], List.getElem_mem j.isLt, hm⟩)
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji.symm) with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hL i0.val j.val i0.isLt j.isLt hlt
        · exact (List.pairwise_iff_getElem.mp hL j.val i0.val j.isLt i0.isLt hgt).symm
    have hL'_union : edgeUnion L' = insert s(p, w 0) (edgeUnion L) := by
      rw [edgeUnion_set L i0 Q' hL, hQ'_edge]
      ext e
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff]
      have hQ_sub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion L :=
        fun x hx => Set.mem_iUnion₂.mpr ⟨Q, List.getElem_mem i0.isLt, hx⟩
      by_cases heQ : e ∈ Q.walk.toSubgraph.edgeSet
      · have heL := hQ_sub heQ
        tauto
      · tauto
    have hQ_iff : ∀ v : V, (v = Q.fst ∨ v = Q.snd) ↔ (v = z ∨ v = w 0) := by
      intro v
      rcases hQ_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]; exact or_comm
    have hne_zw0 : z ≠ w 0 := by
      rcases hQ_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact Q.ne_ends
      · rw [← h1, ← h2]; exact Q.ne_ends.symm
    refine ⟨L', List.length_set, hL'_disj, hL'_union, ?_, ?_, ?_⟩
    · have hc := endCount_set L i0 Q' p
      have h1 : ¬(p = Q.fst ∨ p = Q.snd) := by rw [hQ_iff]; push Not; exact ⟨hzp.symm, (hne_p 0).symm⟩
      have h2 : p = Q'.fst ∨ p = Q'.snd := Or.inr rfl
      change endCount L' p + (if p = Q.fst ∨ p = Q.snd then 1 else 0) =
        endCount L p + (if p = Q'.fst ∨ p = Q'.snd then 1 else 0) at hc
      simp only [h1, h2, ↓reduceIte] at hc
      omega
    · have hc := endCount_set L i0 Q' (w 0)
      have h1 : w 0 = Q.fst ∨ w 0 = Q.snd := (hQ_iff _).mpr (Or.inr rfl)
      have h2 : ¬(w 0 = Q'.fst ∨ w 0 = Q'.snd) := by
        push Not; exact ⟨hne_zw0.symm, hne_p 0⟩
      change endCount L' (w 0) + (if w 0 = Q.fst ∨ w 0 = Q.snd then 1 else 0) =
        endCount L (w 0) + (if w 0 = Q'.fst ∨ w 0 = Q'.snd then 1 else 0) at hc
      simp only [h1, h2, ↓reduceIte] at hc
      omega
    · intro v hvp hvw0
      have hc := endCount_set L i0 Q' v
      have hiff : (v = Q.fst ∨ v = Q.snd) ↔ (v = Q'.fst ∨ v = Q'.snd) := by
        rw [hQ_iff]; simp only [Q', hvw0, hvp, or_false]
      change endCount L' v + (if v = Q.fst ∨ v = Q.snd then 1 else 0) =
        endCount L v + (if v = Q'.fst ∨ v = Q'.snd then 1 else 0) at hc
      by_cases hvz : v = Q.fst ∨ v = Q.snd
      · have hvz' := hiff.mp hvz
        simp only [hvz, hvz', ↓reduceIte] at hc; omega
      · have hvz' : ¬(v = Q'.fst ∨ v = Q'.snd) := fun h => hvz (hiff.mpr h)
        simp only [hvz, hvz', ↓reduceIte] at hc; omega
  | succ m ih =>
    intro L hL p w idx hw_inj hne_p hadj hnot hends hsteps hp_not

    let i0 : Fin L.length := idx 0
    let Q₀ : PathPiece G := L[i0.val]
    have h01_fin : (0 : Fin (m + 2)) ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
    have hne_01 : w 0 ≠ w 1 := fun h => h01_fin (hw_inj h)
    have hstep0 : IsFirstStepFrom Q₀ p (w 0) (w 1) := hsteps 0
    have hnot_Q0 : s(p, w 0) ∉ Q₀.walk.toSubgraph.edgeSet :=
      fun hm => hnot (Set.mem_iUnion₂.mpr ⟨Q₀, List.getElem_mem i0.isLt, hm⟩)
    obtain ⟨z, Q₀', hQ0_ends, hQ0'_fst, hQ0'_snd, hQ0'_sup, hQ0'_edge, hQ0'_other⟩ :=
      flip_half_path Q₀ hstep0 hadj hnot_Q0
    let L₁ : List (PathPiece G) := L.set i0.val Q₀'
    have hL₁_len : L₁.length = L.length := List.length_set
    have hpw1_in_Q0 : s(p, w 1) ∈ Q₀.walk.toSubgraph.edgeSet := isFirstStepFrom_edge_mem hstep0
    have hL₁_disj : PairwiseEdgeDisj L₁ := by
      apply pairwiseEdgeDisj_set hL i0 Q₀'
      intro j hji
      rw [hQ0'_edge, Set.disjoint_insert_left]
      refine ⟨?_, ?_⟩
      · intro hm
        exact hnot (Set.mem_iUnion₂.mpr ⟨L[j.val], List.getElem_mem j.isLt, hm⟩)
      · have hd : Disjoint Q₀.walk.toSubgraph.edgeSet (L[j.val]).walk.toSubgraph.edgeSet := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji.symm) with hlt | hgt
          · exact List.pairwise_iff_getElem.mp hL i0.val j.val i0.isLt j.isLt hlt
          · exact (List.pairwise_iff_getElem.mp hL j.val i0.val j.isLt i0.isLt hgt).symm
        exact hd.mono_left Set.sdiff_subset
    have hne_edge_10 : s(p, w 1) ≠ s(p, w 0) := by
      intro h
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨_, h'⟩ | ⟨h', _⟩
      · exact hne_01 h'.symm
      · exact absurd h' (hne_p 0).symm
    have hL₁_union : edgeUnion L₁ = insert s(p, w 0) (edgeUnion L \ {s(p, w 1)}) := by
      rw [edgeUnion_set L i0 Q₀' hL, hQ0'_edge]
      ext e
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      have hQ0_sub : Q₀.walk.toSubgraph.edgeSet ⊆ edgeUnion L :=
        fun x hx => Set.mem_iUnion₂.mpr ⟨Q₀, List.getElem_mem i0.isLt, hx⟩
      by_cases heQ0 : e ∈ Q₀.walk.toSubgraph.edgeSet
      · have heL := hQ0_sub heQ0
        by_cases he1 : e = s(p, w 1)
        · subst he1
          constructor
          · rintro ((h0 | ⟨_, hne⟩) | ⟨_, hnq⟩)
            · exact absurd h0 hne_edge_10
            · exact absurd rfl hne
            · exact absurd heQ0 hnq
          · rintro (h0 | ⟨_, hne⟩)
            · exact absurd h0 hne_edge_10
            · exact absurd rfl hne
        · exact ⟨fun _ => Or.inr ⟨heL, he1⟩, fun _ => Or.inl (Or.inr ⟨heQ0, he1⟩)⟩
      · by_cases he1 : e = s(p, w 1)
        · subst he1; exact absurd hpw1_in_Q0 heQ0
        · constructor
          · rintro ((h0 | ⟨hQ, _⟩) | ⟨hL', _⟩)
            · exact Or.inl h0
            · exact absurd hQ heQ0
            · exact Or.inr ⟨hL', he1⟩
          · rintro (h0 | ⟨hL', _⟩)
            · exact Or.inl (Or.inl h0)
            · exact Or.inr ⟨hL', heQ0⟩
    have hpw1_adj : G.Adj p (w 1) := Q₀.walk.toSubgraph.adj_sub hpw1_in_Q0
    have hpw1_not_L1 : s(p, w 1) ∉ edgeUnion L₁ := by
      rw [hL₁_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      rintro (heq | ⟨_, hne⟩)
      · exact hne_edge_10 heq
      · exact hne rfl
    let idx' : Fin (m + 1) → Fin L₁.length := fun i => ⟨(idx i.succ).val, by rw [hL₁_len]; exact (idx i.succ).isLt⟩
    let w' : Fin (m + 1) → V := fun i => w i.succ
    have hne_w0_w : ∀ i : Fin (m + 1), w i.succ ≠ w 0 :=
      fun i h => absurd (hw_inj h) (Fin.succ_ne_zero i)
    have hget_fin : ∀ {a b : Fin L.length}, a = b → L[a.val]'a.isLt = L[b.val]'b.isLt := by
      intro a b h; cases h; rfl
    have hidx'_get : ∀ i : Fin (m + 1),
        (idx i.succ = i0 ∧ L₁[idx' i] = Q₀' ∧ w i.succ = z) ∨
        (idx i.succ ≠ i0 ∧ L₁[idx' i] = L[idx i.succ]) := by
      intro i
      by_cases hi : idx i.succ = i0
      · left
        have hval : (idx i.succ).val = i0.val := congrArg Fin.val hi
        have hget : L₁[idx' i] = Q₀' := by
          change (L.set i0.val Q₀')[(idx i.succ).val]'(by rw [List.length_set]; exact (idx i.succ).isLt) = Q₀'
          simp [hval]
        have hwz : w i.succ = z := by
          have hend := hends i.succ
          have hgetL : L[idx i.succ] = Q₀ := hget_fin hi
          rw [hgetL] at hend
          rcases hQ0_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2] at hend
            exact hend.resolve_right (hne_w0_w i)
          · rw [h1, h2] at hend
            exact hend.resolve_left (hne_w0_w i)
        exact ⟨hi, hget, hwz⟩
      · right
        refine ⟨hi, ?_⟩
        change (L.set i0.val Q₀')[(idx i.succ).val]'(by rw [List.length_set]; exact (idx i.succ).isLt) =
          L[(idx i.succ).val]
        exact List.getElem_set_ne (Fin.val_ne_of_ne hi).symm _
    have h_ih_ends : ∀ i : Fin (m + 1),
        w' i = (L₁[idx' i]).fst ∨ w' i = (L₁[idx' i]).snd := by
      intro i
      rcases hidx'_get i with ⟨_, hget, hwz⟩ | ⟨_, hget⟩
      · rw [hget, hQ0'_fst]; exact Or.inl hwz
      · rw [hget]; exact hends i.succ
    have h_ih_steps : ∀ i : Fin m,
        IsFirstStepFrom (L₁[idx' i.castSucc]) p (w' i.castSucc) (w' i.succ) := by
      intro i
      have hstep_i : IsFirstStepFrom (L[(idx i.succ.castSucc).val]'(idx i.succ.castSucc).isLt)
          p (w i.succ.castSucc) (w i.succ.succ) := hsteps i.succ
      have hcs : i.castSucc.succ = i.succ.castSucc := (Fin.succ_castSucc i).symm
      have hL_cs : L[(idx i.castSucc.succ).val]'(idx i.castSucc.succ).isLt =
          L[(idx i.succ.castSucc).val]'(idx i.succ.castSucc).isLt :=
        hget_fin (congrArg idx hcs)
      have hw_cs : w i.castSucc.succ = w i.succ.castSucc := congrArg w hcs
      rcases hidx'_get i.castSucc with ⟨hi, hget, hwz⟩ | ⟨_, hget⟩
      · rw [hget]
        change IsFirstStepFrom Q₀' p (w i.castSucc.succ) (w i.succ.succ)
        rw [hwz]
        apply hQ0'_other
        rw [← hwz]
        have hgetL : L[(idx i.succ.castSucc).val]'(idx i.succ.castSucc).isLt = Q₀ :=
          hL_cs.symm.trans (hget_fin hi)
        rw [hgetL, ← hw_cs] at hstep_i
        exact hstep_i
      · rw [hget]
        change IsFirstStepFrom (L[(idx i.castSucc.succ).val]'(idx i.castSucc.succ).isLt)
          p (w i.castSucc.succ) (w i.succ.succ)
        rw [hL_cs, hw_cs]
        exact hstep_i
    have h_ih_not : p ∉ (L₁[idx' (Fin.last m)]).walk.support := by
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
      have hL_last : L[(idx (Fin.last m).succ).val]'(idx (Fin.last m).succ).isLt =
          L[(idx (Fin.last (m + 1))).val]'(idx (Fin.last (m + 1))).isLt :=
        hget_fin (congrArg idx hlast)
      rcases hidx'_get (Fin.last m) with ⟨hi, hget, _⟩ | ⟨_, hget⟩
      · rw [hget]
        intro hm
        have hm0 := (hQ0'_sup p).mp hm
        have hgetL : L[(idx (Fin.last (m + 1))).val]'(idx (Fin.last (m + 1))).isLt = Q₀ :=
          hL_last.symm.trans (hget_fin hi)
        rw [← hgetL] at hm0
        exact hp_not hm0
      · rw [hget]
        change p ∉ (L[(idx (Fin.last m).succ).val]'(idx (Fin.last m).succ).isLt).walk.support
        rw [hL_last]; exact hp_not
    obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_union, hL₂_p, hL₂_w1, hL₂_other⟩ :=
      ih L₁ hL₁_disj p w' idx'
        (fun a b h => Fin.succ_injective _ (hw_inj h))
        (fun i => hne_p i.succ)
        hpw1_adj
        hpw1_not_L1
        h_ih_ends
        h_ih_steps
        h_ih_not
    have hQ0_iff : ∀ v : V, (v = Q₀.fst ∨ v = Q₀.snd) ↔ (v = z ∨ v = w 0) := by
      intro v
      rcases hQ0_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]; exact or_comm
    have hQ0'_iff : ∀ v : V, (v = Q₀'.fst ∨ v = Q₀'.snd) ↔ (v = z ∨ v = w 1) := by
      intro v; rw [hQ0'_fst, hQ0'_snd]
    have hne_zw0 : z ≠ w 0 := by
      rcases hQ0_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact Q₀.ne_ends
      · rw [← h1, ← h2]; exact Q₀.ne_ends.symm
    have hne_zw1 : z ≠ w 1 := by rw [← hQ0'_fst, ← hQ0'_snd]; exact Q₀'.ne_ends
    have hend1_w0 : endCount L₁ (w 0) + 1 = endCount L (w 0) := by
      have hc := endCount_set L i0 Q₀' (w 0)
      have h1 : w 0 = Q₀.fst ∨ w 0 = Q₀.snd := (hQ0_iff _).mpr (Or.inr rfl)
      have h2 : ¬(w 0 = Q₀'.fst ∨ w 0 = Q₀'.snd) := by
        rw [hQ0'_iff]; push Not; exact ⟨hne_zw0.symm, hne_01⟩
      change endCount L₁ (w 0) + (if w 0 = Q₀.fst ∨ w 0 = Q₀.snd then 1 else 0) =
        endCount L (w 0) + (if w 0 = Q₀'.fst ∨ w 0 = Q₀'.snd then 1 else 0) at hc
      simp only [h1, h2, ↓reduceIte] at hc; omega
    have hend1_w1 : endCount L₁ (w 1) = endCount L (w 1) + 1 := by
      have hc := endCount_set L i0 Q₀' (w 1)
      have h1 : ¬(w 1 = Q₀.fst ∨ w 1 = Q₀.snd) := by
        rw [hQ0_iff]; push Not; exact ⟨hne_zw1.symm, hne_01.symm⟩
      have h2 : w 1 = Q₀'.fst ∨ w 1 = Q₀'.snd := (hQ0'_iff _).mpr (Or.inr rfl)
      change endCount L₁ (w 1) + (if w 1 = Q₀.fst ∨ w 1 = Q₀.snd then 1 else 0) =
        endCount L (w 1) + (if w 1 = Q₀'.fst ∨ w 1 = Q₀'.snd then 1 else 0) at hc
      simp only [h1, h2, ↓reduceIte] at hc; omega
    have hend1_other : ∀ v : V, v ≠ w 0 → v ≠ w 1 → endCount L₁ v = endCount L v := by
      intro v hv0 hv1
      have hc := endCount_set L i0 Q₀' v
      have hiff : (v = Q₀.fst ∨ v = Q₀.snd) ↔ (v = Q₀'.fst ∨ v = Q₀'.snd) := by
        rw [hQ0_iff, hQ0'_iff]; simp [hv0, hv1]
      change endCount L₁ v + (if v = Q₀.fst ∨ v = Q₀.snd then 1 else 0) =
        endCount L v + (if v = Q₀'.fst ∨ v = Q₀'.snd then 1 else 0) at hc
      by_cases hv : v = Q₀.fst ∨ v = Q₀.snd
      · have hv' := hiff.mp hv
        simp only [hv, hv', ↓reduceIte] at hc; omega
      · have hv' : ¬(v = Q₀'.fst ∨ v = Q₀'.snd) := fun h => hv (hiff.mpr h)
        simp only [hv, hv', ↓reduceIte] at hc; omega
    refine ⟨L₂, hL₂_len.trans hL₁_len, hL₂_disj, ?_, ?_, ?_, ?_⟩
    · rw [hL₂_union, hL₁_union]
      ext e
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      have hpw1_in_L : s(p, w 1) ∈ edgeUnion L :=
        Set.mem_iUnion₂.mpr ⟨Q₀, List.getElem_mem i0.isLt, hpw1_in_Q0⟩
      by_cases he : e = s(p, w 1)
      · subst he; exact ⟨fun _ => Or.inr hpw1_in_L, fun _ => Or.inl rfl⟩
      · constructor
        · rintro (h1 | h0 | ⟨hL', _⟩)
          · exact absurd h1 he
          · exact Or.inl h0
          · exact Or.inr hL'
        · rintro (h0 | hL')
          · exact Or.inr (Or.inl h0)
          · exact Or.inr (Or.inr ⟨hL', he⟩)
    · rw [hL₂_p, hend1_other p (hne_p 0).symm (hne_p 1).symm]
    · rw [hL₂_other (w 0) (hne_p 0) hne_01, hend1_w0]
    · intro v hvp hv0
      by_cases hv1 : v = w 1
      · subst hv1
        have h1 : endCount L₂ (w 1) + 1 = endCount L₁ (w 1) := hL₂_w1
        omega
      · rw [hL₂_other v hvp hv1, hend1_other v hv0 hv1]

private theorem absorb_uncovered_edge {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (p y : V) (hpy : G.Adj p y) (hnot : s(p, y) ∉ edgeUnion L)
    (hend_pos : ∀ v : V, v ≠ p → 1 ≤ endCount L v) :
    ∃ L' : List (PathPiece G),
      L'.length = L.length ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = insert s(p, y) (edgeUnion L) ∧
      endCount L' p = endCount L p + 1 ∧
      endCount L' y + 1 = endCount L y ∧
      (∀ v : V, v ≠ p → v ≠ y → endCount L' v = endCount L v) := by
  classical

  have hex_idx : ∀ v : {u : V // u ≠ p}, ∃ i : Fin L.length,
      v.val = (L[i.val]).fst ∨ v.val = (L[i.val]).snd := by
    intro v
    have hpos : 0 < L.countP (fun P => decide (v.val = P.fst ∨ v.val = P.snd)) := by
      have := hend_pos v.val v.property; unfold endCount at this; omega
    obtain ⟨P, hPL, hPv⟩ := List.countP_pos_iff.mp hpos
    rw [List.mem_iff_getElem] at hPL
    rcases hPL with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, of_decide_eq_true hPv⟩
  choose idx hidx using hex_idx

  have hex_step : ∀ v : {u : V // u ≠ p},
      ∃ o : Option {u : V // u ≠ p},
        (o = none ∧ p ∉ (L[idx v]).walk.support) ∨
        (∃ w : {u : V // u ≠ p}, o = some w ∧ IsFirstStepFrom (L[idx v]) p v.val w.val) := by
    intro v
    by_cases hp : p ∈ (L[idx v]).walk.support
    · obtain ⟨w, hw⟩ := exists_isFirstStepFrom (L[idx v]) (hidx v) hp v.property.symm
      have hwp : w ≠ p := (isFirstStepFrom_ne hw).1.symm
      exact ⟨some ⟨w, hwp⟩, Or.inr ⟨⟨w, hwp⟩, rfl, hw⟩⟩
    · exact ⟨none, Or.inl ⟨rfl, hp⟩⟩
  choose step hstep using hex_step

  let y₀ : {u : V // u ≠ p} := ⟨y, hpy.ne.symm⟩
  have hy_not_range : ∀ v, step v ≠ some y₀ := by
    intro v h
    rcases hstep v with ⟨hnone, _⟩ | ⟨w, hsome, hfs⟩
    · rw [hnone] at h; cases h
    · rw [hsome] at h
      have hwy : w = y₀ := Option.some.inj h
      rw [hwy] at hfs
      exact hnot (Set.mem_iUnion₂.mpr ⟨L[idx v], List.getElem_mem (idx v).isLt, isFirstStepFrom_edge_mem hfs⟩)
  have hstep_inj : ∀ v₁ v₂ w, step v₁ = some w → step v₂ = some w → v₁ = v₂ := by
    intro v₁ v₂ w h1 h2
    rcases hstep v₁ with ⟨hnone, _⟩ | ⟨w₁, hs1, hfs1⟩
    · rw [hnone] at h1; cases h1
    · rcases hstep v₂ with ⟨hnone, _⟩ | ⟨w₂, hs2, hfs2⟩
      · rw [hnone] at h2; cases h2
      · rw [hs1] at h1; rw [hs2] at h2
        have hw1 : w₁ = w := Option.some.inj h1
        have hw2 : w₂ = w := Option.some.inj h2
        subst hw1; subst hw2
        by_cases hidx_eq : idx v₁ = idx v₂
        · have hget : L[idx v₁] = L[idx v₂] := by
            have : ∀ {a b : Fin L.length}, a = b → L[a.val] = L[b.val] := by
              intro a b hab; cases hab; rfl
            exact this hidx_eq
          rw [hget] at hfs1
          exact Subtype.ext (isFirstStepFrom_same_path_eq hfs1 hfs2)
        · exfalso
          have hm1 := isFirstStepFrom_edge_mem hfs1
          have hm2 := isFirstStepFrom_edge_mem hfs2
          have hd : Disjoint (L[idx v₁]).walk.toSubgraph.edgeSet (L[idx v₂]).walk.toSubgraph.edgeSet := by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hidx_eq) with hlt | hgt
            · exact List.pairwise_iff_getElem.mp hL (idx v₁).val (idx v₂).val (idx v₁).isLt (idx v₂).isLt hlt
            · exact (List.pairwise_iff_getElem.mp hL (idx v₂).val (idx v₁).val (idx v₂).isLt (idx v₁).isLt hgt).symm
          exact Set.disjoint_left.mp hd hm1 hm2

  let iter : ℕ → Option {u : V // u ≠ p} := fun k => Nat.rec (some y₀) (fun _ acc => acc.bind step) k
  have hiter_inj : ∀ i j u, iter i = some u → iter j = some u → i = j := by
    intro i
    induction i with
    | zero =>
      intro j u hi hj
      cases j with
      | zero => rfl
      | succ j' =>
        exfalso
        have hu : u = y₀ := (Option.some.inj hi).symm
        subst hu
        change (iter j').bind step = some y₀ at hj
        cases hprev : iter j' with
        | none => rw [hprev] at hj; simp at hj
        | some v => rw [hprev] at hj; exact hy_not_range v hj
    | succ i' ih =>
      intro j u hi hj
      cases j with
      | zero =>
        exfalso
        have hu : u = y₀ := (Option.some.inj hj).symm
        subst hu
        change (iter i').bind step = some y₀ at hi
        cases hprev : iter i' with
        | none => rw [hprev] at hi; simp at hi
        | some v => rw [hprev] at hi; exact hy_not_range v hi
      | succ j' =>
        change (iter i').bind step = some u at hi
        change (iter j').bind step = some u at hj
        cases h1 : iter i' with
        | none => rw [h1] at hi; simp at hi
        | some v₁ =>
          cases h2 : iter j' with
          | none => rw [h2] at hj; simp at hj
          | some v₂ =>
            rw [h1] at hi; rw [h2] at hj
            have hv : v₁ = v₂ := hstep_inj v₁ v₂ u hi hj
            subst hv
            exact congrArg Nat.succ (ih j' v₁ h1 h2)
  have hex_none : ∃ k : ℕ, iter k = none := by
    refine Classical.byContradiction fun hall => ?_
    push Not at hall
    let N := Fintype.card {u : V // u ≠ p}
    have hsome : ∀ i : Fin (N + 1), ∃ u, iter i.val = some u :=
      fun i => Option.ne_none_iff_exists'.mp (hall i.val)
    choose val hval using hsome
    have hlt : Fintype.card {u : V // u ≠ p} < Fintype.card (Fin (N + 1)) := by simp [N]
    obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt val hlt
    have : a.val = b.val := hiter_inj a.val b.val (val a) (hval a) (heq ▸ hval b)
    exact hab (Fin.ext this)
  let kmin := @Nat.find (fun n => iter n = none) (Classical.decPred _) hex_none
  have hkmin_spec : iter kmin = none :=
    @Nat.find_spec (fun n => iter n = none) (Classical.decPred _) hex_none
  have hkmin_pos : 0 < kmin := by
    by_contra h0
    have hk0 : kmin = 0 := by omega
    rw [hk0] at hkmin_spec
    cases hkmin_spec
  let m := kmin - 1
  have hm_succ : m + 1 = kmin := by omega
  have hsome_le : ∀ i : Fin (m + 1), ∃ u : {u : V // u ≠ p}, iter i.val = some u := by
    intro i
    have hlt : i.val < kmin := by omega
    exact Option.ne_none_iff_exists'.mp
      (@Nat.find_min (fun n => iter n = none) (Classical.decPred _) hex_none i.val hlt)
  choose chain hchain using hsome_le
  have hchain0 : (chain 0).val = y := by
    have h0 := hchain 0
    have : chain 0 = y₀ := (Option.some.inj h0).symm
    exact congrArg Subtype.val this
  have habs := absorb_chain m L hL p (fun i => (chain i).val) (fun i => idx (chain i))
    (fun a b h => Fin.ext (hiter_inj a.val b.val (chain a) (hchain a) (Subtype.ext h ▸ hchain b)))
    (fun i => (chain i).property)
    (hchain0.symm ▸ hpy)
    (hchain0.symm ▸ hnot)
    (fun i => hidx (chain i))
    (by
      intro i
      have h1 := hchain i.castSucc
      rw [Fin.val_castSucc] at h1
      have h2 := hchain i.succ
      have hbind : (iter i.val).bind step = some (chain i.succ) := h2
      rw [h1] at hbind
      simp only [Option.bind_some] at hbind
      rcases hstep (chain i.castSucc) with ⟨hnone, _⟩ | ⟨w, hsome, hfs⟩
      · rw [hnone] at hbind; cases hbind
      · rw [hsome] at hbind
        have hw : w = chain i.succ := Option.some.inj hbind
        rwa [← hw])
    (by
      have hm_eq := hchain (Fin.last m)
      rw [Fin.val_last] at hm_eq
      have hlast_none : (iter m).bind step = none := by
        change iter (m + 1) = none; rw [hm_succ]; exact hkmin_spec
      rw [hm_eq] at hlast_none
      simp only [Option.bind_some] at hlast_none
      rcases hstep (chain (Fin.last m)) with ⟨_, hp_not⟩ | ⟨w, hsome, _⟩
      · exact hp_not
      · rw [hsome] at hlast_none; cases hlast_none)
  rw [hchain0] at habs
  exact habs

private theorem lovasz_all_odd_list {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd : ∀ v : V, Odd (G.degree v)) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      L.length = Fintype.card V / 2 ∧
      (∀ v : V, endCount L v = 1) := by
  classical
  suffices ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → (∀ v : V, Odd (G.degree v)) →
      ∃ L : List (PathPiece G),
        IsPathListDecomp G L ∧
        L.length = Fintype.card V / 2 ∧
        (∀ v : V, endCount L v = 1) from
    this G.edgeFinset.card G rfl hodd
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm hodd
    by_cases hacyc : G.IsAcyclic
    · obtain ⟨L, hL, hend, hlen⟩ := forest_path_decomp G hacyc
      have hodd_all : oddVerts G = Finset.univ := by
        ext v; simp [oddVerts, hodd v]
      refine ⟨L, hL, ?_, fun v => by simp [hend v, hodd v]⟩
      rw [hlen, hodd_all, Finset.card_univ]
    ·
      rw [SimpleGraph.IsAcyclic] at hacyc
      push Not at hacyc
      rcases hacyc with ⟨v₀, c, hc⟩

      let G' := delEdges G c.toSubgraph.edgeSet
      have hG'_le : G' ≤ G := delEdges_le G _
      have hG'_odd : ∀ v : V, Odd (G'.degree v) := by
        intro v
        have hrel := degree_delEdges_subgraph G c.toSubgraph v
        have hev := even_incEdges_of_isCycle hc v
        rcases hodd v with ⟨a, ha⟩
        rcases hev with ⟨b, hb⟩
        change (G'.degree v) + (incEdges c.toSubgraph v).card = G.degree v at hrel
        exact ⟨a - b, by omega⟩
      have hG'_lt : G'.edgeFinset.card < m := by
        rw [← hm]
        exact card_edgeFinset_delEdges_lt G c.toSubgraph.edgeSet (e := s(v₀, c.snd))
          (c.adj_snd hc.not_nil) (c.toSubgraph_adj_snd hc.not_nil)
      obtain ⟨L₀', hL₀'_dec, hL₀'_len, hL₀'_end⟩ := ih G'.edgeFinset.card hG'_lt G' rfl hG'_odd

      let L₀ : List (PathPiece G) :=
        L₀'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))
      have hL₀_len : L₀.length = Fintype.card V / 2 := by simp [L₀, hL₀'_len]
      have hL₀_disj : PairwiseEdgeDisj L₀ := hL₀'_dec.1.map (homLe hG'_le) (homLe_injective hG'_le)
      have hL₀_union : edgeUnion L₀ = G.edgeSet \ c.toSubgraph.edgeSet := by
        rw [edgeUnion_map, hL₀'_dec.2, delEdges_edgeSet]
        ext e
        simp only [Set.mem_image]
        constructor
        · rintro ⟨e₀, he₀, rfl⟩
          have heq : Sym2.map (homLe hG'_le) e₀ = e₀ := by
            induction e₀ using Sym2.ind with | _ a b => rfl
          rwa [heq]
        · intro he
          refine ⟨e, he, ?_⟩
          induction e using Sym2.ind with | _ a b => rfl
      have hL₀_end : ∀ v : V, endCount L₀ v = 1 := by
        intro v
        have h := endCount_map_apply (homLe hG'_le) (homLe_injective hG'_le) L₀' v
        exact h.trans (hL₀'_end v)
      let r := c.length
      have hr3 : 3 ≤ r := hc.three_le_length
      have hce_distinct : ∀ i j : ℕ, i < r → j < r → i ≠ j →
          s(c.getVert i, c.getVert (i + 1)) ≠ s(c.getVert j, c.getVert (j + 1)) := by
        intro i j hi hj hij
        have hnd := hc.isTrail.edges_nodup
        have hlen_e : c.edges.length = r := Walk.length_edges c
        have hgi : c.edges[i]'(by omega) = s(c.getVert i, c.getVert (i + 1)) :=
          getElem_edges_eq_mk c i (by omega)
        have hgj : c.edges[j]'(by omega) = s(c.getVert j, c.getVert (j + 1)) :=
          getElem_edges_eq_mk c j (by omega)
        rw [← hgi, ← hgj]
        exact fun h => hij ((List.Nodup.getElem_inj_iff hnd).mp h)
      have hce_in_c : ∀ i : ℕ, i < r → s(c.getVert i, c.getVert (i + 1)) ∈ c.toSubgraph.edgeSet :=
        fun i hi => c.toSubgraph_adj_getVert hi
      have hstep_loop : ∀ k : ℕ, k ≤ r →
          ∃ L : List (PathPiece G),
            L.length = Fintype.card V / 2 ∧
            PairwiseEdgeDisj L ∧
            edgeUnion L = (G.edgeSet \ c.toSubgraph.edgeSet) ∪
              {e : Sym2 V | ∃ i < k, e = s(c.getVert i, c.getVert (i + 1))} ∧
            (if k = 0 ∨ k = r then (∀ v : V, endCount L v = 1)
             else endCount L v₀ = 2 ∧ endCount L (c.getVert k) = 0 ∧
               ∀ v : V, v ≠ v₀ → v ≠ c.getVert k → endCount L v = 1) := by
        intro k
        induction k with
        | zero =>
          intro _
          refine ⟨L₀, hL₀_len, hL₀_disj, ?_, ?_⟩
          · rw [hL₀_union]; ext e; simp
          · simp [hL₀_end]
        | succ k ihk =>
          intro hk_le
          obtain ⟨Lk, hLk_len, hLk_disj, hLk_union, hLk_end⟩ := ihk (by omega)
          have hk_lt : k < r := by omega
          have hadj_k : G.Adj (c.getVert k) (c.getVert (k + 1)) := c.adj_getVert_succ hk_lt
          have hnot_k : s(c.getVert k, c.getVert (k + 1)) ∉ edgeUnion Lk := by
            rw [hLk_union, Set.mem_union]
            rintro (⟨_, hnotc⟩ | ⟨i, hi, heq⟩)
            · exact hnotc (hce_in_c k hk_lt)
            · exact hce_distinct k i hk_lt (by omega) (by omega) heq
          have hend_pos : ∀ v : V, v ≠ c.getVert k → 1 ≤ endCount Lk v := by
            intro v hvk
            by_cases hk0 : k = 0
            · simp only [hk0, true_or, ↓reduceIte] at hLk_end
              rw [hLk_end v]
            · have hkr : k ≠ r := by omega
              simp only [hk0, hkr, or_self, ↓reduceIte] at hLk_end
              by_cases hv0 : v = v₀
              · rw [hv0, hLk_end.1]; omega
              · rw [hLk_end.2.2 v hv0 hvk]
          obtain ⟨Lk', hLk'_len, hLk'_disj, hLk'_union, hLk'_p, hLk'_y, hLk'_other⟩ :=
            absorb_uncovered_edge Lk hLk_disj (c.getVert k) (c.getVert (k + 1))
              hadj_k hnot_k hend_pos
          refine ⟨Lk', hLk'_len.trans hLk_len, hLk'_disj, ?_, ?_⟩
          · rw [hLk'_union, hLk_union]
            ext e
            simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
            constructor
            · rintro (rfl | hdiff | ⟨i, hi, rfl⟩)
              · exact Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩
              · exact Or.inl hdiff
              · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
            · rintro (hdiff | ⟨i, hi, rfl⟩)
              · exact Or.inr (Or.inl hdiff)
              · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
                · exact Or.inr (Or.inr ⟨i, hlt, rfl⟩)
                · exact Or.inl rfl
          · by_cases hk_last : k + 1 = r
            · simp only [hk_last, or_true, ↓reduceIte]
              have hk0 : k ≠ 0 := by omega
              have hkr : k ≠ r := by omega
              simp only [hk0, hkr, or_self, ↓reduceIte] at hLk_end
              have hgv_end : c.getVert (k + 1) = v₀ := by rw [hk_last]; exact c.getVert_length
              intro v
              by_cases hvk : v = c.getVert k
              · rw [hvk, hLk'_p, hLk_end.2.1]
              · by_cases hv0 : v = v₀
                · subst hv0
                  have h1 : endCount Lk' (c.getVert (k + 1)) + 1 = endCount Lk (c.getVert (k + 1)) := hLk'_y
                  rw [hgv_end, hLk_end.1] at h1; omega
                · have hv_ne_end : v ≠ c.getVert (k + 1) := fun h => hv0 (h.trans hgv_end)
                  rw [hLk'_other v hvk hv_ne_end, hLk_end.2.2 v hv0 hvk]
            · simp only [Nat.succ_ne_zero, hk_last, or_self, ↓reduceIte]
              have hk1_lt : k + 1 < r := by omega
              have hne_k1_v0 : c.getVert (k + 1) ≠ v₀ := by
                intro heq
                have := (hc.getVert_endpoint_iff (le_of_lt hk1_lt)).mp heq
                omega
              by_cases hk0 : k = 0
              · subst hk0
                simp only [true_or, ↓reduceIte] at hLk_end
                have hgv0 : c.getVert 0 = v₀ := Walk.getVert_zero c
                rw [hgv0] at hLk'_p hLk'_other
                refine ⟨by rw [hLk'_p, hLk_end v₀], ?_, ?_⟩
                · have h1 := hLk'_y; rw [hLk_end (c.getVert 1)] at h1; omega
                · intro v hv0 hv1; rw [hLk'_other v hv0 hv1, hLk_end v]
              · have hkr : k ≠ r := by omega
                simp only [hk0, hkr, or_self, ↓reduceIte] at hLk_end
                have hne_k_v0 : c.getVert k ≠ v₀ := by
                  intro heq
                  have := (hc.getVert_endpoint_iff (le_of_lt hk_lt)).mp heq
                  omega
                refine ⟨?_, ?_, ?_⟩
                · rw [hLk'_other v₀ hne_k_v0.symm hne_k1_v0.symm, hLk_end.1]
                · have h1 := hLk'_y
                  rw [hLk_end.2.2 (c.getVert (k + 1)) hne_k1_v0 hadj_k.ne.symm] at h1
                  omega
                · intro v hv0 hv1
                  by_cases hvk : v = c.getVert k
                  · rw [hvk, hLk'_p, hLk_end.2.1]
                  · rw [hLk'_other v hvk hv1, hLk_end.2.2 v hv0 hvk]
      obtain ⟨L, hL_len, hL_disj, hL_union, hL_end⟩ := hstep_loop r le_rfl
      simp only [or_true, ↓reduceIte] at hL_end
      refine ⟨L, ⟨hL_disj, ?_⟩, hL_len, hL_end⟩
      rw [hL_union]
      ext e
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨heG, _⟩ | ⟨i, hi, rfl⟩)
        · exact heG
        · exact c.adj_getVert_succ hi
      · intro heG
        by_cases hec : e ∈ c.toSubgraph.edgeSet
        · right
          induction e using Sym2.ind with | _ a b =>
          rw [Subgraph.mem_edgeSet, Walk.toSubgraph_adj_iff] at hec
          rcases hec with ⟨i, heq, hi⟩
          exact ⟨i, hi, heq.symm⟩
        · exact Or.inl ⟨heG, hec⟩

private def IsCleanDecomp {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (L : List (PathPiece B)) : Prop :=
  IsPathListDecomp B L ∧
  (∀ v : W, Odd (B.degree v) → endCount L v = 1) ∧
  (∀ v : W, Even (B.degree v) → endCount L v = 0 ∨ endCount L v = 2)

private def evenSupport {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (L : List (PathPiece B)) : Finset W :=
  Finset.univ.filter (fun v : W => Even (B.degree v) ∧ endCount L v = 2)

private def HasCleanPair {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] : Prop :=
  ∃ L₁ L₂ : List (PathPiece B),
    IsCleanDecomp B L₁ ∧ IsCleanDecomp B L₂ ∧
    Disjoint (evenSupport B L₁) (evenSupport B L₂)

private lemma mem_evenSupport {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj] {L : List (PathPiece B)} {v : W} :
    v ∈ evenSupport B L ↔ Even (B.degree v) ∧ endCount L v = 2 := by
  simp [evenSupport]

private lemma split_at_finset {W : Type*} [DecidableEq W] {B : SimpleGraph W}
    (A : Finset W) {L : List (PathPiece B)} (hL : IsPathListDecomp B L)
    (hA_adj : ∀ w ∈ A, ∃ u : W, B.Adj w u)
    (hA_zero : ∀ w ∈ A, endCount L w = 0) :
    ∃ L' : List (PathPiece B),
      IsPathListDecomp B L' ∧
      (∀ w ∈ A, endCount L' w = 2) ∧
      (∀ v : W, v ∉ A → endCount L' v = endCount L v) := by
  induction A using Finset.induction_on generalizing L with
  | empty =>
    exact ⟨L, hL, by simp, fun _ _ => rfl⟩
  | insert a s has ih =>
    obtain ⟨u, hau⟩ := hA_adj a (Finset.mem_insert_self a s)
    have ha0 : endCount L a = 0 := hA_zero a (Finset.mem_insert_self a s)
    obtain ⟨L₁, hL₁, hL₁a, hL₁ne⟩ := exists_split_at_internal hL hau ha0
    have hs_adj : ∀ w ∈ s, ∃ x : W, B.Adj w x :=
      fun w hw => hA_adj w (Finset.mem_insert_of_mem hw)
    have hs_zero : ∀ w ∈ s, endCount L₁ w = 0 := by
      intro w hw
      have hwa : w ≠ a := fun h => has (h ▸ hw)
      rw [hL₁ne w hwa]
      exact hA_zero w (Finset.mem_insert_of_mem hw)
    obtain ⟨L₂, hL₂, hL₂s, hL₂ne⟩ := ih hL₁ hs_adj hs_zero
    refine ⟨L₂, hL₂, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hws
      · rw [hL₂ne w has, hL₁a]
      · exact hL₂s w hws
    · intro v hv
      have hva : v ≠ a := fun h => hv (h ▸ Finset.mem_insert_self a s)
      have hvs : v ∉ s := fun h => hv (Finset.mem_insert_of_mem h)
      rw [hL₂ne v hvs, hL₁ne v hva]

private lemma adj_of_mem_edgeUnion {V : Type*} {G : SimpleGraph V}
    {L : List (PathPiece G)} {p w : V} (h : s(p, w) ∈ edgeUnion L) : G.Adj p w := by
  rcases Set.mem_iUnion₂.mp h with ⟨P, _, hP⟩
  exact P.walk.toSubgraph.adj_sub hP

private theorem local_absorb_uncovered_edge {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (p y : V) (hpy : G.Adj p y) (hnot : s(p, y) ∉ edgeUnion L)
    (hy_pos : 1 ≤ endCount L y)
    (hnb_pos : ∀ w : V, s(p, w) ∈ edgeUnion L → 1 ≤ endCount L w) :
    ∃ L' : List (PathPiece G),
      L'.length = L.length ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = insert s(p, y) (edgeUnion L) ∧
      endCount L' p = endCount L p + 1 ∧
      endCount L' y + 1 = endCount L y ∧
      (∀ v : V, v ≠ p → v ≠ y → endCount L' v = endCount L v) := by
  classical

  let Dom := {u : V // u = y ∨ s(p, u) ∈ edgeUnion L}
  have hdom_ne : ∀ v : Dom, v.val ≠ p := by
    intro v
    rcases v.property with hvy | hmem
    · rw [hvy]; exact hpy.ne.symm
    · exact (adj_of_mem_edgeUnion hmem).ne.symm
  have hdom_pos : ∀ v : Dom, 1 ≤ endCount L v.val := by
    intro v
    rcases v.property with hvy | hmem
    · rw [hvy]; exact hy_pos
    · exact hnb_pos v.val hmem

  have hex_idx : ∀ v : Dom, ∃ i : Fin L.length,
      v.val = (L[i.val]).fst ∨ v.val = (L[i.val]).snd := by
    intro v
    have hpos : 0 < L.countP (fun P => decide (v.val = P.fst ∨ v.val = P.snd)) := by
      have := hdom_pos v; unfold endCount at this; omega
    obtain ⟨P, hPL, hPv⟩ := List.countP_pos_iff.mp hpos
    rw [List.mem_iff_getElem] at hPL
    rcases hPL with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, of_decide_eq_true hPv⟩
  choose idx hidx using hex_idx

  have hex_step : ∀ v : Dom,
      ∃ o : Option Dom,
        (o = none ∧ p ∉ (L[idx v]).walk.support) ∨
        (∃ w : Dom, o = some w ∧ IsFirstStepFrom (L[idx v]) p v.val w.val) := by
    intro v
    by_cases hp : p ∈ (L[idx v]).walk.support
    · obtain ⟨w, hw⟩ := exists_isFirstStepFrom (L[idx v]) (hidx v) hp (hdom_ne v).symm
      have hw_mem : s(p, w) ∈ edgeUnion L :=
        Set.mem_iUnion₂.mpr ⟨L[idx v], List.getElem_mem (idx v).isLt, isFirstStepFrom_edge_mem hw⟩
      exact ⟨some ⟨w, Or.inr hw_mem⟩, Or.inr ⟨⟨w, Or.inr hw_mem⟩, rfl, hw⟩⟩
    · exact ⟨none, Or.inl ⟨rfl, hp⟩⟩
  choose step hstep using hex_step

  let y₀ : Dom := ⟨y, Or.inl rfl⟩
  have hy_not_range : ∀ v : Dom, step v ≠ some y₀ := by
    intro v h
    rcases hstep v with ⟨hnone, _⟩ | ⟨w, hsome, hfs⟩
    · rw [hnone] at h; cases h
    · rw [hsome] at h
      have hwy : w = y₀ := Option.some.inj h
      rw [hwy] at hfs
      exact hnot (Set.mem_iUnion₂.mpr
        ⟨L[idx v], List.getElem_mem (idx v).isLt, isFirstStepFrom_edge_mem hfs⟩)
  have hstep_inj : ∀ v₁ v₂ w : Dom, step v₁ = some w → step v₂ = some w → v₁ = v₂ := by
    intro v₁ v₂ w h1 h2
    rcases hstep v₁ with ⟨hnone, _⟩ | ⟨w₁, hs1, hfs1⟩
    · rw [hnone] at h1; cases h1
    · rcases hstep v₂ with ⟨hnone, _⟩ | ⟨w₂, hs2, hfs2⟩
      · rw [hnone] at h2; cases h2
      · rw [hs1] at h1; rw [hs2] at h2
        have hw1 : w₁ = w := Option.some.inj h1
        have hw2 : w₂ = w := Option.some.inj h2
        subst hw1; subst hw2
        by_cases hidx_eq : idx v₁ = idx v₂
        · have hget : L[idx v₁] = L[idx v₂] := by
            have : ∀ {a b : Fin L.length}, a = b → L[a.val] = L[b.val] := by
              intro a b hab; cases hab; rfl
            exact this hidx_eq
          rw [hget] at hfs1
          exact Subtype.ext (isFirstStepFrom_same_path_eq hfs1 hfs2)
        · exfalso
          have hm1 := isFirstStepFrom_edge_mem hfs1
          have hm2 := isFirstStepFrom_edge_mem hfs2
          have hd : Disjoint (L[idx v₁]).walk.toSubgraph.edgeSet
              (L[idx v₂]).walk.toSubgraph.edgeSet := by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hidx_eq) with hlt | hgt
            · exact List.pairwise_iff_getElem.mp hL (idx v₁).val (idx v₂).val
                (idx v₁).isLt (idx v₂).isLt hlt
            · exact (List.pairwise_iff_getElem.mp hL (idx v₂).val (idx v₁).val
                (idx v₂).isLt (idx v₁).isLt hgt).symm
          exact Set.disjoint_left.mp hd hm1 hm2

  let iter : ℕ → Option Dom := fun k => Nat.rec (some y₀) (fun _ acc => acc.bind step) k
  have hiter_inj : ∀ i j u, iter i = some u → iter j = some u → i = j := by
    intro i
    induction i with
    | zero =>
      intro j u hi hj
      cases j with
      | zero => rfl
      | succ j' =>
        exfalso
        have hu : u = y₀ := (Option.some.inj hi).symm
        subst hu
        change (iter j').bind step = some y₀ at hj
        cases hprev : iter j' with
        | none => rw [hprev] at hj; simp at hj
        | some v => rw [hprev] at hj; exact hy_not_range v hj
    | succ i' ih =>
      intro j u hi hj
      cases j with
      | zero =>
        exfalso
        have hu : u = y₀ := (Option.some.inj hj).symm
        subst hu
        change (iter i').bind step = some y₀ at hi
        cases hprev : iter i' with
        | none => rw [hprev] at hi; simp at hi
        | some v => rw [hprev] at hi; exact hy_not_range v hi
      | succ j' =>
        change (iter i').bind step = some u at hi
        change (iter j').bind step = some u at hj
        cases h1 : iter i' with
        | none => rw [h1] at hi; simp at hi
        | some v₁ =>
          cases h2 : iter j' with
          | none => rw [h2] at hj; simp at hj
          | some v₂ =>
            rw [h1] at hi; rw [h2] at hj
            have hv : v₁ = v₂ := hstep_inj v₁ v₂ u hi hj
            subst hv
            exact congrArg Nat.succ (ih j' v₁ h1 h2)
  have hex_none : ∃ k : ℕ, iter k = none := by
    refine Classical.byContradiction fun hall => ?_
    push Not at hall
    let N := Fintype.card Dom
    have hsome : ∀ i : Fin (N + 1), ∃ u, iter i.val = some u :=
      fun i => Option.ne_none_iff_exists'.mp (hall i.val)
    choose val hval using hsome
    have hlt : Fintype.card Dom < Fintype.card (Fin (N + 1)) := by simp [N]
    obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt val hlt
    have : a.val = b.val := hiter_inj a.val b.val (val a) (hval a) (heq ▸ hval b)
    exact hab (Fin.ext this)
  let kmin := @Nat.find (fun n => iter n = none) (Classical.decPred _) hex_none
  have hkmin_spec : iter kmin = none :=
    @Nat.find_spec (fun n => iter n = none) (Classical.decPred _) hex_none
  have hkmin_pos : 0 < kmin := by
    by_contra h0
    have hk0 : kmin = 0 := by omega
    rw [hk0] at hkmin_spec
    cases hkmin_spec
  let m := kmin - 1
  have hm_succ : m + 1 = kmin := by omega
  have hsome_le : ∀ i : Fin (m + 1), ∃ u : Dom, iter i.val = some u := by
    intro i
    have hlt : i.val < kmin := by omega
    exact Option.ne_none_iff_exists'.mp
      (@Nat.find_min (fun n => iter n = none) (Classical.decPred _) hex_none i.val hlt)
  choose chain hchain using hsome_le
  have hchain0 : (chain 0).val = y := by
    have h0 := hchain 0
    have : chain 0 = y₀ := (Option.some.inj h0).symm
    exact congrArg Subtype.val this
  have habs := absorb_chain m L hL p (fun i => (chain i).val) (fun i => idx (chain i))
    (fun a b h => Fin.ext (hiter_inj a.val b.val (chain a) (hchain a) (Subtype.ext h ▸ hchain b)))
    (fun i => hdom_ne (chain i))
    (hchain0.symm ▸ hpy)
    (hchain0.symm ▸ hnot)
    (fun i => hidx (chain i))
    (by
      intro i
      have h1 := hchain i.castSucc
      rw [Fin.val_castSucc] at h1
      have h2 := hchain i.succ
      have hbind : (iter i.val).bind step = some (chain i.succ) := h2
      rw [h1] at hbind
      simp only [Option.bind_some] at hbind
      rcases hstep (chain i.castSucc) with ⟨hnone, _⟩ | ⟨w, hsome, hfs⟩
      · rw [hnone] at hbind; cases hbind
      · rw [hsome] at hbind
        have hw : w = chain i.succ := Option.some.inj hbind
        rwa [← hw])
    (by
      have hm_eq := hchain (Fin.last m)
      rw [Fin.val_last] at hm_eq
      have hlast_none : (iter m).bind step = none := by
        change iter (m + 1) = none; rw [hm_succ]; exact hkmin_spec
      rw [hm_eq] at hlast_none
      simp only [Option.bind_some] at hlast_none
      rcases hstep (chain (Fin.last m)) with ⟨_, hp_not⟩ | ⟨w, hsome, _⟩
      · exact hp_not
      · rw [hsome] at hlast_none; cases hlast_none)
  rw [hchain0] at habs
  exact habs

private theorem local_absorb_uncovered_edge_of_sub {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L) (hU : edgeUnion L = H.edgeSet)
    (p y : V) (hpy : G.Adj p y) (hnot : ¬H.Adj p y)
    (hy_pos : 1 ≤ endCount L y)
    (hnb_pos : ∀ w : V, H.Adj p w → 1 ≤ endCount L w) :
    ∃ L' : List (PathPiece G),
      L'.length = L.length ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = insert s(p, y) H.edgeSet ∧
      endCount L' p = endCount L p + 1 ∧
      endCount L' y + 1 = endCount L y ∧
      (∀ v : V, v ≠ p → v ≠ y → endCount L' v = endCount L v) := by
  have hnot' : s(p, y) ∉ edgeUnion L := by rwa [hU, SimpleGraph.mem_edgeSet]
  have hnb' : ∀ w : V, s(p, w) ∈ edgeUnion L → 1 ≤ endCount L w := by
    intro w hw; rw [hU, SimpleGraph.mem_edgeSet] at hw; exact hnb_pos w hw
  simpa only [hU] using local_absorb_uncovered_edge L hL p y hpy hnot' hy_pos hnb'

private def evenSubgraph {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧ Even (G.degree u) ∧ Even (G.degree v)
  symm := ⟨fun _ _ ⟨h, hu, hv⟩ => ⟨h.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨h, _, _⟩ => G.loopless.irrefl _ h⟩

private def IsEvenForest {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (evenSubgraph G).IsAcyclic

private def IsEvenIndepSet {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u v : V, G.Adj u v → Even (G.degree u) → Odd (G.degree v)

private def evenVerts {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun v : V => Even (G.degree v))

private lemma partition_at_most_two_per_fiber {α β : Type*} [DecidableEq α] [DecidableEq β]
    (B : Finset α) (f : α → β)
    (hfib : ∀ i : β, (B.filter (fun x => f x = i)).card ≤ 2) :
    ∃ A : Finset α, A ⊆ B ∧ Set.InjOn f A ∧ (B \ A).card ≤ B.card / 2 := by
  classical
  have hex : ∀ i : {y : β // y ∈ B.image f}, ∃ x : α, x ∈ B ∧ f x = i.val := fun i =>
    Finset.mem_image.mp i.property
  choose rep hrep using hex
  let A : Finset α := (B.image f).attach.image rep
  have hA_sub : A ⊆ B := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact (hrep i).1
  have hrep_inj : Function.Injective rep := by
    intro i j hij
    have hi := (hrep i).2
    have hj := (hrep j).2
    rw [hij] at hi
    exact Subtype.ext (hi.symm.trans hj)
  have hA_inj : Set.InjOn f A := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    have hi := (hrep i).2
    have hj := (hrep j).2
    have hij : i = j := Subtype.ext (hi.symm.trans (hxy.trans hj))
    subst hij; rfl
  have hA_card : A.card = (B.image f).card := by
    rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_attach]
  have hB_le : B.card ≤ 2 * (B.image f).card := by
    calc B.card
        = ∑ i ∈ B.image f, (B.filter (fun x => f x = i)).card :=
          Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem f hx)
      _ ≤ ∑ _i ∈ B.image f, 2 := Finset.sum_le_sum (fun i _ => hfib i)
      _ = 2 * (B.image f).card := by simp [Nat.mul_comm]
  have hsdiff : (B \ A).card = B.card - A.card := Finset.card_sdiff_of_subset hA_sub
  refine ⟨A, hA_sub, hA_inj, ?_⟩
  omega

private lemma deg_pos_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) : 0 < G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G u v).mpr h⟩

private lemma adj_of_edgeUnion {V : Type*} {G : SimpleGraph V}
    {L : List (PathPiece G)} {u v : V} (h : s(u, v) ∈ edgeUnion L) : G.Adj u v := by
  rcases Set.mem_iUnion₂.mp h with ⟨P, _, hP⟩
  exact Walk.adj_of_mem_edges P.walk ((Walk.mem_edges_toSubgraph _).mp hP)

private lemma absorb_chain_tracking_ec_zero {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L) (p : V)
    (w : Fin 1 → V) (idx : Fin 1 → Fin L.length)
    (hne_p : ∀ i : Fin 1, w i ≠ p)
    (hadj : G.Adj p (w 0))
    (hnot : s(p, w 0) ∉ edgeUnion L)
    (hends : ∀ i : Fin 1, w i = (L[(idx i).val]).fst ∨ w i = (L[(idx i).val]).snd)
    (hp_not : p ∉ (L[(idx (Fin.last 0)).val]).walk.support) :
    ∃ L' : List (PathPiece G),
      ∃ hlen : L'.length = L.length,
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = insert s(p, w 0) (edgeUnion L) ∧
      endCount L' p = endCount L p + 1 ∧
      endCount L' (w 0) + 1 = endCount L (w 0) ∧
      (∀ v : V, v ≠ p → v ≠ w 0 → endCount L' v = endCount L v) ∧
      (∀ j : Fin L.length, (∀ i : Fin 1, idx i ≠ j) →
        L'[j.val]'(hlen.symm ▸ j.isLt) = L[j.val]) ∧
      (∀ (j : Fin L.length) (z u : V),
        j ≠ idx (Fin.last 0) →
        (∀ i : Fin 1, z ≠ w i) →
        (z = (L[j.val]).fst ∨ z = (L[j.val]).snd) →
        IsFirstStepFrom (L[j.val]) p z u →
        (z = (L'[j.val]'(hlen.symm ▸ j.isLt)).fst ∨
         z = (L'[j.val]'(hlen.symm ▸ j.isLt)).snd) ∧
        IsFirstStepFrom (L'[j.val]'(hlen.symm ▸ j.isLt)) p z u) := by
    let i0 : Fin L.length := idx 0
    let Q := L[i0.val]
    have hp_not' : p ∉ Q.walk.support := hp_not
    have h0_end : w 0 = Q.fst ∨ w 0 = Q.snd := hends 0
    have hQ_ext : ∃ Q' : PathPiece G,
        ((Q'.fst = p ∧ Q'.snd = Q.snd ∧ w 0 = Q.fst) ∨
         (Q'.fst = p ∧ Q'.snd = Q.fst ∧ w 0 = Q.snd)) ∧
        Q'.walk.toSubgraph.edgeSet = insert s(p, w 0) Q.walk.toSubgraph.edgeSet := by
      rcases h0_end with hwf | hws
      · have hadj' : G.Adj p Q.fst := hwf ▸ hadj
        have hpath : (Walk.cons hadj' Q.walk).IsPath :=
          Walk.IsPath.cons Q.isPath hp_not'
        have hne : p ≠ Q.snd := fun h => hp_not' (h ▸ Walk.end_mem_support Q.walk)
        refine ⟨⟨p, Q.snd, Walk.cons hadj' Q.walk, hpath, hne⟩, Or.inl ⟨rfl, rfl, hwf⟩, ?_⟩
        ext e; simp [hwf]
      · have hadj' : G.Adj p Q.snd := hws ▸ hadj
        have hp_rev : p ∉ Q.walk.reverse.support := by
          rwa [Walk.support_reverse, List.mem_reverse]
        have hpath : (Walk.cons hadj' Q.walk.reverse).IsPath :=
          Walk.IsPath.cons Q.isPath.reverse hp_rev
        have hne : p ≠ Q.fst := fun h => hp_not' (h ▸ Walk.start_mem_support Q.walk)
        refine ⟨⟨p, Q.fst, Walk.cons hadj' Q.walk.reverse, hpath, hne⟩, Or.inr ⟨rfl, rfl, hws⟩, ?_⟩
        ext e
        simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Walk.edges_reverse,
          List.mem_reverse, Set.mem_insert_iff, hws]
    obtain ⟨Q', hQ'_ends, hQ'_edge⟩ := hQ_ext
    let L' := L.set i0.val Q'
    have hlen : L'.length = L.length := List.length_set
    have hpd' : PairwiseEdgeDisj L' :=
      pairwiseEdgeDisj_set hL i0 Q' (fun j hj => by
        rw [hQ'_edge, Set.disjoint_insert_left]
        refine ⟨fun hm => hnot (Set.mem_iUnion₂.mpr ⟨L[j.val], List.getElem_mem j.isLt, hm⟩), ?_⟩
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
        · exact (List.pairwise_iff_getElem.mp hL j.val i0.val j.isLt i0.isLt hlt).symm
        · exact List.pairwise_iff_getElem.mp hL i0.val j.val i0.isLt j.isLt hgt)
    have hu' : edgeUnion L' = insert s(p, w 0) (edgeUnion L) := by
      have hmem0 : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion L :=
        fun e he => Set.mem_iUnion₂.mpr ⟨Q, List.getElem_mem i0.isLt, he⟩
      ext e
      rw [edgeUnion_set L i0 Q' hL, hQ'_edge]
      simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff]
      constructor
      · rintro ((rfl | he0) | ⟨heL, _⟩)
        · exact Or.inl rfl
        · exact Or.inr (hmem0 he0)
        · exact Or.inr heL
      · rintro (rfl | heL)
        · exact Or.inl (Or.inl rfl)
        · by_cases he0 : e ∈ Q.walk.toSubgraph.edgeSet
          · exact Or.inl (Or.inr he0)
          · exact Or.inr ⟨heL, he0⟩
    have hp_not_Q : ¬(p = Q.fst ∨ p = Q.snd) := by
      rintro (h | h)
      · exact hp_not' (h ▸ Walk.start_mem_support Q.walk)
      · exact hp_not' (h ▸ Walk.end_mem_support Q.walk)
    have hp_in_Q' : p = Q'.fst ∨ p = Q'.snd := by
      rcases hQ'_ends with ⟨hf, _, _⟩ | ⟨hf, _, _⟩ <;> exact Or.inl hf.symm
    have hw0_not_Q' : ¬(w 0 = Q'.fst ∨ w 0 = Q'.snd) := by
      rcases hQ'_ends with ⟨hf, hs, hwf⟩ | ⟨hf, hs, hws⟩
      · rw [hf, hs]; rintro (h | h)
        · exact hne_p 0 h
        · exact Q.ne_ends (hwf.symm.trans h)
      · rw [hf, hs]; rintro (h | h)
        · exact hne_p 0 h
        · exact Q.ne_ends (h.symm.trans hws)
    have hec_p : endCount L' p = endCount L p + 1 := by
      have hc := endCount_set L i0 Q' p
      rw [if_neg hp_not_Q, if_pos hp_in_Q'] at hc; exact hc
    have hec_w0 : endCount L' (w 0) + 1 = endCount L (w 0) := by
      have hc := endCount_set L i0 Q' (w 0)
      rw [if_pos h0_end, if_neg hw0_not_Q'] at hc; exact hc
    have hec_other : ∀ v : V, v ≠ p → v ≠ w 0 → endCount L' v = endCount L v := by
      intro v hvp hvw
      have hc := endCount_set L i0 Q' v
      have hiff : (v = Q.fst ∨ v = Q.snd) ↔ (v = Q'.fst ∨ v = Q'.snd) := by
        rcases hQ'_ends with ⟨hf, hs, hwf⟩ | ⟨hf, hs, hws⟩
        · rw [hf, hs, ← hwf]; simp [hvp, hvw]
        · rw [hf, hs, ← hws]; simp [hvp, hvw]
      by_cases hv : v = Q.fst ∨ v = Q.snd
      · rw [if_pos hv, if_pos (hiff.mp hv)] at hc; exact Nat.add_right_cancel hc
      · rw [if_neg hv, if_neg (fun h => hv (hiff.mpr h))] at hc; exact Nat.add_right_cancel hc
    refine ⟨L', hlen, hpd', hu', hec_p, hec_w0, hec_other, ?_, ?_⟩
    · intro j hj
      exact List.getElem_set_ne (fun h => hj 0 (Fin.ext h)) _
    · intro j z u hj _ hze hfs
      have hget : L'[j.val]'(hlen.symm ▸ j.isLt) = L[j.val] :=
        List.getElem_set_ne (Fin.val_ne_of_ne hj).symm _
      rw [hget]; exact ⟨hze, hfs⟩

private lemma flip_step_endCounts {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (i0 : Fin L.length) (Q' : PathPiece G) {z₀ a b : V}
    (hQ_ends : ((L[i0.val]).fst = z₀ ∧ (L[i0.val]).snd = a) ∨
               ((L[i0.val]).fst = a ∧ (L[i0.val]).snd = z₀))
    (hQ'_fst : Q'.fst = z₀) (hQ'_snd : Q'.snd = b) (hab : a ≠ b) :
    endCount (L.set i0.val Q') a + 1 = endCount L a ∧
    endCount (L.set i0.val Q') b = endCount L b + 1 ∧
    (∀ v : V, v ≠ a → v ≠ b → endCount (L.set i0.val Q') v = endCount L v) := by
  have hne_za : z₀ ≠ a := by
    rcases hQ_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact (L[i0.val]).ne_ends
    · rw [← h1, ← h2]; exact (L[i0.val]).ne_ends.symm
  have hne_zb : z₀ ≠ b := by rw [← hQ'_fst, ← hQ'_snd]; exact Q'.ne_ends
  have hQ0_iff : ∀ v : V, (v = (L[i0.val]).fst ∨ v = (L[i0.val]).snd) ↔ (v = z₀ ∨ v = a) := by
    intro v
    rcases hQ_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact or_comm
  have hQ'_iff : ∀ v : V, (v = Q'.fst ∨ v = Q'.snd) ↔ (v = z₀ ∨ v = b) := by
    intro v; rw [hQ'_fst, hQ'_snd]
  refine ⟨?_, ?_, ?_⟩
  · have hc := endCount_set L i0 Q' a
    have h1 : a = (L[i0.val]).fst ∨ a = (L[i0.val]).snd := (hQ0_iff _).mpr (Or.inr rfl)
    have h2 : ¬(a = Q'.fst ∨ a = Q'.snd) := by rw [hQ'_iff]; push Not; exact ⟨hne_za.symm, hab⟩
    rw [if_pos h1, if_neg h2] at hc; exact hc
  · have hc := endCount_set L i0 Q' b
    have h1 : ¬(b = (L[i0.val]).fst ∨ b = (L[i0.val]).snd) := by
      rw [hQ0_iff]; push Not; exact ⟨hne_zb.symm, hab.symm⟩
    have h2 : b = Q'.fst ∨ b = Q'.snd := (hQ'_iff _).mpr (Or.inr rfl)
    rw [if_neg h1, if_pos h2] at hc; exact hc
  · intro v hva hvb
    have hc := endCount_set L i0 Q' v
    have hiff : (v = (L[i0.val]).fst ∨ v = (L[i0.val]).snd) ↔ (v = Q'.fst ∨ v = Q'.snd) := by
      rw [hQ0_iff, hQ'_iff]; simp [hva, hvb]
    by_cases hv : v = (L[i0.val]).fst ∨ v = (L[i0.val]).snd
    · rw [if_pos hv, if_pos (hiff.mp hv)] at hc; exact Nat.add_right_cancel hc
    · rw [if_neg hv, if_neg (fun h => hv (hiff.mpr h))] at hc; exact Nat.add_right_cancel hc

private theorem absorb_chain_tracking_ec {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ (m : ℕ) (L : List (PathPiece G)) (_hL : PairwiseEdgeDisj L) (p : V)
      (w : Fin (m + 1) → V) (idx : Fin (m + 1) → Fin L.length),
      Function.Injective w →
      (∀ i : Fin (m + 1), w i ≠ p) →
      G.Adj p (w 0) →
      s(p, w 0) ∉ edgeUnion L →
      (∀ i : Fin (m + 1), w i = (L[(idx i).val]).fst ∨ w i = (L[(idx i).val]).snd) →
      (∀ i : Fin m, IsFirstStepFrom (L[(idx i.castSucc).val]) p (w i.castSucc) (w i.succ)) →
      p ∉ (L[(idx (Fin.last m)).val]).walk.support →
      ∃ L' : List (PathPiece G),
        ∃ hlen : L'.length = L.length,
        PairwiseEdgeDisj L' ∧
        edgeUnion L' = insert s(p, w 0) (edgeUnion L) ∧
        endCount L' p = endCount L p + 1 ∧
        endCount L' (w 0) + 1 = endCount L (w 0) ∧
        (∀ v : V, v ≠ p → v ≠ w 0 → endCount L' v = endCount L v) ∧
        (∀ j : Fin L.length, (∀ i : Fin (m + 1), idx i ≠ j) →
          L'[j.val]'(hlen.symm ▸ j.isLt) = L[j.val]) ∧
        (∀ (j : Fin L.length) (z u : V),
          j ≠ idx (Fin.last m) →
          (∀ i : Fin (m + 1), z ≠ w i) →
          (z = (L[j.val]).fst ∨ z = (L[j.val]).snd) →
          IsFirstStepFrom (L[j.val]) p z u →
          (z = (L'[j.val]'(hlen.symm ▸ j.isLt)).fst ∨
           z = (L'[j.val]'(hlen.symm ▸ j.isLt)).snd) ∧
          IsFirstStepFrom (L'[j.val]'(hlen.symm ▸ j.isLt)) p z u) := by
  intro m
  induction m with
  | zero =>
    intro L hL p w idx _ hne_p hadj hnot hends _ hp_not
    exact absorb_chain_tracking_ec_zero L hL p w idx hne_p hadj hnot hends hp_not
  | succ m ih =>
    intro L hL p w idx hwinj hne_p hadj hnot hends hsteps hp_not
    let i0 : Fin L.length := idx 0
    have hstep0 : IsFirstStepFrom (L[i0.val]) p (w 0) (w 1) := hsteps 0
    have hnot_i0 : s(p, w 0) ∉ (L[i0.val]).walk.toSubgraph.edgeSet :=
      fun hm => hnot (Set.mem_iUnion₂.mpr ⟨L[i0.val], List.getElem_mem i0.isLt, hm⟩)
    obtain ⟨z₀, Q', hQ_ends, hQ'_fst, hQ'_snd, hQ'_supp, hQ'_edge, hQ'_keep⟩ :=
      flip_half_path (L[i0.val]) hstep0 hadj hnot_i0
    let L₁ := L.set i0.val Q'
    have hlen1 : L₁.length = L.length := List.length_set
    have hpw1_orig : s(p, w 1) ∈ (L[i0.val]).walk.toSubgraph.edgeSet :=
      isFirstStepFrom_edge_mem hstep0
    have hL₁_disj : PairwiseEdgeDisj L₁ :=
      pairwiseEdgeDisj_set hL i0 Q' (fun j hj => by
        rw [hQ'_edge, Set.disjoint_insert_left]
        refine ⟨fun hm => hnot (Set.mem_iUnion₂.mpr ⟨L[j.val], List.getElem_mem j.isLt, hm⟩), ?_⟩
        have hd : Disjoint (L[i0.val]).walk.toSubgraph.edgeSet (L[j.val]).walk.toSubgraph.edgeSet := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
          · exact (List.pairwise_iff_getElem.mp hL j.val i0.val j.isLt i0.isLt hlt).symm
          · exact List.pairwise_iff_getElem.mp hL i0.val j.val i0.isLt j.isLt hgt
        exact hd.mono_left Set.sdiff_subset)
    have hpw1_not_L₁ : s(p, w 1) ∉ edgeUnion L₁ := by
      rw [edgeUnion_set L i0 Q' hL, hQ'_edge]
      rintro ((heq | ⟨_, hne⟩) | ⟨_, hnot0⟩)
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨_, h10⟩ | ⟨h1p, _⟩
        · exact absurd (congrArg Fin.val (hwinj h10)) (by simp)
        · exact hne_p 0 h1p.symm
      · exact hne rfl
      · exact hnot0 hpw1_orig
    have hL₁_union : insert s(p, w 1) (edgeUnion L₁) = insert s(p, w 0) (edgeUnion L) := by
      have hmem0 : (L[i0.val]).walk.toSubgraph.edgeSet ⊆ edgeUnion L :=
        fun e he => Set.mem_iUnion₂.mpr ⟨L[i0.val], List.getElem_mem i0.isLt, he⟩
      ext e
      rw [edgeUnion_set L i0 Q' hL, hQ'_edge]
      simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | (rfl | ⟨he0, _⟩) | ⟨heL, _⟩)
        · exact Or.inr (hmem0 hpw1_orig)
        · exact Or.inl rfl
        · exact Or.inr (hmem0 he0)
        · exact Or.inr heL
      · rintro (rfl | heL)
        · exact Or.inr (Or.inl (Or.inl rfl))
        · by_cases he1 : e = s(p, w 1)
          · exact Or.inl he1
          · by_cases he0 : e ∈ (L[i0.val]).walk.toSubgraph.edgeSet
            · exact Or.inr (Or.inl (Or.inr ⟨he0, he1⟩))
            · exact Or.inr (Or.inr ⟨heL, he0⟩)
    have hne_01 : w 0 ≠ w 1 := fun h => absurd (congrArg Fin.val (hwinj h)) (by simp)
    obtain ⟨hend1_w0, hend1_w1, hend1_other⟩ :=
      flip_step_endCounts L i0 Q' hQ_ends hQ'_fst hQ'_snd hne_01
    have hL₁_pres : ∀ (j : Fin L.length) (z : V), z ≠ w 0 →
        (z = (L[j.val]).fst ∨ z = (L[j.val]).snd) →
        (z = (L₁[j.val]'(hlen1.symm ▸ j.isLt)).fst ∨ z = (L₁[j.val]'(hlen1.symm ▸ j.isLt)).snd) ∧
        (∀ u, IsFirstStepFrom (L[j.val]) p z u →
          IsFirstStepFrom (L₁[j.val]'(hlen1.symm ▸ j.isLt)) p z u) := by
      intro j z hzw0 hze
      by_cases hj : j = i0
      · subst hj
        have hget : L₁[i0.val]'(hlen1.symm ▸ i0.isLt) = Q' := List.getElem_set_self _
        rw [hget]
        have hzz₀ : z = z₀ := by
          rcases hQ_ends with ⟨hf, hs⟩ | ⟨hf, hs⟩ <;> rcases hze with h | h
          · rw [hf] at h; exact h
          · rw [hs] at h; exact absurd h hzw0
          · rw [hf] at h; exact absurd h hzw0
          · rw [hs] at h; exact h
        subst hzz₀
        exact ⟨Or.inl hQ'_fst.symm, fun u hfs => hQ'_keep u hfs⟩
      · have hget : L₁[j.val]'(hlen1.symm ▸ j.isLt) = L[j.val] :=
          List.getElem_set_ne (Fin.val_ne_of_ne hj).symm _
        rw [hget]
        exact ⟨hze, fun _ hfs => hfs⟩
    let w' : Fin (m + 1) → V := fun i => w i.succ
    let idx' : Fin (m + 1) → Fin L₁.length :=
      fun i => ⟨(idx i.succ).val, hlen1.symm ▸ (idx i.succ).isLt⟩
    have hp_not_last : p ∉ (L₁[(idx' (Fin.last m)).val]).walk.support := by
      have hfl : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
      have hidx'_eq : (idx' (Fin.last m)).val = (idx (Fin.last (m + 1))).val := by
        dsimp only [idx']; rw [hfl]
      have hget_eq : L₁[(idx' (Fin.last m)).val] =
          L₁[(idx (Fin.last (m + 1))).val]'(hlen1.symm ▸ (idx (Fin.last (m + 1))).isLt) := by
        congr 1
      rw [hget_eq]
      by_cases hlast : idx (Fin.last (m + 1)) = i0
      · have hget : L₁[(idx (Fin.last (m + 1))).val]'(hlen1.symm ▸ (idx (Fin.last (m + 1))).isLt) = Q' := by
          have h1 : L₁[(idx (Fin.last (m + 1))).val]'(hlen1.symm ▸ (idx (Fin.last (m + 1))).isLt) =
              L₁[i0.val]'(hlen1.symm ▸ i0.isLt) := by
            have := congrArg Fin.val hlast; congr 1
          exact h1.trans (List.getElem_set_self _)
        rw [hget, hQ'_supp]
        have hL_eq : L[i0.val] = L[(idx (Fin.last (m + 1))).val] :=
          congrArg (fun k : Fin L.length => L[k.val]) hlast.symm
        rw [hL_eq]; exact hp_not
      · have hget : L₁[(idx (Fin.last (m + 1))).val]'(hlen1.symm ▸ (idx (Fin.last (m + 1))).isLt) =
            L[(idx (Fin.last (m + 1))).val] :=
          List.getElem_set_ne (Fin.val_ne_of_ne hlast).symm _
        rw [hget]; exact hp_not
    have hadj1 : G.Adj p (w' 0) :=
      Walk.adj_of_mem_edges _ ((Walk.mem_edges_toSubgraph _).mp hpw1_orig)
    obtain ⟨L', hlen2, hL'_disj, hL'_union, hL'_ec_p, hL'_ec_w1, hL'_ec_other, hL'_unch, hL'_pres⟩ :=
      ih L₁ hL₁_disj p w' idx'
        (fun a b h => Fin.succ_injective _ (hwinj h))
        (fun i => hne_p i.succ)
        hadj1
        hpw1_not_L₁
        (fun i => (hL₁_pres (idx i.succ) (w i.succ) (fun h => absurd (hwinj h) (Fin.succ_ne_zero i))
          (hends i.succ)).1)
        (fun i => (hL₁_pres (idx i.castSucc.succ) (w i.castSucc.succ)
          (fun h => absurd (hwinj h) (Fin.succ_ne_zero _)) (hends _)).2 (w i.succ.succ)
          (hsteps i.succ))
        hp_not_last
    have hL'_p : endCount L' p = endCount L p + 1 := by
      rw [hL'_ec_p, hend1_other p (hne_p 0).symm (hne_p 1).symm]
    have hL'_w0 : endCount L' (w 0) + 1 = endCount L (w 0) := by
      rw [hL'_ec_other (w 0) (hne_p 0) hne_01, hend1_w0]
    have hL'_other : ∀ v : V, v ≠ p → v ≠ w 0 → endCount L' v = endCount L v := by
      intro v hvp hvw0
      by_cases hvw1 : v = w 1
      · subst hvw1
        have h1 : endCount L' (w 1) + 1 = endCount L₁ (w 1) := hL'_ec_w1
        have h2 : endCount L₁ (w 1) = endCount L (w 1) + 1 := hend1_w1
        omega
      · rw [hL'_ec_other v hvp hvw1, hend1_other v hvw0 hvw1]
    refine ⟨L', hlen2.trans hlen1, hL'_disj, hL'_union.trans hL₁_union,
      hL'_p, hL'_w0, hL'_other, ?_, ?_⟩
    · intro j hj
      have h1 : L'[j.val]'((hlen2.trans hlen1).symm ▸ j.isLt) = L₁[j.val]'(hlen1.symm ▸ j.isLt) :=
        hL'_unch ⟨j.val, hlen1.symm ▸ j.isLt⟩ (fun i h =>
          hj i.succ (Fin.ext (by simpa [idx'] using congrArg Fin.val h)))
      have h2 : L₁[j.val]'(hlen1.symm ▸ j.isLt) = L[j.val] :=
        List.getElem_set_ne (fun h => hj 0 (Fin.ext h)) _
      exact h1.trans h2
    · intro j z u hj hz hze hfs
      have h1 := hL₁_pres j z (hz 0) hze
      have hj' : (⟨j.val, hlen1.symm ▸ j.isLt⟩ : Fin L₁.length) ≠ idx' (Fin.last m) :=
        fun h => hj (Fin.ext (by simpa [idx'] using congrArg Fin.val h))
      exact hL'_pres ⟨j.val, hlen1.symm ▸ j.isLt⟩ z u hj' (fun i => hz i.succ) h1.1 (h1.2 u hfs)

private theorem pyber_clean_case0 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ v : V, Even (G.degree v) → G.degree v = 0) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  let VO : Set V := {v : V | Odd (G.degree v)}
  let GO := G.induce VO
  have hGO_deg : ∀ x : VO, GO.degree x = G.degree x.val := by
    intro x
    rw [← GO.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    have hinj : Function.Injective (Subtype.val : VO → V) := Subtype.val_injective
    rw [← Finset.card_image_of_injective _ hinj]
    congr 1
    ext z
    simp only [Finset.mem_image, mem_neighborFinset]
    constructor
    · rintro ⟨⟨z', _⟩, hxz, rfl⟩; exact hxz
    · intro hxz
      have hz_odd : Odd (G.degree z) := by
        rw [← Nat.not_even_iff_odd]
        intro hev
        have hpos : 0 < G.degree z := deg_pos_of_adj hxz.symm
        have hzero := h0 z hev
        omega
      exact ⟨⟨z, hz_odd⟩, hxz, rfl⟩
  have hGO_odd : ∀ x : VO, Odd (GO.degree x) := fun x => by rw [hGO_deg x]; exact x.property
  obtain ⟨LO, hLO_dec, hLO_len, hLO_ec⟩ := lovasz_all_odd_list GO hGO_odd
  let f : GO →g G := indHom G VO
  have hf_inj : Function.Injective f := indHom_injective G VO
  let L := LO.map (PathPiece.map f hf_inj)
  have hL_dec : IsPathListDecomp G L := by
    refine ⟨hLO_dec.1.map f hf_inj, ?_⟩
    rw [edgeUnion_map, hLO_dec.2]
    ext e
    simp only [Set.mem_image]
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ a b => exact he'
    · intro he
      induction e using Sym2.ind with
      | _ a b =>
        have he' : G.Adj a b := he
        have ha_odd : Odd (G.degree a) := by
          rw [← Nat.not_even_iff_odd]; intro hev
          have h1 := deg_pos_of_adj he'; have h2 := h0 a hev; omega
        have hb_odd : Odd (G.degree b) := by
          rw [← Nat.not_even_iff_odd]; intro hev
          have h1 := deg_pos_of_adj he'.symm; have h2 := h0 b hev; omega
        refine ⟨s(⟨a, ha_odd⟩, ⟨b, hb_odd⟩), he', ?_⟩
        rw [Sym2.map_mk]; rfl
  refine ⟨L, ⟨hL_dec, ?_, ?_⟩, ?_⟩
  · intro v hodd
    have h1 := endCount_map_apply f hf_inj LO ⟨v, hodd⟩
    change endCount L v = endCount LO ⟨v, hodd⟩ at h1
    rw [h1, hLO_ec ⟨v, hodd⟩]
  · intro v hev
    left
    refine endCount_map_of_notMem_range f hf_inj LO ?_
    rintro ⟨⟨u, hu_odd⟩, hu_eq⟩
    have hv_eq : u = v := hu_eq
    subst hv_eq
    exact (Nat.not_even_iff_odd.mpr hu_odd) hev
  · rw [List.length_map, hLO_len]
    exact Nat.div_le_div_right (Fintype.card_subtype_le _)

private lemma degree_delStar {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V) (B : Finset V) (hadj : ∀ w ∈ B, G.Adj p w)
    [DecidableRel (delEdges G {e | ∃ w ∈ B, e = s(p, w)}).Adj] :
    (delEdges G {e | ∃ w ∈ B, e = s(p, w)}).degree p + B.card = G.degree p ∧
    (∀ w ∈ B, (delEdges G {e | ∃ w ∈ B, e = s(p, w)}).degree w + 1 = G.degree w) ∧
    (∀ v : V, v ≠ p → v ∉ B → (delEdges G {e | ∃ w ∈ B, e = s(p, w)}).degree v = G.degree v) := by
  let S : Set (Sym2 V) := {e | ∃ w ∈ B, e = s(p, w)}
  let H := delEdges G S
  have hB_sub : B ⊆ G.neighborFinset p := fun w hw =>
    (mem_neighborFinset G p w).mpr (hadj w hw)
  have hHp : H.neighborFinset p = G.neighborFinset p \ B := by
    ext z
    rw [mem_neighborFinset, Finset.mem_sdiff, mem_neighborFinset]
    change (G.Adj p z ∧ s(p, z) ∉ S) ↔ G.Adj p z ∧ z ∉ B
    constructor
    · rintro ⟨hpz, hnot⟩
      exact ⟨hpz, fun hzB => hnot ⟨z, hzB, rfl⟩⟩
    · rintro ⟨hpz, hzB⟩
      refine ⟨hpz, ?_⟩
      rintro ⟨w, hwB, heq⟩
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact hzB hwB
      · exact (hadj w hwB).ne h1
  refine ⟨?_, ?_, ?_⟩
  · change H.degree p + B.card = G.degree p
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hHp,
      Finset.card_sdiff_add_card_eq_card hB_sub]
  · intro w hwB
    change H.degree w + 1 = G.degree w
    have hHw : H.neighborFinset w = (G.neighborFinset w).erase p := by
      ext z
      rw [mem_neighborFinset, Finset.mem_erase, mem_neighborFinset]
      change (G.Adj w z ∧ s(w, z) ∉ S) ↔ z ≠ p ∧ G.Adj w z
      constructor
      · rintro ⟨hwz, hnot⟩
        refine ⟨?_, hwz⟩
        rintro rfl
        exact hnot ⟨w, hwB, Sym2.eq_swap⟩
      · rintro ⟨hzp, hwz⟩
        refine ⟨hwz, ?_⟩
        rintro ⟨w', hw'B, heq⟩
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨hwp, _⟩ | ⟨_, hzp'⟩
        · exact (hadj w hwB).ne hwp.symm
        · exact hzp hzp'
    have hp_in : p ∈ G.neighborFinset w := (mem_neighborFinset G w p).mpr (hadj w hwB).symm
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hHw,
      Finset.card_erase_of_mem hp_in]
    have hpos : 0 < (G.neighborFinset w).card := Finset.card_pos.mpr ⟨p, hp_in⟩
    omega
  · intro v hvp hvB
    change H.degree v = G.degree v
    have hHv : H.neighborFinset v = G.neighborFinset v := by
      ext z
      rw [mem_neighborFinset, mem_neighborFinset]
      change (G.Adj v z ∧ s(v, z) ∉ S) ↔ G.Adj v z
      constructor
      · exact fun h => h.1
      · intro hvz
        refine ⟨hvz, ?_⟩
        rintro ⟨w, hwB, heq⟩
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hvp h1
        · exact hvB (h1 ▸ hwB)
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hHv]

private lemma exists_insert_injOn_of_card_gt {α β : Type*} [DecidableEq α] [DecidableEq β]
    {C₁ C₂ : Finset α} {f : α → β}
    (hcard : C₂.card < C₁.card)
    (hinj₁ : Set.InjOn f C₁) (hinj₂ : Set.InjOn f C₂) :
    ∃ x₀ ∈ C₁, x₀ ∉ C₂ ∧ Set.InjOn f (insert x₀ C₂ : Finset α) := by
  have hlt : (C₂.image f).card < (C₁.image f).card := by
    rw [Finset.card_image_of_injOn hinj₁, Finset.card_image_of_injOn hinj₂]
    exact hcard
  obtain ⟨y, hy1, hy2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rcases Finset.mem_image.mp hy1 with ⟨x₀, hx₀, rfl⟩
  have hx₀_not : x₀ ∉ C₂ := fun hm => hy2 (Finset.mem_image_of_mem f hm)
  refine ⟨x₀, hx₀, hx₀_not, ?_⟩
  intro a ha b hb hab
  simp only [Finset.coe_insert, Set.mem_insert_iff] at ha hb
  rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
  · rfl
  · exfalso; exact hy2 (Finset.mem_image.mpr ⟨b, hb', hab.symm⟩)
  · exfalso; exact hy2 (Finset.mem_image.mpr ⟨a, ha', hab⟩)
  · exact hinj₂ ha' hb' hab

private lemma extract_two_fiber_component {α β₁ β₂ : Type*}
    [DecidableEq α] [DecidableEq β₁] [DecidableEq β₂]
    (B : Finset α) (hB : B.Nonempty)
    (f₁ : α → β₁) (hf₁ : ∀ y : β₁, (B.filter (fun x => f₁ x = y)).card ≤ 2)
    (f₂ : α → β₂) (hf₂ : ∀ y : β₂, (B.filter (fun x => f₂ x = y)).card ≤ 2)
    (b_opt : Option α)
    (hb_opt : ∀ b₀, b_opt = some b₀ → b₀ ∈ B ∧ ∀ x ∈ B, f₂ x = f₂ b₀ → x = b₀) :
    ∃ K₁ K₂ : Finset α,
      (K₁ ∪ K₂).Nonempty ∧
      K₁ ∪ K₂ ⊆ B ∧
      Disjoint K₁ K₂ ∧
      K₁.card = ((K₁ ∪ K₂).card + 1) / 2 ∧
      K₂.card = (K₁ ∪ K₂).card / 2 ∧
      Set.InjOn f₁ K₁ ∧ Set.InjOn f₁ K₂ ∧
      Set.InjOn f₂ K₁ ∧ Set.InjOn f₂ K₂ ∧
      (∀ x ∈ K₁ ∪ K₂, ∀ y ∈ B, f₁ y = f₁ x → y ∈ K₁ ∪ K₂) ∧
      (∀ x ∈ K₁ ∪ K₂, ∀ y ∈ B, f₂ y = f₂ x → y ∈ K₁ ∪ K₂) ∧
      (∀ b₀, b_opt = some b₀ → b₀ ∈ K₁) := by
  classical

  have huniq₁ : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, y ≠ x → z ≠ x → f₁ y = f₁ x → f₁ z = f₁ x → y = z := by
    intro x hx y hy z hz hyx hzx hfy hfz
    by_contra hyz
    have hsub : ({x, y, z} : Finset α) ⊆ B.filter (fun u => f₁ u = f₁ x) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [Finset.mem_filter]
      rcases hu with rfl | rfl | rfl
      · exact ⟨hx, rfl⟩
      · exact ⟨hy, hfy⟩
      · exact ⟨hz, hfz⟩
    have hcard3 : ({x, y, z} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hyx.symm, hzx.symm]),
          Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    have h2 := hf₁ (f₁ x)
    omega
  have huniq₂ : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, y ≠ x → z ≠ x → f₂ y = f₂ x → f₂ z = f₂ x → y = z := by
    intro x hx y hy z hz hyx hzx hfy hfz
    by_contra hyz
    have hsub : ({x, y, z} : Finset α) ⊆ B.filter (fun u => f₂ u = f₂ x) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [Finset.mem_filter]
      rcases hu with rfl | rfl | rfl
      · exact ⟨hx, rfl⟩
      · exact ⟨hy, hfy⟩
      · exact ⟨hz, hfz⟩
    have hcard3 : ({x, y, z} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hyx.symm, hzx.symm]),
          Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    have h2 := hf₂ (f₂ x)
    omega
  let mate₁ : α → Option α := fun x =>
    if hx : x ∈ B ∧ ∃ y ∈ B, y ≠ x ∧ f₁ y = f₁ x then
      some (Classical.choose hx.2)
    else none
  let mate₂ : α → Option α := fun x =>
    if hx : x ∈ B ∧ ∃ y ∈ B, y ≠ x ∧ f₂ y = f₂ x then
      some (Classical.choose hx.2)
    else none
  have hmate₁_iff : ∀ x y : α, mate₁ x = some y ↔ x ∈ B ∧ y ∈ B ∧ y ≠ x ∧ f₁ y = f₁ x := by
    intro x y
    dsimp only [mate₁]
    split_ifs with h
    · constructor
      · intro heq
        have hy := Option.some.inj heq
        subst hy
        have hspec := Classical.choose_spec h.2
        exact ⟨h.1, hspec.1, hspec.2.1, hspec.2.2⟩
      · rintro ⟨hx, hy, hyx, hfy⟩
        congr 1
        have hspec := Classical.choose_spec h.2
        exact huniq₁ x hx _ hspec.1 y hy hspec.2.1 hyx hspec.2.2 hfy
    · constructor
      · intro hc; cases hc
      · rintro ⟨hx, hy, hyx, hfy⟩; exact absurd ⟨hx, y, hy, hyx, hfy⟩ h
  have hmate₂_iff : ∀ x y : α, mate₂ x = some y ↔ x ∈ B ∧ y ∈ B ∧ y ≠ x ∧ f₂ y = f₂ x := by
    intro x y
    dsimp only [mate₂]
    split_ifs with h
    · constructor
      · intro heq
        have hy := Option.some.inj heq
        subst hy
        have hspec := Classical.choose_spec h.2
        exact ⟨h.1, hspec.1, hspec.2.1, hspec.2.2⟩
      · rintro ⟨hx, hy, hyx, hfy⟩
        congr 1
        have hspec := Classical.choose_spec h.2
        exact huniq₂ x hx _ hspec.1 y hy hspec.2.1 hyx hspec.2.2 hfy
    · constructor
      · intro hc; cases hc
      · rintro ⟨hx, hy, hyx, hfy⟩; exact absurd ⟨hx, y, hy, hyx, hfy⟩ h
  have hmate₁_symm : ∀ x y : α, mate₁ x = some y → mate₁ y = some x := fun x y h => by
    obtain ⟨hx, hy, hyx, hfy⟩ := (hmate₁_iff x y).mp h
    exact (hmate₁_iff y x).mpr ⟨hy, hx, hyx.symm, hfy.symm⟩
  have hmate₂_symm : ∀ x y : α, mate₂ x = some y → mate₂ y = some x := fun x y h => by
    obtain ⟨hx, hy, hyx, hfy⟩ := (hmate₂_iff x y).mp h
    exact (hmate₂_iff y x).mpr ⟨hy, hx, hyx.symm, hfy.symm⟩
  have hmate₁_none : ∀ x ∈ B, mate₁ x = none → ∀ y ∈ B, f₁ y = f₁ x → y = x := by
    intro x hx hn y hy hfy
    by_contra hyx
    have := (hmate₁_iff x y).mpr ⟨hx, hy, hyx, hfy⟩
    rw [hn] at this; cases this
  have hmate₂_none : ∀ x ∈ B, mate₂ x = none → ∀ y ∈ B, f₂ y = f₂ x → y = x := by
    intro x hx hn y hy hfy
    by_contra hyx
    have := (hmate₂_iff x y).mpr ⟨hx, hy, hyx, hfy⟩
    rw [hn] at this; cases this

  have mk_path : ∀ (stepA stepB : α → Option α)
      (hA_mem : ∀ x y, stepA x = some y → x ∈ B ∧ y ∈ B ∧ y ≠ x)
      (hB_mem : ∀ x y, stepB x = some y → x ∈ B ∧ y ∈ B ∧ y ≠ x)
      (hA_symm : ∀ x y, stepA x = some y → stepA y = some x)
      (hB_symm : ∀ x y, stepB x = some y → stepB y = some x)
      (x₀ : α) (hx₀ : x₀ ∈ B) (hB0 : stepB x₀ = none),
      ∃ (K₁ K₂ : Finset α),
        x₀ ∈ K₁ ∧
        K₁ ∪ K₂ ⊆ B ∧
        Disjoint K₁ K₂ ∧
        K₁.card = ((K₁ ∪ K₂).card + 1) / 2 ∧
        K₂.card = (K₁ ∪ K₂).card / 2 ∧
        (∀ x ∈ K₁, ∀ y, stepA x = some y → y ∈ K₂) ∧
        (∀ x ∈ K₂, ∀ y, stepA x = some y → y ∈ K₁) ∧
        (∀ x ∈ K₁, ∀ y, stepB x = some y → y ∈ K₂) ∧
        (∀ x ∈ K₂, ∀ y, stepB x = some y → y ∈ K₁) := by
    intro stepA stepB hA_mem hB_mem hA_symm hB_symm x₀ hx₀ hB0
    let stepAt : ℕ → α → Option α := fun n => if n % 2 = 0 then stepA else stepB
    have hstepAt_mem : ∀ n x y, stepAt n x = some y → x ∈ B ∧ y ∈ B ∧ y ≠ x := by
      intro n x y h; dsimp only [stepAt] at h; split_ifs at h
      · exact hA_mem x y h
      · exact hB_mem x y h
    have hstepAt_symm : ∀ n x y, stepAt n x = some y → stepAt n y = some x := by
      intro n x y h; dsimp only [stepAt] at h ⊢; split_ifs at h ⊢
      · exact hA_symm x y h
      · exact hB_symm x y h
    let w : ℕ → Option α := Nat.rec (some x₀) (fun n acc => acc.bind (stepAt n))
    have hw_succ : ∀ n, w (n + 1) = (w n).bind (stepAt n) := fun _ => rfl
    have hw_some_prev : ∀ n y, w (n + 1) = some y → ∃ x, w n = some x ∧ stepAt n x = some y := by
      intro n y h
      rw [hw_succ] at h
      cases hprev : w n with
      | none => rw [hprev] at h; simp at h
      | some x => rw [hprev] at h; exact ⟨x, rfl, h⟩
    have hw_mem : ∀ n x, w n = some x → x ∈ B := by
      intro n; induction n with
      | zero => intro x h; exact (Option.some.inj h) ▸ hx₀
      | succ n _ =>
        intro y hy
        obtain ⟨x, _, hstep⟩ := hw_some_prev n y hy
        exact (hstepAt_mem n x y hstep).2.1

    have hw_inj : ∀ j i x, i < j → w i = some x → w j = some x → False := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro i x hij hi hj
        have hj1 : ∃ u, w (j - 1) = some u ∧ stepAt (j - 1) u = some x := by
          have : j = (j - 1) + 1 := by omega
          rw [this] at hj
          exact hw_some_prev (j - 1) x hj
        rcases hj1 with ⟨u, hwu, hstep_u⟩
        by_cases hi0 : i = 0
        · subst hi0
          have hx0 : x = x₀ := (Option.some.inj hi).symm
          rw [hx0] at hstep_u
          by_cases hpar : (j - 1) % 2 = 0
          · have hA_ux : stepA u = some x₀ := by simpa [stepAt, hpar] using hstep_u
            have hA_x0u : stepA x₀ = some u := hA_symm u x₀ hA_ux
            have hw1 : w 1 = some u := by
              change (some x₀).bind (stepAt 0) = some u
              simpa [stepAt] using hA_x0u
            have hjm1_ne0 : j - 1 ≠ 0 := by
              intro h0; rw [h0] at hwu
              have : u = x₀ := (Option.some.inj hwu).symm
              exact (hA_mem u x₀ hA_ux).2.2 this.symm
            have hjm1_gt1 : 1 < j - 1 := by omega
            exact ih (j - 1) (by omega) 1 u hjm1_gt1 hw1 hwu
          · have hB_ux : stepB u = some x₀ := by simpa [stepAt, hpar] using hstep_u
            have hB_x0u : stepB x₀ = some u := hB_symm u x₀ hB_ux
            rw [hB0] at hB_x0u; cases hB_x0u
        · have hi1 : ∃ v, w (i - 1) = some v ∧ stepAt (i - 1) v = some x := by
            have : i = (i - 1) + 1 := by omega
            rw [this] at hi
            exact hw_some_prev (i - 1) x hi
          rcases hi1 with ⟨v, hwv, hstep_v⟩
          by_cases hpar : (i - 1) % 2 = (j - 1) % 2
          · have hstep_eq : stepAt (i - 1) = stepAt (j - 1) := by
              dsimp only [stepAt]; rw [hpar]
            have h1 : stepAt (j - 1) x = some v := hstepAt_symm (j - 1) v x (hstep_eq ▸ hstep_v)
            have h2 : stepAt (j - 1) x = some u := hstepAt_symm (j - 1) u x hstep_u
            have hvu : v = u := Option.some.inj (h1.symm.trans h2)
            subst hvu
            exact ih (j - 1) (by omega) (i - 1) v (by omega) hwv hwu
          ·
            have hpar' : i % 2 = (j - 1) % 2 := by omega
            have hstep_eq : stepAt i = stepAt (j - 1) := by dsimp only [stepAt]; rw [hpar']
            have hxu : stepAt i x = some u := hstep_eq.symm ▸ hstepAt_symm (j - 1) u x hstep_u
            have hwi1 : w (i + 1) = some u := by
              rw [hw_succ, hi, Option.bind_some]; exact hxu
            by_cases hlt : i + 1 < j - 1
            · exact ih (j - 1) (by omega) (i + 1) u hlt hwi1 hwu
            · by_cases heq : i + 1 = j - 1
              ·

                have hpar2 : (i - 1) % 2 = (j - 1) % 2 := by

                  omega
                exact hpar hpar2
              ·
                have hij1 : i = j - 1 := by omega
                rw [hij1] at hi
                have hux : u = x := Option.some.inj (hwu.symm.trans hi)
                exact (hstepAt_mem (j - 1) u x hstep_u).2.2 hux.symm

    have hex_none : ∃ n, w n = none := by
      refine Classical.byContradiction fun hall => ?_
      push Not at hall
      let g : Fin (B.card + 1) → B := fun k =>
        let hne := Option.ne_none_iff_exists'.mp (hall k.val)
        ⟨Classical.choose hne, hw_mem k.val _ (Classical.choose_spec hne)⟩
      obtain ⟨k₁, k₂, hne_k, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
      have h1 := Classical.choose_spec (Option.ne_none_iff_exists'.mp (hall k₁.val))
      have h2 := Classical.choose_spec (Option.ne_none_iff_exists'.mp (hall k₂.val))
      have hval : Classical.choose (Option.ne_none_iff_exists'.mp (hall k₁.val)) =
          Classical.choose (Option.ne_none_iff_exists'.mp (hall k₂.val)) := congrArg Subtype.val heq
      rw [hval] at h1
      rcases lt_or_gt_of_ne (fun h => hne_k (Fin.ext h)) with hlt | hgt
      · exact hw_inj k₂.val k₁.val _ hlt h1 h2
      · exact hw_inj k₁.val k₂.val _ hgt h2 h1
    let L := @Nat.find (fun n => w n = none) (Classical.decPred _) hex_none
    have hL_none : w L = none := @Nat.find_spec (fun n => w n = none) (Classical.decPred _) hex_none
    have hL_pos : 0 < L := by
      by_contra h0; have hL0 : L = 0 := by omega
      rw [hL0] at hL_none; cases hL_none
    have hL_some : ∀ i : Fin L, ∃ x, w i.val = some x := fun i =>
      Option.ne_none_iff_exists'.mp
        (@Nat.find_min (fun n => w n = none) (Classical.decPred _) hex_none i.val i.isLt)
    choose val hval using hL_some
    have hval_inj : Function.Injective val := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact hw_inj j.val i.val (val j) hlt (hij ▸ hval i) (hval j)
      · exact hw_inj i.val j.val (val i) hgt (hij.symm ▸ hval j) (hval i)
    let I₁ : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => i.val % 2 = 0)
    let I₂ : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => i.val % 2 = 1)
    let K₁ : Finset α := I₁.image val
    let K₂ : Finset α := I₂.image val
    have hI_disj : Disjoint I₁ I₂ := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [I₁, I₂, Finset.mem_filter] at h1 h2; omega
    have hI_union : I₁ ∪ I₂ = Finset.univ := by
      ext i; simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact Nat.mod_two_eq_zero_or_one i.val
    have hK_disj : Disjoint K₁ K₂ := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j, hj, hji⟩
      exact Finset.disjoint_left.mp hI_disj hi (hval_inj hji ▸ hj)
    have hK_union : K₁ ∪ K₂ = Finset.univ.image val := by
      rw [← Finset.image_union, hI_union]
    have hK_card : (K₁ ∪ K₂).card = L := by
      rw [hK_union, Finset.card_image_of_injective _ hval_inj, Finset.card_univ, Fintype.card_fin]

    have hI1_card : I₁.card = (L + 1) / 2 := by
      have hbij : I₁ = (Finset.range ((L + 1) / 2)).attach.image
          (fun k => (⟨2 * k.val, by have := Finset.mem_range.mp k.2; omega⟩ : Fin L)) := by
        ext i; simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        constructor
        · intro hi
          have hilt := i.isLt
          exact ⟨i.val / 2, by omega, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨k, _, rfl⟩; simp
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
    have hI2_card : I₂.card = L / 2 := by
      have hsum : I₁.card + I₂.card = L := by
        rw [← Finset.card_union_of_disjoint hI_disj, hI_union, Finset.card_univ, Fintype.card_fin]
      omega
    have hK1_card : K₁.card = (L + 1) / 2 := by
      rw [Finset.card_image_of_injective _ hval_inj, hI1_card]
    have hK2_card : K₂.card = L / 2 := by
      rw [Finset.card_image_of_injective _ hval_inj, hI2_card]
    have hx0_K1 : x₀ ∈ K₁ := by
      refine Finset.mem_image.mpr ⟨⟨0, hL_pos⟩, by simp [I₁], ?_⟩
      exact (Option.some.inj (hval ⟨0, hL_pos⟩)).symm
    have hK_sub : K₁ ∪ K₂ ⊆ B := by
      rw [hK_union]; intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hw_mem i.val _ (hval i)

    have hstep_val : ∀ (i : Fin L) (y : α), stepAt i.val (val i) = some y →
        ∃ (j : Fin L), j.val = i.val + 1 ∧ val j = y := by
      intro i y hst
      have hw1 : w (i.val + 1) = some y := by rw [hw_succ, hval i, Option.bind_some]; exact hst
      have hlt : i.val + 1 < L := by
        by_contra hge
        have heq : i.val + 1 = L := by omega
        rw [heq, hL_none] at hw1; cases hw1
      exact ⟨⟨i.val + 1, hlt⟩, rfl, Option.some.inj ((hval ⟨i.val + 1, hlt⟩).symm.trans hw1)⟩
    have hprev_val : ∀ (i : Fin L) (y : α), 0 < i.val → stepAt (i.val - 1) (val i) = some y →
        ∃ (j : Fin L), j.val = i.val - 1 ∧ val j = y := by
      intro i y hi0 hst
      have hi_eq : i.val = (i.val - 1) + 1 := by omega
      have hvi := hval i
      rw [hi_eq] at hvi
      obtain ⟨z, hwz, hstepz⟩ := hw_some_prev (i.val - 1) (val i) hvi
      have h1 := hstepAt_symm (i.val - 1) z (val i) hstepz
      have hyz : y = z := Option.some.inj (hst.symm.trans h1)
      subst hyz
      refine ⟨⟨i.val - 1, by omega⟩, rfl, Option.some.inj ((hval ⟨i.val - 1, by omega⟩).symm.trans hwz)⟩
    refine ⟨K₁, K₂, hx0_K1, hK_sub, hK_disj, by rw [hK_card, hK1_card], by rw [hK_card, hK2_card],
      ?_, ?_, ?_, ?_⟩
    ·
      intro x hx y hst
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have hi_ev : i.val % 2 = 0 := (Finset.mem_filter.mp hi).2
      have hst' : stepAt i.val (val i) = some y := by simpa [stepAt, hi_ev] using hst
      obtain ⟨j, hj, rfl⟩ := hstep_val i y hst'
      exact Finset.mem_image.mpr ⟨j, by simp [I₂, hj]; omega, rfl⟩
    ·
      intro x hx y hst
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have hi_odd : i.val % 2 = 1 := (Finset.mem_filter.mp hi).2
      have hst' : stepAt (i.val - 1) (val i) = some y := by
        have hpar : (i.val - 1) % 2 = 0 := by omega
        simpa [stepAt, hpar] using hst
      obtain ⟨j, hj, rfl⟩ := hprev_val i y (by omega) hst'
      exact Finset.mem_image.mpr ⟨j, by simp [I₁, hj]; omega, rfl⟩
    ·
      intro x hx y hst
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have hi_ev : i.val % 2 = 0 := (Finset.mem_filter.mp hi).2
      by_cases hi0 : i.val = 0
      · have hval0 : val i = x₀ := by
          have := hval i; rw [hi0] at this; exact (Option.some.inj this).symm
        rw [hval0, hB0] at hst; cases hst
      · have hst' : stepAt (i.val - 1) (val i) = some y := by
          have hpar : (i.val - 1) % 2 = 1 := by omega
          simpa [stepAt, hpar] using hst
        obtain ⟨j, hj, rfl⟩ := hprev_val i y (by omega) hst'
        exact Finset.mem_image.mpr ⟨j, by simp [I₂, hj]; omega, rfl⟩
    ·
      intro x hx y hst
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have hi_odd : i.val % 2 = 1 := (Finset.mem_filter.mp hi).2
      have hst' : stepAt i.val (val i) = some y := by simpa [stepAt, hi_odd] using hst
      obtain ⟨j, hj, rfl⟩ := hstep_val i y hst'
      exact Finset.mem_image.mpr ⟨j, by simp [I₁, hj]; omega, rfl⟩

  have finish : ∀ (K₁ K₂ : Finset α),
      (K₁ ∪ K₂).Nonempty → K₁ ∪ K₂ ⊆ B → Disjoint K₁ K₂ →
      K₁.card = ((K₁ ∪ K₂).card + 1) / 2 → K₂.card = (K₁ ∪ K₂).card / 2 →
      (∀ x ∈ K₁, ∀ y, mate₁ x = some y → y ∈ K₂) →
      (∀ x ∈ K₂, ∀ y, mate₁ x = some y → y ∈ K₁) →
      (∀ x ∈ K₁, ∀ y, mate₂ x = some y → y ∈ K₂) →
      (∀ x ∈ K₂, ∀ y, mate₂ x = some y → y ∈ K₁) →
      (∀ b₀, b_opt = some b₀ → b₀ ∈ K₁) →
      ∃ K₁ K₂ : Finset α,
        (K₁ ∪ K₂).Nonempty ∧ K₁ ∪ K₂ ⊆ B ∧ Disjoint K₁ K₂ ∧
        K₁.card = ((K₁ ∪ K₂).card + 1) / 2 ∧ K₂.card = (K₁ ∪ K₂).card / 2 ∧
        Set.InjOn f₁ K₁ ∧ Set.InjOn f₁ K₂ ∧ Set.InjOn f₂ K₁ ∧ Set.InjOn f₂ K₂ ∧
        (∀ x ∈ K₁ ∪ K₂, ∀ y ∈ B, f₁ y = f₁ x → y ∈ K₁ ∪ K₂) ∧
        (∀ x ∈ K₁ ∪ K₂, ∀ y ∈ B, f₂ y = f₂ x → y ∈ K₁ ∪ K₂) ∧
        (∀ b₀, b_opt = some b₀ → b₀ ∈ K₁) := by
    intro K₁ K₂ hne hsub hdisj hc1 hc2 hm1_12 hm1_21 hm2_12 hm2_21 hbo
    refine ⟨K₁, K₂, hne, hsub, hdisj, hc1, hc2, ?_, ?_, ?_, ?_, ?_, ?_, hbo⟩
    · intro x hx y hy hxy
      by_contra hne_xy
      have h1 := (hmate₁_iff x y).mpr ⟨hsub (Finset.mem_union_left _ hx),
        hsub (Finset.mem_union_left _ hy), Ne.symm hne_xy, hxy.symm⟩
      exact Finset.disjoint_left.mp hdisj hy (hm1_12 x hx y h1)
    · intro x hx y hy hxy
      by_contra hne_xy
      have h1 := (hmate₁_iff x y).mpr ⟨hsub (Finset.mem_union_right _ hx),
        hsub (Finset.mem_union_right _ hy), Ne.symm hne_xy, hxy.symm⟩
      exact Finset.disjoint_right.mp hdisj hy (hm1_21 x hx y h1)
    · intro x hx y hy hxy
      by_contra hne_xy
      have h2 := (hmate₂_iff x y).mpr ⟨hsub (Finset.mem_union_left _ hx),
        hsub (Finset.mem_union_left _ hy), Ne.symm hne_xy, hxy.symm⟩
      exact Finset.disjoint_left.mp hdisj hy (hm2_12 x hx y h2)
    · intro x hx y hy hxy
      by_contra hne_xy
      have h2 := (hmate₂_iff x y).mpr ⟨hsub (Finset.mem_union_right _ hx),
        hsub (Finset.mem_union_right _ hy), Ne.symm hne_xy, hxy.symm⟩
      exact Finset.disjoint_right.mp hdisj hy (hm2_21 x hx y h2)
    · intro x hx y hy hfy
      by_cases hyx : y = x
      · exact hyx ▸ hx
      · have h1 := (hmate₁_iff x y).mpr ⟨hsub hx, hy, hyx, hfy⟩
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact Finset.mem_union_right _ (hm1_12 x hx1 y h1)
        · exact Finset.mem_union_left _ (hm1_21 x hx2 y h1)
    · intro x hx y hy hfy
      by_cases hyx : y = x
      · exact hyx ▸ hx
      · have h2 := (hmate₂_iff x y).mpr ⟨hsub hx, hy, hyx, hfy⟩
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact Finset.mem_union_right _ (hm2_12 x hx1 y h2)
        · exact Finset.mem_union_left _ (hm2_21 x hx2 y h2)

  rcases Option.eq_none_or_eq_some b_opt with hbo | ⟨b₀, hbo⟩
  swap
  · obtain ⟨hb₀_B, hb₀_uniq⟩ := hb_opt b₀ hbo
    have hB0 : mate₂ b₀ = none := by
      cases hm : mate₂ b₀ with
      | none => rfl
      | some y =>
        obtain ⟨_, hyB, hyne, hfy⟩ := (hmate₂_iff b₀ y).mp hm
        exact absurd (hb₀_uniq y hyB hfy) hyne
    obtain ⟨K₁, K₂, hx0, hsub, hdisj, hc1, hc2, h12, h21, g12, g21⟩ :=
      mk_path mate₁ mate₂
        (fun x y h => let t := (hmate₁_iff x y).mp h; ⟨t.1, t.2.1, t.2.2.1⟩)
        (fun x y h => let t := (hmate₂_iff x y).mp h; ⟨t.1, t.2.1, t.2.2.1⟩)
        hmate₁_symm hmate₂_symm b₀ hb₀_B hB0
    exact finish K₁ K₂ ⟨b₀, Finset.mem_union_left _ hx0⟩ hsub hdisj hc1 hc2 h12 h21 g12 g21
      (fun b' hb' => by rw [← Option.some.inj (hbo.symm.trans hb')]; exact hx0)
  ·
    by_cases hex2 : ∃ x₀ ∈ B, mate₂ x₀ = none
    · rcases hex2 with ⟨x₀, hx₀, hB0⟩
      obtain ⟨K₁, K₂, hx0, hsub, hdisj, hc1, hc2, h12, h21, g12, g21⟩ :=
        mk_path mate₁ mate₂
          (fun x y h => let t := (hmate₁_iff x y).mp h; ⟨t.1, t.2.1, t.2.2.1⟩)
          (fun x y h => let t := (hmate₂_iff x y).mp h; ⟨t.1, t.2.1, t.2.2.1⟩)
          hmate₁_symm hmate₂_symm x₀ hx₀ hB0
      exact finish K₁ K₂ ⟨x₀, Finset.mem_union_left _ hx0⟩ hsub hdisj hc1 hc2 h12 h21 g12 g21
        (fun _ h => by rw [hbo] at h; cases h)
    ·
      by_cases hex1 : ∃ x₀ ∈ B, mate₁ x₀ = none
      · rcases hex1 with ⟨x₀, hx₀, hA0⟩
        obtain ⟨K₁, K₂, hx0, hsub, hdisj, hc1, hc2, g12, g21, h12, h21⟩ :=
          mk_path mate₂ mate₁
            (fun x y h => let t := (hmate₂_iff x y).mp h; ⟨t.1, t.2.1, t.2.2.1⟩)
            (fun x y h => let t := (hmate₁_iff x y).mp h; ⟨t.1, t.2.1, t.2.2.1⟩)
            hmate₂_symm hmate₁_symm x₀ hx₀ hA0
        exact finish K₁ K₂ ⟨x₀, Finset.mem_union_left _ hx0⟩ hsub hdisj hc1 hc2 h12 h21 g12 g21
          (fun _ h => by rw [hbo] at h; cases h)
      ·
        push Not at hex2 hex1
        rcases hB with ⟨x₀, hx₀⟩
        let stepAt : ℕ → α → Option α := fun n => if n % 2 = 0 then mate₁ else mate₂
        have hstepAt_mem : ∀ n x y, stepAt n x = some y → x ∈ B ∧ y ∈ B ∧ y ≠ x := by
          intro n x y h; dsimp only [stepAt] at h; split_ifs at h
          · let t := (hmate₁_iff x y).mp h; exact ⟨t.1, t.2.1, t.2.2.1⟩
          · let t := (hmate₂_iff x y).mp h; exact ⟨t.1, t.2.1, t.2.2.1⟩
        have hstepAt_symm : ∀ n x y, stepAt n x = some y → stepAt n y = some x := by
          intro n x y h; dsimp only [stepAt] at h ⊢; split_ifs at h ⊢
          · exact hmate₁_symm x y h
          · exact hmate₂_symm x y h
        have hstepAt_ne : ∀ n x, x ∈ B → stepAt n x ≠ none := by
          intro n x hx; dsimp only [stepAt]; split_ifs
          · exact hex1 x hx
          · exact hex2 x hx
        let w : ℕ → Option α := Nat.rec (some x₀) (fun n acc => acc.bind (stepAt n))
        have hw_some : ∀ n, ∃ x ∈ B, w n = some x := by
          intro n; induction n with
          | zero => exact ⟨x₀, hx₀, rfl⟩
          | succ n ih =>
            rcases ih with ⟨x, hx, hwx⟩
            obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (hstepAt_ne n x hx)
            refine ⟨y, (hstepAt_mem n x y hy).2.1, ?_⟩
            change (w n).bind (stepAt n) = some y
            rw [hwx, Option.bind_some]; exact hy
        choose g hg_mem hg_eq using hw_some
        have hg_step : ∀ n, stepAt n (g n) = some (g (n + 1)) := by
          intro n
          have h1 := hg_eq (n + 1)
          change (w n).bind (stepAt n) = some (g (n + 1)) at h1
          rwa [hg_eq n, Option.bind_some] at h1
        have hex_rep : ∃ n, ∃ i < n, g i = g n := by
          let f : Fin (B.card + 1) → B := fun k => ⟨g k.val, hg_mem k.val⟩
          obtain ⟨k₁, k₂, hne_k, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
          have hval : g k₁.val = g k₂.val := congrArg Subtype.val heq
          rcases lt_or_gt_of_ne (fun h => hne_k (Fin.ext h)) with hlt | hgt
          · exact ⟨k₂.val, k₁.val, hlt, hval⟩
          · exact ⟨k₁.val, k₂.val, hgt, hval.symm⟩
        let L := @Nat.find (fun n => ∃ i < n, g i = g n) (Classical.decPred _) hex_rep
        have hL_spec : ∃ i < L, g i = g L :=
          @Nat.find_spec (fun n => ∃ i < n, g i = g n) (Classical.decPred _) hex_rep
        have hL_min : ∀ n < L, ∀ i < n, g i ≠ g n := by
          intro n hn i hi heq
          exact @Nat.find_min (fun m => ∃ j < m, g j = g m) (Classical.decPred _) hex_rep n hn ⟨i, hi, heq⟩
        rcases hL_spec with ⟨i₀, hi₀_lt, hgi0⟩
        have hL_pos : 0 < L := by omega

        have hi₀_zero : i₀ = 0 := by
          by_contra hi0
          have hgi_step := hg_step (i₀ - 1)
          have hgi_eq : (i₀ - 1) + 1 = i₀ := by omega
          rw [hgi_eq] at hgi_step
          have hgL_step := hg_step (L - 1)
          have hgL_eq : (L - 1) + 1 = L := by omega
          rw [hgL_eq] at hgL_step
          by_cases hpar : (i₀ - 1) % 2 = (L - 1) % 2
          · have hse : stepAt (i₀ - 1) = stepAt (L - 1) := by dsimp only [stepAt]; rw [hpar]
            have h1 := hstepAt_symm (L - 1) (g (i₀ - 1)) (g i₀) (hse ▸ hgi_step)
            have h2 := hstepAt_symm (L - 1) (g (L - 1)) (g L) hgL_step
            rw [hgi0] at h1
            have heq_prev : g (i₀ - 1) = g (L - 1) := Option.some.inj (h1.symm.trans h2)
            exact hL_min (L - 1) (by omega) (i₀ - 1) (by omega) heq_prev
          · have hpar' : i₀ % 2 = (L - 1) % 2 := by omega
            have hse : stepAt i₀ = stepAt (L - 1) := by dsimp only [stepAt]; rw [hpar']
            have h1 := hg_step i₀
            have h2 := hstepAt_symm (L - 1) (g (L - 1)) (g L) hgL_step
            rw [← hgi0, ← hse] at h2
            have heq_next : g (i₀ + 1) = g (L - 1) := Option.some.inj (h1.symm.trans h2)
            by_cases hlt : i₀ + 1 < L - 1
            · exact hL_min (L - 1) (by omega) (i₀ + 1) hlt heq_next
            · by_cases heq1 : i₀ + 1 = L - 1
              · omega
              · have : i₀ = L - 1 := by omega
                rw [this] at hgi0
                exact (hstepAt_mem (L - 1) (g (L - 1)) (g L) hgL_step).2.2 hgi0.symm
        subst hi₀_zero

        have hL_even : L % 2 = 0 := by
          by_contra hodd
          have hpar : (L - 1) % 2 = 0 := by omega
          have hgL_step := hg_step (L - 1)
          have hgL_eq : (L - 1) + 1 = L := by omega
          rw [hgL_eq, ← hgi0] at hgL_step
          have hA : mate₁ (g (L - 1)) = some (g 0) := by simpa [stepAt, hpar] using hgL_step
          have hA' : mate₁ (g 0) = some (g (L - 1)) := hmate₁_symm _ _ hA
          have hg1 : mate₁ (g 0) = some (g 1) := by simpa [stepAt] using hg_step 0
          have heq1 : g 1 = g (L - 1) := Option.some.inj (hg1.symm.trans hA')
          by_cases hL1 : L = 1
          · rw [hL1] at hgi0
            have hne := (hstepAt_mem 0 (g 0) (g 1) (hg_step 0)).2.2
            exact hne hgi0.symm
          · exact hL_min (L - 1) (by omega) 1 (by omega) heq1
        have hg_inj : Function.Injective (fun k : Fin L => g k.val) := by
          intro a b hab
          by_contra hne
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
          · exact hL_min b.val b.isLt a.val hlt hab
          · exact hL_min a.val a.isLt b.val hgt hab.symm
        let I₁ : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => i.val % 2 = 0)
        let I₂ : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => i.val % 2 = 1)
        let val : Fin L → α := fun k => g k.val
        let K₁ : Finset α := I₁.image val
        let K₂ : Finset α := I₂.image val
        have hI_disj : Disjoint I₁ I₂ := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [I₁, I₂, Finset.mem_filter] at h1 h2; omega
        have hI_union : I₁ ∪ I₂ = Finset.univ := by
          ext i; simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          exact Nat.mod_two_eq_zero_or_one i.val
        have hK_disj : Disjoint K₁ K₂ := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨i, hi, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨j, hj, hji⟩
          exact Finset.disjoint_left.mp hI_disj hi (hg_inj hji ▸ hj)
        have hK_union : K₁ ∪ K₂ = Finset.univ.image val := by rw [← Finset.image_union, hI_union]
        have hK_card : (K₁ ∪ K₂).card = L := by
          rw [hK_union, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
        have hI1_card : I₁.card = L / 2 := by
          have hbij : I₁ = (Finset.range (L / 2)).attach.image
              (fun k => (⟨2 * k.val, by have := Finset.mem_range.mp k.2; omega⟩ : Fin L)) := by
            ext i; simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
            constructor
            · intro hi
              have hilt := i.isLt
              exact ⟨i.val / 2, by omega, Fin.ext (by dsimp; omega)⟩
            · rintro ⟨k, _, rfl⟩; simp
          rw [hbij, Finset.card_image_of_injective]
          · simp
          · intro a b hab; exact Subtype.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
        have hI2_card : I₂.card = L / 2 := by
          have hsum : I₁.card + I₂.card = L := by
            rw [← Finset.card_union_of_disjoint hI_disj, hI_union, Finset.card_univ, Fintype.card_fin]
          omega
        have hK1_card : K₁.card = (L + 1) / 2 := by
          rw [Finset.card_image_of_injective _ hg_inj, hI1_card]; omega
        have hK2_card : K₂.card = L / 2 := by
          rw [Finset.card_image_of_injective _ hg_inj, hI2_card]
        have hK_sub : K₁ ∪ K₂ ⊆ B := by
          rw [hK_union]; intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hg_mem i.val
        refine finish K₁ K₂ ⟨val ⟨0, hL_pos⟩, Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨⟨0, hL_pos⟩, by simp [I₁], rfl⟩)⟩ hK_sub hK_disj (by rw [hK_card, hK1_card])
          (by rw [hK_card, hK2_card]) ?_ ?_ ?_ ?_ (fun _ h => by rw [hbo] at h; cases h)
        ·
          intro x hx y hst
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          have hi_ev : i.val % 2 = 0 := (Finset.mem_filter.mp hi).2
          have h1 : mate₁ (g i.val) = some (g (i.val + 1)) := by simpa [stepAt, hi_ev] using hg_step i.val
          have hy : y = g (i.val + 1) := Option.some.inj (hst.symm.trans h1)
          have hlt : i.val + 1 < L := by omega
          exact Finset.mem_image.mpr ⟨⟨i.val + 1, hlt⟩, by simp [I₂]; omega, hy.symm⟩
        ·
          intro x hx y hst
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          have hi_odd : i.val % 2 = 1 := (Finset.mem_filter.mp hi).2
          have hpar : (i.val - 1) % 2 = 0 := by omega
          have h1 := hg_step (i.val - 1)
          have hidx : (i.val - 1) + 1 = i.val := by omega
          rw [hidx] at h1
          have h2 : mate₁ (g i.val) = some (g (i.val - 1)) :=
            hmate₁_symm _ _ (by simpa [stepAt, hpar] using h1)
          have hy : y = g (i.val - 1) := Option.some.inj (hst.symm.trans h2)
          exact Finset.mem_image.mpr ⟨⟨i.val - 1, by omega⟩, by simp [I₁]; omega, hy.symm⟩
        ·
          intro x hx y hst
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          have hi_ev : i.val % 2 = 0 := (Finset.mem_filter.mp hi).2
          by_cases hi0 : i.val = 0
          · have hpar : (L - 1) % 2 = 1 := by omega
            have h1 := hg_step (L - 1)
            have hidx : (L - 1) + 1 = L := by omega
            rw [hidx, ← hgi0] at h1
            have h2 : mate₂ (g 0) = some (g (L - 1)) :=
              hmate₂_symm _ _ (by simpa [stepAt, hpar] using h1)
            have hy : y = g (L - 1) := Option.some.inj (by
              dsimp only [val] at hst; rw [hi0] at hst; exact hst.symm.trans h2)
            exact Finset.mem_image.mpr ⟨⟨L - 1, by omega⟩, by simp [I₂]; omega, hy.symm⟩
          · have hpar : (i.val - 1) % 2 = 1 := by omega
            have h1 := hg_step (i.val - 1)
            have hidx : (i.val - 1) + 1 = i.val := by omega
            rw [hidx] at h1
            have h2 : mate₂ (g i.val) = some (g (i.val - 1)) :=
              hmate₂_symm _ _ (by simpa [stepAt, hpar] using h1)
            have hy : y = g (i.val - 1) := Option.some.inj (hst.symm.trans h2)
            exact Finset.mem_image.mpr ⟨⟨i.val - 1, by omega⟩, by simp [I₂]; omega, hy.symm⟩
        ·
          intro x hx y hst
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          have hi_odd : i.val % 2 = 1 := (Finset.mem_filter.mp hi).2
          have h1 : mate₂ (g i.val) = some (g (i.val + 1)) := by simpa [stepAt, hi_odd] using hg_step i.val
          have hy : y = g (i.val + 1) := Option.some.inj (hst.symm.trans h1)
          by_cases hlast : i.val + 1 = L
          · rw [hlast, ← hgi0] at hy
            exact Finset.mem_image.mpr ⟨⟨0, hL_pos⟩, by simp [I₁], hy.symm⟩
          · exact Finset.mem_image.mpr ⟨⟨i.val + 1, by omega⟩, by simp [I₁]; omega, hy.symm⟩

private theorem balanced_two_fiber_partition {α β₁ β₂ : Type*}
    [DecidableEq α] [DecidableEq β₁] [DecidableEq β₂]
    (B : Finset α)
    (f₁ : α → β₁) (hf₁ : ∀ y : β₁, (B.filter (fun x => f₁ x = y)).card ≤ 2)
    (f₂ : α → β₂) (hf₂ : ∀ y : β₂, (B.filter (fun x => f₂ x = y)).card ≤ 2)
    (b_opt : Option α)
    (hb_opt : ∀ b₀, b_opt = some b₀ → b₀ ∈ B ∧ ∀ x ∈ B, f₂ x = f₂ b₀ → x = b₀) :
    ∃ C₁ C₂ : Finset α,
      Disjoint C₁ C₂ ∧
      C₁ ∪ C₂ = B ∧
      C₁.card = (B.card + 1) / 2 ∧
      C₂.card = B.card / 2 ∧
      Set.InjOn f₁ C₁ ∧ Set.InjOn f₁ C₂ ∧
      Set.InjOn f₂ C₁ ∧ Set.InjOn f₂ C₂ ∧
      (∀ b₀, b_opt = some b₀ → b₀ ∈ C₁) := by
  classical
  suffices ∀ (n : ℕ) (B : Finset α), B.card = n →
      (∀ y : β₁, (B.filter (fun x => f₁ x = y)).card ≤ 2) →
      (∀ y : β₂, (B.filter (fun x => f₂ x = y)).card ≤ 2) →
      ∀ (b_opt : Option α),
      (∀ b₀, b_opt = some b₀ → b₀ ∈ B ∧ ∀ x ∈ B, f₂ x = f₂ b₀ → x = b₀) →
      ∃ C₁ C₂ : Finset α,
        Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = B ∧
        C₁.card = (B.card + 1) / 2 ∧ C₂.card = B.card / 2 ∧
        Set.InjOn f₁ C₁ ∧ Set.InjOn f₁ C₂ ∧ Set.InjOn f₂ C₁ ∧ Set.InjOn f₂ C₂ ∧
        (∀ b₀, b_opt = some b₀ → b₀ ∈ C₁) from
    this B.card B rfl hf₁ hf₂ b_opt hb_opt
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hcard hf₁ hf₂ b_opt hb_opt
    by_cases hne : B.Nonempty
    · obtain ⟨K₁, K₂, hKne, hKsub, hKdisj, hKc1, hKc2, hK1f1, hK2f1, hK1f2, hK2f2,
        hKcl1, hKcl2, hKbo⟩ :=
        extract_two_fiber_component B hne f₁ hf₁ f₂ hf₂ b_opt hb_opt
      let K := K₁ ∪ K₂
      let R := B \ K
      have hKR_disj : Disjoint K R := Finset.disjoint_sdiff
      have hKR_union : K ∪ R = B := Finset.union_sdiff_of_subset hKsub
      have hR_lt : R.card < n := by
        have h1 : K.card + R.card = B.card := by
          rw [← Finset.card_union_of_disjoint hKR_disj, hKR_union]
        have h2 : 0 < K.card := Finset.card_pos.mpr hKne
        omega
      have hf₁_R : ∀ y, (R.filter (fun x => f₁ x = y)).card ≤ 2 := fun y =>
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)) (hf₁ y)
      have hf₂_R : ∀ y, (R.filter (fun x => f₂ x = y)).card ≤ 2 := fun y =>
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)) (hf₂ y)
      obtain ⟨R₁, R₂, hRdisj, hRunion, hRc1, hRc2, hR1f1, hR2f1, hR1f2, hR2f2, _⟩ :=
        ih R.card hR_lt R rfl hf₁_R hf₂_R none (fun _ h => by cases h)
      have hcomb : ∀ (A₁ A₂ : Finset α),
          Disjoint A₁ A₂ → A₁ ∪ A₂ = R →
          Set.InjOn f₁ A₁ → Set.InjOn f₁ A₂ → Set.InjOn f₂ A₁ → Set.InjOn f₂ A₂ →
          Disjoint (K₁ ∪ A₁) (K₂ ∪ A₂) ∧
          (K₁ ∪ A₁) ∪ (K₂ ∪ A₂) = B ∧
          Set.InjOn f₁ (K₁ ∪ A₁ : Finset α) ∧ Set.InjOn f₁ (K₂ ∪ A₂ : Finset α) ∧
          Set.InjOn f₂ (K₁ ∪ A₁ : Finset α) ∧ Set.InjOn f₂ (K₂ ∪ A₂ : Finset α) ∧
          (K₁ ∪ A₁).card = K₁.card + A₁.card ∧ (K₂ ∪ A₂).card = K₂.card + A₂.card := by
        intro A₁ A₂ hAd hAu hA1f1 hA2f1 hA1f2 hA2f2
        have hK1R : Disjoint K₁ R := hKR_disj.mono_left Finset.subset_union_left
        have hK2R : Disjoint K₂ R := hKR_disj.mono_left Finset.subset_union_right
        have hA1R : A₁ ⊆ R := hAu ▸ Finset.subset_union_left
        have hA2R : A₂ ⊆ R := hAu ▸ Finset.subset_union_right
        have hK1A1 : Disjoint K₁ A₁ := hK1R.mono_right hA1R
        have hK2A2 : Disjoint K₂ A₂ := hK2R.mono_right hA2R
        have hK1A2 : Disjoint K₁ A₂ := hK1R.mono_right hA2R
        have hK2A1 : Disjoint K₂ A₁ := hK2R.mono_right hA1R
        have hdisj_all : Disjoint (K₁ ∪ A₁) (K₂ ∪ A₂) := by
          rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
          exact ⟨⟨hKdisj, hK1A2⟩, ⟨hK2A1.symm, hAd⟩⟩
        have hunion_all : (K₁ ∪ A₁) ∪ (K₂ ∪ A₂) = B := by
          rw [← hKR_union, ← hAu]; ext x; simp [K]; tauto
        have hinj_union1 : ∀ {S₁ S₂ : Finset α},
            S₁ ⊆ K → S₂ ⊆ R → Set.InjOn f₁ S₁ → Set.InjOn f₁ S₂ →
            Set.InjOn f₁ (S₁ ∪ S₂ : Finset α) := by
          intro S₁ S₂ hS1 hS2 hi1 hi2 a ha b hb hab
          simp only [Finset.coe_union, Set.mem_union] at ha hb
          rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
          · exact hi1 ha1 hb1 hab
          · exfalso
            have hbK := hKcl1 a (hS1 ha1) b (Finset.sdiff_subset (hS2 hb2)) hab.symm
            exact Finset.disjoint_left.mp hKR_disj hbK (hS2 hb2)
          · exfalso
            have haK := hKcl1 b (hS1 hb1) a (Finset.sdiff_subset (hS2 ha2)) hab
            exact Finset.disjoint_left.mp hKR_disj haK (hS2 ha2)
          · exact hi2 ha2 hb2 hab
        have hinj_union2 : ∀ {S₁ S₂ : Finset α},
            S₁ ⊆ K → S₂ ⊆ R → Set.InjOn f₂ S₁ → Set.InjOn f₂ S₂ →
            Set.InjOn f₂ (S₁ ∪ S₂ : Finset α) := by
          intro S₁ S₂ hS1 hS2 hi1 hi2 a ha b hb hab
          simp only [Finset.coe_union, Set.mem_union] at ha hb
          rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
          · exact hi1 ha1 hb1 hab
          · exfalso
            have hbK := hKcl2 a (hS1 ha1) b (Finset.sdiff_subset (hS2 hb2)) hab.symm
            exact Finset.disjoint_left.mp hKR_disj hbK (hS2 hb2)
          · exfalso
            have haK := hKcl2 b (hS1 hb1) a (Finset.sdiff_subset (hS2 ha2)) hab
            exact Finset.disjoint_left.mp hKR_disj haK (hS2 ha2)
          · exact hi2 ha2 hb2 hab
        refine ⟨hdisj_all, hunion_all,
          hinj_union1 Finset.subset_union_left hA1R hK1f1 hA1f1,
          hinj_union1 Finset.subset_union_right hA2R hK2f1 hA2f1,
          hinj_union2 Finset.subset_union_left hA1R hK1f2 hA1f2,
          hinj_union2 Finset.subset_union_right hA2R hK2f2 hA2f2,
          Finset.card_union_of_disjoint hK1A1, Finset.card_union_of_disjoint hK2A2⟩
      have hcard_sum : (K₁ ∪ K₂).card + R.card = B.card := by
        rw [← Finset.card_union_of_disjoint hKR_disj, hKR_union]
      by_cases hKev : (K₁ ∪ K₂).card % 2 = 0
      · obtain ⟨hd, hu, hf11, hf12, hf21, hf22, hc1, hc2⟩ :=
          hcomb R₁ R₂ hRdisj hRunion hR1f1 hR2f1 hR1f2 hR2f2
        exact ⟨K₁ ∪ R₁, K₂ ∪ R₂, hd, hu, by omega, by omega, hf11, hf12, hf21, hf22,
          fun b₀ hb => Finset.mem_union_left _ (hKbo b₀ hb)⟩
      · obtain ⟨hd, hu, hf11, hf12, hf21, hf22, hc1, hc2⟩ :=
          hcomb R₂ R₁ hRdisj.symm (by rw [Finset.union_comm, hRunion]) hR2f1 hR1f1 hR2f2 hR1f2
        exact ⟨K₁ ∪ R₂, K₂ ∪ R₁, hd, hu, by omega, by omega, hf11, hf12, hf21, hf22,
          fun b₀ hb => Finset.mem_union_left _ (hKbo b₀ hb)⟩
    · have hB0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hB0
      exact ⟨∅, ∅, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
        fun b₀ hb => absurd (hb_opt b₀ hb).1 (by simp)⟩

private lemma phase1_exec_chains {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (a : V) (B B_good A : Finset V) (hBg_sub : B_good ⊆ B) (hA_sub : A ⊆ B_good)
    (hadj : ∀ b ∈ B, G.Adj a b)
    (hnot : ∀ b ∈ B, s(a, b) ∉ edgeUnion L)
    (idx : {v : V // G.Adj a v} → Fin L.length)
    (mlen : V → ℕ) (ch : ∀ b, Fin (mlen b + 1) → {v : V // G.Adj a v})
    (hch0 : ∀ b ∈ B, (ch b 0).val = b)
    (hch_disj : ∀ {b₁ b₂ : V}, b₁ ∈ B → b₂ ∈ B →
      ∀ (i : Fin (mlen b₁ + 1)) (j : Fin (mlen b₂ + 1)),
        ch b₁ i = ch b₂ j → b₁ = b₂ ∧ i.val = j.val)
    (hinit_ends : ∀ x ∈ B_good, ∀ i : Fin (mlen x + 1),
      (ch x i).val = (L[(idx (ch x i)).val]).fst ∨ (ch x i).val = (L[(idx (ch x i)).val]).snd)
    (hinit_steps : ∀ x ∈ B_good, ∀ i : Fin (mlen x),
      IsFirstStepFrom (L[(idx (ch x i.castSucc)).val]) a (ch x i.castSucc).val (ch x i.succ).val)
    (ha_not_sink : ∀ x ∈ B_good, a ∉ (L[(idx (ch x (Fin.last (mlen x)))).val]).walk.support)
    (hA_inj : Set.InjOn (fun x => idx (ch x (Fin.last (mlen x)))) A) :
    ∃ L₁ : List (PathPiece G),
      L₁.length = L.length ∧
      PairwiseEdgeDisj L₁ ∧
      edgeUnion L₁ = edgeUnion L ∪ {e | ∃ w ∈ A, e = s(a, w)} ∧
      endCount L₁ a = endCount L a + A.card ∧
      (∀ w ∈ A, endCount L₁ w + 1 = endCount L w) ∧
      (∀ v : V, v ≠ a → v ∉ A → endCount L₁ v = endCount L v) := by
  let sink : V → {v : V // G.Adj a v} := fun b => ch b (Fin.last (mlen b))
  let sidx_fin : V → Fin L.length := fun b => idx (sink b)
  have hexec_sub : ∀ (T : List V), T.Nodup → (∀ x ∈ T, x ∈ A) →
      ∃ L₁ : List (PathPiece G),
        ∃ hlen : L₁.length = L.length,
        PairwiseEdgeDisj L₁ ∧
        edgeUnion L₁ = edgeUnion L ∪ {e | ∃ x ∈ T, e = s(a, x)} ∧
        endCount L₁ a = endCount L a + T.length ∧
        (∀ x ∈ T, endCount L₁ x + 1 = endCount L x) ∧
        (∀ v : V, v ≠ a → v ∉ T → endCount L₁ v = endCount L v) ∧
        (∀ x ∈ A, x ∉ T →
          (∀ i : Fin (mlen x + 1), (ch x i).val = (L₁[(idx (ch x i)).val]'(hlen.symm ▸ (idx (ch x i)).isLt)).fst ∨
                                   (ch x i).val = (L₁[(idx (ch x i)).val]'(hlen.symm ▸ (idx (ch x i)).isLt)).snd) ∧
          (∀ i : Fin (mlen x), IsFirstStepFrom (L₁[(idx (ch x i.castSucc)).val]'(hlen.symm ▸ (idx (ch x i.castSucc)).isLt))
                                 a (ch x i.castSucc).val (ch x i.succ).val) ∧
          a ∉ (L₁[(sidx_fin x).val]'(hlen.symm ▸ (sidx_fin x).isLt)).walk.support) := by
    intro T
    induction T with
    | nil =>
      intro _ _
      refine ⟨L, rfl, hL, by ext e; simp, by simp, by simp, fun _ _ _ => rfl, ?_⟩
      intro x hxA _
      have hxBg : x ∈ B_good := hA_sub hxA
      exact ⟨hinit_ends x hxBg, hinit_steps x hxBg, ha_not_sink x hxBg⟩
    | cons a₀ T ih =>
      intro hnd hTA
      rw [List.nodup_cons] at hnd
      have ha₀A : a₀ ∈ A := hTA a₀ List.mem_cons_self
      have ha₀Bg : a₀ ∈ B_good := hA_sub ha₀A
      have ha₀B : a₀ ∈ B := hBg_sub ha₀Bg
      obtain ⟨L₀, hlen₀, hL₀_disj, hL₀_union, hL₀_eca, hL₀_ecT, hL₀_ecO, hL₀_rem⟩ :=
        ih hnd.2 (fun x hx => hTA x (List.mem_cons_of_mem _ hx))
      obtain ⟨ha₀_ends, ha₀_steps, ha₀_sink_not⟩ := hL₀_rem a₀ ha₀A hnd.1
      have hch0_eq : (ch a₀ 0).val = a₀ := hch0 a₀ ha₀B
      have ha₀_not_L₀ : s(a, (ch a₀ 0).val) ∉ edgeUnion L₀ := by
        rw [hch0_eq, hL₀_union]
        rintro (hm | ⟨x, hxT, heq⟩)
        · exact hnot a₀ ha₀B hm
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨_, h⟩ | ⟨h, _⟩
          · subst h; exact hnd.1 hxT
          · exact (hadj x (hBg_sub (hA_sub (hTA x (List.mem_cons_of_mem _ hxT))))).ne h
      let w₀ : Fin (mlen a₀ + 1) → V := fun i => (ch a₀ i).val
      let idx₀ : Fin (mlen a₀ + 1) → Fin L₀.length :=
        fun i => ⟨(idx (ch a₀ i)).val, hlen₀.symm ▸ (idx (ch a₀ i)).isLt⟩
      have hw₀_inj : Function.Injective w₀ := fun i j hij =>
        Fin.ext (hch_disj ha₀B ha₀B i j (Subtype.ext hij)).2
      have hadj0 : G.Adj a (w₀ 0) := by dsimp only [w₀]; rw [hch0_eq]; exact hadj a₀ ha₀B
      obtain ⟨L₁, hlen₁, hL₁_disj, hL₁_union, hL₁_eca, hL₁_eca0, hL₁_ecO, hL₁_unch, hL₁_pres⟩ :=
        absorb_chain_tracking_ec (mlen a₀) L₀ hL₀_disj a w₀ idx₀
          hw₀_inj (fun i => (ch a₀ i).property.ne.symm) hadj0
          ha₀_not_L₀ ha₀_ends ha₀_steps ha₀_sink_not
      have hw0_eq : w₀ 0 = a₀ := hch0_eq
      rw [hw0_eq] at hL₁_union hL₁_eca0 hL₁_ecO
      refine ⟨L₁, hlen₁.trans hlen₀, hL₁_disj, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hL₁_union, hL₀_union]
        ext e; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons]
        constructor
        · rintro (rfl | heL | ⟨x, hxT, rfl⟩)
          · exact Or.inr ⟨a₀, Or.inl rfl, rfl⟩
          · exact Or.inl heL
          · exact Or.inr ⟨x, Or.inr hxT, rfl⟩
        · rintro (heL | ⟨x, rfl | hxT, rfl⟩)
          · exact Or.inr (Or.inl heL)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨x, hxT, rfl⟩)
      · rw [hL₁_eca, hL₀_eca, List.length_cons]; omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxT
        · rw [hL₁_eca0, hL₀_ecO x (hadj x ha₀B).ne.symm hnd.1]
        · have hx_ne : x ≠ a₀ := fun h => hnd.1 (h ▸ hxT)
          have hx_nea : x ≠ a := (hadj x (hBg_sub (hA_sub (hTA x (List.mem_cons_of_mem _ hxT))))).ne.symm
          rw [hL₁_ecO x hx_nea hx_ne, hL₀_ecT x hxT]
      · intro v hva hvnot
        rw [List.mem_cons, not_or] at hvnot
        rw [hL₁_ecO v hva hvnot.1, hL₀_ecO v hva hvnot.2]
      · intro x hxA hx_not_cons
        rw [List.mem_cons, not_or] at hx_not_cons
        have hx_ne_a₀ : x ≠ a₀ := hx_not_cons.1
        have hxBg : x ∈ B_good := hA_sub hxA
        have hxB : x ∈ B := hBg_sub hxBg
        obtain ⟨hx_ends, hx_steps, hx_sink_not⟩ := hL₀_rem x hxA hx_not_cons.2
        have hdisj_ch : ∀ (i : Fin (mlen x + 1)) (k' : Fin (mlen a₀ + 1)), (ch x i).val ≠ w₀ k' :=
          fun i k' heq => hx_ne_a₀ (hch_disj hxB ha₀B i k' (Subtype.ext heq)).1
        have hsidx_not_in_idx₀ : ∀ k' : Fin (mlen a₀ + 1),
            idx₀ k' ≠ ⟨(sidx_fin x).val, hlen₀.symm ▸ (sidx_fin x).isLt⟩ := by
          intro k' heq
          have heq' : idx (ch a₀ k') = sidx_fin x := Fin.ext (by simpa [idx₀] using congrArg Fin.val heq)
          by_cases hlast : k' = Fin.last (mlen a₀)
          · subst hlast
            exact hx_ne_a₀ (hA_inj hxA ha₀A heq'.symm)
          · have hk_lt : k'.val < mlen a₀ :=
              Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k'.isLt) (fun h => hlast (Fin.ext h))
            let k'' : Fin (mlen a₀) := ⟨k'.val, hk_lt⟩
            have hk_eq : k' = k''.castSucc := Fin.ext rfl
            rw [hk_eq] at heq'
            have hfs := hinit_steps a₀ ha₀Bg k''
            have ha_in : a ∈ (L[(idx (ch a₀ k''.castSucc)).val]).walk.support :=
              Walk.fst_mem_support_of_mem_edges _
                ((Walk.mem_edges_toSubgraph _).mp (isFirstStepFrom_edge_mem hfs))
            have hget : L[(idx (ch a₀ k''.castSucc)).val] = L[(sidx_fin x).val] := by
              have hval : (idx (ch a₀ k''.castSucc)).val = (sidx_fin x).val := congrArg Fin.val heq'
              simp only [hval]
            rw [hget] at ha_in
            exact ha_not_sink x hxBg ha_in
        have hsidx_unch : L₁[(sidx_fin x).val]'((hlen₁.trans hlen₀).symm ▸ (sidx_fin x).isLt) =
            L₀[(sidx_fin x).val]'(hlen₀.symm ▸ (sidx_fin x).isLt) :=
          hL₁_unch ⟨(sidx_fin x).val, hlen₀.symm ▸ (sidx_fin x).isLt⟩ hsidx_not_in_idx₀
        have hstep_ne_sink₀ : ∀ (i : Fin (mlen x)),
            (⟨(idx (ch x i.castSucc)).val, hlen₀.symm ▸ (idx (ch x i.castSucc)).isLt⟩ : Fin L₀.length) ≠
              idx₀ (Fin.last (mlen a₀)) := by
          intro i heq
          have heq' : idx (ch x i.castSucc) = sidx_fin a₀ :=
            Fin.ext (by simpa [idx₀, sidx_fin, sink] using congrArg Fin.val heq)
          have hfs0 := hinit_steps x hxBg i
          have ha_in : a ∈ (L[(idx (ch x i.castSucc)).val]).walk.support :=
            Walk.fst_mem_support_of_mem_edges _
              ((Walk.mem_edges_toSubgraph _).mp (isFirstStepFrom_edge_mem hfs0))
          have hget : L[(idx (ch x i.castSucc)).val] = L[(sidx_fin a₀).val] := by
            have hval : (idx (ch x i.castSucc)).val = (sidx_fin a₀).val := congrArg Fin.val heq'
            simp only [hval]
          rw [hget] at ha_in
          exact ha_not_sink a₀ ha₀Bg ha_in
        refine ⟨?_, ?_, ?_⟩
        · intro i
          by_cases hlast : i = Fin.last (mlen x)
          · subst hlast
            have h1 := hx_ends (Fin.last (mlen x))
            change (sink x).val = (L₀[(sidx_fin x).val]'(hlen₀.symm ▸ (sidx_fin x).isLt)).fst ∨
                   (sink x).val = (L₀[(sidx_fin x).val]'(hlen₀.symm ▸ (sidx_fin x).isLt)).snd at h1
            change (sink x).val = (L₁[(sidx_fin x).val]'((hlen₁.trans hlen₀).symm ▸ (sidx_fin x).isLt)).fst ∨
                   (sink x).val = (L₁[(sidx_fin x).val]'((hlen₁.trans hlen₀).symm ▸ (sidx_fin x).isLt)).snd
            rw [hsidx_unch]; exact h1
          · have hi_lt : i.val < mlen x :=
              Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h => hlast (Fin.ext h))
            let i' : Fin (mlen x) := ⟨i.val, hi_lt⟩
            have hi_eq : i = i'.castSucc := Fin.ext rfl
            rw [hi_eq]
            exact (hL₁_pres ⟨(idx (ch x i'.castSucc)).val, hlen₀.symm ▸ (idx (ch x i'.castSucc)).isLt⟩
              (ch x i'.castSucc).val (ch x i'.succ).val (hstep_ne_sink₀ i') (hdisj_ch i'.castSucc)
              (hx_ends i'.castSucc) (hx_steps i')).1
        · intro i
          exact (hL₁_pres ⟨(idx (ch x i.castSucc)).val, hlen₀.symm ▸ (idx (ch x i.castSucc)).isLt⟩
            (ch x i.castSucc).val (ch x i.succ).val (hstep_ne_sink₀ i) (hdisj_ch i.castSucc)
            (hx_ends i.castSucc) (hx_steps i)).2
        · rw [hsidx_unch]; exact hx_sink_not
  obtain ⟨L₁, hlen₁, hL₁_disj, hL₁_union, hL₁_eca, hL₁_ecA, hL₁_ecO, _⟩ :=
    hexec_sub A.toList (Finset.nodup_toList A) (fun x hx => (Finset.mem_toList).mp hx)
  refine ⟨L₁, hlen₁, hL₁_disj, ?_, ?_, ?_, ?_⟩
  · rw [hL₁_union]; ext e; simp [Finset.mem_toList]
  · rw [hL₁_eca, Finset.length_toList]
  · intro x hx; exact hL₁_ecA x (Finset.mem_toList.mpr hx)
  · intro v hva hvA; exact hL₁_ecO v hva (by simpa [Finset.mem_toList] using hvA)

private theorem phase1_extract_sidx {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (a : V) (B : Finset V) (hadj : ∀ b ∈ B, G.Adj a b)
    (hnot : ∀ b ∈ B, s(a, b) ∉ edgeUnion L)
    (p_opt : Option V) (hp_notB : ∀ p, p_opt = some p → p ∉ B)
    (hend_pos : ∀ v : V, G.Adj a v → (∀ p, p_opt = some p → v ≠ p) → 1 ≤ endCount L v) :
    ∃ (B_good : Finset V) (sidx : V → ℕ),
      B_good ⊆ B ∧
      (p_opt = none → B_good = B) ∧
      (∀ p, p_opt = some p → (B \ B_good).card ≤ 1) ∧
      (∀ i : ℕ, (B_good.filter (fun b => sidx b = i)).card ≤ 2) ∧
      (∀ A : Finset V, A ⊆ B_good → Set.InjOn sidx A →
        ∃ L₁ : List (PathPiece G),
          L₁.length = L.length ∧
          PairwiseEdgeDisj L₁ ∧
          edgeUnion L₁ = edgeUnion L ∪ {e | ∃ w ∈ A, e = s(a, w)} ∧
          endCount L₁ a = endCount L a + A.card ∧
          (∀ w ∈ A, endCount L₁ w + 1 = endCount L w) ∧
          (∀ v : V, v ≠ a → v ∉ A → endCount L₁ v = endCount L v)) := by
  classical
  by_cases hBne : B.Nonempty
  swap
  · have hB0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBne
    subst hB0
    refine ⟨∅, fun _ => 0, Finset.Subset.refl _, fun _ => rfl, fun _ _ => by simp,
      fun _ => by simp, ?_⟩
    intro A hA _
    have hA0 : A = ∅ := Finset.subset_empty.mp hA
    subst hA0
    exact ⟨L, rfl, hL, by ext e; simp, by simp, by simp, fun _ _ _ => rfl⟩
  rcases hBne with ⟨b₀, hb₀B⟩
  let U := {v : V // G.Adj a v}
  let u₀ : U := ⟨b₀, hadj b₀ hb₀B⟩
  let isGood : U → Prop := fun u => ∀ p, p_opt = some p → u.val ≠ p
  have hpos_good : ∀ u : U, isGood u → 1 ≤ endCount L u.val := fun u hg => hend_pos u.val u.property hg
  have hex_idx : ∀ u : U, isGood u → ∃ i : Fin L.length, u.val = (L[i.val]).fst ∨ u.val = (L[i.val]).snd := by
    intro u hg
    have hpos : 0 < L.countP (fun P => decide (u.val = P.fst ∨ u.val = P.snd)) := by
      have := hpos_good u hg; unfold endCount at this; omega
    obtain ⟨P, hP_mem, hP_end⟩ := List.countP_pos_iff.mp hpos
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hP_mem
    exact ⟨⟨i, hi⟩, of_decide_eq_true hP_end⟩
  have hL_pos : 0 < L.length := by
    obtain ⟨i, _⟩ := hex_idx u₀ (fun p hp heq => hp_notB p hp (heq ▸ hb₀B))
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let i₀ : Fin L.length := ⟨0, hL_pos⟩
  have hex_idx_all : ∀ u : U, ∃ i : Fin L.length,
      (¬isGood u) ∨ (u.val = (L[i.val]).fst ∨ u.val = (L[i.val]).snd) := fun u =>
    if hg : isGood u then
      let ⟨i, hi⟩ := hex_idx u hg
      ⟨i, Or.inr hi⟩
    else ⟨i₀, Or.inl hg⟩
  choose idx hidx_or using hex_idx_all
  have hidx_good : ∀ u : U, isGood u → u.val = (L[(idx u).val]).fst ∨ u.val = (L[(idx u).val]).snd :=
    fun u hg => (hidx_or u).resolve_left (not_not.mpr hg)
  have hex_step : ∀ u : U,
      ∃ o : Option U,
        (o = none ∧ (¬isGood u ∨ a ∉ (L[(idx u).val]).walk.support)) ∨
        (∃ w : U, o = some w ∧ isGood u ∧ IsFirstStepFrom (L[(idx u).val]) a u.val w.val) := by
    intro u
    by_cases hg : isGood u
    · by_cases ha_in : a ∈ (L[(idx u).val]).walk.support
      · obtain ⟨w, hfs⟩ := exists_isFirstStepFrom (L[(idx u).val]) (hidx_good u hg) ha_in u.property.ne
        have haw : G.Adj a w := Walk.adj_of_mem_edges (L[(idx u).val]).walk
          ((Walk.mem_edges_toSubgraph _).mp (isFirstStepFrom_edge_mem hfs))
        exact ⟨some ⟨w, haw⟩, Or.inr ⟨⟨w, haw⟩, rfl, hg, hfs⟩⟩
      · exact ⟨none, Or.inl ⟨rfl, Or.inr ha_in⟩⟩
    · exact ⟨none, Or.inl ⟨rfl, Or.inl hg⟩⟩
  choose step hstep using hex_step
  have hstep_inj : ∀ u₁ u₂ w : U, step u₁ = some w → step u₂ = some w → u₁ = u₂ := by
    intro u₁ u₂ w h1 h2
    rcases hstep u₁ with ⟨hnone, _⟩ | ⟨w₁, hsome₁, _, hfs₁⟩
    · rw [hnone] at h1; cases h1
    rcases hstep u₂ with ⟨hnone, _⟩ | ⟨w₂, hsome₂, _, hfs₂⟩
    · rw [hnone] at h2; cases h2
    have hw1 : w₁ = w := Option.some.inj (hsome₁.symm.trans h1)
    have hw2 : w₂ = w := Option.some.inj (hsome₂.symm.trans h2)
    rw [hw1] at hfs₁; rw [hw2] at hfs₂
    have he₁ := isFirstStepFrom_edge_mem hfs₁
    have he₂ := isFirstStepFrom_edge_mem hfs₂
    by_cases hidx_eq : idx u₁ = idx u₂
    · have hget : L[(idx u₁).val] = L[(idx u₂).val] := by
        have hval : (idx u₁).val = (idx u₂).val := congrArg Fin.val hidx_eq
        simp only [hval]
      rw [hget] at hfs₁
      exact Subtype.ext (isFirstStepFrom_same_path_eq hfs₁ hfs₂)
    · exfalso
      have hd : Disjoint (L[(idx u₁).val]).walk.toSubgraph.edgeSet
          (L[(idx u₂).val]).walk.toSubgraph.edgeSet := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hidx_eq) with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hL (idx u₁).val (idx u₂).val (idx u₁).isLt (idx u₂).isLt hlt
        · exact (List.pairwise_iff_getElem.mp hL (idx u₂).val (idx u₁).val (idx u₂).isLt (idx u₁).isLt hgt).symm
      exact Set.disjoint_left.mp hd he₁ he₂
  have hB_not_range : ∀ b (hb : b ∈ B) (u : U), step u ≠ some ⟨b, hadj b hb⟩ := by
    intro b hb u h
    rcases hstep u with ⟨hnone, _⟩ | ⟨w, hsome, _, hfs⟩
    · rw [hnone] at h; cases h
    have hw : w = ⟨b, hadj b hb⟩ := Option.some.inj (hsome.symm.trans h)
    subst hw
    exact hnot b hb (Set.mem_iUnion₂.mpr ⟨L[(idx u).val], List.getElem_mem _, isFirstStepFrom_edge_mem hfs⟩)
  let iter : U → ℕ → Option U := fun u n => Nat.rec (some u) (fun _ acc => acc.bind step) n
  have hiter_disj_or_eq : ∀ {b₁ b₂ : V} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (i j : ℕ) (u : U),
      iter ⟨b₁, hadj b₁ hb₁⟩ i = some u → iter ⟨b₂, hadj b₂ hb₂⟩ j = some u →
      b₁ = b₂ ∧ i = j := by
    intro b₁ b₂ hb₁ hb₂ i
    induction i with
    | zero =>
      intro j u hi hj
      have hu : u = ⟨b₁, hadj b₁ hb₁⟩ := (Option.some.inj hi).symm
      subst hu
      cases j with
      | zero => exact ⟨congrArg Subtype.val (Option.some.inj hj).symm, rfl⟩
      | succ j' =>
        exfalso
        change (iter _ j').bind step = some _ at hj
        cases hprev : iter ⟨b₂, hadj b₂ hb₂⟩ j' with
        | none => rw [hprev] at hj; simp at hj
        | some v => rw [hprev] at hj; exact hB_not_range b₁ hb₁ v hj
    | succ i' ih =>
      intro j u hi hj
      cases j with
      | zero =>
        exfalso
        have hu : u = ⟨b₂, hadj b₂ hb₂⟩ := (Option.some.inj hj).symm
        subst hu
        change (iter _ i').bind step = some _ at hi
        cases hprev : iter ⟨b₁, hadj b₁ hb₁⟩ i' with
        | none => rw [hprev] at hi; simp at hi
        | some v => rw [hprev] at hi; exact hB_not_range b₂ hb₂ v hi
      | succ j' =>
        change (iter _ i').bind step = some u at hi
        change (iter _ j').bind step = some u at hj
        cases h1 : iter ⟨b₁, hadj b₁ hb₁⟩ i' with
        | none => rw [h1] at hi; simp at hi
        | some v₁ =>
          cases h2 : iter ⟨b₂, hadj b₂ hb₂⟩ j' with
          | none => rw [h2] at hj; simp at hj
          | some v₂ =>
            rw [h1] at hi; rw [h2] at hj
            have hv : v₁ = v₂ := hstep_inj v₁ v₂ u hi hj
            subst hv
            obtain ⟨hb, hij⟩ := ih j' v₁ h1 h2
            exact ⟨hb, congrArg Nat.succ hij⟩
  have hex_chain : ∀ b : V, ∃ (m : ℕ) (w : Fin (m + 1) → U),
      ∀ hbB : b ∈ B,
        (∀ i : Fin (m + 1), iter ⟨b, hadj b hbB⟩ i.val = some (w i)) ∧
        step (w (Fin.last m)) = none := by
    intro b
    by_cases hbB : b ∈ B
    · let y₀ : U := ⟨b, hadj b hbB⟩
      have hex_none : ∃ n : ℕ, iter y₀ n = none := by
        refine Classical.byContradiction fun hall => ?_
        push Not at hall
        let N := Fintype.card U
        have hsome : ∀ i : Fin (N + 1), ∃ u, iter y₀ i.val = some u :=
          fun i => Option.ne_none_iff_exists'.mp (hall i.val)
        choose val hval using hsome
        obtain ⟨x, c, hxc, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt val (by simp [N])
        exact hxc (Fin.ext (hiter_disj_or_eq hbB hbB x.val c.val (val x) (hval x) (heq ▸ hval c)).2)
      let kmin := @Nat.find (fun n => iter y₀ n = none) (Classical.decPred _) hex_none
      have hkmin_spec : iter y₀ kmin = none :=
        @Nat.find_spec (fun n => iter y₀ n = none) (Classical.decPred _) hex_none
      have hkmin_pos : 0 < kmin := by
        by_contra h0; have : kmin = 0 := by omega
        rw [this] at hkmin_spec; cases hkmin_spec
      let m := kmin - 1
      have hsome_le : ∀ i : Fin (m + 1), ∃ u : U, iter y₀ i.val = some u := fun i =>
        Option.ne_none_iff_exists'.mp
          (@Nat.find_min (fun n => iter y₀ n = none) (Classical.decPred _) hex_none i.val (by omega))
      choose w hw using hsome_le
      refine ⟨m, w, fun _ => ⟨hw, ?_⟩⟩
      have hlast : iter y₀ (m + 1) = none := by
        have hm1 : m + 1 = kmin := by omega
        rw [hm1]; exact hkmin_spec
      change (iter y₀ m).bind step = none at hlast
      have hwlast := hw (Fin.last m)
      simp only [Fin.val_last] at hwlast
      rw [hwlast, Option.bind_some] at hlast
      exact hlast
    · exact ⟨0, fun _ => u₀, fun h => absurd h hbB⟩
  choose mlen ch hch using hex_chain
  let sink : V → U := fun b => ch b (Fin.last (mlen b))
  let sidx_fin : V → Fin L.length := fun b => idx (sink b)
  let sidx : V → ℕ := fun b => (sidx_fin b).val
  have hsink_inj : Set.InjOn sink B := by
    intro b₁ hb₁ b₂ hb₂ heq
    have h1 := (hch b₁ hb₁).1 (Fin.last (mlen b₁))
    have h2 := (hch b₂ hb₂).1 (Fin.last (mlen b₂))
    dsimp only [sink] at heq
    rw [← heq] at h2
    exact (hiter_disj_or_eq hb₁ hb₂ _ _ (sink b₁) h1 h2).1
  let B_good : Finset V := B.filter (fun b => isGood (sink b))
  have hBg_sub : B_good ⊆ B := Finset.filter_subset _ _
  have hBg_none : p_opt = none → B_good = B := by
    intro hp0
    ext b; simp only [B_good, Finset.mem_filter, and_iff_left_iff_imp]
    intro _ p hp; rw [hp0] at hp; cases hp
  have hBg_some : ∀ p, p_opt = some p → (B \ B_good).card ≤ 1 := by
    intro p hp
    refine Finset.card_le_one.mpr ?_
    intro b₁ hb₁ b₂ hb₂
    simp only [Finset.mem_sdiff, B_good, Finset.mem_filter, not_and] at hb₁ hb₂
    have h1 : (sink b₁).val = p := by
      have := hb₁.2 hb₁.1; dsimp only [isGood] at this; push Not at this
      rcases this with ⟨p', hp', heq⟩
      rwa [← Option.some.inj (hp.symm.trans hp')] at heq
    have h2 : (sink b₂).val = p := by
      have := hb₂.2 hb₂.1; dsimp only [isGood] at this; push Not at this
      rcases this with ⟨p', hp', heq⟩
      rwa [← Option.some.inj (hp.symm.trans hp')] at heq
    exact hsink_inj hb₁.1 hb₂.1 (Subtype.ext (h1.trans h2.symm))
  have hch_good : ∀ b ∈ B_good, ∀ i : Fin (mlen b + 1), isGood (ch b i) := by
    intro b hbBg i
    have hbB : b ∈ B := hBg_sub hbBg
    by_cases hlast : i = Fin.last (mlen b)
    · subst hlast; exact (Finset.mem_filter.mp hbBg).2
    · have hilt : i.val < mlen b := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h => hlast (Fin.ext h))
      have h1 := (hch b hbB).1 i
      have h2 := (hch b hbB).1 ⟨i.val + 1, by omega⟩
      change (iter _ i.val).bind step = some _ at h2
      rw [h1, Option.bind_some] at h2
      rcases hstep (ch b i) with ⟨hnone, _⟩ | ⟨_, _, hg, _⟩
      · rw [hnone] at h2; cases h2
      · exact hg
  have ha_not_sink : ∀ b ∈ B_good, a ∉ (L[(sidx_fin b).val]).walk.support := by
    intro b hbBg
    have hbB : b ∈ B := hBg_sub hbBg
    have hnone := (hch b hbB).2
    have hg : isGood (sink b) := (Finset.mem_filter.mp hbBg).2
    rcases hstep (sink b) with ⟨_, hng | hnot_a⟩ | ⟨_, hsome, _, _⟩
    · exact absurd hg hng
    · exact hnot_a
    · rw [hsome] at hnone; cases hnone
  have hfib : ∀ i : ℕ, (B_good.filter (fun b => sidx b = i)).card ≤ 2 := by
    intro i
    by_cases hi : i < L.length
    · have hsub : (B_good.filter (fun b => sidx b = i)).image (fun b => (sink b).val) ⊆
          {(L[i]).fst, (L[i]).snd} := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
        rcases Finset.mem_filter.mp hb with ⟨hbBg, hbi⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have hend := hidx_good (sink b) (Finset.mem_filter.mp hbBg).2
        have hget : L[(sidx_fin b).val] = L[i] := by
          have hval : (sidx_fin b).val = i := hbi
          simp only [hval]
        change (sink b).val = (L[(sidx_fin b).val]).fst ∨ (sink b).val = (L[(sidx_fin b).val]).snd at hend
        rwa [hget] at hend
      have hval_inj : Set.InjOn (fun b => (sink b).val) (B_good.filter (fun b => sidx b = i)) := by
        intro b₁ hb₁ b₂ hb₂ heq
        exact hsink_inj (hBg_sub (Finset.mem_filter.mp hb₁).1)
          (hBg_sub (Finset.mem_filter.mp hb₂).1) (Subtype.ext heq)
      calc (B_good.filter (fun b => sidx b = i)).card
          = ((B_good.filter (fun b => sidx b = i)).image (fun b => (sink b).val)).card :=
            (Finset.card_image_of_injOn hval_inj).symm
        _ ≤ ({(L[i]).fst, (L[i]).snd} : Finset V).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    · have hemp : B_good.filter (fun b => sidx b = i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro b _ hbi
        exact hi (hbi ▸ (sidx_fin b).isLt)
      rw [hemp]; simp
  refine ⟨B_good, sidx, hBg_sub, hBg_none, hBg_some, hfib, ?_⟩
  intro A hA_sub hA_inj_nat
  have hA_inj : Set.InjOn (fun x => idx (ch x (Fin.last (mlen x)))) A :=
    fun x hx y hy hxy => hA_inj_nat hx hy (congrArg Fin.val hxy)
  refine phase1_exec_chains L hL a B B_good A hBg_sub hA_sub hadj hnot idx mlen ch
    (fun b hbB => congrArg Subtype.val (Option.some.inj ((hch b hbB).1 0)).symm)
    (fun hb₁ hb₂ i j hij => hiter_disj_or_eq hb₁ hb₂ i.val j.val (ch _ i)
      ((hch _ hb₁).1 i) (hij ▸ (hch _ hb₂).1 j))
    (fun x hxBg i => hidx_good (ch x i) (hch_good x hxBg i))
    (fun x hxBg i => by
      have hxB : x ∈ B := hBg_sub hxBg
      have hi1 := (hch x hxB).1 i.castSucc
      have hi2 := (hch x hxB).1 i.succ
      simp only [Fin.val_castSucc] at hi1
      change (iter _ i.val).bind step = some (ch x i.succ) at hi2
      rw [hi1, Option.bind_some] at hi2
      rcases hstep (ch x i.castSucc) with ⟨hnone, _⟩ | ⟨w, hsome, _, hfs⟩
      · rw [hnone] at hi2; cases hi2
      · rw [hsome] at hi2
        have hw : w = ch x i.succ := Option.some.inj hi2
        exact hw ▸ hfs)
    ha_not_sink hA_inj

private lemma phase2_absorb_deferred_gen {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (D : Finset V) (c₀ : ℕ)
    (hD_adj : ∀ w ∈ D, G.Adj a w)
    (hD_ev : ∀ w ∈ D, Even (G.degree w))
    (hD_nb_odd : ∀ w ∈ D, ∀ u : V, u ≠ a → G.Adj w u → Odd (G.degree u))
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (hD_not : ∀ w ∈ D, s(a, w) ∉ edgeUnion L)
    (hL_a : endCount L a = D.card + c₀)
    (hL_D : ∀ w ∈ D, endCount L w = 1)
    (hL_odd : ∀ u : V, u ≠ a → Odd (G.degree u) → endCount L u = 1) :
    ∃ L' : List (PathPiece G),
      L'.length = L.length ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = edgeUnion L ∪ {e | ∃ w ∈ D, e = s(a, w)} ∧
      endCount L' a = c₀ ∧
      (∀ w ∈ D, endCount L' w = 2) ∧
      (∀ v : V, v ≠ a → v ∉ D → endCount L' v = endCount L v) := by
  induction D using Finset.induction_on generalizing L with
  | empty =>
    refine ⟨L, rfl, hL, by ext e; simp, by simpa using hL_a, by simp, fun _ _ _ => rfl⟩
  | insert w₀ s hw₀s ih =>
    have hw₀_adj : G.Adj a w₀ := hD_adj w₀ (Finset.mem_insert_self w₀ s)
    have hw₀_ev : Even (G.degree w₀) := hD_ev w₀ (Finset.mem_insert_self w₀ s)
    have hw₀_not : s(w₀, a) ∉ edgeUnion L := by
      rw [Sym2.eq_swap]; exact hD_not w₀ (Finset.mem_insert_self w₀ s)
    have ha_pos : 1 ≤ endCount L a := by
      have hcard_ins : (insert w₀ s).card = s.card + 1 := Finset.card_insert_of_notMem hw₀s
      omega
    have hnb_pos : ∀ u : V, s(w₀, u) ∈ edgeUnion L → 1 ≤ endCount L u := by
      intro u hu
      have hw₀u : G.Adj w₀ u := adj_of_edgeUnion hu
      by_cases hua : u = a
      · rwa [hua]
      · have hu_odd : Odd (G.degree u) := hD_nb_odd w₀ (Finset.mem_insert_self w₀ s) u hua hw₀u
        rw [hL_odd u hua hu_odd]
    obtain ⟨L₁, hL₁_len, hL₁_disj, hL₁_union, hL₁_w0, hL₁_a, hL₁_other⟩ :=
      local_absorb_uncovered_edge L hL w₀ a hw₀_adj.symm hw₀_not ha_pos hnb_pos
    have hcard_ins : (insert w₀ s).card = s.card + 1 := Finset.card_insert_of_notMem hw₀s
    have hL₁_a_eq : endCount L₁ a = s.card + c₀ := by omega
    have hL₁_w0_eq : endCount L₁ w₀ = 2 := by
      have := hL_D w₀ (Finset.mem_insert_self w₀ s); omega
    have hs_not : ∀ w ∈ s, s(a, w) ∉ edgeUnion L₁ := by
      intro w hws
      rw [hL₁_union]
      rintro (heq | hm)
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨haw0, _⟩ | ⟨_, hww0⟩
        · exact hw₀_adj.ne haw0
        · exact hw₀s (hww0 ▸ hws)
      · exact hD_not w (Finset.mem_insert_of_mem hws) hm
    have hs_ec : ∀ w ∈ s, endCount L₁ w = 1 := by
      intro w hws
      have hww0 : w ≠ w₀ := fun h => hw₀s (h ▸ hws)
      have hwa : w ≠ a := (hD_adj w (Finset.mem_insert_of_mem hws)).ne.symm
      rw [hL₁_other w hww0 hwa]
      exact hL_D w (Finset.mem_insert_of_mem hws)
    have hL₁_odd : ∀ u : V, u ≠ a → Odd (G.degree u) → endCount L₁ u = 1 := by
      intro u hua hu_odd
      have huw0 : u ≠ w₀ := fun h => (Nat.not_even_iff_odd.mpr hu_odd) (h ▸ hw₀_ev)
      rw [hL₁_other u huw0 hua]
      exact hL_odd u hua hu_odd
    obtain ⟨L', hL'_len, hL'_disj, hL'_union, hL'_a, hL'_s, hL'_other⟩ :=
      ih (fun w hw => hD_adj w (Finset.mem_insert_of_mem hw))
         (fun w hw => hD_ev w (Finset.mem_insert_of_mem hw))
         (fun w hw => hD_nb_odd w (Finset.mem_insert_of_mem hw))
         L₁ hL₁_disj hs_not hL₁_a_eq hs_ec hL₁_odd
    refine ⟨L', hL'_len.trans hL₁_len, hL'_disj, ?_, hL'_a, ?_, ?_⟩
    · rw [hL'_union, hL₁_union, Sym2.eq_swap]
      ext e
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, Finset.mem_insert]
      constructor
      · rintro ((rfl | heL) | ⟨w, hws, rfl⟩)
        · exact Or.inr ⟨w₀, Or.inl rfl, rfl⟩
        · exact Or.inl heL
        · exact Or.inr ⟨w, Or.inr hws, rfl⟩
      · rintro (heL | ⟨w, rfl | hws, rfl⟩)
        · exact Or.inl (Or.inr heL)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨w, hws, rfl⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hws
      · rw [hL'_other w hw₀_adj.ne.symm hw₀s, hL₁_w0_eq]
      · exact hL'_s w hws
    · intro v hva hvnot
      have hvw0 : v ≠ w₀ := fun h => hvnot (h ▸ Finset.mem_insert_self w₀ s)
      have hvs : v ∉ s := fun h => hvnot (Finset.mem_insert_of_mem h)
      rw [hL'_other v hva hvs, hL₁_other v hvw0 hva]

private theorem hasCleanPair_of_evenIndepSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hind : IsEvenIndepSet G) : HasCleanPair G := by
  classical
  suffices ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → IsEvenIndepSet G → HasCleanPair G from
    this G.edgeFinset.card G rfl hind
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm hind
    by_cases hcase0 : ∀ v : V, Even (G.degree v) → G.degree v = 0
    · obtain ⟨L, hclean, _⟩ := pyber_clean_case0 G hcase0
      have hemp : evenSupport G L = ∅ := by
        ext v; simp only [mem_evenSupport, Finset.notMem_empty, iff_false, not_and]
        intro hv_ev h2
        have h0 := hcase0 v hv_ev

        have hpos_ec : 0 < L.countP (fun P => decide (v = P.fst ∨ v = P.snd)) := by
          unfold endCount at h2; omega
        obtain ⟨P, _, hP_end_d⟩ := List.countP_pos_iff.mp hpos_ec
        have hP_end : v = P.fst ∨ v = P.snd := of_decide_eq_true hP_end_d
        have hne : P.fst ≠ P.snd := P.ne_ends
        have hadj : ∃ w, G.Adj v w := by
          rcases hP_end with rfl | rfl
          · exact ⟨P.walk.snd, P.walk.adj_snd (fun h => hne (Walk.Nil.eq h))⟩
          · exact ⟨P.walk.reverse.snd, P.walk.reverse.adj_snd (fun h => hne (Walk.Nil.eq h).symm)⟩
        rcases hadj with ⟨w, hvw⟩
        have hpos := deg_pos_of_adj hvw
        omega
      exact ⟨L, L, hclean, hclean, by rw [hemp]; exact Finset.disjoint_empty_left _⟩
    · push Not at hcase0
      rcases hcase0 with ⟨w₀, hw₀_ev, hw₀_ne0⟩
      have hw₀_pos : 0 < (G.neighborFinset w₀).card := by
        rw [G.card_neighborFinset_eq_degree]; omega
      obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp hw₀_pos
      have hpw₀ : G.Adj p w₀ := ((mem_neighborFinset G w₀ p).mp hp_mem).symm
      have hp_odd : Odd (G.degree p) := hind w₀ p hpw₀.symm hw₀_ev
      let Ep : Finset V := Finset.univ.filter (fun w => G.Adj p w ∧ Even (G.degree w))
      have hEp_adj : ∀ w ∈ Ep, G.Adj p w := fun w hw => (Finset.mem_filter.mp hw).2.1
      have hEp_ev : ∀ w ∈ Ep, Even (G.degree w) := fun w hw => (Finset.mem_filter.mp hw).2.2
      have hw₀_Ep : w₀ ∈ Ep := Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hpw₀, hw₀_ev⟩
      let S : Set (Sym2 V) := {e | ∃ w ∈ Ep, e = s(p, w)}
      let H := delEdges G S
      have hH_le : H ≤ G := delEdges_le G S
      obtain ⟨hdeg_p, hdeg_Ep, hdeg_other⟩ := degree_delStar G p Ep hEp_adj
      have hH_lt : H.edgeFinset.card < m := by
        rw [← hm]
        exact card_edgeFinset_delEdges_lt G S (e := s(p, w₀)) hpw₀ ⟨w₀, hw₀_Ep, rfl⟩
      have hH_odd_Ep : ∀ w ∈ Ep, Odd (H.degree w) := by
        intro w hw
        have hpos := deg_pos_of_adj (hEp_adj w hw).symm
        have hd : H.degree w + 1 = G.degree w := hdeg_Ep w hw
        rcases hEp_ev w hw with ⟨r, hr⟩
        exact ⟨r - 1, by omega⟩
      have hH_ind : IsEvenIndepSet H := by
        intro u v huv hev_u
        have huv_G : G.Adj u v := huv.1
        have huv_notS : s(u, v) ∉ S := huv.2
        have hu_notEp : u ∉ Ep := fun huEp =>
          (Nat.not_even_iff_odd.mpr (hH_odd_Ep u huEp)) hev_u
        have hv_notEp : v ∉ Ep := by
          intro hvEp
          by_cases hup : u = p
          · subst hup; exact huv_notS ⟨v, hvEp, rfl⟩
          · have hu_ev_G : Even (G.degree u) := by rwa [← hdeg_other u hup hu_notEp]
            exact (Nat.not_even_iff_odd.mpr (hind u v huv_G hu_ev_G)) (hEp_ev v hvEp)
        by_cases hup : u = p
        · subst hup
          have hvp : v ≠ u := huv_G.ne.symm
          have hv_odd_G : Odd (G.degree v) := by
            rw [← Nat.not_even_iff_odd]; intro hv_ev
            exact hv_notEp (Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv_G, hv_ev⟩)
          rwa [hdeg_other v hvp hv_notEp]
        · have hu_ev_G : Even (G.degree u) := by rwa [← hdeg_other u hup hu_notEp]
          have hv_odd_G : Odd (G.degree v) := hind u v huv_G hu_ev_G
          by_cases hvp : v = p
          · subst hvp
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv_G.symm, hu_ev_G⟩) hu_notEp
          · rwa [hdeg_other v hvp hv_notEp]
      obtain ⟨L₁', L₂', hcl₁', hcl₂', hdisj'⟩ := ih H.edgeFinset.card hH_lt H rfl hH_ind

      have mapH : ∀ (LH : List (PathPiece H)), IsCleanDecomp H LH →
          let LM := LH.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))
          PairwiseEdgeDisj LM ∧ edgeUnion LM = H.edgeSet ∧
          (∀ v : V, endCount LM v = endCount LH v) ∧
          (∀ w ∈ Ep, s(p, w) ∉ edgeUnion LM) ∧
          (∀ v : V, G.Adj p v → 1 ≤ endCount LM v) := by
        intro LH hclH
        refine ⟨hclH.1.1.map _ _, ?_,
          fun v => endCount_map_apply (homLe hH_le) (homLe_injective hH_le) LH v, ?_, ?_⟩
        · rw [edgeUnion_map, hclH.1.2]
          ext e; simp only [Set.mem_image]
          constructor
          · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ a b => exact he'
          · intro he; induction e using Sym2.ind with | _ a b => exact ⟨s(a, b), he, by simp [homLe]⟩
        · intro w hw hm
          rw [edgeUnion_map, hclH.1.2] at hm
          rcases hm with ⟨e', he', heq⟩
          have he_eq : e' = s(p, w) := by
            induction e' using Sym2.ind with | _ x y => simpa [homLe] using heq
          rw [he_eq] at he'
          exact he'.2 ⟨w, hw, rfl⟩
        · intro v hpv
          have hec_v : endCount (LH.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))) v =
              endCount LH v := endCount_map_apply (homLe hH_le) (homLe_injective hH_le) LH v
          change 1 ≤ endCount (LH.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))) v
          rw [hec_v]
          by_cases hvEp : v ∈ Ep
          · rw [hclH.2.1 v (hH_odd_Ep v hvEp)]
          · have hv_odd_G : Odd (G.degree v) := by
              rw [← Nat.not_even_iff_odd]; intro hev
              exact hvEp (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpv, hev⟩)
            have hv_odd_H : Odd (H.degree v) := by rwa [hdeg_other v hpv.ne.symm hvEp]
            rw [hclH.2.1 v hv_odd_H]
      let LM₁ := L₁'.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))
      let LM₂ := L₂'.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))
      obtain ⟨hLM1_disj, hLM1_union, hLM1_ec, hLM1_not, hLM1_nb⟩ := mapH L₁' hcl₁'
      obtain ⟨hLM2_disj, hLM2_union, hLM2_ec, hLM2_not, hLM2_nb⟩ := mapH L₂' hcl₂'
      obtain ⟨Bg₁, sidx₁, _, hBg1_eq, _, hfib₁, hexec₁⟩ :=
        phase1_extract_sidx LM₁ hLM1_disj p Ep hEp_adj hLM1_not none (fun _ h => by cases h)
          (fun v hpv _ => hLM1_nb v hpv)
      obtain ⟨Bg₂, sidx₂, _, hBg2_eq, _, hfib₂, hexec₂⟩ :=
        phase1_extract_sidx LM₂ hLM2_disj p Ep hEp_adj hLM2_not none (fun _ h => by cases h)
          (fun v hpv _ => hLM2_nb v hpv)
      have hBg1 : Bg₁ = Ep := hBg1_eq rfl
      have hBg2 : Bg₂ = Ep := hBg2_eq rfl
      rw [hBg1] at hfib₁ hexec₁
      rw [hBg2] at hfib₂ hexec₂
      obtain ⟨C₁, C₂, hCdisj, hCunion, hCc1, hCc2, hC1f1, hC2f1, hC1f2, hC2f2, _⟩ :=
        balanced_two_fiber_partition Ep sidx₁ hfib₁ sidx₂ hfib₂ none (fun _ h => by cases h)

      have lift_side : ∀ (LH : List (PathPiece H)) (hclH : IsCleanDecomp H LH)
          (LM : List (PathPiece G)),
          LM = LH.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le)) →
          ∀ (A : Finset V), A ⊆ Ep →
          (∃ L₁ : List (PathPiece G),
            L₁.length = LM.length ∧ PairwiseEdgeDisj L₁ ∧
            edgeUnion L₁ = edgeUnion LM ∪ {e | ∃ w ∈ A, e = s(p, w)} ∧
            endCount L₁ p = endCount LM p + A.card ∧
            (∀ w ∈ A, endCount L₁ w + 1 = endCount LM w) ∧
            (∀ v : V, v ≠ p → v ∉ A → endCount L₁ v = endCount LM v)) →
          endCount LM p + A.card = (Ep \ A).card + 1 →
          ∃ L_G : List (PathPiece G),
            IsCleanDecomp G L_G ∧
            (∀ v : V, Even (G.degree v) → v ∈ evenSupport G L_G →
              (v ∈ Ep \ A) ∨ (v ∉ Ep ∧ v ∈ evenSupport H LH)) := by
        intro LH hclH LM hLM_eq A hA_sub hP1 hbal
        subst hLM_eq
        obtain ⟨_, hLM_union, hLM_ec, hLM_not, _⟩ := mapH LH hclH
        obtain ⟨L₁, _, hL₁_disj, hL₁_union, hL₁_ecp, hL₁_ecA, hL₁_ecO⟩ := hP1
        let D := Ep \ A
        have hD_not : ∀ w ∈ D, s(p, w) ∉ edgeUnion L₁ := by
          intro w hwD
          have hwEp := (Finset.mem_sdiff.mp hwD).1
          have hwA := (Finset.mem_sdiff.mp hwD).2
          rw [hL₁_union]
          rintro (hm | ⟨x, hxA, heq⟩)
          · exact hLM_not w hwEp hm
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            rcases heq with ⟨_, hwx⟩ | ⟨hpx, _⟩
            · exact hwA (hwx ▸ hxA)
            · exact (hEp_adj x (hA_sub hxA)).ne hpx
        have hL₁_D : ∀ w ∈ D, endCount L₁ w = 1 := by
          intro w hwD
          have hwEp := (Finset.mem_sdiff.mp hwD).1
          have hwA := (Finset.mem_sdiff.mp hwD).2
          rw [hL₁_ecO w (hEp_adj w hwEp).ne.symm hwA, hLM_ec w]
          exact hclH.2.1 w (hH_odd_Ep w hwEp)
        have hL₁_odd : ∀ u : V, u ≠ p → Odd (G.degree u) → endCount L₁ u = 1 := by
          intro u hup hu_odd
          have huEp : u ∉ Ep := fun hu => (Nat.not_even_iff_odd.mpr hu_odd) (hEp_ev u hu)
          have huA : u ∉ A := fun hu => huEp (hA_sub hu)
          rw [hL₁_ecO u hup huA, hLM_ec u]
          exact hclH.2.1 u (by rwa [hdeg_other u hup huEp])
        obtain ⟨L₂, _, hL₂_disj, hL₂_union, hL₂_ecp, hL₂_ecD, hL₂_ecO⟩ :=
          phase2_absorb_deferred_gen G p D 1
            (fun w hw => hEp_adj w (Finset.mem_sdiff.mp hw).1)
            (fun w hw => hEp_ev w (Finset.mem_sdiff.mp hw).1)
            (fun w hw u _ hwu => hind w u hwu (hEp_ev w (Finset.mem_sdiff.mp hw).1))
            L₁ hL₁_disj hD_not (by rw [hL₁_ecp]; exact hbal) hL₁_D hL₁_odd
        have hL₂_edge : edgeUnion L₂ = G.edgeSet := by
          rw [hL₂_union, hL₁_union, hLM_union]
          ext e; simp only [Set.mem_union, Set.mem_ofPred_eq, H, delEdges_edgeSet, Set.mem_sdiff, S]
          constructor
          · rintro ((⟨heG, _⟩ | ⟨x, hxA, rfl⟩) | ⟨w, hwD, rfl⟩)
            · exact heG
            · exact hEp_adj x (hA_sub hxA)
            · exact hEp_adj w (Finset.mem_sdiff.mp hwD).1
          · intro heG
            by_cases heS : ∃ w ∈ Ep, e = s(p, w)
            · rcases heS with ⟨w, hwEp, rfl⟩
              by_cases hwA : w ∈ A
              · exact Or.inl (Or.inr ⟨w, hwA, rfl⟩)
              · exact Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨hwEp, hwA⟩, rfl⟩
            · exact Or.inl (Or.inl ⟨heG, heS⟩)
        refine ⟨L₂, ⟨⟨hL₂_disj, hL₂_edge⟩, ?_, ?_⟩, ?_⟩
        · intro v hv_odd
          by_cases hvp : v = p
          · subst hvp; exact hL₂_ecp
          · have hvEp : v ∉ Ep := fun hv => (Nat.not_even_iff_odd.mpr hv_odd) (hEp_ev v hv)
            have hvD : v ∉ D := fun hv => hvEp (Finset.mem_sdiff.mp hv).1
            rw [hL₂_ecO v hvp hvD]; exact hL₁_odd v hvp hv_odd
        · intro v hv_ev
          have hvp : v ≠ p := fun h => (Nat.not_even_iff_odd.mpr hp_odd) (h ▸ hv_ev)
          by_cases hvEp : v ∈ Ep
          · by_cases hvA : v ∈ A
            · left
              have hvD : v ∉ D := fun hv => (Finset.mem_sdiff.mp hv).2 hvA
              rw [hL₂_ecO v hvp hvD]
              have h1 := hL₁_ecA v hvA
              have h2 : endCount (LH.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))) v = 1 := by
                rw [hLM_ec v]; exact hclH.2.1 v (hH_odd_Ep v hvEp)
              omega
            · right; exact hL₂_ecD v (Finset.mem_sdiff.mpr ⟨hvEp, hvA⟩)
          · have hvD : v ∉ D := fun hv => hvEp (Finset.mem_sdiff.mp hv).1
            have hvA : v ∉ A := fun hv => hvEp (hA_sub hv)
            rw [hL₂_ecO v hvp hvD, hL₁_ecO v hvp hvA, hLM_ec v]
            exact hclH.2.2 v (by rwa [hdeg_other v hvp hvEp])
        · intro v hv_ev hv_supp
          have h2 := (mem_evenSupport.mp hv_supp).2
          have hvp : v ≠ p := fun h => (Nat.not_even_iff_odd.mpr hp_odd) (h ▸ hv_ev)
          by_cases hvEp : v ∈ Ep
          · by_cases hvA : v ∈ A
            · exfalso
              have hvD : v ∉ D := fun hv => (Finset.mem_sdiff.mp hv).2 hvA
              rw [hL₂_ecO v hvp hvD] at h2
              have h1 := hL₁_ecA v hvA
              have h3 : endCount (LH.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))) v = 1 := by
                rw [hLM_ec v]; exact hclH.2.1 v (hH_odd_Ep v hvEp)
              omega
            · exact Or.inl (Finset.mem_sdiff.mpr ⟨hvEp, hvA⟩)
          · refine Or.inr ⟨hvEp, mem_evenSupport.mpr ⟨by rwa [hdeg_other v hvp hvEp], ?_⟩⟩
            have hvD : v ∉ D := fun hv => hvEp (Finset.mem_sdiff.mp hv).1
            have hvA : v ∉ A := fun hv => hvEp (hA_sub hv)
            rwa [hL₂_ecO v hvp hvD, hL₁_ecO v hvp hvA, hLM_ec v] at h2
      have hC1_sub : C₁ ⊆ Ep := hCunion ▸ Finset.subset_union_left
      have hC2_sub : C₂ ⊆ Ep := hCunion ▸ Finset.subset_union_right
      have hEp_sdiff_C1 : Ep \ C₁ = C₂ := by
        rw [← hCunion, Finset.union_sdiff_cancel_left hCdisj]
      have hEp_sdiff_C2 : Ep \ C₂ = C₁ := by
        rw [← hCunion, Finset.union_sdiff_cancel_right hCdisj]

      have hdp : H.degree p + Ep.card = G.degree p := hdeg_p
      by_cases hEv : Even Ep.card
      · have hp_odd_H : Odd (H.degree p) := by
          rcases hp_odd with ⟨r, hr⟩; rcases hEv with ⟨s, hs⟩; exact ⟨r - s, by omega⟩
        have he1p : endCount LM₁ p = 1 := by rw [hLM1_ec p, hcl₁'.2.1 p hp_odd_H]
        have he2p : endCount LM₂ p = 1 := by rw [hLM2_ec p, hcl₂'.2.1 p hp_odd_H]
        obtain ⟨LG₁, hclG₁, hsup₁⟩ := lift_side L₁' hcl₁' LM₁ rfl C₁ hC1_sub (hexec₁ C₁ hC1_sub hC1f1)
          (by rw [hEp_sdiff_C1, he1p, hCc1, hCc2]; rcases hEv with ⟨s, hs⟩; omega)
        obtain ⟨LG₂, hclG₂, hsup₂⟩ := lift_side L₂' hcl₂' LM₂ rfl C₂ hC2_sub (hexec₂ C₂ hC2_sub hC2f2)
          (by rw [hEp_sdiff_C2, he2p, hCc1, hCc2]; rcases hEv with ⟨s, hs⟩; omega)
        refine ⟨LG₁, LG₂, hclG₁, hclG₂, ?_⟩
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have hv_ev := (mem_evenSupport.mp hv1).1
        rcases hsup₁ v hv_ev hv1 with hvC2 | ⟨hvnot, hvH1⟩ <;>
          rcases hsup₂ v hv_ev hv2 with hvC1 | ⟨hvnot2, hvH2⟩
        · rw [hEp_sdiff_C1] at hvC2; rw [hEp_sdiff_C2] at hvC1
          exact Finset.disjoint_left.mp hCdisj hvC1 hvC2
        · exact hvnot2 (Finset.sdiff_subset hvC2)
        · exact hvnot (Finset.sdiff_subset hvC1)
        · exact Finset.disjoint_left.mp hdisj' hvH1 hvH2
      · have hOdd : Odd Ep.card := Nat.not_even_iff_odd.mp hEv
        have hp_ev_H : Even (H.degree p) := by
          rcases hp_odd with ⟨r, hr⟩; rcases hOdd with ⟨s, hs⟩; exact ⟨r - s, by omega⟩
        have hcases1 := hcl₁'.2.2 p hp_ev_H
        have hcases2 := hcl₂'.2.2 p hp_ev_H
        rcases hcases1 with he1p0 | he1p2 <;> rcases hcases2 with he2p0 | he2p2
        ·
          have hlt_C : C₂.card < C₁.card := by rcases hOdd with ⟨s, hs⟩; omega
          obtain ⟨x₀, hx₀C1, hx₀_notC2, hinjA2⟩ := exists_insert_injOn_of_card_gt hlt_C hC1f2 hC2f2
          let A₂ : Finset V := insert x₀ C₂
          have hA2_sub : A₂ ⊆ Ep := Finset.insert_subset (hC1_sub hx₀C1) hC2_sub
          have hA2_card : A₂.card = C₂.card + 1 := Finset.card_insert_of_notMem hx₀_notC2
          have hD2_card : (Ep \ A₂).card = C₂.card := by
            have := Finset.card_sdiff_add_card_eq_card hA2_sub; rcases hOdd with ⟨s, hs⟩; omega
          have hD2_sub_C1 : Ep \ A₂ ⊆ C₁ := by
            intro x hx
            have hxEp := (Finset.mem_sdiff.mp hx).1
            have hxnotA2 := (Finset.mem_sdiff.mp hx).2
            rw [← hCunion, Finset.mem_union] at hxEp
            exact hxEp.resolve_right (fun hxC2 => hxnotA2 (Finset.mem_insert_of_mem hxC2))
          obtain ⟨LG₁, hclG₁, hsup₁⟩ := lift_side L₁' hcl₁' LM₁ rfl C₁ hC1_sub (hexec₁ C₁ hC1_sub hC1f1)
            (by rw [hEp_sdiff_C1, hLM1_ec p, he1p0, hCc1, hCc2]; rcases hOdd with ⟨s, hs⟩; omega)
          obtain ⟨LG₂, hclG₂, hsup₂⟩ := lift_side L₂' hcl₂' LM₂ rfl A₂ hA2_sub (hexec₂ A₂ hA2_sub hinjA2)
            (by rw [hLM2_ec p, he2p0, hA2_card, hD2_card]; omega)
          refine ⟨LG₁, LG₂, hclG₁, hclG₂, ?_⟩
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          have hv_ev := (mem_evenSupport.mp hv1).1
          rcases hsup₁ v hv_ev hv1 with hvC2 | ⟨hvnot, hvH1⟩ <;>
            rcases hsup₂ v hv_ev hv2 with hvD2 | ⟨hvnot2, hvH2⟩
          · rw [hEp_sdiff_C1] at hvC2
            exact Finset.disjoint_left.mp hCdisj (hD2_sub_C1 hvD2) hvC2
          · exact hvnot2 (Finset.sdiff_subset hvC2)
          · exact hvnot (Finset.sdiff_subset hvD2)
          · exact Finset.disjoint_left.mp hdisj' hvH1 hvH2
        ·
          obtain ⟨LG₁, hclG₁, hsup₁⟩ := lift_side L₁' hcl₁' LM₁ rfl C₁ hC1_sub (hexec₁ C₁ hC1_sub hC1f1)
            (by rw [hEp_sdiff_C1, hLM1_ec p, he1p0, hCc1, hCc2]; rcases hOdd with ⟨s, hs⟩; omega)
          obtain ⟨LG₂, hclG₂, hsup₂⟩ := lift_side L₂' hcl₂' LM₂ rfl C₂ hC2_sub (hexec₂ C₂ hC2_sub hC2f2)
            (by rw [hEp_sdiff_C2, hLM2_ec p, he2p2, hCc1, hCc2]; rcases hOdd with ⟨s, hs⟩; omega)
          refine ⟨LG₁, LG₂, hclG₁, hclG₂, ?_⟩
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          have hv_ev := (mem_evenSupport.mp hv1).1
          rcases hsup₁ v hv_ev hv1 with hvC2 | ⟨hvnot, hvH1⟩ <;>
            rcases hsup₂ v hv_ev hv2 with hvC1 | ⟨hvnot2, hvH2⟩
          · rw [hEp_sdiff_C1] at hvC2; rw [hEp_sdiff_C2] at hvC1
            exact Finset.disjoint_left.mp hCdisj hvC1 hvC2
          · exact hvnot2 (Finset.sdiff_subset hvC2)
          · exact hvnot (Finset.sdiff_subset hvC1)
          · exact Finset.disjoint_left.mp hdisj' hvH1 hvH2
        ·
          obtain ⟨LG₁, hclG₁, hsup₁⟩ := lift_side L₁' hcl₁' LM₁ rfl C₂ hC2_sub (hexec₁ C₂ hC2_sub hC2f1)
            (by rw [hEp_sdiff_C2, hLM1_ec p, he1p2, hCc1, hCc2]; rcases hOdd with ⟨s, hs⟩; omega)
          obtain ⟨LG₂, hclG₂, hsup₂⟩ := lift_side L₂' hcl₂' LM₂ rfl C₁ hC1_sub (hexec₂ C₁ hC1_sub hC1f2)
            (by rw [hEp_sdiff_C1, hLM2_ec p, he2p0, hCc1, hCc2]; rcases hOdd with ⟨s, hs⟩; omega)
          refine ⟨LG₁, LG₂, hclG₁, hclG₂, ?_⟩
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          have hv_ev := (mem_evenSupport.mp hv1).1
          rcases hsup₁ v hv_ev hv1 with hvC1 | ⟨hvnot, hvH1⟩ <;>
            rcases hsup₂ v hv_ev hv2 with hvC2 | ⟨hvnot2, hvH2⟩
          · rw [hEp_sdiff_C2] at hvC1; rw [hEp_sdiff_C1] at hvC2
            exact Finset.disjoint_left.mp hCdisj hvC1 hvC2
          · exact hvnot2 (Finset.sdiff_subset hvC1)
          · exact hvnot (Finset.sdiff_subset hvC2)
          · exact Finset.disjoint_left.mp hdisj' hvH1 hvH2
        ·
          exfalso
          exact Finset.disjoint_left.mp hdisj'
            (mem_evenSupport.mpr ⟨hp_ev_H, he1p2⟩) (mem_evenSupport.mpr ⟨hp_ev_H, he2p2⟩)

private lemma exists_leaf_star_of_isAcyclic_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hacyc : F.IsAcyclic) (hne : F.edgeSet.Nonempty) :
    ∃ (a : V) (B : Finset V) (p_opt : Option V),
      B.Nonempty ∧
      (∀ w ∈ B, F.Adj a w ∧ ∀ z : V, F.Adj w z → z = a) ∧
      (∀ p, p_opt = some p → F.Adj a p ∧ p ∉ B) ∧
      (∀ w : V, F.Adj a w → w ∈ B ∨ p_opt = some w) := by
  classical
  let S : Set ℕ := {k : ℕ | ∃ (u v : V) (p : F.Walk u v), p.IsPath ∧ p.length = k}
  have hS_ne : S.Nonempty := by
    rcases hne with ⟨e, he⟩
    induction e using Sym2.ind with | _ x y =>
    exact ⟨1, x, y, Walk.cons he .nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [he.ne]), rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨Fintype.card V, ?_⟩
    rintro k ⟨u, v, p, hp, rfl⟩
    have hlen : p.support.length = p.length + 1 := p.length_support
    have hcard : p.support.length ≤ Fintype.card V := hp.support_nodup.length_le_card
    omega
  have hkmax_mem : sSup S ∈ S := Nat.sSup_mem hS_ne hS_bdd
  have hkmax_ge1 : 1 ≤ sSup S := by
    rcases hne with ⟨e, he⟩
    induction e using Sym2.ind with | _ x y =>
    exact le_csSup hS_bdd ⟨x, y, Walk.cons he .nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [he.ne]), rfl⟩
  rcases hkmax_mem with ⟨u, b, q, hq_path, hq_len⟩

  cases hrev : q.reverse with
  | nil =>
    have : q.length = 0 := by rw [← Walk.length_reverse, hrev]; rfl
    omega
  | @cons _ a _ hba q₁ =>
    have hqrev_path : (Walk.cons hba q₁).IsPath := hrev ▸ hq_path.reverse
    have hq₁_path : q₁.IsPath := hqrev_path.of_cons
    have hb_not_q1 : b ∉ q₁.support := by
      have hnd := hqrev_path.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hq₁_len : q₁.length + 1 = sSup S := by
      have h1 : (Walk.cons hba q₁).length = q.length := by rw [← hrev, Walk.length_reverse]
      simp only [Walk.length_cons] at h1; omega

    have hb_leaf : ∀ z : V, F.Adj b z → z = a := by
      intro z hbz
      by_contra hza
      by_cases hz_in : z ∈ q₁.support
      · let r := q₁.takeUntil z hz_in
        have hr_path : r.IsPath := hq₁_path.takeUntil hz_in
        have hr_edges : s(b, z) ∉ (Walk.cons hba r).edges := by
          simp only [Walk.edges_cons, List.mem_cons, Sym2.eq_iff, not_or]
          refine ⟨⟨fun ⟨_, h⟩ => hza h, fun ⟨h, _⟩ => hba.ne h⟩, ?_⟩
          intro hm
          have hb_r : b ∈ r.support := Walk.fst_mem_support_of_mem_edges r hm
          exact hb_not_q1 (Walk.support_takeUntil_subset_support q₁ hz_in hb_r)
        have hcyc : (Walk.cons hbz.symm (Walk.cons hba r)).IsCycle := by
          rw [Walk.cons_isCycle_iff]
          exact ⟨Walk.IsPath.cons hr_path (fun hm => hb_not_q1 (Walk.support_takeUntil_subset_support q₁ hz_in hm)),
            by simpa [Sym2.eq_swap] using hr_edges⟩
        exact hacyc _ hcyc
      · have hzb : z ≠ b := hbz.ne.symm
        have hz_not_rev : z ∉ (Walk.cons hba q₁).support := by
          rw [Walk.support_cons, List.mem_cons]; push Not; exact ⟨hzb, hz_in⟩
        let p_ext := Walk.cons hbz.symm (Walk.cons hba q₁)
        have hp_ext : p_ext.IsPath := Walk.IsPath.cons hqrev_path hz_not_rev
        have hle := le_csSup hS_bdd ⟨z, u, p_ext, hp_ext, rfl⟩
        simp only [p_ext, Walk.length_cons] at hle; omega
    let B : Finset V := (F.neighborFinset a).filter (fun w => ∀ z : V, F.Adj w z → z = a)
    have hb_B : b ∈ B := Finset.mem_filter.mpr ⟨(mem_neighborFinset F a b).mpr hba.symm, hb_leaf⟩
    have hB_spec : ∀ w ∈ B, F.Adj a w ∧ ∀ z : V, F.Adj w z → z = a := fun w hw =>
      ⟨(mem_neighborFinset F a w).mp (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩

    cases q₁ with
    | nil =>
      refine ⟨u, B, none, ⟨b, hb_B⟩, hB_spec, (fun _ h => nomatch h), ?_⟩
      intro w haw
      left
      refine Finset.mem_filter.mpr ⟨(mem_neighborFinset F u w).mpr haw, ?_⟩
      intro z hwz
      by_contra hza

      have hne_z : z ≠ w := hwz.ne.symm
      have hp2 : (Walk.cons haw (Walk.cons hwz .nil)).IsPath := by
        refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hne_z.symm])) ?_
        simp [haw.ne, Ne.symm hza]
      have hle := le_csSup hS_bdd ⟨u, z, Walk.cons haw (Walk.cons hwz .nil), hp2, rfl⟩
      simp only [Walk.length_cons, Walk.length_nil] at hle hq₁_len
      omega
    | @cons _ p _ hap q₂ =>
      have ha_not_q2 : a ∉ q₂.support := by
        have hnd := hq₁_path.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1
      have hall_or_p : ∀ w : V, F.Adj a w → w ∈ B ∨ w = p := by
        intro w haw
        by_cases hwB : w ∈ B
        · exact Or.inl hwB
        · right
          by_contra hwp

          have hex_z : ∃ z : V, F.Adj w z ∧ z ≠ a := by
            by_contra hno; push Not at hno
            exact hwB (Finset.mem_filter.mpr ⟨(mem_neighborFinset F a w).mpr haw, hno⟩)
          rcases hex_z with ⟨z, hwz, hza⟩
          by_cases hw_q1 : w ∈ (Walk.cons hap q₂).support
          · rw [Walk.support_cons, List.mem_cons] at hw_q1
            have hw_q2 : w ∈ q₂.support := hw_q1.resolve_left haw.ne.symm
            let r := q₂.takeUntil w hw_q2
            have hr_path : r.IsPath := hq₁_path.of_cons.takeUntil hw_q2
            have ha_not_r : a ∉ r.support := fun hm =>
              ha_not_q2 (Walk.support_takeUntil_subset_support q₂ hw_q2 hm)
            have hw_not_eq_p : w ≠ p := hwp
            have hnot_edge : s(w, a) ∉ (Walk.cons hap r).edges := by
              simp only [Walk.edges_cons, List.mem_cons, Sym2.eq_iff, not_or]
              refine ⟨⟨fun ⟨h, _⟩ => haw.ne h.symm, fun ⟨h, _⟩ => hw_not_eq_p h⟩, ?_⟩
              intro hm
              have ha_r : a ∈ r.support := Walk.snd_mem_support_of_mem_edges r hm
              exact ha_not_r ha_r
            exact hacyc _ ((Walk.cons_isCycle_iff (Walk.cons hap r) haw.symm).mpr
              ⟨Walk.IsPath.cons hr_path ha_not_r, hnot_edge⟩)
          ·
            by_cases hz_q1 : z ∈ (Walk.cons hap q₂).support
            · let r := (Walk.cons hap q₂).takeUntil z hz_q1
              have hr_path : r.IsPath := hq₁_path.takeUntil hz_q1
              have hw_not_r : w ∉ r.support := fun hm =>
                hw_q1 (Walk.support_takeUntil_subset_support (Walk.cons hap q₂) hz_q1 hm)
              have hnot_edge : s(z, w) ∉ (Walk.cons haw.symm r).edges := by
                simp only [Walk.edges_cons, List.mem_cons, Sym2.eq_iff, not_or]
                refine ⟨⟨fun ⟨h, _⟩ => hwz.ne h.symm, fun ⟨h, _⟩ => hza h⟩, ?_⟩
                intro hm
                have hw_r : w ∈ r.support := Walk.snd_mem_support_of_mem_edges r hm
                exact hw_not_r hw_r
              exact hacyc _ ((Walk.cons_isCycle_iff (Walk.cons haw.symm r) hwz.symm).mpr
                ⟨Walk.IsPath.cons hr_path hw_not_r, hnot_edge⟩)
            ·
              let p_ext := Walk.cons hwz.symm (Walk.cons haw.symm (Walk.cons hap q₂))
              have hp_ext : p_ext.IsPath := by
                refine Walk.IsPath.cons (Walk.IsPath.cons hq₁_path hw_q1) ?_
                rw [Walk.support_cons, List.mem_cons]; push Not; exact ⟨hwz.ne.symm, hz_q1⟩
              have hle := le_csSup hS_bdd ⟨z, u, p_ext, hp_ext, rfl⟩
              simp only [p_ext, Walk.length_cons] at hle hq₁_len
              omega
      by_cases hpB : p ∈ B
      · refine ⟨a, B, none, ⟨b, hb_B⟩, hB_spec, (fun _ h => nomatch h), ?_⟩
        intro w haw
        left
        rcases hall_or_p w haw with hwB | rfl
        · exact hwB
        · exact hpB
      · refine ⟨a, B, some p, ⟨b, hb_B⟩, hB_spec, fun p' hp' => by
          rw [← Option.some.inj hp']; exact ⟨hap, hpB⟩, ?_⟩
        intro w haw
        rcases hall_or_p w haw with hwB | rfl
        · exact Or.inl hwB
        · exact Or.inr rfl

private theorem hasCleanPair_of_evenForest {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfor : IsEvenForest G) : HasCleanPair G := by
  classical
  suffices ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → IsEvenForest G → HasCleanPair G from
    this G.edgeFinset.card G rfl hfor
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm hfor
    by_cases hne : (evenSubgraph G).edgeSet.Nonempty
    swap
    · have hind : IsEvenIndepSet G := by
        intro u v huv hu_ev
        rw [← Nat.not_even_iff_odd]
        intro hv_ev
        exact hne ⟨s(u, v), ⟨huv, hu_ev, hv_ev⟩⟩
      exact hasCleanPair_of_evenIndepSet G hind
    obtain ⟨a, B, p_opt, hBne, hB_spec, hp_spec, hall_nbrs⟩ :=
      exists_leaf_star_of_isAcyclic_nonempty (evenSubgraph G) hfor hne
    rcases hBne with ⟨b₀, hb₀B⟩
    have ha_ev : Even (G.degree a) := (hB_spec b₀ hb₀B).1.2.1
    have hB_adj : ∀ w ∈ B, G.Adj a w := fun w hw => (hB_spec w hw).1.1
    have hB_ev : ∀ w ∈ B, Even (G.degree w) := fun w hw => (hB_spec w hw).1.2.2
    have hB_nb_odd : ∀ w ∈ B, ∀ u : V, u ≠ a → G.Adj w u → Odd (G.degree u) := by
      intro w hw u hua hwu
      rw [← Nat.not_even_iff_odd]
      intro hu_ev
      exact hua ((hB_spec w hw).2 u ⟨hwu, hB_ev w hw, hu_ev⟩)
    let S : Set (Sym2 V) := {e | ∃ w ∈ B, e = s(a, w)}
    let G' := delEdges G S
    have hG'_le : G' ≤ G := delEdges_le G S
    obtain ⟨hdeg_a, hdeg_B, hdeg_other⟩ := degree_delStar G a B hB_adj
    have hG'_lt : G'.edgeFinset.card < m := by
      rw [← hm]
      exact card_edgeFinset_delEdges_lt G S (e := s(a, b₀)) (hB_adj b₀ hb₀B) ⟨b₀, hb₀B, rfl⟩
    have hG'_odd_B : ∀ w ∈ B, Odd (G'.degree w) := by
      intro w hw
      have hpos := deg_pos_of_adj (hB_adj w hw).symm
      have hd : G'.degree w + 1 = G.degree w := hdeg_B w hw
      rcases hB_ev w hw with ⟨r, hr⟩
      exact ⟨r - 1, by omega⟩
    have hsub_E : evenSubgraph G' ≤ evenSubgraph G := by
      intro u v ⟨huv', hu', hv'⟩
      have hu_notB : u ∉ B := fun hu => (Nat.not_even_iff_odd.mpr (hG'_odd_B u hu)) hu'
      have hv_notB : v ∉ B := fun hv => (Nat.not_even_iff_odd.mpr (hG'_odd_B v hv)) hv'
      have hu_G : Even (G.degree u) := by
        by_cases hua : u = a
        · exact hua ▸ ha_ev
        · rwa [← hdeg_other u hua hu_notB]
      have hv_G : Even (G.degree v) := by
        by_cases hva : v = a
        · exact hva ▸ ha_ev
        · rwa [← hdeg_other v hva hv_notB]
      exact ⟨huv'.1, hu_G, hv_G⟩
    have hG'_for : IsEvenForest G' := fun v c hc =>
      hfor (c.map (homLe hsub_E)) (hc.map (homLe_injective hsub_E))

    obtain ⟨L₁₀, L₂₀, hcl₁₀, hcl₂₀, hdisj₀⟩ := ih G'.edgeFinset.card hG'_lt G' rfl hG'_for

    have hex_aligned : ∃ L₁' L₂' : List (PathPiece G'),
        IsCleanDecomp G' L₁' ∧ IsCleanDecomp G' L₂' ∧
        Disjoint (evenSupport G' L₁') (evenSupport G' L₂') ∧
        (∀ p, p_opt = some p → 1 ≤ endCount L₁' p) := by
      rcases Option.eq_none_or_eq_some p_opt with hp0 | ⟨p, hp⟩
      · exact ⟨L₁₀, L₂₀, hcl₁₀, hcl₂₀, hdisj₀, fun _ h => by rw [hp0] at h; cases h⟩
      · obtain ⟨hapE, hp_notB⟩ := hp_spec p hp
        have hp_ne_a : p ≠ a := hapE.1.ne.symm
        have hp_ev_G' : Even (G'.degree p) := by rw [hdeg_other p hp_ne_a hp_notB]; exact hapE.2.2
        have hp_adj_a : G'.Adj p a := ⟨hapE.1.symm, by
          rintro ⟨w, hwB, heq⟩
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨hpa, _⟩ | ⟨hpw, _⟩
          · exact hp_ne_a hpa
          · exact hp_notB (hpw ▸ hwB)⟩
        rcases hcl₁₀.2.2 p hp_ev_G' with he1_0 | he1_2
        ·
          rcases hcl₂₀.2.2 p hp_ev_G' with he2_0 | he2_2
          · obtain ⟨L₂s, hdec₂s, hp₂s, ho₂s⟩ := exists_split_at_internal hcl₂₀.1 hp_adj_a he2_0
            have hcl₂s : IsCleanDecomp G' L₂s := by
              refine ⟨hdec₂s, ?_, ?_⟩
              · intro v hv_odd
                have hvp : v ≠ p := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hp_ev_G')
                rw [ho₂s v hvp]; exact hcl₂₀.2.1 v hv_odd
              · intro v hv_ev
                by_cases hvp : v = p
                · subst hvp; exact Or.inr hp₂s
                · rw [ho₂s v hvp]; exact hcl₂₀.2.2 v hv_ev
            refine ⟨L₂s, L₁₀, hcl₂s, hcl₁₀, ?_, fun p' hp' => by
              rw [← Option.some.inj (hp.symm.trans hp')]; omega⟩
            rw [Finset.disjoint_left]
            intro v hv2 hv1
            by_cases hvp : v = p
            · subst hvp
              have h1 := (mem_evenSupport.mp hv1).2; omega
            · have hv2' : v ∈ evenSupport G' L₂₀ := by
                rw [mem_evenSupport] at hv2 ⊢
                have h2 := hv2.2
                rw [ho₂s v hvp] at h2
                exact ⟨hv2.1, h2⟩
              exact Finset.disjoint_left.mp hdisj₀ hv1 hv2'
          · exact ⟨L₂₀, L₁₀, hcl₂₀, hcl₁₀, hdisj₀.symm, fun p' hp' => by
              rw [← Option.some.inj (hp.symm.trans hp')]; omega⟩
        · exact ⟨L₁₀, L₂₀, hcl₁₀, hcl₂₀, hdisj₀, fun p' hp' => by
            rw [← Option.some.inj (hp.symm.trans hp')]; omega⟩
    obtain ⟨L₁', L₂', hcl₁', hcl₂', hdisj', hp_pos₁⟩ := hex_aligned

    have mapG' : ∀ (LG' : List (PathPiece G')), IsCleanDecomp G' LG' →
        let LM := LG'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))
        PairwiseEdgeDisj LM ∧ edgeUnion LM = G'.edgeSet ∧
        (∀ v : V, endCount LM v = endCount LG' v) ∧
        (∀ w ∈ B, s(a, w) ∉ edgeUnion LM) ∧
        (∀ v : V, G.Adj a v → (∀ p, p_opt = some p → v ≠ p) → 1 ≤ endCount LM v) := by
      intro LG' hcl'
      refine ⟨hcl'.1.1.map _ _, ?_,
        fun v => endCount_map_apply (homLe hG'_le) (homLe_injective hG'_le) LG' v, ?_, ?_⟩
      · rw [edgeUnion_map, hcl'.1.2]
        ext e; simp only [Set.mem_image]
        constructor
        · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ x y => exact he'
        · intro he; induction e using Sym2.ind with | _ x y => exact ⟨s(x, y), he, by simp [homLe]⟩
      · intro w hw hm
        rw [edgeUnion_map, hcl'.1.2] at hm
        rcases hm with ⟨e', he', heq⟩
        have he_eq : e' = s(a, w) := by
          induction e' using Sym2.ind with | _ x y => simpa [homLe] using heq
        rw [he_eq] at he'
        exact he'.2 ⟨w, hw, rfl⟩
      · intro v hav hvp_ne
        have hec_v : endCount (LG'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))) v =
            endCount LG' v := endCount_map_apply (homLe hG'_le) (homLe_injective hG'_le) LG' v
        change 1 ≤ endCount (LG'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))) v
        rw [hec_v]
        by_cases hvB : v ∈ B
        · rw [hcl'.2.1 v (hG'_odd_B v hvB)]
        · have hv_odd_G : Odd (G.degree v) := by
            rw [← Nat.not_even_iff_odd]; intro hv_ev
            rcases hall_nbrs v ⟨hav, ha_ev, hv_ev⟩ with hvB' | hvp
            · exact hvB hvB'
            · exact hvp_ne v hvp rfl
          have hv_odd_G' : Odd (G'.degree v) := by rwa [hdeg_other v hav.ne.symm hvB]
          rw [hcl'.2.1 v hv_odd_G']
    let LM₁ := L₁'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))
    let LM₂ := L₂'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))
    obtain ⟨hLM1_disj, hLM1_union, hLM1_ec, hLM1_not, hLM1_nb_other⟩ := mapG' L₁' hcl₁'
    obtain ⟨hLM2_disj, hLM2_union, hLM2_ec, hLM2_not, hLM2_nb⟩ := mapG' L₂' hcl₂'
    have hLM1_nb : ∀ v : V, G.Adj a v → 1 ≤ endCount LM₁ v := by
      intro v hav
      by_cases hvp : p_opt = some v
      · rw [hLM1_ec v]; exact hp_pos₁ v hvp
      · exact hLM1_nb_other v hav (fun p hp heq => hvp (heq ▸ hp))
    have hp_notB : ∀ p, p_opt = some p → p ∉ B := fun p hp => (hp_spec p hp).2
    obtain ⟨Bg₁, sidx₁, _, hBg1_eq, _, hfib₁, hexec₁⟩ :=
      phase1_extract_sidx LM₁ hLM1_disj a B hB_adj hLM1_not none (fun _ h => by cases h)
        (fun v hav _ => hLM1_nb v hav)
    obtain ⟨Bg₂, sidx₂, hBg2_sub, hBg2_none, hBg2_some, hfib₂, hexec₂⟩ :=
      phase1_extract_sidx LM₂ hLM2_disj a B hB_adj hLM2_not p_opt hp_notB hLM2_nb
    have hBg1 : Bg₁ = B := hBg1_eq rfl
    rw [hBg1] at hfib₁ hexec₁

    let f₂ : V → Option ℕ := fun b => if b ∈ Bg₂ then some (sidx₂ b) else none
    have hcard_bad : (B \ Bg₂).card ≤ 1 := by
      rcases Option.eq_none_or_eq_some p_opt with hp0 | ⟨p, hp⟩
      · rw [hBg2_none hp0]; simp
      · exact hBg2_some p hp
    have hf₂_fib : ∀ y : Option ℕ, (B.filter (fun b => f₂ b = y)).card ≤ 2 := by
      intro y
      cases y with
      | none =>
        have hsub : B.filter (fun b => f₂ b = none) ⊆ B \ Bg₂ := by
          intro b hb
          rcases Finset.mem_filter.mp hb with ⟨hbB, hfn⟩
          refine Finset.mem_sdiff.mpr ⟨hbB, ?_⟩
          intro hbBg; dsimp only [f₂] at hfn; rw [if_pos hbBg] at hfn; cases hfn
        exact le_trans (Finset.card_le_card hsub) (by omega)
      | some i =>
        have hsub : B.filter (fun b => f₂ b = some i) ⊆ Bg₂.filter (fun b => sidx₂ b = i) := by
          intro b hb
          rcases Finset.mem_filter.mp hb with ⟨_, hfs⟩
          dsimp only [f₂] at hfs
          split_ifs at hfs with hbBg
          exact Finset.mem_filter.mpr ⟨hbBg, Option.some.inj hfs⟩
        exact le_trans (Finset.card_le_card hsub) (hfib₂ i)
    let b_bad_opt : Option V :=
      if h : (B \ Bg₂).Nonempty then some (Classical.choose h) else none
    have hb_bad_spec : ∀ b₀, b_bad_opt = some b₀ → b₀ ∈ B ∧ ∀ x ∈ B, f₂ x = f₂ b₀ → x = b₀ := by
      intro b₀ hb₀
      dsimp only [b_bad_opt] at hb₀
      split_ifs at hb₀ with hne_bad
      have heq := Option.some.inj hb₀
      subst heq
      have hmem := Classical.choose_spec hne_bad
      have hbB := (Finset.mem_sdiff.mp hmem).1
      have hbnot := (Finset.mem_sdiff.mp hmem).2
      refine ⟨hbB, ?_⟩
      intro x hxB hfx
      have hfb0 : f₂ (Classical.choose hne_bad) = none := by simp [f₂, hbnot]
      rw [hfb0] at hfx
      have hxnot : x ∉ Bg₂ := by
        intro hxBg; simp [f₂, hxBg] at hfx
      have hx_bad : x ∈ B \ Bg₂ := Finset.mem_sdiff.mpr ⟨hxB, hxnot⟩
      exact Finset.card_le_one.mp hcard_bad x hx_bad _ hmem
    obtain ⟨C₁, C₂, hCdisj, hCunion, hCc1, hCc2, hC1f1, _, _, hC2f2, hC1_bad⟩ :=
      balanced_two_fiber_partition B sidx₁ hfib₁ f₂ hf₂_fib b_bad_opt hb_bad_spec
    have hC1_sub : C₁ ⊆ B := hCunion ▸ Finset.subset_union_left
    have hC2_sub : C₂ ⊆ B := hCunion ▸ Finset.subset_union_right
    have hC2_good : C₂ ⊆ Bg₂ := by
      intro x hxC2
      by_contra hxnot
      have hne_bad : (B \ Bg₂).Nonempty := ⟨x, Finset.mem_sdiff.mpr ⟨hC2_sub hxC2, hxnot⟩⟩
      let b₀ := Classical.choose hne_bad
      have hb₀_mem : b₀ ∈ B \ Bg₂ := Classical.choose_spec hne_bad
      have hx_eq : x = b₀ := Finset.card_le_one.mp hcard_bad x
        (Finset.mem_sdiff.mpr ⟨hC2_sub hxC2, hxnot⟩) b₀ hb₀_mem
      have hb₀_C1 : b₀ ∈ C₁ := hC1_bad b₀ (by simp [b_bad_opt, hne_bad, b₀])
      exact Finset.disjoint_left.mp hCdisj hb₀_C1 (hx_eq ▸ hxC2)
    have hC2_inj2 : Set.InjOn sidx₂ C₂ := by
      intro x hx y hy hxy
      exact hC2f2 hx hy (by simp [f₂, hC2_good hx, hC2_good hy, hxy])
    have hB_sdiff_C1 : B \ C₁ = C₂ := by
      rw [← hCunion, Finset.union_sdiff_cancel_left hCdisj]
    have hB_sdiff_C2 : B \ C₂ = C₁ := by
      rw [← hCunion, Finset.union_sdiff_cancel_right hCdisj]

    have lift_star : ∀ (LG' : List (PathPiece G')) (hcl' : IsCleanDecomp G' LG')
        (LM : List (PathPiece G)),
        LM = LG'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le)) →
        ∀ (A : Finset V) (c₀ : ℕ), A ⊆ B → (c₀ = 0 ∨ c₀ = 2) →
        (∃ L₁ : List (PathPiece G),
          L₁.length = LM.length ∧ PairwiseEdgeDisj L₁ ∧
          edgeUnion L₁ = edgeUnion LM ∪ {e | ∃ w ∈ A, e = s(a, w)} ∧
          endCount L₁ a = endCount LM a + A.card ∧
          (∀ w ∈ A, endCount L₁ w + 1 = endCount LM w) ∧
          (∀ v : V, v ≠ a → v ∉ A → endCount L₁ v = endCount LM v)) →
        endCount LM a + A.card = (B \ A).card + c₀ →
        ∃ L_G : List (PathPiece G),
          IsCleanDecomp G L_G ∧
          endCount L_G a = c₀ ∧
          (∀ v : V, v ≠ a → Even (G.degree v) → v ∈ evenSupport G L_G →
            (v ∈ B \ A) ∨ (v ∉ B ∧ v ∈ evenSupport G' LG')) := by
      intro LG' hcl' LM hLM_eq A c₀ hA_sub hc₀ hP1 hbal
      subst hLM_eq
      obtain ⟨_, hLM_union, hLM_ec, hLM_not, _⟩ := mapG' LG' hcl'
      obtain ⟨L₁, _, hL₁_disj, hL₁_union, hL₁_eca, hL₁_ecA, hL₁_ecO⟩ := hP1
      let D := B \ A
      have hD_not : ∀ w ∈ D, s(a, w) ∉ edgeUnion L₁ := by
        intro w hwD
        have hwB := (Finset.mem_sdiff.mp hwD).1
        have hwA := (Finset.mem_sdiff.mp hwD).2
        rw [hL₁_union]
        rintro (hm | ⟨x, hxA, heq⟩)
        · exact hLM_not w hwB hm
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨_, hwx⟩ | ⟨hax, _⟩
          · exact hwA (hwx ▸ hxA)
          · exact (hB_adj x (hA_sub hxA)).ne hax
      have hL₁_D : ∀ w ∈ D, endCount L₁ w = 1 := by
        intro w hwD
        have hwB := (Finset.mem_sdiff.mp hwD).1
        have hwA := (Finset.mem_sdiff.mp hwD).2
        rw [hL₁_ecO w (hB_adj w hwB).ne.symm hwA, hLM_ec w]
        exact hcl'.2.1 w (hG'_odd_B w hwB)
      have hL₁_odd : ∀ u : V, u ≠ a → Odd (G.degree u) → endCount L₁ u = 1 := by
        intro u hua hu_odd
        have huB : u ∉ B := fun hu => (Nat.not_even_iff_odd.mpr hu_odd) (hB_ev u hu)
        have huA : u ∉ A := fun hu => huB (hA_sub hu)
        rw [hL₁_ecO u hua huA, hLM_ec u]
        exact hcl'.2.1 u (by rwa [hdeg_other u hua huB])
      obtain ⟨L₂, _, hL₂_disj, hL₂_union, hL₂_eca, hL₂_ecD, hL₂_ecO⟩ :=
        phase2_absorb_deferred_gen G a D c₀
          (fun w hw => hB_adj w (Finset.mem_sdiff.mp hw).1)
          (fun w hw => hB_ev w (Finset.mem_sdiff.mp hw).1)
          (fun w hw => hB_nb_odd w (Finset.mem_sdiff.mp hw).1)
          L₁ hL₁_disj hD_not (by rw [hL₁_eca]; exact hbal) hL₁_D hL₁_odd
      have hL₂_edge : edgeUnion L₂ = G.edgeSet := by
        rw [hL₂_union, hL₁_union, hLM_union]
        ext e; simp only [Set.mem_union, Set.mem_ofPred_eq, G', delEdges_edgeSet, Set.mem_sdiff, S]
        constructor
        · rintro ((⟨heG, _⟩ | ⟨x, hxA, rfl⟩) | ⟨w, hwD, rfl⟩)
          · exact heG
          · exact hB_adj x (hA_sub hxA)
          · exact hB_adj w (Finset.mem_sdiff.mp hwD).1
        · intro heG
          by_cases heS : ∃ w ∈ B, e = s(a, w)
          · rcases heS with ⟨w, hwB, rfl⟩
            by_cases hwA : w ∈ A
            · exact Or.inl (Or.inr ⟨w, hwA, rfl⟩)
            · exact Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨hwB, hwA⟩, rfl⟩
          · exact Or.inl (Or.inl ⟨heG, heS⟩)
      refine ⟨L₂, ⟨⟨hL₂_disj, hL₂_edge⟩, ?_, ?_⟩, hL₂_eca, ?_⟩
      · intro v hv_odd
        have hva : v ≠ a := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ ha_ev)
        have hvB : v ∉ B := fun hv => (Nat.not_even_iff_odd.mpr hv_odd) (hB_ev v hv)
        have hvD : v ∉ D := fun hv => hvB (Finset.mem_sdiff.mp hv).1
        rw [hL₂_ecO v hva hvD]; exact hL₁_odd v hva hv_odd
      · intro v hv_ev
        by_cases hva : v = a
        · subst hva; rw [hL₂_eca]; exact hc₀
        · by_cases hvB : v ∈ B
          · by_cases hvA : v ∈ A
            · left
              have hvD : v ∉ D := fun hv => (Finset.mem_sdiff.mp hv).2 hvA
              rw [hL₂_ecO v hva hvD]
              have h1 := hL₁_ecA v hvA
              have h2 : endCount (LG'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))) v = 1 := by
                rw [hLM_ec v]; exact hcl'.2.1 v (hG'_odd_B v hvB)
              omega
            · right; exact hL₂_ecD v (Finset.mem_sdiff.mpr ⟨hvB, hvA⟩)
          · have hvD : v ∉ D := fun hv => hvB (Finset.mem_sdiff.mp hv).1
            have hvA : v ∉ A := fun hv => hvB (hA_sub hv)
            rw [hL₂_ecO v hva hvD, hL₁_ecO v hva hvA, hLM_ec v]
            exact hcl'.2.2 v (by rwa [hdeg_other v hva hvB])
      · intro v hva hv_ev hv_supp
        have h2 := (mem_evenSupport.mp hv_supp).2
        by_cases hvB : v ∈ B
        · by_cases hvA : v ∈ A
          · exfalso
            have hvD : v ∉ D := fun hv => (Finset.mem_sdiff.mp hv).2 hvA
            rw [hL₂_ecO v hva hvD] at h2
            have h1 := hL₁_ecA v hvA
            have h3 : endCount (LG'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))) v = 1 := by
              rw [hLM_ec v]; exact hcl'.2.1 v (hG'_odd_B v hvB)
            omega
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨hvB, hvA⟩)
        · refine Or.inr ⟨hvB, mem_evenSupport.mpr ⟨by rwa [hdeg_other v hva hvB], ?_⟩⟩
          have hvD : v ∉ D := fun hv => hvB (Finset.mem_sdiff.mp hv).1
          have hvA : v ∉ A := fun hv => hvB (hA_sub hv)
          rwa [hL₂_ecO v hva hvD, hL₁_ecO v hva hvA, hLM_ec v] at h2

    have hda : G'.degree a + B.card = G.degree a := hdeg_a
    by_cases hEv : Even B.card
    · have ha_ev_G' : Even (G'.degree a) := by
        rcases ha_ev with ⟨r, hr⟩; rcases hEv with ⟨s, hs⟩; exact ⟨r - s, by omega⟩
      have he1a := hcl₁'.2.2 a ha_ev_G'
      have he2a := hcl₂'.2.2 a ha_ev_G'
      obtain ⟨LG₁, hclG₁, heG1a, hsup₁⟩ := lift_star L₁' hcl₁' LM₁ rfl C₁ (endCount L₁' a) hC1_sub he1a
        (hexec₁ C₁ hC1_sub hC1f1)
        (by rw [hB_sdiff_C1, hLM1_ec a, hCc1, hCc2]; rcases hEv with ⟨s, hs⟩; omega)
      obtain ⟨LG₂, hclG₂, heG2a, hsup₂⟩ := lift_star L₂' hcl₂' LM₂ rfl C₂ (endCount L₂' a) hC2_sub he2a
        (hexec₂ C₂ hC2_good hC2_inj2)
        (by rw [hB_sdiff_C2, hLM2_ec a, hCc1, hCc2]; rcases hEv with ⟨s, hs⟩; omega)
      refine ⟨LG₁, LG₂, hclG₁, hclG₂, ?_⟩
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      by_cases hva : v = a
      · subst hva
        have h1 := (mem_evenSupport.mp hv1).2
        have h2 := (mem_evenSupport.mp hv2).2
        rw [heG1a] at h1; rw [heG2a] at h2
        exact Finset.disjoint_left.mp hdisj'
          (mem_evenSupport.mpr ⟨ha_ev_G', h1⟩) (mem_evenSupport.mpr ⟨ha_ev_G', h2⟩)
      · have hv_ev := (mem_evenSupport.mp hv1).1
        rcases hsup₁ v hva hv_ev hv1 with hvC2 | ⟨hvnot, hvH1⟩ <;>
          rcases hsup₂ v hva hv_ev hv2 with hvC1 | ⟨hvnot2, hvH2⟩
        · rw [hB_sdiff_C1] at hvC2; rw [hB_sdiff_C2] at hvC1
          exact Finset.disjoint_left.mp hCdisj hvC1 hvC2
        · exact hvnot2 (Finset.sdiff_subset hvC2)
        · exact hvnot (Finset.sdiff_subset hvC1)
        · exact Finset.disjoint_left.mp hdisj' hvH1 hvH2
    · have hOdd : Odd B.card := Nat.not_even_iff_odd.mp hEv
      have ha_odd_G' : Odd (G'.degree a) := by
        rcases ha_ev with ⟨r, hr⟩; rcases hOdd with ⟨s, hs⟩; exact ⟨r - s - 1, by omega⟩
      have he1a : endCount LM₁ a = 1 := by rw [hLM1_ec a, hcl₁'.2.1 a ha_odd_G']
      have he2a : endCount LM₂ a = 1 := by rw [hLM2_ec a, hcl₂'.2.1 a ha_odd_G']
      obtain ⟨LG₁, hclG₁, heG1a, hsup₁⟩ := lift_star L₁' hcl₁' LM₁ rfl C₁ 2 hC1_sub (Or.inr rfl)
        (hexec₁ C₁ hC1_sub hC1f1)
        (by rw [hB_sdiff_C1, he1a, hCc1, hCc2]; rcases hOdd with ⟨s, hs⟩; omega)
      obtain ⟨LG₂, hclG₂, heG2a, hsup₂⟩ := lift_star L₂' hcl₂' LM₂ rfl C₂ 0 hC2_sub (Or.inl rfl)
        (hexec₂ C₂ hC2_good hC2_inj2)
        (by rw [hB_sdiff_C2, he2a, hCc1, hCc2]; rcases hOdd with ⟨s, hs⟩; omega)
      refine ⟨LG₁, LG₂, hclG₁, hclG₂, ?_⟩
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      by_cases hva : v = a
      · subst hva
        have h2 := (mem_evenSupport.mp hv2).2; omega
      · have hv_ev := (mem_evenSupport.mp hv1).1
        rcases hsup₁ v hva hv_ev hv1 with hvC2 | ⟨hvnot, hvH1⟩ <;>
          rcases hsup₂ v hva hv_ev hv2 with hvC1 | ⟨hvnot2, hvH2⟩
        · rw [hB_sdiff_C1] at hvC2; rw [hB_sdiff_C2] at hvC1
          exact Finset.disjoint_left.mp hCdisj hvC1 hvC2
        · exact hvnot2 (Finset.sdiff_subset hvC2)
        · exact hvnot (Finset.sdiff_subset hvC1)
        · exact Finset.disjoint_left.mp hdisj' hvH1 hvH2

private theorem phase1_absorb_subset {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (p : V) (B : Finset V) (hadj : ∀ b ∈ B, G.Adj p b)
    (hnot : ∀ b ∈ B, s(p, b) ∉ edgeUnion L)
    (hend_pos : ∀ v : V, G.Adj p v → 1 ≤ endCount L v)
    (k : ℕ) (hk : k ≤ B.card - B.card / 2) :
    ∃ (A : Finset V) (L₁ : List (PathPiece G)),
      A ⊆ B ∧ A.card = k ∧
      L₁.length = L.length ∧
      PairwiseEdgeDisj L₁ ∧
      edgeUnion L₁ = edgeUnion L ∪ {e | ∃ a ∈ A, e = s(p, a)} ∧
      endCount L₁ p = endCount L p + k ∧
      (∀ a ∈ A, endCount L₁ a + 1 = endCount L a) ∧
      (∀ v : V, v ≠ p → v ∉ A → endCount L₁ v = endCount L v) := by
  classical
  by_cases hBe : B = ∅
  · subst hBe
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    exact ⟨∅, L, Finset.Subset.refl _, rfl, rfl, hL, by ext e; simp, by simp,
      by simp, fun _ _ _ => rfl⟩
  obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.mpr hBe

  let U := {u : V // G.Adj p u}
  let u₀ : U := ⟨b₀, hadj b₀ hb₀⟩
  have hU_ne : ∀ v : U, v.val ≠ p := fun v => v.property.ne.symm
  have hex_idx : ∀ v : U, ∃ i : Fin L.length, v.val = (L[i.val]).fst ∨ v.val = (L[i.val]).snd := by
    intro v
    have hpos : 0 < L.countP (fun P => decide (v.val = P.fst ∨ v.val = P.snd)) := by
      have := hend_pos v.val v.property; unfold endCount at this; omega
    obtain ⟨P, hPL, hPv⟩ := List.countP_pos_iff.mp hpos
    rw [List.mem_iff_getElem] at hPL
    rcases hPL with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, of_decide_eq_true hPv⟩
  choose idx hidx using hex_idx
  have hex_step : ∀ v : U, ∃ o : Option U,
      (o = none ∧ p ∉ (L[idx v]).walk.support) ∨
      (∃ w : U, o = some w ∧ IsFirstStepFrom (L[idx v]) p v.val w.val) := by
    intro v
    by_cases hp : p ∈ (L[idx v]).walk.support
    · obtain ⟨w, hw⟩ := exists_isFirstStepFrom (L[idx v]) (hidx v) hp (hU_ne v).symm
      have hpw_adj : G.Adj p w :=
        Walk.adj_of_mem_edges _ ((Walk.mem_edges_toSubgraph _).mp (isFirstStepFrom_edge_mem hw))
      exact ⟨some ⟨w, hpw_adj⟩, Or.inr ⟨⟨w, hpw_adj⟩, rfl, hw⟩⟩
    · exact ⟨none, Or.inl ⟨rfl, hp⟩⟩
  choose step hstep using hex_step
  have hB_not_range : ∀ (b : V) (hbB : b ∈ B) (v : U), step v ≠ some ⟨b, hadj b hbB⟩ := by
    intro b hbB v h
    rcases hstep v with ⟨hnone, _⟩ | ⟨w, hsome, hfs⟩
    · rw [hnone] at h; cases h
    · rw [hsome] at h
      have hwb : w = ⟨b, hadj b hbB⟩ := Option.some.inj h
      rw [hwb] at hfs
      exact hnot b hbB
        (Set.mem_iUnion₂.mpr ⟨L[idx v], List.getElem_mem (idx v).isLt, isFirstStepFrom_edge_mem hfs⟩)
  have hstep_inj : ∀ v₁ v₂ w : U, step v₁ = some w → step v₂ = some w → v₁ = v₂ := by
    intro v₁ v₂ w h1 h2
    rcases hstep v₁ with ⟨hnone, _⟩ | ⟨w₁, hs1, hfs1⟩
    · rw [hnone] at h1; cases h1
    · rcases hstep v₂ with ⟨hnone, _⟩ | ⟨w₂, hs2, hfs2⟩
      · rw [hnone] at h2; cases h2
      · rw [hs1] at h1; rw [hs2] at h2
        have hw1 : w₁ = w := Option.some.inj h1
        have hw2 : w₂ = w := Option.some.inj h2
        subst hw1; subst hw2
        by_cases hidx_eq : idx v₁ = idx v₂
        · have hget : L[idx v₁] = L[idx v₂] := by
            have : ∀ {a b : Fin L.length}, a = b → L[a.val] = L[b.val] := by
              intro a b hab; cases hab; rfl
            exact this hidx_eq
          rw [hget] at hfs1
          exact Subtype.ext (isFirstStepFrom_same_path_eq hfs1 hfs2)
        · exfalso
          have hd : Disjoint (L[idx v₁]).walk.toSubgraph.edgeSet (L[idx v₂]).walk.toSubgraph.edgeSet := by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hidx_eq) with hlt | hgt
            · exact List.pairwise_iff_getElem.mp hL (idx v₁).val (idx v₂).val (idx v₁).isLt (idx v₂).isLt hlt
            · exact (List.pairwise_iff_getElem.mp hL (idx v₂).val (idx v₁).val (idx v₂).isLt (idx v₁).isLt hgt).symm
          exact Set.disjoint_left.mp hd (isFirstStepFrom_edge_mem hfs1) (isFirstStepFrom_edge_mem hfs2)
  let iter : U → ℕ → Option U := fun y n => Nat.rec (some y) (fun _ acc => acc.bind step) n
  have hiter_disj_or_eq : ∀ {b₁ b₂ : V} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (i j : ℕ) (u : U),
      iter ⟨b₁, hadj b₁ hb₁⟩ i = some u →
      iter ⟨b₂, hadj b₂ hb₂⟩ j = some u →
      b₁ = b₂ ∧ i = j := by
    intro b₁ b₂ hb₁ hb₂ i
    induction i with
    | zero =>
      intro j u hi hj
      have hu : u = ⟨b₁, hadj b₁ hb₁⟩ := (Option.some.inj hi).symm
      subst hu
      cases j with
      | zero => exact ⟨congrArg Subtype.val (Option.some.inj hj).symm, rfl⟩
      | succ j' =>
        exfalso
        change (iter _ j').bind step = some _ at hj
        cases hprev : iter ⟨b₂, hadj b₂ hb₂⟩ j' with
        | none => rw [hprev] at hj; simp at hj
        | some v => rw [hprev] at hj; exact hB_not_range b₁ hb₁ v hj
    | succ i' ih =>
      intro j u hi hj
      cases j with
      | zero =>
        exfalso
        have hu : u = ⟨b₂, hadj b₂ hb₂⟩ := (Option.some.inj hj).symm
        subst hu
        change (iter _ i').bind step = some _ at hi
        cases hprev : iter ⟨b₁, hadj b₁ hb₁⟩ i' with
        | none => rw [hprev] at hi; simp at hi
        | some v => rw [hprev] at hi; exact hB_not_range b₂ hb₂ v hi
      | succ j' =>
        change (iter _ i').bind step = some u at hi
        change (iter _ j').bind step = some u at hj
        cases h1 : iter ⟨b₁, hadj b₁ hb₁⟩ i' with
        | none => rw [h1] at hi; simp at hi
        | some v₁ =>
          cases h2 : iter ⟨b₂, hadj b₂ hb₂⟩ j' with
          | none => rw [h2] at hj; simp at hj
          | some v₂ =>
            rw [h1] at hi; rw [h2] at hj
            have hv : v₁ = v₂ := hstep_inj v₁ v₂ u hi hj
            subst hv
            obtain ⟨hb, hij⟩ := ih j' v₁ h1 h2
            exact ⟨hb, congrArg Nat.succ hij⟩
  have hex_chain : ∀ b : V, ∃ (m : ℕ) (w : Fin (m + 1) → U),
      ∀ hbB : b ∈ B,
        (∀ i : Fin (m + 1), iter ⟨b, hadj b hbB⟩ i.val = some (w i)) ∧
        step (w (Fin.last m)) = none := by
    intro b
    by_cases hbB : b ∈ B
    · let y₀ : U := ⟨b, hadj b hbB⟩
      have hex_none : ∃ n : ℕ, iter y₀ n = none := by
        refine Classical.byContradiction fun hall => ?_
        push Not at hall
        let N := Fintype.card U
        have hsome : ∀ i : Fin (N + 1), ∃ u, iter y₀ i.val = some u :=
          fun i => Option.ne_none_iff_exists'.mp (hall i.val)
        choose val hval using hsome
        obtain ⟨a, c, hac, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt val (by simp [N])
        exact hac (Fin.ext (hiter_disj_or_eq hbB hbB a.val c.val (val a) (hval a) (heq ▸ hval c)).2)
      let kmin := @Nat.find (fun n => iter y₀ n = none) (Classical.decPred _) hex_none
      have hkmin_spec : iter y₀ kmin = none :=
        @Nat.find_spec (fun n => iter y₀ n = none) (Classical.decPred _) hex_none
      have hkmin_pos : 0 < kmin := by
        by_contra h0; have : kmin = 0 := by omega
        rw [this] at hkmin_spec; cases hkmin_spec
      let m := kmin - 1
      have hsome_le : ∀ i : Fin (m + 1), ∃ u : U, iter y₀ i.val = some u := fun i =>
        Option.ne_none_iff_exists'.mp
          (@Nat.find_min (fun n => iter y₀ n = none) (Classical.decPred _) hex_none i.val (by omega))
      choose w hw using hsome_le
      refine ⟨m, w, fun _ => ⟨hw, ?_⟩⟩
      have hlast : iter y₀ (m + 1) = none := by
        have hm1 : m + 1 = kmin := by omega
        rw [hm1]; exact hkmin_spec
      change (iter y₀ m).bind step = none at hlast
      have hwlast := hw (Fin.last m)
      simp only [Fin.val_last] at hwlast
      rw [hwlast, Option.bind_some] at hlast
      exact hlast
    · exact ⟨0, fun _ => u₀, fun h => absurd h hbB⟩
  choose mlen ch hch using hex_chain
  let sink : V → U := fun b => ch b (Fin.last (mlen b))
  let sidx : V → Fin L.length := fun b => idx (sink b)
  have hsink_inj : Set.InjOn sink B := by
    intro b₁ hb₁ b₂ hb₂ heq
    have h1 := (hch b₁ hb₁).1 (Fin.last (mlen b₁))
    have h2 := (hch b₂ hb₂).1 (Fin.last (mlen b₂))
    dsimp only [sink] at heq
    rw [← heq] at h2
    exact (hiter_disj_or_eq hb₁ hb₂ _ _ (sink b₁) h1 h2).1
  have hfib : ∀ i : Fin L.length, (B.filter (fun b => sidx b = i)).card ≤ 2 := by
    intro i
    have hsub : (B.filter (fun b => sidx b = i)).image (fun b => (sink b).val) ⊆
        {(L[i.val]).fst, (L[i.val]).snd} := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
      rcases Finset.mem_filter.mp hb with ⟨_, hbi⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hend := hidx (sink b)
      have hget : L[(sidx b).val] = L[i.val] := by
        have hval : (sidx b).val = i.val := congrArg Fin.val hbi
        simp only [hval]
      change (sink b).val = (L[(sidx b).val]).fst ∨ (sink b).val = (L[(sidx b).val]).snd at hend
      rwa [hget] at hend
    have hval_inj : Set.InjOn (fun b => (sink b).val) (B.filter (fun b => sidx b = i)) := by
      intro b₁ hb₁ b₂ hb₂ heq
      exact hsink_inj (Finset.mem_filter.mp hb₁).1 (Finset.mem_filter.mp hb₂).1 (Subtype.ext heq)
    calc (B.filter (fun b => sidx b = i)).card
        = ((B.filter (fun b => sidx b = i)).image (fun b => (sink b).val)).card :=
          (Finset.card_image_of_injOn hval_inj).symm
      _ ≤ ({(L[i.val]).fst, (L[i.val]).snd} : Finset V).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  obtain ⟨A₀, hA0_sub, hA0_inj, hR0_card⟩ := partition_at_most_two_per_fiber B sidx hfib
  have hA0_ge : k ≤ A₀.card := by
    have hsum := Finset.card_sdiff_add_card_eq_card hA0_sub
    omega
  obtain ⟨A, hAA0, hA_card⟩ := Finset.exists_subset_card_eq hA0_ge
  have hA_sub : A ⊆ B := Finset.Subset.trans hAA0 hA0_sub
  have hA_inj : Set.InjOn sidx A := hA0_inj.mono (Finset.coe_subset.mpr hAA0)
  have hp_not_sink : ∀ b ∈ B, p ∉ (L[sidx b]).walk.support := by
    intro b hbB
    have hnone := (hch b hbB).2
    rcases hstep (sink b) with ⟨_, hnot_p⟩ | ⟨_, hsome, _⟩
    · exact hnot_p
    · rw [hsome] at hnone; cases hnone

  have hexec_sub : ∀ (T : List V), T.Nodup → (∀ a ∈ T, a ∈ A) →
      ∃ L₁ : List (PathPiece G),
        ∃ hlen : L₁.length = L.length,
        PairwiseEdgeDisj L₁ ∧
        edgeUnion L₁ = edgeUnion L ∪ {e | ∃ a ∈ T, e = s(p, a)} ∧
        endCount L₁ p = endCount L p + T.length ∧
        (∀ a ∈ T, endCount L₁ a + 1 = endCount L a) ∧
        (∀ v : V, v ≠ p → v ∉ T → endCount L₁ v = endCount L v) ∧
        (∀ a ∈ A, a ∉ T →
          (∀ i : Fin (mlen a + 1), (ch a i).val = (L₁[(idx (ch a i)).val]'(hlen.symm ▸ (idx (ch a i)).isLt)).fst ∨
                                   (ch a i).val = (L₁[(idx (ch a i)).val]'(hlen.symm ▸ (idx (ch a i)).isLt)).snd) ∧
          (∀ i : Fin (mlen a), IsFirstStepFrom (L₁[(idx (ch a i.castSucc)).val]'(hlen.symm ▸ (idx (ch a i.castSucc)).isLt))
                                 p (ch a i.castSucc).val (ch a i.succ).val) ∧
          p ∉ (L₁[(sidx a).val]'(hlen.symm ▸ (sidx a).isLt)).walk.support) := by
    intro T
    induction T with
    | nil =>
      intro _ _
      refine ⟨L, rfl, hL, by ext e; simp, by simp, by simp, fun _ _ _ => rfl, ?_⟩
      intro a haA _
      have haB : a ∈ B := hA_sub haA
      refine ⟨fun i => hidx (ch a i), ?_, hp_not_sink a haB⟩
      intro i
      have hi1 := (hch a haB).1 i.castSucc
      have hi2 := (hch a haB).1 i.succ
      simp only [Fin.val_castSucc] at hi1
      change (iter ⟨a, hadj a haB⟩ i.val).bind step = some (ch a i.succ) at hi2
      rw [hi1, Option.bind_some] at hi2
      rcases hstep (ch a i.castSucc) with ⟨hnone, _⟩ | ⟨w, hsome, hfs⟩
      · rw [hnone] at hi2; cases hi2
      · rw [hsome] at hi2
        have hw : w = ch a i.succ := Option.some.inj hi2
        rwa [← hw]
    | cons a₀ T ih =>
      intro hnd hTA
      rw [List.nodup_cons] at hnd
      have ha₀A : a₀ ∈ A := hTA a₀ List.mem_cons_self
      have ha₀B : a₀ ∈ B := hA_sub ha₀A
      obtain ⟨L₀, hlen₀, hL₀_disj, hL₀_union, hL₀_ecp, hL₀_ecT, hL₀_ecO, hL₀_rem⟩ :=
        ih hnd.2 (fun a ha => hTA a (List.mem_cons_of_mem _ ha))
      obtain ⟨ha₀_ends, ha₀_steps, ha₀_sink_not⟩ := hL₀_rem a₀ ha₀A hnd.1
      have hch0_eq : (ch a₀ 0).val = a₀ := by
        have h0 := (hch a₀ ha₀B).1 0
        exact congrArg Subtype.val (Option.some.inj h0).symm
      have ha₀_not_L₀ : s(p, (ch a₀ 0).val) ∉ edgeUnion L₀ := by
        rw [hch0_eq, hL₀_union]
        rintro (hm | ⟨a, haT, heq⟩)
        · exact hnot a₀ ha₀B hm
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨_, h⟩ | ⟨h, _⟩
          · subst h; exact hnd.1 haT
          · exact (hadj a (hA_sub (hTA a (List.mem_cons_of_mem _ haT)))).ne h
      let w₀ : Fin (mlen a₀ + 1) → V := fun i => (ch a₀ i).val
      let idx₀ : Fin (mlen a₀ + 1) → Fin L₀.length :=
        fun i => ⟨(idx (ch a₀ i)).val, hlen₀.symm ▸ (idx (ch a₀ i)).isLt⟩
      have hw₀_inj : Function.Injective w₀ := fun i j hij =>
        Fin.ext (hiter_disj_or_eq ha₀B ha₀B i.val j.val (ch a₀ i)
          ((hch a₀ ha₀B).1 i) (Subtype.ext hij ▸ (hch a₀ ha₀B).1 j)).2
      have hadj0 : G.Adj p (w₀ 0) := by dsimp only [w₀]; rw [hch0_eq]; exact hadj a₀ ha₀B
      obtain ⟨L₁, hlen₁, hL₁_disj, hL₁_union, hL₁_ecp, hL₁_eca0, hL₁_ecO, hL₁_unch, hL₁_pres⟩ :=
        absorb_chain_tracking_ec (mlen a₀) L₀ hL₀_disj p w₀ idx₀
          hw₀_inj (fun i => hU_ne (ch a₀ i)) hadj0
          ha₀_not_L₀ ha₀_ends ha₀_steps ha₀_sink_not
      have hw0_eq : w₀ 0 = a₀ := hch0_eq
      rw [hw0_eq] at hL₁_union hL₁_eca0 hL₁_ecO
      refine ⟨L₁, hlen₁.trans hlen₀, hL₁_disj, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hL₁_union, hL₀_union]
        ext e; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons]
        constructor
        · rintro (rfl | heL | ⟨a, haT, rfl⟩)
          · exact Or.inr ⟨a₀, Or.inl rfl, rfl⟩
          · exact Or.inl heL
          · exact Or.inr ⟨a, Or.inr haT, rfl⟩
        · rintro (heL | ⟨a, rfl | haT, rfl⟩)
          · exact Or.inr (Or.inl heL)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨a, haT, rfl⟩)
      · rw [hL₁_ecp, hL₀_ecp, List.length_cons]; omega
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | haT
        · rw [hL₁_eca0, hL₀_ecO a (hadj a ha₀B).ne.symm hnd.1]
        · have ha_ne : a ≠ a₀ := fun h => hnd.1 (h ▸ haT)
          have ha_nep : a ≠ p := (hadj a (hA_sub (hTA a (List.mem_cons_of_mem _ haT)))).ne.symm
          rw [hL₁_ecO a ha_nep ha_ne, hL₀_ecT a haT]
      · intro v hvp hvnot
        rw [List.mem_cons, not_or] at hvnot
        rw [hL₁_ecO v hvp hvnot.1, hL₀_ecO v hvp hvnot.2]
      · intro a haA ha_not_cons
        rw [List.mem_cons, not_or] at ha_not_cons
        have ha_ne_a₀ : a ≠ a₀ := ha_not_cons.1
        have haB : a ∈ B := hA_sub haA
        obtain ⟨ha_ends, ha_steps, ha_sink_not⟩ := hL₀_rem a haA ha_not_cons.2
        have hdisj_ch : ∀ (i : Fin (mlen a + 1)) (k' : Fin (mlen a₀ + 1)), (ch a i).val ≠ w₀ k' := by
          intro i k' heq
          have := (hiter_disj_or_eq haB ha₀B i.val k'.val (ch a i)
            ((hch a haB).1 i) (Subtype.ext heq ▸ (hch a₀ ha₀B).1 k')).1
          exact ha_ne_a₀ this
        have hsidx_not_in_idx₀ : ∀ k' : Fin (mlen a₀ + 1),
            idx₀ k' ≠ ⟨(sidx a).val, hlen₀.symm ▸ (sidx a).isLt⟩ := by
          intro k' heq
          have heq' : idx (ch a₀ k') = sidx a := Fin.ext (by simpa [idx₀] using congrArg Fin.val heq)
          by_cases hlast : k' = Fin.last (mlen a₀)
          · subst hlast
            exact ha_ne_a₀ (hA_inj haA ha₀A heq'.symm)
          · have hk_lt : k'.val < mlen a₀ :=
              Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k'.isLt) (fun h => hlast (Fin.ext h))
            have hk1 := (hch a₀ ha₀B).1 k'
            have hk2 := (hch a₀ ha₀B).1 ⟨k'.val + 1, by omega⟩
            change (iter _ k'.val).bind step = some _ at hk2
            rw [hk1, Option.bind_some] at hk2
            rcases hstep (ch a₀ k') with ⟨hnone, _⟩ | ⟨_, _, hfs⟩
            · rw [hnone] at hk2; cases hk2
            · have hp_in : p ∈ (L[(idx (ch a₀ k')).val]).walk.support :=
                Walk.fst_mem_support_of_mem_edges _
                  ((Walk.mem_edges_toSubgraph _).mp (isFirstStepFrom_edge_mem hfs))
              have hget : L[(idx (ch a₀ k')).val] = L[(sidx a).val] := by
                have hval : (idx (ch a₀ k')).val = (sidx a).val := congrArg Fin.val heq'
                simp only [hval]
              rw [hget] at hp_in
              exact hp_not_sink a haB hp_in
        have hsidx_unch : L₁[(sidx a).val]'((hlen₁.trans hlen₀).symm ▸ (sidx a).isLt) =
            L₀[(sidx a).val]'(hlen₀.symm ▸ (sidx a).isLt) :=
          hL₁_unch ⟨(sidx a).val, hlen₀.symm ▸ (sidx a).isLt⟩ hsidx_not_in_idx₀
        have hstep_ne_sink₀ : ∀ (i : Fin (mlen a)),
            (⟨(idx (ch a i.castSucc)).val, hlen₀.symm ▸ (idx (ch a i.castSucc)).isLt⟩ : Fin L₀.length) ≠
              idx₀ (Fin.last (mlen a₀)) := by
          intro i heq
          have heq' : idx (ch a i.castSucc) = sidx a₀ :=
            Fin.ext (by simpa [idx₀, sidx, sink] using congrArg Fin.val heq)
          have hk1 := (hch a haB).1 i.castSucc
          have hk2 := (hch a haB).1 i.succ
          simp only [Fin.val_castSucc] at hk1
          change (iter _ i.val).bind step = some _ at hk2
          rw [hk1, Option.bind_some] at hk2
          rcases hstep (ch a i.castSucc) with ⟨hnone, _⟩ | ⟨_, _, hfs0⟩
          · rw [hnone] at hk2; cases hk2
          · have hp_in : p ∈ (L[(idx (ch a i.castSucc)).val]).walk.support :=
              Walk.fst_mem_support_of_mem_edges _
                ((Walk.mem_edges_toSubgraph _).mp (isFirstStepFrom_edge_mem hfs0))
            have hget : L[(idx (ch a i.castSucc)).val] = L[(sidx a₀).val] := by
              have hval : (idx (ch a i.castSucc)).val = (sidx a₀).val := congrArg Fin.val heq'
              simp only [hval]
            rw [hget] at hp_in
            exact hp_not_sink a₀ ha₀B hp_in
        refine ⟨?_, ?_, ?_⟩
        · intro i
          by_cases hlast : i = Fin.last (mlen a)
          · subst hlast
            have h1 := ha_ends (Fin.last (mlen a))
            change (sink a).val = (L₀[(sidx a).val]'(hlen₀.symm ▸ (sidx a).isLt)).fst ∨
                   (sink a).val = (L₀[(sidx a).val]'(hlen₀.symm ▸ (sidx a).isLt)).snd at h1
            change (sink a).val = (L₁[(sidx a).val]'((hlen₁.trans hlen₀).symm ▸ (sidx a).isLt)).fst ∨
                   (sink a).val = (L₁[(sidx a).val]'((hlen₁.trans hlen₀).symm ▸ (sidx a).isLt)).snd
            rw [hsidx_unch]; exact h1
          · have hi_lt : i.val < mlen a :=
              Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h => hlast (Fin.ext h))
            let i' : Fin (mlen a) := ⟨i.val, hi_lt⟩
            have hi_eq : i = i'.castSucc := Fin.ext rfl
            rw [hi_eq]
            exact (hL₁_pres ⟨(idx (ch a i'.castSucc)).val, hlen₀.symm ▸ (idx (ch a i'.castSucc)).isLt⟩
              (ch a i'.castSucc).val (ch a i'.succ).val (hstep_ne_sink₀ i') (hdisj_ch i'.castSucc)
              (ha_ends i'.castSucc) (ha_steps i')).1
        · intro i
          exact (hL₁_pres ⟨(idx (ch a i.castSucc)).val, hlen₀.symm ▸ (idx (ch a i.castSucc)).isLt⟩
            (ch a i.castSucc).val (ch a i.succ).val (hstep_ne_sink₀ i) (hdisj_ch i.castSucc)
            (ha_ends i.castSucc) (ha_steps i)).2
        · rw [hsidx_unch]; exact ha_sink_not
  obtain ⟨L₁, hlen₁, hL₁_disj, hL₁_union, hL₁_ecp, hL₁_ecA, hL₁_ecO, _⟩ :=
    hexec_sub A.toList (Finset.nodup_toList A) (fun a ha => (Finset.mem_toList).mp ha)
  refine ⟨A, L₁, hA_sub, hA_card, hlen₁, hL₁_disj, ?_, ?_, ?_, ?_⟩
  · rw [hL₁_union]; ext e; simp [Finset.mem_toList]
  · rw [hL₁_ecp, Finset.length_toList, hA_card]
  · intro a ha; exact hL₁_ecA a (Finset.mem_toList.mpr ha)
  · intro v hvp hvA; exact hL₁_ecO v hvp (by simpa [Finset.mem_toList] using hvA)

private def evenSubgraphMinus {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : SimpleGraph V where
  Adj u w := G.Adj u w ∧ Even (G.degree u) ∧ Even (G.degree w) ∧ u ≠ v ∧ w ≠ v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

private def IsApexEvenForest {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Prop :=
  (evenSubgraphMinus G v).IsAcyclic

private lemma two_mul_length_of_clean {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : List (PathPiece G)}
    (hcl : IsCleanDecomp G L) :
    2 * L.length =
      (Finset.univ.filter (fun u : V => Odd (G.degree u))).card +
      2 * (evenSupport G L).card := by
  rw [← sum_endCount_eq_two_mul_length L]
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
    (fun u : V => Odd (G.degree u)) (fun u : V => endCount L u)
  rw [← hpart]
  have hodd : (∑ u ∈ Finset.univ.filter (fun u : V => Odd (G.degree u)), endCount L u) =
      (Finset.univ.filter (fun u : V => Odd (G.degree u))).card := by
    calc
      (∑ u ∈ Finset.univ.filter (fun u : V => Odd (G.degree u)), endCount L u)
          = ∑ _u ∈ Finset.univ.filter (fun u : V => Odd (G.degree u)), 1 := by
            refine Finset.sum_congr rfl (fun u hu => ?_)
            exact hcl.2.1 u (Finset.mem_filter.mp hu).2
      _ = (Finset.univ.filter (fun u : V => Odd (G.degree u))).card := by simp
  have heven : (∑ u ∈ Finset.univ.filter (fun u : V => ¬Odd (G.degree u)), endCount L u) =
      2 * (evenSupport G L).card := by
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun u : V => ¬Odd (G.degree u)))
      (fun u : V => endCount L u = 2) (fun u : V => endCount L u)
    rw [← hsplit]
    have h2 : (Finset.univ.filter (fun u : V => ¬Odd (G.degree u))).filter
        (fun u : V => endCount L u = 2) = evenSupport G L := by
      ext u
      simp [evenSupport, Nat.not_odd_iff_even]
    have h0 : ∑ u ∈ (Finset.univ.filter (fun u : V => ¬Odd (G.degree u))).filter
        (fun u : V => ¬endCount L u = 2), endCount L u = 0 := by
      refine Finset.sum_eq_zero (fun u hu => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_odd_iff_even] at hu
      rcases hcl.2.2 u hu.1 with h0 | h2
      · exact h0
      · exact absurd h2 hu.2
    rw [h0, add_zero, h2]
    calc
      (∑ u ∈ evenSupport G L, endCount L u) = ∑ _u ∈ evenSupport G L, 2 :=
        Finset.sum_congr rfl (fun u hu => (mem_evenSupport.mp hu).2)
      _ = 2 * (evenSupport G L).card := by simp [mul_comm]
  rw [hodd, heven]

private lemma card_odd_add_even {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Finset.univ.filter (fun u : V => Odd (G.degree u))).card +
      (Finset.univ.filter (fun u : V => Even (G.degree u))).card = Fintype.card V := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset V)) (p := fun u : V => Odd (G.degree u))
  have hneg : Finset.univ.filter (fun u : V => ¬Odd (G.degree u)) =
      Finset.univ.filter (fun u : V => Even (G.degree u)) := by
    ext u; simp [Nat.not_odd_iff_even]
  rw [hneg, Finset.card_univ] at h
  exact h

private lemma exists_leaf_of_isAcyclic_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (hacyc : F.IsAcyclic) (hne : F.edgeSet.Nonempty) :
    ∃ a b : V, F.Adj a b ∧ ∀ w : V, F.Adj b w → w = a := by
  classical
  let S : Set ℕ := {k : ℕ | ∃ (u v : V) (p : F.Walk u v), p.IsPath ∧ p.length = k}
  have hS_ne : S.Nonempty := by
    rcases hne with ⟨e, he⟩
    induction e using Sym2.ind with | _ x y =>
    exact ⟨1, x, y, SimpleGraph.Walk.cons he .nil,
      SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [he.ne]), rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨Fintype.card V, ?_⟩
    rintro k ⟨u, v, p, hp, rfl⟩
    have hlen : p.support.length = p.length + 1 := p.length_support
    have hcard : p.support.length ≤ Fintype.card V := hp.support_nodup.length_le_card
    omega
  have h1_mem : ∃ k ∈ S, 1 ≤ k := by
    rcases hne with ⟨e, he⟩
    induction e using Sym2.ind with | _ x y =>
    exact ⟨1, ⟨x, y, SimpleGraph.Walk.cons he .nil,
      SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [he.ne]), rfl⟩, le_rfl⟩
  let kmax := sSup S
  have hkmax_mem : kmax ∈ S := Nat.sSup_mem hS_ne hS_bdd
  have hkmax_ge1 : 1 ≤ kmax := by
    rcases h1_mem with ⟨k, hkS, hk1⟩
    exact le_trans hk1 (le_csSup hS_bdd hkS)
  rcases hkmax_mem with ⟨u, b, p, hp, hplen⟩
  have hrev_not_nil : ¬p.reverse.Nil := by
    intro hnil
    have h0 : p.reverse.length = 0 := SimpleGraph.Walk.Nil.length_eq_zero hnil
    rw [SimpleGraph.Walk.length_reverse] at h0
    omega
  let a := p.reverse.snd
  have hba : F.Adj b a := p.reverse.adj_snd hrev_not_nil
  refine ⟨a, b, hba.symm, ?_⟩
  intro w hbw
  by_contra hwa
  by_cases hw_in : w ∈ p.support
  · have hw_rev : w ∈ p.reverse.support := by simpa using hw_in
    let q := p.reverse.takeUntil w hw_rev
    have hq_path : q.IsPath := hp.reverse.takeUntil hw_rev
    have hq_ne_nil : ¬q.Nil := fun hnil => hbw.ne (SimpleGraph.Walk.Nil.eq hnil)
    have hq_ge2 : 2 ≤ q.length := by
      cases hq_eq : q with
      | nil => exact absurd (by simp [hq_eq]) hq_ne_nil
      | @cons _ z _ hbz q' =>
        cases q' with
        | nil =>
          have hw_eq : w = a := by
            have hprefix := SimpleGraph.Walk.take_spec p.reverse hw_rev
            change q.append (p.reverse.dropUntil w hw_rev) = p.reverse at hprefix
            rw [hq_eq] at hprefix
            have hsnd := congrArg SimpleGraph.Walk.snd hprefix
            simpa [a] using hsnd
          exact absurd hw_eq hwa
        | cons _ _ => simp
    have hcyc : (SimpleGraph.Walk.cons hbw.symm q).IsCycle := by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      refine ⟨hq_path, ?_⟩
      intro hmem_edges
      cases hq_eq : q with
      | nil => exact absurd (by simp [hq_eq]) hq_ne_nil
      | @cons _ z _ hbz q' =>
        rw [hq_eq] at hmem_edges hq_path hq_ge2
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at hmem_edges
        rcases hmem_edges with (⟨h1, _⟩ | ⟨hwz, _⟩) | hin
        · exact hbw.ne h1.symm
        · subst hwz
          cases q' with
          | nil => change 2 ≤ 1 at hq_ge2; omega
          | cons _ _ =>
            have hnd := hq_path.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.2.1 (SimpleGraph.Walk.end_mem_support _)
        · have hb_in : b ∈ q'.support :=
            SimpleGraph.Walk.fst_mem_support_of_mem_edges q' (by simpa [Sym2.eq_swap] using hin)
          have hnd := hq_path.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 hb_in
    exact hacyc _ hcyc
  · let p_ext : F.Walk w u := SimpleGraph.Walk.cons hbw.symm p.reverse
    have hp_ext : p_ext.IsPath :=
      SimpleGraph.Walk.IsPath.cons hp.reverse (by simpa using hw_in)
    have hmem_ext : kmax + 1 ∈ S :=
      ⟨w, u, p_ext, hp_ext, by simp [p_ext, hplen]⟩
    have hle := le_csSup hS_bdd hmem_ext
    omega

private lemma isAcyclic_of_all_edges_at {V : Type*} (H : SimpleGraph V) (v : V)
    (hall : ∀ u w : V, H.Adj u w → u = v ∨ w = v) : H.IsAcyclic := by
  intro x c hc
  have hge3 : 3 ≤ c.length := hc.three_le_length
  have hnd : c.support.tail.Nodup := hc.support_nodup
  cases c with
  | nil => simp at hge3
  | @cons _ y _ hxy c1 =>
    cases c1 with
    | nil => simp at hge3
    | @cons _ z _ hyz c2 =>
      cases c2 with
      | nil => simp at hge3
      | @cons _ w _ hzw c3 =>

        simp only [Walk.support_cons, List.tail_cons, List.nodup_cons, List.mem_cons] at hnd
        have hyz_ne : y ≠ z := fun h => hnd.1 (Or.inl h)
        have hy_not_c3 : y ∉ c3.support := fun h => hnd.1 (Or.inr h)
        have hz_not_c3 : z ∉ c3.support := hnd.2.1
        have hw_c3 : w ∈ c3.support := Walk.start_mem_support c3
        have hx_c3 : x ∈ c3.support := Walk.end_mem_support c3
        rcases hall y z hyz with rfl | rfl
        ·
          rcases hall z w hzw with hz | hw
          · exact hyz_ne hz.symm
          · exact hy_not_c3 (hw ▸ hw_c3)
        ·
          rcases hall x y hxy with rfl | hy
          · exact hz_not_c3 hx_c3
          · exact hyz_ne hy

private lemma degree_delEdge_local {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b)
    [DecidableRel (delEdges G {s(a, b)}).Adj] :
    (delEdges G {s(a, b)}).degree a + 1 = G.degree a ∧
    (delEdges G {s(a, b)}).degree b + 1 = G.degree b ∧
    (∀ u : V, u ≠ a → u ≠ b → (delEdges G {s(a, b)}).degree u = G.degree u) := by
  let G' := delEdges G {s(a, b)}
  have hnb : ∀ u : V, G'.neighborFinset u =
      if u = a then (G.neighborFinset a).erase b
      else if u = b then (G.neighborFinset b).erase a
      else G.neighborFinset u := by
    intro u
    by_cases hua : u = a
    · subst hua; rw [if_pos rfl]
      ext w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      change (G.Adj u w ∧ s(u, w) ∉ ({s(u, b)} : Set (Sym2 V))) ↔ w ≠ b ∧ G.Adj u w
      simp only [Set.mem_singleton_iff, Sym2.eq_iff]
      constructor
      · rintro ⟨haw, hne⟩; exact ⟨fun h => hne (Or.inl ⟨trivial, h⟩), haw⟩
      · rintro ⟨hwb, haw⟩
        refine ⟨haw, ?_⟩
        rintro (⟨_, rfl⟩ | ⟨h1, _⟩)
        · exact hwb rfl
        · exact hab.ne h1
    · rw [if_neg hua]
      by_cases hub : u = b
      · subst hub; rw [if_pos rfl]
        ext w
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        change (G.Adj u w ∧ s(u, w) ∉ ({s(a, u)} : Set (Sym2 V))) ↔ w ≠ a ∧ G.Adj u w
        simp only [Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · rintro ⟨hbw, hne⟩; exact ⟨fun h => hne (Or.inr ⟨trivial, h⟩), hbw⟩
        · rintro ⟨hwa, hbw⟩
          refine ⟨hbw, ?_⟩
          rintro (⟨h1, _⟩ | ⟨_, rfl⟩)
          · exact hab.ne.symm h1
          · exact hwa rfl
      · rw [if_neg hub]
        ext w
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        change (G.Adj u w ∧ s(u, w) ∉ ({s(a, b)} : Set (Sym2 V))) ↔ G.Adj u w
        simp only [Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · exact And.left
        · intro huw
          refine ⟨huw, ?_⟩
          rintro (⟨h1, _⟩ | ⟨h1, _⟩)
          · exact hua h1
          · exact hub h1
  refine ⟨?_, ?_, ?_⟩
  · rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hnb a, if_pos rfl]
    have hmem : b ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G a b).mpr hab
    have hcard := Finset.card_erase_of_mem hmem
    have hpos : 1 ≤ (G.neighborFinset a).card := Finset.card_pos.mpr ⟨b, hmem⟩
    omega
  · rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hnb b,
      if_neg hab.ne.symm, if_pos rfl]
    have hmem : a ∈ G.neighborFinset b := (SimpleGraph.mem_neighborFinset G b a).mpr hab.symm
    have hcard := Finset.card_erase_of_mem hmem
    have hpos : 1 ≤ (G.neighborFinset b).card := Finset.card_pos.mpr ⟨a, hmem⟩
    omega
  · intro u hua hub
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hnb u,
      if_neg hua, if_neg hub]

private theorem apex_leaf_clean_absorb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v b a : V}
    (hab : G.Adj a b)
    (ha_ev : Even (G.degree a)) (hb_ev : Even (G.degree b))
    (ha_ne : a ≠ v) (hb_ne : b ≠ v)
    (hnb_odd : ∀ w : V, G.Adj b w → w ≠ a → w ≠ v → Odd (G.degree w))
    [DecidableRel (delEdges G {s(a, b)}).Adj]
    {L' : List (PathPiece (delEdges G {s(a, b)}))}
    (hclean' : IsCleanDecomp (delEdges G {s(a, b)}) L')
    (hv_ec : endCount L' v = 2) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      L.length = L'.length ∧
      endCount L b = 2 ∧
      endCount L a = 0 ∧
      endCount L v = 2 ∧
      (∀ u : V, u ≠ b → u ≠ a → endCount L u = endCount L' u) := by
  let G' := delEdges G {s(a, b)}
  have hle : G' ≤ G := delEdges_le G _
  obtain ⟨hdeg_a, hdeg_b, hdeg_other⟩ := degree_delEdge_local G hab
  have hdeg_a' : G'.degree a + 1 = G.degree a := hdeg_a
  have hdeg_b' : G'.degree b + 1 = G.degree b := hdeg_b
  have hpos_a : 1 ≤ G.degree a := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨b, (SimpleGraph.mem_neighborFinset G a b).mpr hab⟩
  have hpos_b : 1 ≤ G.degree b := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨a, (SimpleGraph.mem_neighborFinset G b a).mpr hab.symm⟩
  have hodd_a' : Odd (G'.degree a) := by rcases ha_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hodd_b' : Odd (G'.degree b) := by rcases hb_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have he'a : endCount L' a = 1 := hclean'.2.1 a hodd_a'
  have he'b : endCount L' b = 1 := hclean'.2.1 b hodd_b'
  let M : List (PathPiece G) := L'.map (PathPiece.map (homLe hle) (homLe_injective hle))
  have hM_pd : PairwiseEdgeDisj M := hclean'.1.1.map (homLe hle) (homLe_injective hle)
  have hM_len : M.length = L'.length := List.length_map _
  have hM_end : ∀ u : V, endCount M u = endCount L' u :=
    fun u => endCount_map_apply (homLe hle) (homLe_injective hle) L' u
  have hM_union : edgeUnion M = G'.edgeSet := by
    rw [edgeUnion_map, hclean'.1.2]
    ext e
    simp only [Set.mem_image]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      have heq : Sym2.map (homLe hle) e₀ = e₀ := by
        induction e₀ using Sym2.ind with | _ x y => rfl
      rwa [heq]
    · intro he
      refine ⟨e, he, ?_⟩
      induction e using Sym2.ind with | _ x y => rfl
  have ha_pos : 1 ≤ endCount M a := by rw [hM_end a, he'a]
  have hnb_pos : ∀ w : V, G'.Adj b w → 1 ≤ endCount M w := by
    intro w hbw'
    have hbw : G.Adj b w := hbw'.1
    have hwa : w ≠ a := fun h => by subst h; exact hbw'.2 (by simp [Sym2.eq_swap])
    have hwb : w ≠ b := hbw.ne.symm
    by_cases hwv : w = v
    · subst hwv; rw [hM_end w, hv_ec]; omega
    · have hodd_w' : Odd (G'.degree w) := by
        rw [hdeg_other w hwa hwb]
        exact hnb_odd w hbw hwa hwv
      rw [hM_end w, hclean'.2.1 w hodd_w']
  have hnot_ba : ¬G'.Adj b a := fun h => h.2 (by simp [Sym2.eq_swap])
  obtain ⟨L, hlen, hpd, hunion, hend_b, hend_a, hend_other⟩ :=
    local_absorb_uncovered_edge_of_sub M hM_pd hM_union b a hab.symm hnot_ba ha_pos hnb_pos
  have hunion_G : edgeUnion L = G.edgeSet := by
    rw [hunion, delEdges_edgeSet]
    ext e
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨he, _⟩)
      · exact hab.symm
      · exact he
    · intro he
      by_cases h : e = s(b, a)
      · exact Or.inl h
      · exact Or.inr ⟨he, fun h' => h (h'.trans Sym2.eq_swap)⟩
  have heb2 : endCount L b = 2 := by rw [hM_end b, he'b] at hend_b; omega
  have hea0 : endCount L a = 0 := by rw [hM_end a, he'a] at hend_a; omega
  have hother : ∀ u : V, u ≠ b → u ≠ a → endCount L u = endCount L' u := fun u hub hua => by
    rw [hend_other u hub hua, hM_end u]
  have hev2 : endCount L v = 2 := by rw [hother v hb_ne.symm ha_ne.symm, hv_ec]
  refine ⟨L, ⟨⟨hpd, hunion_G⟩, ?_, ?_⟩, hlen.trans hM_len, heb2, hea0, hev2, hother⟩
  · intro u hodd_u
    have hub : u ≠ b := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_u) hb_ev
    have hua : u ≠ a := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_u) ha_ev
    rw [hother u hub hua]
    exact hclean'.2.1 u (by rwa [hdeg_other u hua hub])
  · intro u hev_u
    by_cases hub : u = b
    · subst hub; exact Or.inr heb2
    · by_cases hua : u = a
      · subst hua; exact Or.inl hea0
      · rw [hother u hub hua]
        exact hclean'.2.2 u (by rwa [hdeg_other u hua hub])

private theorem apex_forest_clean_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V}
    (hv_ev : Even (G.degree v)) (hv_pos : 0 < G.degree v)
    (hapex : IsApexEvenForest G v) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      endCount L v = 2 ∧
      2 * ((evenSupport G L).erase v).card ≤
        ((Finset.univ.filter (fun u : V => Even (G.degree u))).erase v).card := by
  classical
  suffices ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m →
      Even (G.degree v) → 0 < G.degree v → IsApexEvenForest G v →
      ∃ L : List (PathPiece G),
        IsCleanDecomp G L ∧
        endCount L v = 2 ∧
        2 * ((evenSupport G L).erase v).card ≤
          ((Finset.univ.filter (fun u : V => Even (G.degree u))).erase v).card from
    this G.edgeFinset.card G rfl hv_ev hv_pos hapex
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hcard hv_ev hv_pos hapex
    by_cases hne : (evenSubgraphMinus G v).edgeSet.Nonempty
    ·
      obtain ⟨a, b, hab_f, hleaf_f⟩ := exists_leaf_of_isAcyclic_nonempty _ hapex hne
      have hab : G.Adj a b := hab_f.1
      have ha_ev : Even (G.degree a) := hab_f.2.1
      have hb_ev : Even (G.degree b) := hab_f.2.2.1
      have ha_ne : a ≠ v := hab_f.2.2.2.1
      have hb_ne : b ≠ v := hab_f.2.2.2.2
      have hnb_odd : ∀ w : V, G.Adj b w → w ≠ a → w ≠ v → Odd (G.degree w) := by
        intro w hbw hwa hwv
        by_contra hnot
        have hw_ev : Even (G.degree w) := Nat.not_odd_iff_even.mp hnot
        exact hwa (hleaf_f w ⟨hbw, hb_ev, hw_ev, hb_ne, hwv⟩)
      let G' := delEdges G {s(a, b)}
      obtain ⟨hdeg_a, hdeg_b, hdeg_other⟩ := degree_delEdge_local G hab
      have hdeg_a' : G'.degree a + 1 = G.degree a := hdeg_a
      have hdeg_b' : G'.degree b + 1 = G.degree b := hdeg_b
      have hpos_a : 1 ≤ G.degree a := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨b, (SimpleGraph.mem_neighborFinset G a b).mpr hab⟩
      have hpos_b : 1 ≤ G.degree b := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨a, (SimpleGraph.mem_neighborFinset G b a).mpr hab.symm⟩
      have hodd_a' : Odd (G'.degree a) := by rcases ha_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      have hodd_b' : Odd (G'.degree b) := by rcases hb_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      have hdeg_v' : G'.degree v = G.degree v := hdeg_other v ha_ne.symm hb_ne.symm
      have hv_ev' : Even (G'.degree v) := hdeg_v' ▸ hv_ev
      have hv_pos' : 0 < G'.degree v := hdeg_v' ▸ hv_pos
      have hsub_f : evenSubgraphMinus G' v ≤ evenSubgraphMinus G v := by
        intro u w ⟨huw', hu', hw', huv, hwv⟩
        have hua : u ≠ a := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_a') hu'
        have hub : u ≠ b := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_b') hu'
        have hwa : w ≠ a := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_a') hw'
        have hwb : w ≠ b := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_b') hw'
        exact ⟨huw'.1, by rwa [← hdeg_other u hua hub], by rwa [← hdeg_other w hwa hwb], huv, hwv⟩
      have hapex' : IsApexEvenForest G' v := by
        intro x c hc
        exact hapex (c.mapLe hsub_f) (hc.mapLe hsub_f)
      have hlt : G'.edgeFinset.card < m := by
        rw [← hcard]
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro e he
          rw [SimpleGraph.mem_edgeFinset] at he ⊢
          exact SimpleGraph.edgeSet_mono (delEdges_le G _) he
        · intro heq
          have hmem : s(a, b) ∈ G.edgeFinset := (SimpleGraph.mem_edgeFinset).mpr hab
          rw [← heq, SimpleGraph.mem_edgeFinset, delEdges_edgeSet] at hmem
          exact hmem.2 rfl
      obtain ⟨L', hcl', hv_ec', hbound'⟩ := ih G'.edgeFinset.card hlt G' rfl hv_ev' hv_pos' hapex'
      obtain ⟨L, hcl, _, heb2, hea0, hev2, hother⟩ :=
        apex_leaf_clean_absorb G hab ha_ev hb_ev ha_ne hb_ne hnb_odd hcl' hv_ec'
      refine ⟨L, hcl, hev2, ?_⟩
      have hsup_eq : (evenSupport G L).erase v = insert b ((evenSupport G' L').erase v) := by
        ext u
        simp only [Finset.mem_erase, Finset.mem_insert, mem_evenSupport]
        constructor
        · rintro ⟨huv, hu_ev, hu_ec⟩
          by_cases hub : u = b
          · exact Or.inl hub
          · right
            have hua : u ≠ a := fun h => by subst h; omega
            refine ⟨huv, by rwa [hdeg_other u hua hub], by rwa [← hother u hub hua]⟩
        · rintro (rfl | ⟨huv, hu_ev', hu_ec'⟩)
          · exact ⟨hb_ne, hb_ev, heb2⟩
          · have hua : u ≠ a := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_a') hu_ev'
            have hub : u ≠ b := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_b') hu_ev'
            exact ⟨huv, by rwa [← hdeg_other u hua hub], by rw [hother u hub hua]; exact hu_ec'⟩
      have hb_not_mem : b ∉ (evenSupport G' L').erase v := by
        intro hmem
        have h := (mem_evenSupport.mp (Finset.mem_erase.mp hmem).2).1
        exact (Nat.not_even_iff_odd.mpr hodd_b') h
      have hev_eq : (Finset.univ.filter (fun u : V => Even (G.degree u))).erase v =
          insert a (insert b ((Finset.univ.filter (fun u : V => Even (G'.degree u))).erase v)) := by
        ext u
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨huv, hu_ev⟩
          by_cases hua : u = a
          · exact Or.inl hua
          · by_cases hub : u = b
            · exact Or.inr (Or.inl hub)
            · exact Or.inr (Or.inr ⟨huv, by rwa [hdeg_other u hua hub]⟩)
        · rintro (rfl | rfl | ⟨huv, hu_ev'⟩)
          · exact ⟨ha_ne, ha_ev⟩
          · exact ⟨hb_ne, hb_ev⟩
          · have hua : u ≠ a := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_a') hu_ev'
            have hub : u ≠ b := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_b') hu_ev'
            exact ⟨huv, by rwa [← hdeg_other u hua hub]⟩
      have ha_not_in : a ∉ insert b ((Finset.univ.filter (fun u : V => Even (G'.degree u))).erase v) := by
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro (h | ⟨_, ha'⟩)
        · exact hab.ne h
        · exact (Nat.not_even_iff_odd.mpr hodd_a') ha'
      have hb_not_in : b ∉ (Finset.univ.filter (fun u : V => Even (G'.degree u))).erase v := by
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨_, hb'⟩
        exact (Nat.not_even_iff_odd.mpr hodd_b') hb'
      rw [hsup_eq, Finset.card_insert_of_notMem hb_not_mem, hev_eq,
          Finset.card_insert_of_notMem ha_not_in, Finset.card_insert_of_notMem hb_not_in]
      omega
    ·
      have hfor : IsEvenForest G := by
        refine isAcyclic_of_all_edges_at (evenSubgraph G) v (fun u w huw => ?_)
        by_contra hnot
        push Not at hnot
        exact hne ⟨s(u, w), ⟨huw.1, huw.2.1, huw.2.2, hnot.1, hnot.2⟩⟩
      obtain ⟨L₁, L₂, hcl₁, hcl₂, hdisj⟩ := hasCleanPair_of_evenForest G hfor
      let E₀ := (Finset.univ.filter (fun u : V => Even (G.degree u))).erase v
      have hsub₁ : (evenSupport G L₁).erase v ⊆ E₀ := by
        intro u hu
        simp only [Finset.mem_erase, mem_evenSupport, E₀, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact ⟨hu.1, hu.2.1⟩
      have hsub₂ : (evenSupport G L₂).erase v ⊆ E₀ := by
        intro u hu
        simp only [Finset.mem_erase, mem_evenSupport, E₀, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact ⟨hu.1, hu.2.1⟩
      have hdisj' : Disjoint ((evenSupport G L₁).erase v) ((evenSupport G L₂).erase v) :=
        hdisj.mono (Finset.erase_subset v _) (Finset.erase_subset v _)
      have hsum_le : ((evenSupport G L₁).erase v).card + ((evenSupport G L₂).erase v).card ≤ E₀.card := by
        rw [← Finset.card_union_of_disjoint hdisj']
        exact Finset.card_le_card (Finset.union_subset hsub₁ hsub₂)
      have hex_good : ∃ L₀ : List (PathPiece G),
          IsCleanDecomp G L₀ ∧ 2 * ((evenSupport G L₀).erase v).card ≤ E₀.card := by
        by_cases h1 : ((evenSupport G L₁).erase v).card ≤ ((evenSupport G L₂).erase v).card
        · exact ⟨L₁, hcl₁, by omega⟩
        · exact ⟨L₂, hcl₂, by omega⟩
      obtain ⟨L₀, hcl₀, hbd₀⟩ := hex_good
      rcases hcl₀.2.2 v hv_ev with hv0 | hv2
      ·
        have hv_adj : ∀ w ∈ ({v} : Finset V), ∃ u : V, G.Adj w u := by
          intro w hw
          rw [Finset.mem_singleton.mp hw]
          have hcard_pos : 0 < (G.neighborFinset v).card := by
            rwa [G.card_neighborFinset_eq_degree]
          obtain ⟨u, hu⟩ := Finset.card_pos.mp hcard_pos
          exact ⟨u, (SimpleGraph.mem_neighborFinset G v u).mp hu⟩
        obtain ⟨L, hdec, hv2', hother⟩ :=
          split_at_finset ({v} : Finset V) hcl₀.1 hv_adj (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hv0)
        have hcl : IsCleanDecomp G L := by
          refine ⟨hdec, ?_, ?_⟩
          · intro u hu_odd
            have huv : u ≠ v := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hu_odd) hv_ev
            rw [hother u (by simp [huv])]
            exact hcl₀.2.1 u hu_odd
          · intro u hu_ev
            by_cases huv : u = v
            · subst huv; exact Or.inr (hv2' u (Finset.mem_singleton_self u))
            · rw [hother u (by simp [huv])]
              exact hcl₀.2.2 u hu_ev
        have hsup_same : (evenSupport G L).erase v = (evenSupport G L₀).erase v := by
          ext u
          simp only [Finset.mem_erase, mem_evenSupport]
          constructor <;> rintro ⟨huv, hev, hec⟩
          · exact ⟨huv, hev, by rwa [← hother u (by simp [huv])]⟩
          · exact ⟨huv, hev, by rw [hother u (by simp [huv])]; exact hec⟩
        exact ⟨L, hcl, hv2' v (Finset.mem_singleton_self v), by rwa [hsup_same]⟩
      · exact ⟨L₀, hcl₀, hv2, hbd₀⟩

private def HalfClean {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ B₀ : Finset V, (∀ v ∈ B₀, Even (G.degree v)) →
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧
      2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card

private theorem hasCleanPair_implies_halfClean {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcp : HasCleanPair G) :
    HalfClean G := by
  obtain ⟨L₁, L₂, h1, h2, hdisj⟩ := hcp
  intro B₀ _
  have hdisj_B0 : Disjoint (B₀ ∩ evenSupport G L₁) (B₀ ∩ evenSupport G L₂) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hsum_le : (B₀ ∩ evenSupport G L₁).card + (B₀ ∩ evenSupport G L₂).card ≤ B₀.card := by
    rw [← Finset.card_union_of_disjoint hdisj_B0]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  by_cases hle : (B₀ ∩ evenSupport G L₁).card ≤ (B₀ ∩ evenSupport G L₂).card
  · exact ⟨L₁, h1, by omega⟩
  · exact ⟨L₂, h2, by omega⟩

private theorem halfClean_of_evenForest {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfor : IsEvenForest G) :
    HalfClean G :=
  hasCleanPair_implies_halfClean (hasCleanPair_of_evenForest G hfor)

private lemma split_at_finset_cactus {W : Type*} [DecidableEq W] {B : SimpleGraph W}
    (A : Finset W) (hA_adj : ∀ w ∈ A, ∃ u : W, B.Adj w u)
    {L₀ : List (PathPiece B)} (hL₀ : IsPathListDecomp B L₀)
    (hA_zero : ∀ w ∈ A, endCount L₀ w = 0) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∀ w ∈ A, endCount L w = 2) ∧
      (∀ v : W, v ∉ A → endCount L v = endCount L₀ v) := by
  induction A using Finset.induction_on generalizing L₀ with
  | empty => exact ⟨L₀, hL₀, (fun _ h => nomatch h), fun _ _ => rfl⟩
  | @insert a s ha ih =>
    obtain ⟨u, hau⟩ := hA_adj a (Finset.mem_insert_self a s)
    obtain ⟨L₁, hL₁, hL₁a, hL₁ne⟩ :=
      exists_split_at_internal hL₀ hau (hA_zero a (Finset.mem_insert_self a s))
    have hs_adj : ∀ w ∈ s, ∃ u : W, B.Adj w u := fun w hw =>
      hA_adj w (Finset.mem_insert_of_mem hw)
    have hs_zero : ∀ w ∈ s, endCount L₁ w = 0 := by
      intro w hw
      have hwa : w ≠ a := fun h => ha (h ▸ hw)
      rw [hL₁ne w hwa]
      exact hA_zero w (Finset.mem_insert_of_mem hw)
    obtain ⟨L₂, hL₂, hL₂s, hL₂ne⟩ := ih hs_adj hL₁ hs_zero
    refine ⟨L₂, hL₂, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hws
      · rw [hL₂ne w ha, hL₁a]
      · exact hL₂s w hws
    · intro v hv
      have hva : v ≠ a := fun h => hv (h ▸ Finset.mem_insert_self a s)
      have hvs : v ∉ s := fun h => hv (Finset.mem_insert_of_mem h)
      rw [hL₂ne v hvs, hL₁ne v hva]

private theorem clean_split_bound_pub {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hpos_ev : ∀ v : W, Even (B.degree v) → ∃ u : W, B.Adj v u)
    {L₀ : List (PathPiece B)} (hclean : IsCleanDecomp B L₀)
    (y : W) (t : W → ℕ) (ht : ∀ v : W, v ≠ y → t v ≤ 2) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      endCount L y = endCount L₀ y ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) +
        ((Finset.univ.erase y).filter (fun v : W => Even (B.degree v) ∧ t v = 0)).card ≤
        (Finset.univ.erase y).card +
          2 * (((Finset.univ.erase y).filter (fun v : W => Even (B.degree v) ∧ t v = 0)) ∩
            evenSupport B L₀).card := by
  let B₀ := (Finset.univ.erase y).filter (fun v : W => Even (B.degree v) ∧ t v = 0)
  let S := evenSupport B L₀
  let A := (Finset.univ.erase y).filter (fun v : W => Even (B.degree v) ∧ t v = 2 ∧ v ∉ S)
  have hA_adj : ∀ w ∈ A, ∃ u : W, B.Adj w u := fun w hw =>
    hpos_ev w (Finset.mem_filter.mp hw).2.1
  have hA_zero : ∀ w ∈ A, endCount L₀ w = 0 := by
    intro w hw
    have hw' := (Finset.mem_filter.mp hw).2
    rcases hclean.2.2 w hw'.1 with h0 | h2
    · exact h0
    · exact absurd (mem_evenSupport.mpr ⟨hw'.1, h2⟩) hw'.2.2
  obtain ⟨L, hL, hLA, hLnotA⟩ := split_at_finset_cactus A hA_adj hclean.1 hA_zero
  have hy_notA : y ∉ A := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  refine ⟨L, hL, hLnotA y hy_notA, ?_⟩
  have hpt : ∀ v ∈ Finset.univ.erase y,
      Nat.dist (endCount L v) (t v) + (if v ∈ B₀ then 1 else 0) ≤
        1 + (if v ∈ B₀ ∩ S then 2 else 0) := by
    intro v hv
    have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
    have htv : t v ≤ 2 := ht v hvy
    by_cases hev : Even (B.degree v)
    · have ht_cases : t v = 0 ∨ t v = 1 ∨ t v = 2 := by omega
      rcases ht_cases with ht0 | ht1 | ht2
      · have hvB0 : v ∈ B₀ := Finset.mem_filter.mpr ⟨hv, hev, ht0⟩
        have hv_notA : v ∉ A := by simp [A, ht0]
        rw [hLnotA v hv_notA, ht0]
        by_cases hvS : v ∈ S
        · have hvBS : v ∈ B₀ ∩ S := Finset.mem_inter.mpr ⟨hvB0, hvS⟩
          have he2 : endCount L₀ v = 2 := (mem_evenSupport.mp hvS).2
          simp [hvB0, hvBS, he2, Nat.dist]
        · have hvBS : v ∉ B₀ ∩ S := fun h => hvS (Finset.mem_inter.mp h).2
          have he0 : endCount L₀ v = 0 := by
            rcases hclean.2.2 v hev with h0 | h2
            · exact h0
            · exact absurd (mem_evenSupport.mpr ⟨hev, h2⟩) hvS
          simp [hvB0, hvBS, he0, Nat.dist]
      · have hvB0 : v ∉ B₀ := by simp [B₀, ht1]
        have hvBS : v ∉ B₀ ∩ S := fun h => hvB0 (Finset.mem_inter.mp h).1
        have hv_notA : v ∉ A := by simp [A, ht1]
        rw [hLnotA v hv_notA, ht1]
        rcases hclean.2.2 v hev with h0 | h2
        · simp [hvB0, hvBS, h0, Nat.dist]
        · simp [hvB0, hvBS, h2, Nat.dist]
      · have hvB0 : v ∉ B₀ := by simp [B₀, ht2]
        have hvBS : v ∉ B₀ ∩ S := fun h => hvB0 (Finset.mem_inter.mp h).1
        have he2 : endCount L v = 2 := by
          by_cases hvS : v ∈ S
          · have hv_notA : v ∉ A := by simp [A, hvS]
            rw [hLnotA v hv_notA]
            exact (mem_evenSupport.mp hvS).2
          · exact hLA v (Finset.mem_filter.mpr ⟨hv, hev, ht2, hvS⟩)
        simp [hvB0, hvBS, he2, ht2, Nat.dist]
    · have hodd : Odd (B.degree v) := Nat.not_even_iff_odd.mp hev
      have hvB0 : v ∉ B₀ := by simp [B₀, hev]
      have hvBS : v ∉ B₀ ∩ S := fun h => hvB0 (Finset.mem_inter.mp h).1
      have hv_notA : v ∉ A := by simp [A, hev]
      rw [hLnotA v hv_notA, hclean.2.1 v hodd]
      simp only [hvB0, hvBS, ↓reduceIte, add_zero]
      unfold Nat.dist; omega
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hB0_sub : B₀ ⊆ Finset.univ.erase y := Finset.filter_subset _ _
  have hBS_sub : B₀ ∩ S ⊆ Finset.univ.erase y :=
    Finset.Subset.trans Finset.inter_subset_left hB0_sub
  have hsum_B0 : (∑ v ∈ Finset.univ.erase y, if v ∈ B₀ then (1 : ℕ) else 0) = B₀.card := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hB0_sub, Finset.sum_const,
      smul_eq_mul, mul_one]
  have hsum_BS : (∑ v ∈ Finset.univ.erase y, if v ∈ B₀ ∩ S then (2 : ℕ) else 0) =
      2 * (B₀ ∩ S).card := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hBS_sub, Finset.sum_const,
      smul_eq_mul, mul_comm]
  rw [hsum_B0, hsum_BS] at hsum
  exact hsum

private def starEdges {V : Type*} (a : V) (B : Finset V) : Set (Sym2 V) :=
  {e | ∃ b ∈ B, e = s(a, b)}

private lemma delEdges_adj_iff' {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V)) (u v : V) :
    (delEdges G S).Adj u v ↔ G.Adj u v ∧ s(u, v) ∉ S := Iff.rfl

private lemma degree_delStar_finset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (B : Finset V) (hadj : ∀ b ∈ B, G.Adj a b)
    [DecidableRel (delEdges G (starEdges a B)).Adj] :
    (delEdges G (starEdges a B)).degree a + B.card = G.degree a ∧
    (∀ b ∈ B, (delEdges G (starEdges a B)).degree b + 1 = G.degree b) ∧
    (∀ v : V, v ≠ a → v ∉ B → (delEdges G (starEdges a B)).degree v = G.degree v) := by
  let H := delEdges G (starEdges a B)
  have ha_notB : a ∉ B := fun hm => (hadj a hm).ne rfl
  have hnb_a : G.neighborFinset a = H.neighborFinset a ∪ B := by
    ext v
    rw [mem_neighborFinset, Finset.mem_union, mem_neighborFinset]
    simp only [H, delEdges_adj_iff', starEdges, Set.mem_ofPred_eq, Sym2.eq_iff]
    constructor
    · intro hav
      by_cases hvB : v ∈ B
      · exact Or.inr hvB
      · left; refine ⟨hav, ?_⟩
        rintro ⟨b, hbB, ⟨_, rfl⟩ | ⟨hab_eq, _⟩⟩
        · exact hvB hbB
        · exact (hadj b hbB).ne hab_eq
    · rintro (⟨hav, _⟩ | hvB)
      · exact hav
      · exact hadj v hvB
  have hdisj_a : Disjoint (H.neighborFinset a) B := by
    rw [Finset.disjoint_right]; intro b hb hm
    rw [mem_neighborFinset] at hm
    exact hm.2 ⟨b, hb, rfl⟩
  have hdeg_a : H.degree a + B.card = G.degree a := by
    rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree, hnb_a,
      Finset.card_union_of_disjoint hdisj_a]
  have hdeg_b : ∀ b ∈ B, H.degree b + 1 = G.degree b := by
    intro b hbB
    have hnb_b : G.neighborFinset b = insert a (H.neighborFinset b) := by
      ext v
      rw [mem_neighborFinset, Finset.mem_insert, mem_neighborFinset]
      simp only [H, delEdges_adj_iff', starEdges, Set.mem_ofPred_eq, Sym2.eq_iff]
      constructor
      · intro hbv
        by_cases hva : v = a
        · exact Or.inl hva
        · right; refine ⟨hbv, ?_⟩
          rintro ⟨x, hxB, ⟨hba, _⟩ | ⟨_, hva'⟩⟩
          · exact (hadj b hbB).ne hba.symm
          · exact hva hva'
      · rintro (rfl | ⟨hbv, _⟩)
        · exact (hadj b hbB).symm
        · exact hbv
    have ha_not : a ∉ H.neighborFinset b := by
      rw [mem_neighborFinset]; intro hm
      exact hm.2 ⟨b, hbB, Sym2.eq_swap⟩
    rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree, hnb_b,
      Finset.card_insert_of_notMem ha_not, Nat.add_comm]
  refine ⟨hdeg_a, hdeg_b, ?_⟩
  intro v hva hvB
  rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  congr 1; ext w
  rw [mem_neighborFinset, mem_neighborFinset]
  simp only [H, delEdges_adj_iff', starEdges, Set.mem_ofPred_eq, Sym2.eq_iff]
  constructor
  · exact fun h => h.1
  · intro hvw; refine ⟨hvw, ?_⟩
    rintro ⟨b, hbB, ⟨h1, _⟩ | ⟨h1, _⟩⟩
    · exact hva h1
    · exact hvB (h1 ▸ hbB)

private lemma isFirstStepFrom_adj {V : Type*} {G : SimpleGraph V}
    {Q : PathPiece G} {p v w : V} (h : IsFirstStepFrom Q p v w) : G.Adj p w := by
  rcases h with ⟨_, _, hadj, _, _, _, _, _⟩
  exact hadj

private lemma exists_simple_chain_of_reflTransGen {V : Type*} (R : V → V → Prop) {y u : V}
    (h : Relation.ReflTransGen R y u) :
    ∃ (m : ℕ) (w : Fin (m + 1) → V),
      w 0 = y ∧ w (Fin.last m) = u ∧ Function.Injective w ∧
      ∀ i : Fin m, R (w i.castSucc) (w i.succ) := by
  classical

  have hex : ∃ m : ℕ, ∃ w : Fin (m + 1) → V,
      w 0 = y ∧ w (Fin.last m) = u ∧ ∀ i : Fin m, R (w i.castSucc) (w i.succ) := by
    induction h with
    | refl =>
      exact ⟨0, fun _ => y, rfl, rfl, fun i => i.elim0⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨m, w, hw0, hwl, hstep⟩
      let w' : Fin (m + 2) → V := fun k => if h : k.val < m + 1 then w ⟨k.val, h⟩ else c
      refine ⟨m + 1, w', ?_, ?_, ?_⟩
      · simp [w', hw0]
      · simp [w', Fin.last]
      · intro i
        by_cases hi : i.val < m
        · have h1 : w' i.castSucc = w ⟨i.val, by omega⟩ := by
            simp only [w', Fin.val_castSucc, show i.val < m + 1 by omega, ↓reduceDIte]
          have h2 : w' i.succ = w ⟨i.val + 1, by omega⟩ := by
            simp only [w', Fin.val_succ, show i.val + 1 < m + 1 by omega, ↓reduceDIte]
          rw [h1, h2]
          exact hstep ⟨i.val, hi⟩
        · have him : i.val = m := by omega
          have h1 : w' i.castSucc = w (Fin.last m) := by
            simp only [w', Fin.val_castSucc, him, Nat.lt_add_one, ↓reduceDIte]; rfl
          have h2 : w' i.succ = c := by simp [w', him]
          rw [h1, h2, hwl]
          exact hbc

  let m := Nat.find hex
  obtain ⟨w, hw0, hwl, hstep⟩ := Nat.find_spec hex
  refine ⟨m, w, hw0, hwl, ?_, hstep⟩

  intro i j hij
  by_contra hne

  have hshortcut : ∀ (a b : Fin (m + 1)), a.val < b.val → w a = w b → False := by
    intro a b hab hweq
    let d := b.val - a.val
    have hd_pos : 0 < d := by omega
    let m' := m - d
    have hm'_lt : m' < m := by omega
    let w' : Fin (m' + 1) → V := fun k =>
      if h : k.val ≤ a.val then w ⟨k.val, by omega⟩ else w ⟨k.val + d, by omega⟩
    have hw'0 : w' 0 = y := by
      simp only [w', Fin.val_zero, Nat.zero_le, ↓reduceDIte]
      exact hw0
    have hw'l : w' (Fin.last m') = u := by
      simp only [w', Fin.val_last]
      by_cases h : m' ≤ a.val
      · have hma : m' = a.val := by omega
        have hbm : b.val = m := by omega
        have h1 : (⟨m', by omega⟩ : Fin (m + 1)) = a := by ext; exact hma
        have h2 : b = Fin.last m := by ext; exact hbm
        simp only [h, ↓reduceDIte, h1, hweq, h2]
        exact hwl
      · have h1 : (⟨m' + d, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp [Fin.last]; omega
        simp only [h, ↓reduceDIte, h1]
        exact hwl
    have hw'step : ∀ k : Fin m', R (w' k.castSucc) (w' k.succ) := by
      intro k
      by_cases h1 : k.val + 1 ≤ a.val
      · have h0 : k.val ≤ a.val := by omega
        simp only [w', Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
        exact hstep ⟨k.val, by omega⟩
      · by_cases h0 : k.val ≤ a.val
        · have hka : k.val = a.val := by omega
          have hLHS : w' k.castSucc = w b := by
            simp only [w', Fin.val_castSucc, h0, ↓reduceDIte]
            have : (⟨k.val, by omega⟩ : Fin (m + 1)) = a := by ext; exact hka
            rw [this, hweq]
          have hRHS : w' k.succ = w ⟨b.val + 1, by omega⟩ := by
            simp only [w', Fin.val_succ, h1, ↓reduceDIte]
            congr 1; ext; dsimp; omega
          rw [hLHS, hRHS]
          have hb_lt : b.val < m := by omega
          exact hstep ⟨b.val, hb_lt⟩
        · simp only [w', Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
          have hkd : k.val + d < m := by omega
          have hst := hstep ⟨k.val + d, hkd⟩
          have heq_r : (⟨k.val + 1 + d, by omega⟩ : Fin (m + 1)) = (⟨k.val + d, hkd⟩ : Fin m).succ := by
            ext; simp only [Fin.val_succ]; omega
          rw [heq_r]
          exact hst
    exact Nat.find_min hex hm'_lt ⟨w', hw'0, hw'l, hw'step⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hshortcut i j hlt hij
  · exact hshortcut j i hgt hij.symm

private lemma endCount_eq_card_endpoint_pairs {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (v : V) :
    endCount L v =
      (Finset.univ.filter (fun ib : Fin L.length × Bool =>
        (if ib.2 then (L[ib.1.val]).snd else (L[ib.1.val]).fst) = v)).card := by
  classical
  unfold endCount

  have hL_count : L.countP (fun P => decide (v = P.fst ∨ v = P.snd)) =
      (Finset.univ.filter (fun i : Fin L.length => v = (L[i.val]).fst ∨ v = (L[i.val]).snd)).card := by
    induction L with
    | nil => simp
    | cons P rest ih =>
      rw [List.countP_cons, ih]

      let S := Finset.univ.filter (fun i : Fin (rest.length + 1) =>
        v = ((P :: rest)[i.val]).fst ∨ v = ((P :: rest)[i.val]).snd)
      let S' := Finset.univ.filter (fun i : Fin rest.length =>
        v = (rest[i.val]).fst ∨ v = (rest[i.val]).snd)
      have hcard_map : (S'.map ⟨Fin.succ, Fin.succ_injective _⟩).card = S'.card :=
        Finset.card_map _
      by_cases hP : v = P.fst ∨ v = P.snd
      · have hS_eq : S = insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective _⟩) := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [S, hP]
          · intro j; simp [S, S']
        rw [if_pos (decide_eq_true hP)]
        change S'.card + 1 = S.card
        rw [hS_eq, Finset.card_insert_of_notMem, hcard_map, Nat.add_comm]
        simp
      · have hS_eq : S = S'.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [S, hP]
          · intro j; simp [S, S']
        rw [if_neg (by simp [hP]), Nat.add_zero]
        change S'.card = S.card
        rw [hS_eq, hcard_map]
  rw [hL_count]

  refine Finset.card_bij
    (fun i _ => (i, decide (v = (L[i.val]).snd)))
    ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_cases hs : v = (L[i.val]).snd
    · simp [hs]
    · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
      rcases hi with h | h
      · exact h.symm
      · exact (hs h).elim
  · intro i₁ _ i₂ _ h
    exact (Prod.mk.inj h).1
  · intro ib hib
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hib
    refine ⟨ib.1, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases h2 : ib.2
      · rw [h2] at hib; simp at hib; exact Or.inl hib.symm
      · rw [h2] at hib; simp at hib; exact Or.inr hib.symm
    · ext
      · rfl
      · cases h2 : ib.2
        · rw [h2] at hib; simp at hib
          have hne : (L[ib.1.val]).fst ≠ (L[ib.1.val]).snd := (L[ib.1.val]).ne_ends
          simp [show v ≠ (L[ib.1.val]).snd from hib ▸ hne]
        · rw [h2] at hib; simp at hib
          simp [hib.symm]

private lemma exists_sink_of_nb_surplus {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (p y : V) (hpy : G.Adj p y) (hnot : s(p, y) ∉ edgeUnion L)
    (hsurp : (Finset.univ.filter (fun v : V => G.Adj p v ∧ endCount L v = 0)).card < endCount L y) :
    let StepRel : V → V → Prop := fun u w =>
      ∃ i : Fin L.length, (u = (L[i.val]).fst ∨ u = (L[i.val]).snd) ∧ IsFirstStepFrom (L[i.val]) p u w
    let HasSink : V → Prop := fun u =>
      ∃ i : Fin L.length, (u = (L[i.val]).fst ∨ u = (L[i.val]).snd) ∧ p ∉ (L[i.val]).walk.support
    ∃ u : V, Relation.ReflTransGen StepRel y u ∧ HasSink u := by
  classical
  intro StepRel HasSink
  let R : Finset V := Finset.univ.filter (fun v => Relation.ReflTransGen StepRel y v)
  have hyR : y ∈ R := by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Relation.ReflTransGen.refl
  have hR_ne_p : ∀ v ∈ R, v ≠ p := by
    intro v hv
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    induction hv with
    | refl => exact hpy.ne.symm
    | tail _ hstep _ =>
      rcases hstep with ⟨_, _, hfs⟩
      exact (isFirstStepFrom_ne hfs).1.symm
  have hR_adj_of_ne : ∀ v ∈ R, v ≠ y → G.Adj p v := by
    intro v hv hvy
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases Relation.ReflTransGen.cases_tail hv with rfl | ⟨u, _, hstep⟩
    · exact (hvy rfl).elim
    · rcases hstep with ⟨_, _, hfs⟩
      exact isFirstStepFrom_adj hfs
  by_contra hno_sink
  push Not at hno_sink
  let endV : Fin L.length × Bool → V := fun ib =>
    if ib.2 then (L[ib.1.val]).snd else (L[ib.1.val]).fst
  let E_R : Finset (Fin L.length × Bool) := Finset.univ.filter (fun ib => endV ib ∈ R)
  have hER_card : E_R.card = ∑ v ∈ R, endCount L v := by
    have hfib : E_R.card = ∑ v ∈ R, (E_R.filter (fun ib => endV ib = v)).card :=
      Finset.card_eq_sum_card_fiberwise (fun ib hib => (Finset.mem_filter.mp hib).2)
    rw [hfib]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [endCount_eq_card_endpoint_pairs L v]
    congr 1; ext ib
    simp only [E_R, Finset.mem_filter, Finset.mem_univ, true_and, endV]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hv, h⟩⟩
  have hstep_ex : ∀ ib : {x // x ∈ E_R},
      ∃ w : {v // v ∈ R.erase y}, IsFirstStepFrom (L[ib.val.1.val]) p (endV ib.val) w.val := by
    intro ib
    have hvR : endV ib.val ∈ R := (Finset.mem_filter.mp ib.property).2
    have hend : endV ib.val = (L[ib.val.1.val]).fst ∨ endV ib.val = (L[ib.val.1.val]).snd := by
      cases h2 : ib.val.2 <;> simp [endV, h2]
    have hp_in : p ∈ (L[ib.val.1.val]).walk.support := by
      by_contra hnot_p
      exact hno_sink (endV ib.val) (Finset.mem_filter.mp hvR).2 ⟨ib.val.1, hend, hnot_p⟩
    have hne_p : p ≠ endV ib.val := (hR_ne_p _ hvR).symm
    obtain ⟨w, hfs⟩ := exists_isFirstStepFrom (L[ib.val.1.val]) hend hp_in hne_p
    have hwR : w ∈ R := by
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hvR ⊢
      exact Relation.ReflTransGen.tail hvR ⟨ib.val.1, hend, hfs⟩
    have hwy : w ≠ y := by
      intro hwy; subst hwy
      have hm : s(p, w) ∈ (L[ib.val.1.val]).walk.toSubgraph.edgeSet := isFirstStepFrom_edge_mem hfs
      exact hnot (Set.mem_iUnion₂.mpr ⟨L[ib.val.1.val], List.getElem_mem _, hm⟩)
    exact ⟨⟨w, Finset.mem_erase.mpr ⟨hwy, hwR⟩⟩, hfs⟩
  choose target htarget using hstep_ex
  have htarget_inj : Function.Injective target := by
    intro ib₁ ib₂ heq
    have hfs₁ := htarget ib₁
    have hfs₂ := htarget ib₂
    rw [heq] at hfs₁
    have hm₁ : s(p, (target ib₂).val) ∈ (L[ib₁.val.1.val]).walk.toSubgraph.edgeSet :=
      isFirstStepFrom_edge_mem hfs₁
    have hm₂ : s(p, (target ib₂).val) ∈ (L[ib₂.val.1.val]).walk.toSubgraph.edgeSet :=
      isFirstStepFrom_edge_mem hfs₂
    have hi_eq : ib₁.val.1 = ib₂.val.1 := by
      by_contra hne
      have hdisj : Disjoint (L[ib₁.val.1.val]).walk.toSubgraph.edgeSet
          (L[ib₂.val.1.val]).walk.toSubgraph.edgeSet := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hL ib₁.val.1.val ib₂.val.1.val
            ib₁.val.1.isLt ib₂.val.1.isLt hlt
        · exact (List.pairwise_iff_getElem.mp hL ib₂.val.1.val ib₁.val.1.val
            ib₂.val.1.isLt ib₁.val.1.isLt hgt).symm
      exact Set.disjoint_left.mp hdisj hm₁ hm₂
    have hfs₁' : IsFirstStepFrom (L[ib₂.val.1.val]) p (endV ib₁.val) (target ib₂).val := by
      simpa [hi_eq] using hfs₁
    have hend_eq : endV ib₁.val = endV ib₂.val := isFirstStepFrom_same_path_eq hfs₁' hfs₂
    ext
    · exact congrArg Fin.val hi_eq
    · cases hb1 : ib₁.val.2 <;> cases hb2 : ib₂.val.2
      · rfl
      · simp only [endV, hb1, hb2, Bool.false_eq_true, ↓reduceIte, hi_eq] at hend_eq
        exact ((L[ib₂.val.1.val]).ne_ends hend_eq).elim
      · simp only [endV, hb1, hb2, Bool.false_eq_true, ↓reduceIte, hi_eq] at hend_eq
        exact ((L[ib₂.val.1.val]).ne_ends hend_eq.symm).elim
      · rfl
  have hupper : ∑ v ∈ R, endCount L v ≤ R.card - 1 := by
    have hc := Fintype.card_le_of_injective target htarget_inj
    simp only [Fintype.card_coe] at hc
    rw [← hER_card]
    calc E_R.card ≤ (R.erase y).card := hc
      _ = R.card - 1 := Finset.card_erase_of_mem hyR
  let Z_p := Finset.univ.filter (fun v : V => G.Adj p v ∧ endCount L v = 0)
  let Z_R := R.filter (fun v : V => endCount L v = 0)
  have hZR_sub : Z_R ⊆ Z_p := by
    intro v hv
    simp only [Z_R, Finset.mem_filter] at hv
    have hvy : v ≠ y := by intro h; subst h; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hR_adj_of_ne v hv.1 hvy, hv.2⟩
  have hZR_lt : Z_R.card < endCount L y := lt_of_le_of_lt (Finset.card_le_card hZR_sub) hsurp
  have hy_not_ZR : y ∉ Z_R := by intro hm; simp only [Z_R, Finset.mem_filter] at hm; omega
  let R_pos := R \ insert y Z_R
  have hsub_ins : insert y Z_R ⊆ R := by
    intro v hv; simp only [Finset.mem_insert] at hv
    rcases hv with rfl | hv; exact hyR; exact (Finset.mem_filter.mp hv).1
  have hR_card_split : R_pos.card + (Z_R.card + 1) = R.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hsub_ins
    rw [Finset.card_insert_of_notMem hy_not_ZR] at h1; exact h1
  have hsum_ge_pos : R_pos.card ≤ ∑ v ∈ R_pos, endCount L v := by
    calc R_pos.card = ∑ _v ∈ R_pos, 1 := by simp
      _ ≤ ∑ v ∈ R_pos, endCount L v := by
        refine Finset.sum_le_sum (fun v hv => ?_)
        simp only [R_pos, Finset.mem_sdiff, Finset.mem_insert, Z_R, Finset.mem_filter] at hv
        have hne0 : endCount L v ≠ 0 := fun h0 => hv.2 (Or.inr ⟨hv.1, h0⟩)
        omega
  have hdisj_y : Disjoint ({y} : Finset V) R_pos := by rw [Finset.disjoint_singleton_left]; simp [R_pos]
  have hsub_y_pos : {y} ∪ R_pos ⊆ R := by
    intro v hv; simp only [Finset.mem_union, Finset.mem_singleton] at hv
    rcases hv with rfl | hv; exact hyR; exact (Finset.mem_sdiff.mp hv).1
  have hlower : R.card ≤ ∑ v ∈ R, endCount L v := by
    have h1 : endCount L y + ∑ v ∈ R_pos, endCount L v ≤ ∑ v ∈ R, endCount L v := by
      have h2 := Finset.sum_le_sum_of_subset (f := fun v => endCount L v) hsub_y_pos
      rw [Finset.sum_union hdisj_y, Finset.sum_singleton] at h2; exact h2
    omega
  have hR_pos_card : 1 ≤ R.card := Finset.card_pos.mpr ⟨y, hyR⟩
  omega

private theorem absorb_uncovered_edge_of_nb_surplus {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (p y : V) (hpy : G.Adj p y) (hnot : s(p, y) ∉ edgeUnion L)
    (hsurp : (Finset.univ.filter (fun v : V => G.Adj p v ∧ endCount L v = 0)).card < endCount L y) :
    ∃ L' : List (PathPiece G),
      L'.length = L.length ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = insert s(p, y) (edgeUnion L) ∧
      endCount L' p = endCount L p + 1 ∧
      endCount L' y + 1 = endCount L y ∧
      (∀ v : V, v ≠ p → v ≠ y → endCount L' v = endCount L v) := by
  classical
  let StepRel : V → V → Prop := fun u w =>
    ∃ i : Fin L.length, (u = (L[i.val]).fst ∨ u = (L[i.val]).snd) ∧ IsFirstStepFrom (L[i.val]) p u w
  obtain ⟨u, hreach, ⟨i_last, hu_end, hp_not_last⟩⟩ :=
    exists_sink_of_nb_surplus L hL p y hpy hnot hsurp
  obtain ⟨m, w, hw0, hwl, hw_inj, hw_step⟩ := exists_simple_chain_of_reflTransGen StepRel hreach
  have hw_ne_p : ∀ k : Fin (m + 1), w k ≠ p := by
    intro k
    by_cases hk : k.val = 0
    · have : k = 0 := Fin.ext hk; rw [this, hw0]; exact hpy.ne.symm
    · have hlt : k.val - 1 < m := by omega
      rcases hw_step ⟨k.val - 1, hlt⟩ with ⟨_, _, hfs⟩
      have hks : (⟨k.val - 1, hlt⟩ : Fin m).succ = k := by ext; simp only [Fin.val_succ]; omega
      rw [hks] at hfs
      exact (isFirstStepFrom_ne hfs).1.symm
  choose idx_step hend_step hfs_step using hw_step
  let idx : Fin (m + 1) → Fin L.length := fun k =>
    if h : k.val < m then idx_step ⟨k.val, h⟩ else i_last
  have hL_cast : ∀ i : Fin m, L[(idx i.castSucc).val] = L[(idx_step i).val] := fun i => by
    congr 1; simp [idx, i.isLt]
  have hL_last : L[(idx (Fin.last m)).val] = L[i_last.val] := by
    congr 1; simp [idx, Fin.last]
  have hw_ends : ∀ k : Fin (m + 1), w k = (L[idx k]).fst ∨ w k = (L[idx k]).snd := by
    intro k
    by_cases hk : k.val < m
    · let i : Fin m := ⟨k.val, hk⟩
      have hk_eq : k = i.castSucc := by ext; rfl
      rw [hk_eq]
      change w i.castSucc = (L[(idx i.castSucc).val]).fst ∨ w i.castSucc = (L[(idx i.castSucc).val]).snd
      rw [hL_cast i]; exact hend_step i
    · have hk_eq : k = Fin.last m := by ext; simp [Fin.last]; omega
      rw [hk_eq, hwl]
      change u = (L[(idx (Fin.last m)).val]).fst ∨ u = (L[(idx (Fin.last m)).val]).snd
      rw [hL_last]; exact hu_end
  have hpy' : G.Adj p (w 0) := by rwa [hw0]
  have hnot' : s(p, w 0) ∉ edgeUnion L := by rwa [hw0]
  have hsteps' : ∀ i : Fin m, IsFirstStepFrom (L[idx i.castSucc]) p (w i.castSucc) (w i.succ) := fun i => by
    change IsFirstStepFrom (L[(idx i.castSucc).val]) p (w i.castSucc) (w i.succ)
    rw [hL_cast i]; exact hfs_step i
  have hlast' : p ∉ (L[idx (Fin.last m)]).walk.support := by
    change p ∉ (L[(idx (Fin.last m)).val]).walk.support
    rw [hL_last]; exact hp_not_last
  obtain ⟨L', hL'_len, hL'_pd, hL'_u, hL'_p, hL'_w0, hL'_o⟩ :=
    absorb_chain m L hL p w idx hw_inj hw_ne_p hpy' hnot' hw_ends hsteps' hlast'
  rw [hw0] at hL'_u hL'_w0 hL'_o
  exact ⟨L', hL'_len, hL'_pd, hL'_u, hL'_p, hL'_w0, hL'_o⟩

private lemma degree_delSingle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (hab : G.Adj a b)
    [DecidableRel (delEdges G {s(a, b)}).Adj] :
    (delEdges G {s(a, b)}).degree a + 1 = G.degree a ∧
    (delEdges G {s(a, b)}).degree b + 1 = G.degree b ∧
    (∀ v : V, v ≠ a → v ≠ b → (delEdges G {s(a, b)}).degree v = G.degree v) := by
  let H := delEdges G {s(a, b)}
  have hnb_a : G.neighborFinset a = insert b (H.neighborFinset a) := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert]
    change G.Adj a w ↔ w = b ∨ G.Adj a w ∧ s(a, w) ∉ ({s(a, b)} : Set (Sym2 V))
    simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or]
    constructor
    · intro haw
      by_cases hwb : w = b
      · exact Or.inl hwb
      · exact Or.inr ⟨haw, fun h => hwb h.2, fun h => hab.ne h.1⟩
    · rintro (rfl | ⟨haw, _⟩); exact hab; exact haw
  have hb_not_Ha : b ∉ H.neighborFinset a := by
    rw [mem_neighborFinset]; intro h; exact h.2 rfl
  have hnb_b : G.neighborFinset b = insert a (H.neighborFinset b) := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert]
    change G.Adj b w ↔ w = a ∨ G.Adj b w ∧ s(b, w) ∉ ({s(a, b)} : Set (Sym2 V))
    simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or]
    constructor
    · intro hbw
      by_cases hwa : w = a
      · exact Or.inl hwa
      · exact Or.inr ⟨hbw, fun h => hab.ne.symm h.1, fun h => hwa h.2⟩
    · rintro (rfl | ⟨hbw, _⟩); exact hab.symm; exact hbw
  have ha_not_Hb : a ∉ H.neighborFinset b := by
    rw [mem_neighborFinset]; intro h; exact h.2 Sym2.eq_swap
  refine ⟨?_, ?_, ?_⟩
  · change H.degree a + 1 = G.degree a
    rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree, hnb_a,
      Finset.card_insert_of_notMem hb_not_Ha]
  · change H.degree b + 1 = G.degree b
    rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree, hnb_b,
      Finset.card_insert_of_notMem ha_not_Hb]
  · intro v hva hvb
    change H.degree v = G.degree v
    rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
    congr 1; ext w
    simp only [mem_neighborFinset]
    change (G.Adj v w ∧ s(v, w) ∉ ({s(a, b)} : Set (Sym2 V))) ↔ G.Adj v w
    simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or]
    exact ⟨fun h => h.1, fun h => ⟨h, fun hc => hva hc.1, fun hc => hvb hc.1⟩⟩

private lemma evenVerts_delSingle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (hab : G.Adj a b)
    (ha_ev : Even (G.degree a)) (hb_ev : Even (G.degree b))
    [DecidableRel (delEdges G {s(a, b)}).Adj] :
    evenVerts (delEdges G {s(a, b)}) =
      evenVerts G \ {a, b} := by
  let H := delEdges G {s(a, b)}
  obtain ⟨hda, hdb, hdo⟩ := degree_delSingle G hab
  change H.degree a + 1 = G.degree a at hda
  change H.degree b + 1 = G.degree b at hdb
  change ∀ v : V, v ≠ a → v ≠ b → H.degree v = G.degree v at hdo
  ext v
  simp only [evenVerts, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
  by_cases hva : v = a
  · subst hva; simp only [not_true_eq_false, false_and, and_false, iff_false]
    change ¬Even (H.degree v)
    rw [Nat.not_even_iff_odd]; rcases ha_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  · by_cases hvb : v = b
    · subst hvb; simp only [not_true_eq_false, and_false, iff_false]
      change ¬Even (H.degree v)
      rw [Nat.not_even_iff_odd]; rcases hb_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    · simp only [hva, hvb, not_false_eq_true, and_self, and_true]
      change Even (H.degree v) ↔ Even (G.degree v)
      rw [hdo v hva hvb]

private theorem clean_absorb_single_edge_of_no_zero_nb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (hab : G.Adj a b)
    (ha_ev : Even (G.degree a)) (hb_ev : Even (G.degree b))
    [DecidableRel (delEdges G {s(a, b)}).Adj]
    {L₀ : List (PathPiece (delEdges G {s(a, b)}))}
    (hclean₀ : IsCleanDecomp (delEdges G {s(a, b)}) L₀)
    (hnb_pos : ∀ w : V, G.Adj b w → w ≠ a → 1 ≤ endCount L₀ w) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      L.length = L₀.length ∧
      endCount L b = 2 ∧
      endCount L a = 0 ∧
      (∀ v : V, v ≠ a → v ≠ b → endCount L v = endCount L₀ v) := by
  let H := delEdges G {s(a, b)}
  obtain ⟨hda, hdb, hdo⟩ := degree_delSingle G hab
  change H.degree a + 1 = G.degree a at hda
  change H.degree b + 1 = G.degree b at hdb
  change ∀ v : V, v ≠ a → v ≠ b → H.degree v = G.degree v at hdo
  have hH_odd_a : Odd (H.degree a) := by rcases ha_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hH_odd_b : Odd (H.degree b) := by rcases hb_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hle : H ≤ G := delEdges_le G {s(a, b)}
  let L₁ : List (PathPiece G) := L₀.map (PathPiece.map (homLe hle) (homLe_injective hle))
  have hL₁_len : L₁.length = L₀.length := List.length_map _
  have hL₁_disj : PairwiseEdgeDisj L₁ := hclean₀.1.1.map (homLe hle) (homLe_injective hle)
  have hL₁_u : edgeUnion L₁ = G.edgeSet \ {s(a, b)} := by
    rw [edgeUnion_map (homLe hle) (homLe_injective hle), hclean₀.1.2]
    ext e; simp only [Set.mem_image, H, delEdges_edgeSet, Set.mem_sdiff]
    constructor
    · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ x y => exact he'
    · intro he; induction e using Sym2.ind with | _ x y => exact ⟨s(x, y), he, by simp [homLe]⟩
  have hL₁_ec : ∀ v : V, endCount L₁ v = endCount L₀ v := fun v =>
    endCount_map_apply (homLe hle) (homLe_injective hle) L₀ v
  have hL₁_eca : endCount L₁ a = 1 := by rw [hL₁_ec]; exact hclean₀.2.1 a hH_odd_a
  have hL₁_ecb : endCount L₁ b = 1 := by rw [hL₁_ec]; exact hclean₀.2.1 b hH_odd_b
  have hnot_ba : s(b, a) ∉ edgeUnion L₁ := by
    rw [hL₁_u]; simp [Sym2.eq_swap]
  have hZ_empty : Finset.univ.filter (fun v : V => G.Adj b v ∧ endCount L₁ v = 0) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    by_cases hva : v = a
    · subst v; omega
    · have := hnb_pos v hv.1 hva; rw [hL₁_ec] at hv; omega
  have hsurp : (Finset.univ.filter (fun v : V => G.Adj b v ∧ endCount L₁ v = 0)).card < endCount L₁ a := by
    rw [hZ_empty, Finset.card_empty, hL₁_eca]; omega
  obtain ⟨L, hL_len, hL_disj, hL_u, hL_ecb, hL_eca, hL_ecO⟩ :=
    absorb_uncovered_edge_of_nb_surplus L₁ hL₁_disj b a hab.symm hnot_ba hsurp
  refine ⟨L, ⟨⟨hL_disj, ?_⟩, ?_, ?_⟩, by omega, by omega, by omega, ?_⟩
  · rw [hL_u, hL₁_u]; ext e
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨he, _⟩)
      · exact hab.symm
      · exact he
    · intro he
      by_cases hba : e = s(b, a)
      · exact Or.inl hba
      · exact Or.inr ⟨he, by rwa [Sym2.eq_swap]⟩
  · intro v hv_odd
    have hva : v ≠ a := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ ha_ev)
    have hvb : v ≠ b := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hb_ev)
    rw [hL_ecO v hvb hva, hL₁_ec]
    exact hclean₀.2.1 v (by rwa [hdo v hva hvb])
  · intro v hv_ev
    by_cases hvb : v = b
    · subst v; exact Or.inr (by omega)
    · by_cases hva : v = a
      · subst v; exact Or.inl (by omega)
      · rw [hL_ecO v hvb hva, hL₁_ec]
        exact hclean₀.2.2 v (by rwa [hdo v hva hvb])
  · intro v hva hvb
    rw [hL_ecO v hvb hva, hL₁_ec]

private theorem clean_even_g_two_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (heven : Even (Fintype.card V))
    {e f : V} (hef : e ≠ f)
    (heq : evenVerts H = {e, f})
    (he_pos : 0 < H.degree e) :
    ∃ L : List (PathPiece H),
      IsCleanDecomp H L ∧
      L.length ≤ Fintype.card V / 2 ∧
      endCount L e = 2 ∧
      endCount L f = 0 := by
  have he_ev : Even (H.degree e) :=
    (Finset.mem_filter.mp (show e ∈ evenVerts H by rw [heq]; simp)).2
  have hf_ev : Even (H.degree f) :=
    (Finset.mem_filter.mp (show f ∈ evenVerts H by rw [heq]; simp)).2
  have hapex : IsApexEvenForest H e := by
    intro v c hc
    have hpos : 0 < c.length := by have := hc.three_le_length; omega
    have hadj := c.adj_getVert_succ hpos
    have h0 : c.getVert 0 ∈ ({e, f} : Finset V) :=
      heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.2.1⟩
    have h1 : c.getVert 1 ∈ ({e, f} : Finset V) :=
      heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.2.2.1⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
    have h0f : c.getVert 0 = f := h0.resolve_left hadj.2.2.2.1
    have h1f : c.getVert 1 = f := h1.resolve_left hadj.2.2.2.2
    exact hadj.1.ne (h0f.trans h1f.symm)
  obtain ⟨L, hcl, he2, hbound⟩ := apex_forest_clean_decomp H he_ev he_pos hapex
  have her_card : ((Finset.univ.filter (fun u : V => Even (H.degree u))).erase e).card = 1 := by
    change ((evenVerts H).erase e).card = 1
    rw [heq, Finset.erase_insert (by simp [hef]), Finset.card_singleton]
  have hsup_er0 : ((evenSupport H L).erase e).card = 0 := by omega
  have hsup_er_empty : (evenSupport H L).erase e = ∅ := Finset.card_eq_zero.mp hsup_er0
  have hf_not_sup : f ∉ evenSupport H L := fun hf_in =>
    Finset.notMem_empty f (hsup_er_empty ▸ Finset.mem_erase.mpr ⟨hef.symm, hf_in⟩)
  have hf0 : endCount L f = 0 := by
    rcases hcl.2.2 f hf_ev with h0 | h2
    · exact h0
    · exact (hf_not_sup (mem_evenSupport.mpr ⟨hf_ev, h2⟩)).elim
  have hsup_le1 : (evenSupport H L).card ≤ 1 := by
    have h1 := Finset.card_erase_add_one (mem_evenSupport.mpr ⟨he_ev, he2⟩)
    omega
  have h2len := two_mul_length_of_clean hcl
  have htot := card_odd_add_even H
  have hev_card : (Finset.univ.filter (fun v : V => Even (H.degree v))).card = 2 := by
    change (evenVerts H).card = 2
    rw [heq, Finset.card_pair hef]
  rcases heven with ⟨m, hm⟩
  exact ⟨L, hcl, by omega, he2, hf0⟩

private theorem clean_even_g_four_of_universal_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {a b c d : V}
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hab : H.Adj a b) (hac : H.Adj a c) (had : H.Adj a d)
    (heq : evenVerts H = {a, b, c, d}) :
    ∃ L : List (PathPiece H),
      IsCleanDecomp H L ∧
      L.length ≤ Fintype.card V / 2 ∧
      endCount L a = 2 := by
  classical
  have ha_ev : Even (H.degree a) := (Finset.mem_filter.mp (show a ∈ evenVerts H by rw [heq]; simp)).2
  have hb_ev : Even (H.degree b) := (Finset.mem_filter.mp (show b ∈ evenVerts H by rw [heq]; simp)).2
  have hc_ev : Even (H.degree c) := (Finset.mem_filter.mp (show c ∈ evenVerts H by rw [heq]; simp)).2
  have hd_ev : Even (H.degree d) := (Finset.mem_filter.mp (show d ∈ evenVerts H by rw [heq]; simp)).2
  let B : Finset V := {b, c, d}
  have hB_card : B.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  have hB_adj : ∀ x ∈ B, H.Adj a x := by
    intro x hx; simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl; exact hab; exact hac; exact had
  let S := starEdges a B
  let H₀ := delEdges H S
  obtain ⟨hda, hdb, hdo⟩ := degree_delStar_finset H a B hB_adj
  change H₀.degree a + B.card = H.degree a at hda
  change ∀ x ∈ B, H₀.degree x + 1 = H.degree x at hdb
  change ∀ v : V, v ≠ a → v ∉ B → H₀.degree v = H.degree v at hdo
  have hH₀_odd : ∀ v : V, Odd (H₀.degree v) := by
    intro v
    by_cases hva : v = a
    · subst v; rcases ha_ev with ⟨k, hk⟩; exact ⟨k - 2, by omega⟩
    · by_cases hvB : v ∈ B
      · have h1 := hdb v hvB
        have hv_ev : Even (H.degree v) := by
          simp only [B, Finset.mem_insert, Finset.mem_singleton] at hvB
          rcases hvB with rfl | rfl | rfl; exact hb_ev; exact hc_ev; exact hd_ev
        rcases hv_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      · rw [hdo v hva hvB, ← Nat.not_even_iff_odd]
        intro hv_ev
        have hm : v ∈ ({a, b, c, d} : Finset V) :=
          heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact hva rfl
        · exact hvB (by simp [B])
        · exact hvB (by simp [B])
        · exact hvB (by simp [B])
  obtain ⟨L₀, ⟨hL₀_disj, hL₀_u⟩, hL₀_len, hL₀_ec⟩ := lovasz_all_odd_list H₀ hH₀_odd
  have hle : H₀ ≤ H := delEdges_le H S
  let L : List (PathPiece H) := L₀.map (PathPiece.map (homLe hle) (homLe_injective hle))
  have hL_len : L.length = L₀.length := List.length_map _
  have hL_disj : PairwiseEdgeDisj L := hL₀_disj.map (homLe hle) (homLe_injective hle)
  have hL_u : edgeUnion L = H.edgeSet \ S := by
    rw [edgeUnion_map (homLe hle) (homLe_injective hle), hL₀_u]
    ext e; simp only [Set.mem_image, H₀, delEdges_edgeSet, Set.mem_sdiff]
    constructor
    · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ x y => exact he'
    · intro he; induction e using Sym2.ind with | _ x y => exact ⟨s(x, y), he, by simp [homLe]⟩
  have hL_ec : ∀ v : V, endCount L v = 1 := fun v => by
    change endCount (L₀.map (PathPiece.map (homLe hle) (homLe_injective hle))) ((homLe hle) v) = 1
    rw [endCount_map_apply (homLe hle) (homLe_injective hle) L₀ v, hL₀_ec v]
  have hB_not : ∀ x ∈ B, s(a, x) ∉ edgeUnion L := by
    intro x hx hm; rw [hL_u] at hm; exact hm.2 ⟨x, hx, rfl⟩
  obtain ⟨A, L₁, hA_sub, hA_card, hL₁_len, hL₁_disj, hL₁_u, hL₁_eca, hL₁_ecA, hL₁_ecO⟩ :=
    phase1_absorb_subset L hL_disj a B hB_adj hB_not (fun v _ => by rw [hL_ec]) 2 (by rw [hB_card])
  have hBA_card : (B \ A).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card hA_sub; omega
  obtain ⟨d', hd'_eq⟩ := Finset.card_eq_one.mp hBA_card
  have hd'_mem : d' ∈ B \ A := by rw [hd'_eq]; exact Finset.mem_singleton_self d'
  have hd'_B : d' ∈ B := (Finset.mem_sdiff.mp hd'_mem).1
  have hd'_notA : d' ∉ A := (Finset.mem_sdiff.mp hd'_mem).2
  have had' : H.Adj a d' := hB_adj d' hd'_B
  have hnot_d'a : s(d', a) ∉ edgeUnion L₁ := by
    intro hm; rw [hL₁_u] at hm
    rcases hm with hmL | ⟨x, hxA, heq_e⟩
    · rw [Sym2.eq_swap] at hmL; exact hB_not d' hd'_B hmL
    · rw [Sym2.eq_iff] at heq_e
      rcases heq_e with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact had'.ne.symm h1
      · exact hd'_notA (h2 ▸ hxA)
  have hL₁_eca_eq : endCount L₁ a = 3 := by rw [hL₁_eca, hL_ec]
  have hL₁_ecd' : endCount L₁ d' = 1 := by rw [hL₁_ecO d' had'.ne.symm hd'_notA, hL_ec]
  have hZ_sub : Finset.univ.filter (fun v : V => H.Adj d' v ∧ endCount L₁ v = 0) ⊆ A := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    by_contra hvA
    by_cases hva : v = a
    · subst v; omega
    · rw [hL₁_ecO v hva hvA, hL_ec] at hv; omega
  have hsurp : (Finset.univ.filter (fun v : V => H.Adj d' v ∧ endCount L₁ v = 0)).card < endCount L₁ a := by
    calc (Finset.univ.filter (fun v : V => H.Adj d' v ∧ endCount L₁ v = 0)).card
        ≤ A.card := Finset.card_le_card hZ_sub
      _ = 2 := hA_card
      _ < 3 := by omega
      _ = endCount L₁ a := hL₁_eca_eq.symm
  obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_u, hL₂_ecd', hL₂_eca, hL₂_ecO⟩ :=
    absorb_uncovered_edge_of_nb_surplus L₁ hL₁_disj d' a had'.symm hnot_d'a hsurp
  have hB_eq : B = insert d' A := by
    ext x; constructor
    · intro hx; by_cases hxA : x ∈ A
      · exact Finset.mem_insert_of_mem hxA
      · have hxBA : x ∈ B \ A := Finset.mem_sdiff.mpr ⟨hx, hxA⟩
        rw [hd'_eq, Finset.mem_singleton] at hxBA; rw [hxBA]; exact Finset.mem_insert_self _ _
    · intro hx; rcases Finset.mem_insert.mp hx with rfl | hxA; exact hd'_B; exact hA_sub hxA
  refine ⟨L₂, ⟨⟨hL₂_disj, ?_⟩, ?_, ?_⟩, by omega, by omega⟩
  · rw [hL₂_u, hL₁_u, hL_u]
    ext e; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, S, starEdges]
    constructor
    · rintro (rfl | ⟨he, _⟩ | ⟨x, hxA, rfl⟩)
      · exact had'.symm
      · exact he
      · exact hB_adj x (hA_sub hxA)
    · intro he
      by_cases hS : ∃ x ∈ B, e = s(a, x)
      · rcases hS with ⟨x, hxB, rfl⟩
        rw [hB_eq, Finset.mem_insert] at hxB
        rcases hxB with rfl | hxA
        · exact Or.inl Sym2.eq_swap
        · exact Or.inr (Or.inr ⟨x, hxA, rfl⟩)
      · exact Or.inr (Or.inl ⟨he, hS⟩)
  · intro v hv_odd
    have hva : v ≠ a := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ ha_ev)
    have hvB : v ∉ B := fun hm => by
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact (Nat.not_even_iff_odd.mpr hv_odd) hb_ev
      · exact (Nat.not_even_iff_odd.mpr hv_odd) hc_ev
      · exact (Nat.not_even_iff_odd.mpr hv_odd) hd_ev
    have hvd' : v ≠ d' := fun h => hvB (h ▸ hd'_B)
    have hvA : v ∉ A := fun h => hvB (hA_sub h)
    rw [hL₂_ecO v hvd' hva, hL₁_ecO v hva hvA, hL_ec]
  · intro v hv_ev
    by_cases hva : v = a
    · subst v; exact Or.inr (by omega)
    · by_cases hvd' : v = d'
      · subst v; exact Or.inr (by omega)
      · by_cases hvA : v ∈ A
        · rw [hL₂_ecO v hvd' hva]
          have := hL₁_ecA v hvA; rw [hL_ec] at this; exact Or.inl (by omega)
        · exfalso
          have hm : v ∈ ({a, b, c, d} : Finset V) :=
            heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
          have hvB : v ∈ B := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl | rfl
            · exact (hva rfl).elim
            · exact by simp [B]
            · exact by simp [B]
            · exact by simp [B]
          rw [hB_eq, Finset.mem_insert] at hvB
          rcases hvB with rfl | h; exact hvd' rfl; exact hvA h

private theorem clean_even_g_four_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (heven : Even (Fintype.card V))
    {v x y z : V}
    (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (heq : evenVerts H = {v, x, y, z})
    (hv_pos : 0 < H.degree v)
    (hnot_k3_iso : ¬(H.Adj x y ∧ H.Adj y z ∧ H.Adj x z ∧ ¬H.Adj v x ∧ ¬H.Adj v y ∧ ¬H.Adj v z)) :
    ∃ L : List (PathPiece H),
      IsCleanDecomp H L ∧
      L.length ≤ Fintype.card V / 2 ∧
      endCount L v = 2 := by
  classical
  have hv_ev : Even (H.degree v) := (Finset.mem_filter.mp (show v ∈ evenVerts H by rw [heq]; simp)).2
  by_cases htri : H.Adj x y ∧ H.Adj y z ∧ H.Adj x z
  · have hnb_v : H.Adj v x ∨ H.Adj v y ∨ H.Adj v z := by
      by_contra hnone; push Not at hnone
      exact hnot_k3_iso ⟨htri.1, htri.2.1, htri.2.2, hnone.1, hnone.2.1, hnone.2.2⟩
    by_cases hall : H.Adj v x ∧ H.Adj v y ∧ H.Adj v z
    · exact clean_even_g_four_of_universal_choose_two H hxy hxz hyz hall.1 hall.2.1 hall.2.2 heq
    · have hex_abc : ∃ a b c : V,
          a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c ∧
          evenVerts H = {v, a, b, c} ∧
          H.Adj v a ∧ ¬H.Adj v c ∧ H.Adj b c := by
        by_cases hvx_a : H.Adj v x
        · by_cases hvy_a : H.Adj v y
          · have hvz_n : ¬H.Adj v z := fun h => hall ⟨hvx_a, hvy_a, h⟩
            exact ⟨x, y, z, hxy, hxz, hyz, hvx, hvy, hvz, heq, hvx_a, hvz_n, htri.2.1⟩
          · exact ⟨x, z, y, hxz, hxy, hyz.symm, hvx, hvz, hvy,
              by rw [heq]; ext u; simp [or_comm],
              hvx_a, hvy_a, htri.2.1.symm⟩
        · rcases hnb_v with h | hvy_a | hvz_a
          · exact (hvx_a h).elim
          · exact ⟨y, z, x, hyz, hxy.symm, hxz.symm, hvy, hvz, hvx,
              by rw [heq]; ext u; simp [or_comm, or_left_comm],
              hvy_a, hvx_a, htri.2.2.symm⟩
          · exact ⟨z, y, x, hyz.symm, hxz.symm, hxy.symm, hvz, hvy, hvx,
              by rw [heq]; ext u; simp [or_comm, or_left_comm],
              hvz_a, hvx_a, htri.1.symm⟩
      obtain ⟨a, b, c, hab, hac, hbc, hva, hvb, hvc, heq', hva_adj, hvc_not, hbc_adj⟩ := hex_abc
      have ha_ev' : Even (H.degree a) := (Finset.mem_filter.mp (show a ∈ evenVerts H by rw [heq']; simp)).2
      let H' := delEdges H {s(a, v)}
      have hev_H' : evenVerts H' = {b, c} := by
        rw [evenVerts_delSingle H hva_adj.symm ha_ev' hv_ev, heq']
        ext u
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, h1, h2⟩
          · exact (h2 rfl).elim
          · exact (h1 rfl).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hab.symm, hvb.symm⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hac.symm, hvc.symm⟩
      have hb_adj_H' : H'.Adj b c := by
        refine ⟨hbc_adj, ?_⟩
        simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or]
        exact ⟨fun h => hab h.1.symm, fun h => hvb h.1.symm⟩
      have hb_pos_H' : 0 < H'.degree b := by
        rw [← H'.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨c, (mem_neighborFinset H' b c).mpr hb_adj_H'⟩
      obtain ⟨L₀, hcl₀, hlen₀, hb2, hc0⟩ :=
        clean_even_g_two_choose_two H' heven hbc hev_H' hb_pos_H'
      have hnb_pos : ∀ w : V, H.Adj v w → w ≠ a → 1 ≤ endCount L₀ w := by
        intro w hvw hwa
        by_cases hwb : w = b
        · subst w; omega
        · by_cases hwc : w = c
          · subst w; exact (hvc_not hvw).elim
          · have hw_odd : Odd (H'.degree w) := by
              rw [← Nat.not_even_iff_odd]; intro hw_ev
              have hm : w ∈ ({b, c} : Finset V) :=
                hev_H' ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_ev⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl; exact hwb rfl; exact hwc rfl
            rw [hcl₀.2.1 w hw_odd]
      obtain ⟨L, hcl, hlen, hv2, _, _⟩ :=
        clean_absorb_single_edge_of_no_zero_nb H hva_adj.symm ha_ev' hv_ev hcl₀ hnb_pos
      exact ⟨L, hcl, by omega, hv2⟩
  · have hapex : IsApexEvenForest H v := by
      intro u p hp
      have hlen : 3 ≤ p.length := hp.three_le_length
      have hsup_sub : ∀ w ∈ p.support, w = x ∨ w = y ∨ w = z := by
        intro w hw
        have hedge : ∃ w', (evenSubgraphMinus H v).Adj w w' := by
          cases hp_eq : p with
          | nil => rw [hp_eq] at hlen; simp at hlen
          | @cons a b c hab q =>
            rw [hp_eq, Walk.support_cons, List.mem_cons] at hw
            rcases hw with rfl | hwq
            · exact ⟨b, hab⟩
            · have hq_ne : ¬q.Nil := by
                intro hqn
                have h0 : q.length = 0 := by cases q with | nil => rfl | cons _ _ => cases hqn
                rw [hp_eq, Walk.length_cons, h0] at hlen; omega
              clear hp hlen hp_eq hab p
              induction q with
              | nil => exact (hq_ne Walk.Nil.nil).elim
              | @cons d e f hde r ihr =>
                rw [Walk.support_cons, List.mem_cons] at hwq
                rcases hwq with rfl | hwr
                · exact ⟨e, hde⟩
                · cases r with
                  | nil =>
                    rw [Walk.support_nil, List.mem_singleton] at hwr
                    subst hwr; exact ⟨d, hde.symm⟩
                  | cons h1 h2 =>
                    exact ihr hwr (fun hn => by cases hn)
        rcases hedge with ⟨w', hww'⟩
        have hw_ev : Even (H.degree w) := hww'.2.1
        have hw_ne_v : w ≠ v := hww'.2.2.2.1
        have hm : w ∈ ({v, x, y, z} : Finset V) :=
          heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_ev⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | h; exact (hw_ne_v rfl).elim; exact h
      cases p with
      | nil => simp at hlen
      | @cons _ u₁ _ huu₁ q₁ =>
        cases q₁ with
        | nil => simp at hlen
        | @cons _ u₂ _ hu₁u₂ q₂ =>
          cases q₂ with
          | nil => simp at hlen
          | @cons _ u₃ _ hu₂u₃ q₃ =>
            have hu12 : u₁ ≠ u₂ := hu₁u₂.ne
            have huu1 : u ≠ u₁ := huu₁.ne
            have huu2 : u ≠ u₂ := by
              intro heq2; subst heq2
              have hnd_e := hp.edges_nodup
              simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd_e
              exact hnd_e.1 (Or.inl Sym2.eq_swap)
            have hsub3 : ∀ w ∈ [u, u₁, u₂], w = x ∨ w = y ∨ w = z := fun w hw =>
              hsup_sub w (by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                simp only [Walk.support_cons, List.mem_cons]
                rcases hw with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl)))
            have hu_mem := hsub3 u (by simp)
            have hu1_mem := hsub3 u₁ (by simp)
            have hu2_mem := hsub3 u₂ (by simp)
            have hu3_eq_u : u₃ = u := by
              by_contra hu3_ne
              have htail := hp.support_nodup
              simp only [Walk.support_cons, List.tail_cons] at htail
              have h1 := List.nodup_cons.mp htail
              have h2 := List.nodup_cons.mp h1.2
              have hu3_ne1 : u₃ ≠ u₁ := fun h => h1.1 (List.mem_cons_of_mem _ (h ▸ Walk.start_mem_support q₃))
              have hu3_ne2 : u₃ ≠ u₂ := fun h => h2.1 (h ▸ Walk.start_mem_support q₃)
              have hu3_mem : u₃ = x ∨ u₃ = y ∨ u₃ = z :=
                hsup_sub u₃ (by simp [Walk.support_cons])
              rcases hu_mem with rfl | rfl | rfl <;>
                rcases hu1_mem with rfl | rfl | rfl <;>
                rcases hu2_mem with rfl | rfl | rfl <;>
                rcases hu3_mem with rfl | rfl | rfl <;>
                simp_all
            subst u₃
            have e1 : H.Adj u u₁ := huu₁.1
            have e2 : H.Adj u₁ u₂ := hu₁u₂.1
            have e3 : H.Adj u₂ u := hu₂u₃.1
            rcases hu_mem with rfl | rfl | rfl <;>
              rcases hu1_mem with rfl | rfl | rfl <;>
              rcases hu2_mem with rfl | rfl | rfl <;>
              first
              | exact (huu1 rfl).elim
              | exact (huu2 rfl).elim
              | exact (hu12 rfl).elim
              | exact htri ⟨e1, e2, e3.symm⟩
              | exact htri ⟨e3.symm, e2.symm, e1⟩
              | exact htri ⟨e1.symm, e3.symm, e2⟩
              | exact htri ⟨e2, e3, e1.symm⟩
              | exact htri ⟨e3, e1, e2.symm⟩
              | exact htri ⟨e2.symm, e1.symm, e3⟩
    obtain ⟨L, hcl, hv2, hbd⟩ := apex_forest_clean_decomp H hv_ev hv_pos hapex
    have h2len := two_mul_length_of_clean hcl
    have htot := card_odd_add_even H
    have hv_in_sup : v ∈ evenSupport H L := mem_evenSupport.mpr ⟨hv_ev, hv2⟩
    have hv_in_ev : v ∈ Finset.univ.filter (fun u : V => Even (H.degree u)) := by simp [hv_ev]
    have hsup_card : (evenSupport H L).card = ((evenSupport H L).erase v).card + 1 :=
      (Finset.card_erase_add_one hv_in_sup).symm
    have hev_card : (Finset.univ.filter (fun u : V => Even (H.degree u))).card = 4 := by
      change (evenVerts H).card = 4
      rw [heq]
      rw [Finset.card_insert_of_notMem (by simp [hvx, hvy, hvz]),
          Finset.card_insert_of_notMem (by simp [hxy, hxz]),
          Finset.card_pair hyz]
    have herase_card : ((Finset.univ.filter (fun u : V => Even (H.degree u))).erase v).card = 3 := by
      have := Finset.card_erase_add_one hv_in_ev; omega
    rcases heven with ⟨m, hm⟩
    exact ⟨L, hcl, by omega, hv2⟩

private lemma min_deg_ge_two {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (v : W) : 2 ≤ B.degree v := by
  by_contra hlt
  push Not at hlt
  have hcard : 3 ≤ Fintype.card W := h2c.1
  have h1 : B.degree v ≤ 1 := by omega
  by_cases h0 : B.degree v = 0
  · obtain ⟨u, huv⟩ : ∃ u : W, u ≠ v := by
      by_contra hall; push Not at hall
      have hle : Fintype.card W ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => (hall a).trans (hall b).symm)
      omega
    obtain ⟨w, hwu, hwv⟩ : ∃ w : W, w ≠ u ∧ w ≠ v := by
      have hne : (Finset.univ.erase u |>.erase v).Nonempty := by
        rw [← Finset.card_pos]
        have h1 : (Finset.univ.erase u).card = Fintype.card W - 1 := by simp
        have h2 : ((Finset.univ.erase u).erase v).card = (Finset.univ.erase u).card - 1 :=
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)
        omega
      obtain ⟨w, hw⟩ := hne
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw
      exact ⟨w, hw.2, hw.1⟩
    have hconn := h2c.2.2 w
    obtain ⟨p⟩ := hconn ⟨v, hwv.symm⟩ ⟨u, hwu.symm⟩
    cases p with
    | nil => exact huv rfl
    | @cons _ b _ hadj _ =>
      have hdeg_pos : 0 < B.degree v := by
        rw [← B.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨b.val, (mem_neighborFinset B v b.val).mpr hadj⟩
      omega
  · have hdeg1 : B.degree v = 1 := by omega
    rw [← B.card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg1
    obtain ⟨u, hu⟩ := hdeg1
    have huv : B.Adj v u := (mem_neighborFinset B v u).mp (by rw [hu]; exact Finset.mem_singleton_self u)
    obtain ⟨w, hwu, hwv⟩ : ∃ w : W, w ≠ u ∧ w ≠ v := by
      have hne : (Finset.univ.erase u |>.erase v).Nonempty := by
        rw [← Finset.card_pos]
        have h1 : (Finset.univ.erase u).card = Fintype.card W - 1 := by simp
        have h2 : ((Finset.univ.erase u).erase v).card = (Finset.univ.erase u).card - 1 :=
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.ne, Finset.mem_univ v⟩)
        omega
      obtain ⟨w, hw⟩ := hne
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw
      exact ⟨w, hw.2, hw.1⟩
    have hconn := h2c.2.2 u
    obtain ⟨p⟩ := hconn ⟨v, huv.ne⟩ ⟨w, hwu⟩
    cases p with
    | nil => exact hwv rfl
    | @cons _ b _ hadj _ =>
      have hb_mem : b.val ∈ B.neighborFinset v := (mem_neighborFinset B v b.val).mpr hadj
      rw [hu, Finset.mem_singleton] at hb_mem
      exact b.property hb_mem

private lemma two_mul_evenSupport_add_odd_eq {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    {L : List (PathPiece B)} (hclean : IsCleanDecomp B L) :
    2 * (evenSupport B L).card + (Fintype.card W - (evenVerts B).card) =
      2 * L.length := by
  classical
  have hsum := sum_endCount_eq_two_mul_length L
  set E := evenVerts B
  set O := Finset.univ \ E
  have hsplit : ∑ v : W, endCount L v = (∑ v ∈ E, endCount L v) + (∑ v ∈ O, endCount L v) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff)]
    have hu : E ∪ O = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ E)
    rw [hu]
  have hO_sum : ∑ v ∈ O, endCount L v = O.card := by
    have h1 : ∀ v ∈ O, endCount L v = 1 := fun v hv => by
      have hnotE : v ∉ E := (Finset.mem_sdiff.mp hv).2
      have hodd : Odd (B.degree v) := by
        rw [← Nat.not_even_iff_odd]
        intro hev; exact hnotE (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hev⟩)
      exact hclean.2.1 v hodd
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hE_sum : ∑ v ∈ E, endCount L v = 2 * (evenSupport B L).card := by
    have hsub : evenSupport B L ⊆ E := fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, (mem_evenSupport.mp hv).1⟩
    rw [← Finset.sum_sdiff hsub]
    have hzero : ∑ v ∈ E \ evenSupport B L, endCount L v = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      have hvE := (Finset.mem_sdiff.mp hv).1
      have hvNot := (Finset.mem_sdiff.mp hv).2
      have hev : Even (B.degree v) := (Finset.mem_filter.mp hvE).2
      rcases hclean.2.2 v hev with h0 | h2
      · exact h0
      · exfalso; exact hvNot (mem_evenSupport.mpr ⟨hev, h2⟩)
    have htwo : ∑ v ∈ evenSupport B L, endCount L v = 2 * (evenSupport B L).card := by
      have h2 : ∀ v ∈ evenSupport B L, endCount L v = 2 := fun v hv => (mem_evenSupport.mp hv).2
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hO_card : O.card = Fintype.card W - E.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ E), Finset.card_univ]
  omega

private lemma two_mul_evenSupport_le_of_clean_len {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (heven : Even (Fintype.card W))
    {L : List (PathPiece B)} (hclean : IsCleanDecomp B L)
    (hlen : L.length ≤ Fintype.card W / 2) :
    2 * (evenSupport B L).card ≤ (evenVerts B).card := by
  have h := two_mul_evenSupport_add_odd_eq hclean
  have hle : (evenVerts B).card ≤ Fintype.card W := by
    calc (evenVerts B).card ≤ (Finset.univ : Finset W).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card W := Finset.card_univ
  rcases heven with ⟨k, hk⟩
  omega

private theorem pTree_of_halfClean_twoConnected {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hHC : HalfClean B) :
    PTree B := by
  classical
  have hpos_ev : ∀ v : W, Even (B.degree v) → ∃ u : W, B.Adj v u := by
    intro v _
    have hge2 := min_deg_ge_two h2c v
    rw [← B.card_neighborFinset_eq_degree] at hge2
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (B.neighborFinset v).card)
    exact ⟨u, (mem_neighborFinset B v u).mp hu⟩
  intro y t ht
  let B₀ := (Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)
  have hB₀_ev : ∀ v ∈ B₀, Even (B.degree v) := fun v hv => (Finset.mem_filter.mp hv).2.1
  obtain ⟨L₀, hclean, hhalf⟩ := hHC B₀ hB₀_ev
  obtain ⟨L, hdec, hec_y, hbound⟩ := clean_split_bound_pub hpos_ev hclean y t ht
  change (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + B₀.card ≤
    (Finset.univ.erase y).card + 2 * (B₀ ∩ evenSupport B L₀).card at hbound
  have hec_y_le2 : endCount L₀ y ≤ 2 := by
    rcases Nat.even_or_odd (B.degree y) with hev | hodd
    · rcases hclean.2.2 y hev with h0 | h2 <;> omega
    · have := hclean.2.1 y hodd; omega
  have hcard_er : (Finset.univ.erase y).card + 1 = Fintype.card W := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
    have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨y⟩
    omega
  exact ⟨L, hdec, by omega, by omega⟩

private lemma isEvenForest_of_evenVerts_card_le_two {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : (evenVerts B).card ≤ 2) :
    IsEvenForest B := by
  intro v c hc
  have hge3 : 3 ≤ c.length := hc.three_le_length
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have hlen_tail : c.support.tail.length = c.length := by
    rw [List.length_tail, Walk.length_support]; omega
  have hcard_supp : 3 ≤ c.support.tail.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, hlen_tail]; exact hge3
  have hsub : c.support.tail.toFinset ⊆ evenVerts B := by
    have hmem_edge : ∀ {a b : W} (q : (evenSubgraph B).Walk a b),
        0 < q.length → ∀ z ∈ q.support, ∃ e ∈ q.edges, z ∈ e := by
      intro a b q
      induction q with
      | nil => intro h; simp at h
      | @cons a1 b1 c1 h1 q1 ih =>
        intro _ z hz
        rcases (by simpa using hz : z = a1 ∨ z ∈ q1.support) with rfl | hz1
        · exact ⟨s(z, b1), by simp, by simp⟩
        · cases q1 with
          | nil =>
            have : z = b1 := by simpa using hz1
            exact ⟨s(a1, b1), by simp, this ▸ by simp⟩
          | cons h2 q2 =>
            obtain ⟨e, he, hze⟩ := ih (by simp) z hz1
            exact ⟨e, List.mem_cons_of_mem _ he, hze⟩
    intro w hw
    have hw_mem : w ∈ c.support := List.mem_of_mem_tail (List.mem_toFinset.mp hw)
    obtain ⟨e, he, hwe⟩ := hmem_edge c (by omega) w hw_mem
    have he_adj : e ∈ (evenSubgraph B).edgeSet := Walk.edges_subset_edgeSet c he
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet] at he_adj
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, he_adj.2.1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, he_adj.2.2⟩
  have hle := Finset.card_le_card hsub
  omega

private theorem halfClean_of_evenVerts_card_le_two {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : (evenVerts B).card ≤ 2) :
    HalfClean B :=
  halfClean_of_evenForest B (isEvenForest_of_evenVerts_card_le_two B hcard)

private lemma isEvenForest_of_star_evenVerts {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    {a b c d : W}
    (heq : evenVerts B = {a, b, c, d})
    (hbc : ¬ B.Adj b c) (hbd : ¬ B.Adj b d) (hcd : ¬ B.Adj c d) :
    IsEvenForest B := by
  have hedge_a : ∀ x y : W, (evenSubgraph B).Adj x y → x = a ∨ y = a := by
    intro x y hxy
    have hadj : B.Adj x y := hxy.1
    have hx : x ∈ ({a, b, c, d} : Finset W) :=
      heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy.2.1⟩
    have hy : y ∈ ({a, b, c, d} : Finset W) :=
      heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy.2.2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · rcases hy with rfl | rfl | rfl | rfl
      · exact Or.inr rfl
      · exact absurd hadj (B.loopless.irrefl _)
      · exact absurd hadj hbc
      · exact absurd hadj hbd
    · rcases hy with rfl | rfl | rfl | rfl
      · exact Or.inr rfl
      · exact absurd hadj.symm hbc
      · exact absurd hadj (B.loopless.irrefl _)
      · exact absurd hadj hcd
    · rcases hy with rfl | rfl | rfl | rfl
      · exact Or.inr rfl
      · exact absurd hadj.symm hbd
      · exact absurd hadj.symm hcd
      · exact absurd hadj (B.loopless.irrefl _)
  intro v p hp
  have hge3 : 3 ≤ p.length := hp.three_le_length
  have hadj01 := p.adj_getVert_succ (show 0 < p.length by omega)
  have hadj12 := p.adj_getVert_succ (show 1 < p.length by omega)
  have hadj23 := p.adj_getVert_succ (show 2 < p.length by omega)
  have hnd : p.support.tail.Nodup := hp.support_nodup
  have htail_get : ∀ i : ℕ, (hi : i < p.length) →
      p.support.tail[i]'(by rw [List.length_tail, Walk.length_support]; omega) = p.getVert (i + 1) := by
    intro i hi
    rw [List.getElem_tail, Walk.getVert_eq_support_getElem p (by omega)]
  have hne_get : ∀ i j : ℕ, i < p.length → j < p.length → i ≠ j →
      p.getVert (i + 1) ≠ p.getVert (j + 1) := by
    intro i j hi hj hij heqv
    have hlt1 : i < p.support.tail.length := by rw [List.length_tail, Walk.length_support]; omega
    have hlt2 : j < p.support.tail.length := by rw [List.length_tail, Walk.length_support]; omega
    have h1 := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hlt1⟩) (a₂ := ⟨j, hlt2⟩)
      (by simpa only [htail_get i hi, htail_get j hj] using heqv)
    exact hij (Fin.mk.inj h1)
  have hget0 : p.getVert 0 = p.getVert p.length := by
    rw [Walk.getVert_zero, Walk.getVert_length]
  rcases hedge_a _ _ hadj01 with h0 | h1
  · have h1ne : p.getVert 1 ≠ a := fun h => hadj01.1.ne (h0.trans h.symm)
    rcases hedge_a _ _ hadj12 with h1' | h2
    · exact h1ne h1'
    · have h2eq : p.getVert 2 = p.getVert p.length := h2.trans (h0.symm.trans hget0)
      exact hne_get 1 (p.length - 1) (by omega) (by omega) (by omega)
        (by simpa [show p.length - 1 + 1 = p.length by omega] using h2eq)
  · have h2ne : p.getVert 2 ≠ a := fun h => hadj12.1.ne (h1.trans h.symm)
    rcases hedge_a _ _ hadj23 with h2' | h3
    · exact h2ne h2'
    · have h13 : p.getVert 1 = p.getVert 3 := h1.trans h3.symm
      by_cases hlen3 : p.length = 3
      · have h03 : p.getVert 0 = p.getVert 3 := hlen3 ▸ hget0
        exact hadj01.1.ne (h03.trans h13.symm)
      · exact hne_get 0 2 (by omega) (by omega) (by omega) h13

private lemma halfCleanAt_even_g4_card1 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (heven : Even (Fintype.card W)) (h2c : IsTwoConnected B)
    (hg4 : (evenVerts B).card = 4)
    {B₀ : Finset W} (hB₀_sub : B₀ ⊆ evenVerts B)
    (hB₀_card : B₀.card = 1) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
  classical
  obtain ⟨a, hB₀_eq⟩ := Finset.card_eq_one.mp hB₀_card
  have haE : a ∈ evenVerts B := hB₀_sub (hB₀_eq.symm ▸ Finset.mem_singleton_self a)
  set R := (evenVerts B).erase a
  have hR_card : R.card = 3 := by rw [Finset.card_erase_of_mem haE, hg4]
  obtain ⟨b, c, d, hbc_ne, hbd_ne, hcd_ne, hR_eq⟩ := Finset.card_eq_three.mp hR_card
  have hab_ne : a ≠ b := (Finset.mem_erase.mp (hR_eq.symm ▸ (by simp : b ∈ ({b, c, d} : Finset W)))).1.symm
  have hac_ne : a ≠ c := (Finset.mem_erase.mp (hR_eq.symm ▸ (by simp : c ∈ ({b, c, d} : Finset W)))).1.symm
  have had_ne : a ≠ d := (Finset.mem_erase.mp (hR_eq.symm ▸ (by simp : d ∈ ({b, c, d} : Finset W)))).1.symm
  have hVE_eq : evenVerts B = {a, b, c, d} := by
    rw [← Finset.insert_erase haE]
    exact congrArg (insert a) hR_eq

  by_cases hedge : B.Adj b c ∨ B.Adj b d ∨ B.Adj c d
  · obtain ⟨x, y, z, hxy_adj, hxa, hya, hza, hxz, hyz, hVE_perm⟩ :
        ∃ x y z : W, B.Adj x y ∧ x ≠ a ∧ y ≠ a ∧ z ≠ a ∧ x ≠ z ∧ y ≠ z ∧
          evenVerts B = {a, x, y, z} := by
      rcases hedge with h | h | h
      · exact ⟨b, c, d, h, hab_ne.symm, hac_ne.symm, had_ne.symm, hbd_ne, hcd_ne, hVE_eq⟩
      · exact ⟨b, d, c, h, hab_ne.symm, had_ne.symm, hac_ne.symm, hbc_ne, hcd_ne.symm,
          by rw [hVE_eq]; ext u; simp [or_comm]⟩
      · exact ⟨c, d, b, h, hac_ne.symm, had_ne.symm, hab_ne.symm, hbc_ne.symm, hbd_ne.symm,
          by rw [hVE_eq]; ext u; simp [or_comm, or_left_comm]⟩
    have hx_ev : Even (B.degree x) :=
      (Finset.mem_filter.mp (show x ∈ evenVerts B by rw [hVE_perm]; simp)).2
    have hy_ev : Even (B.degree y) :=
      (Finset.mem_filter.mp (show y ∈ evenVerts B by rw [hVE_perm]; simp)).2
    set H := delEdges B {s(x, y)}
    obtain ⟨hdx, hdy, hdo⟩ := degree_delSingle B hxy_adj
    change H.degree x + 1 = B.degree x at hdx
    change H.degree y + 1 = B.degree y at hdy
    change ∀ v : W, v ≠ x → v ≠ y → H.degree v = B.degree v at hdo
    have hVE_H : evenVerts H = {z, a} := by
      ext v
      simp only [evenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases hvx : v = x
      · subst v
        have hodd : ¬ Even (H.degree x) := by rcases hx_ev with ⟨k, hk⟩; intro ⟨m, hm⟩; omega
        simp [hodd, hxz, hxa]
      · by_cases hvy : v = y
        · subst v
          have hodd : ¬ Even (H.degree y) := by rcases hy_ev with ⟨k, hk⟩; intro ⟨m, hm⟩; omega
          simp [hodd, hyz, hya]
        · rw [hdo v hvx hvy]
          have hmem : Even (B.degree v) ↔ v ∈ ({a, x, y, z} : Finset W) := by
            rw [← hVE_perm]; simp [evenVerts]
          rw [hmem]
          simp [hvx, hvy, or_comm]
    have hz_pos : 0 < H.degree z := by
      rw [hdo z hxz.symm hyz.symm]
      have := min_deg_ge_two h2c z; omega
    obtain ⟨L_H, hclean_H, _, _, hec_a⟩ :=
      clean_even_g_two_choose_two H heven hza hVE_H hz_pos

    have hle : H ≤ B := delEdges_le B {s(x, y)}
    let L₁ : List (PathPiece B) := L_H.map (PathPiece.map (homLe hle) (homLe_injective hle))
    let Pxy : PathPiece B :=
      { fst := x
        snd := y
        walk := Walk.cons hxy_adj Walk.nil
        isPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hxy_adj.ne])
        ne_ends := hxy_adj.ne }
    have hL₁_disj : PairwiseEdgeDisj L₁ := hclean_H.1.1.map (homLe hle) (homLe_injective hle)
    have hL₁_u : edgeUnion L₁ = B.edgeSet \ {s(x, y)} := by
      rw [edgeUnion_map (homLe hle) (homLe_injective hle), hclean_H.1.2]
      ext e; simp only [Set.mem_image, H, delEdges_edgeSet, Set.mem_sdiff]
      constructor
      · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ u w => exact he'
      · intro he; induction e using Sym2.ind with | _ u w => exact ⟨s(u, w), he, by simp [homLe]⟩
    have hL₁_ec : ∀ v : W, endCount L₁ v = endCount L_H v := fun v =>
      endCount_map_apply (homLe hle) (homLe_injective hle) L_H v
    have hPxy_edges : Pxy.walk.toSubgraph.edgeSet = {s(x, y)} := by
      ext e; simp [Pxy]
    have hpd : PairwiseEdgeDisj (Pxy :: L₁) := by
      rw [PairwiseEdgeDisj, List.pairwise_cons]
      refine ⟨?_, hL₁_disj⟩
      intro Q hQ
      rw [Set.disjoint_left]
      intro e heP heQ
      rw [hPxy_edges, Set.mem_singleton_iff] at heP
      have heU : e ∈ edgeUnion L₁ := Set.mem_biUnion hQ heQ
      rw [hL₁_u, Set.mem_sdiff, Set.mem_singleton_iff] at heU
      exact heU.2 heP
    have hu : edgeUnion (Pxy :: L₁) = B.edgeSet := by
      rw [edgeUnion_cons, hPxy_edges, hL₁_u]
      ext e; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff]
      constructor
      · rintro (rfl | ⟨he, _⟩); exact hxy_adj; exact he
      · intro he; by_cases h : e = s(x, y); exact Or.inl h; exact Or.inr ⟨he, h⟩
    have hec : ∀ v : W, endCount (Pxy :: L₁) v =
        (if v = x ∨ v = y then 1 else 0) + endCount L_H v := by
      intro v
      rw [endCount_cons, hL₁_ec]
    have hclean : IsCleanDecomp B (Pxy :: L₁) := by
      refine ⟨⟨hpd, hu⟩, ?_, ?_⟩
      · intro v hv_odd
        have hvx : v ≠ x := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hx_ev)
        have hvy : v ≠ y := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hy_ev)
        rw [hec v, if_neg (not_or.mpr ⟨hvx, hvy⟩), zero_add]
        exact hclean_H.2.1 v (by rwa [hdo v hvx hvy])
      · intro v hv_ev
        rw [hec v]
        by_cases hvx : v = x
        · subst v
          rw [if_pos (Or.inl rfl)]
          have hH_odd : Odd (H.degree x) := by rcases hx_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
          rw [hclean_H.2.1 x hH_odd]; exact Or.inr rfl
        · by_cases hvy : v = y
          · subst v
            rw [if_pos (Or.inr rfl)]
            have hH_odd : Odd (H.degree y) := by rcases hy_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
            rw [hclean_H.2.1 y hH_odd]; exact Or.inr rfl
          · rw [if_neg (not_or.mpr ⟨hvx, hvy⟩), zero_add]
            exact hclean_H.2.2 v (by rwa [hdo v hvx hvy])
    refine ⟨Pxy :: L₁, hclean, ?_⟩
    have ha_notS : a ∉ evenSupport B (Pxy :: L₁) := by
      intro hmem
      have h2 := (mem_evenSupport.mp hmem).2
      rw [hec a, if_neg (not_or.mpr ⟨hxa.symm, hya.symm⟩), hec_a] at h2
      omega
    have hempty : B₀ ∩ evenSupport B (Pxy :: L₁) = ∅ := by
      rw [hB₀_eq, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hva, hvS⟩
      rw [Finset.mem_singleton] at hva
      exact ha_notS (hva ▸ hvS)
    rw [hempty, Finset.card_empty]; omega
  ·
    push Not at hedge
    have hfor : IsEvenForest B :=
      isEvenForest_of_star_evenVerts hVE_eq hedge.1 hedge.2.1 hedge.2.2
    exact halfClean_of_evenForest B hfor B₀ (fun v hv => (Finset.mem_filter.mp (hB₀_sub hv)).2)

private def walkTransferAvoidVert {W : Type*} [DecidableEq W]
    {G : SimpleGraph W} {v o : W} :
    ∀ {a b : W} (p : G.Walk a b), v ∉ p.support →
      { q : (delEdges G {s(v, o)}).Walk a b // q.length = p.length }
  | _, _, Walk.nil, _ => ⟨Walk.nil, rfl⟩
  | a, _, @Walk.cons _ _ _ u _ hadj rest, hnot =>
    have ha_ne : a ≠ v := fun h => hnot (by simp [h])
    have hnot_rest : v ∉ rest.support := fun h => hnot (by simp [h])
    have hu_ne : u ≠ v := fun h => hnot_rest (h ▸ rest.start_mem_support)
    have hadj' : (delEdges G {s(v, o)}).Adj a u := ⟨hadj, fun hm => by
      simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hm
      rcases hm with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ha_ne h1
      · exact hu_ne h2⟩
    let ⟨q, hq⟩ := walkTransferAvoidVert rest hnot_rest
    ⟨Walk.cons hadj' q, by simp [hq]⟩

private theorem clean_even_g4_at_v_of_walk {W : Type*} [Fintype W] [DecidableEq W]
    (heven : Even (Fintype.card W)) :
    ∀ (d : ℕ) (G : SimpleGraph W) [DecidableRel G.Adj]
      {v x y z : W}
      (_hvx : v ≠ x) (_hvy : v ≠ y) (_hvz : v ≠ z)
      (_hxy : x ≠ y) (_hxz : x ≠ z) (_hyz : y ≠ z)
      (_hVE : evenVerts G = {v, x, y, z})
      (_hwalk : ∃ t ∈ ({x, y, z} : Finset W), ∃ p : G.Walk v t, p.length ≤ d),
      ∃ L : List (PathPiece G),
        IsCleanDecomp G L ∧ L.length ≤ Fintype.card W / 2 ∧ endCount L v = 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro G _ v x y z hvx hvy hvz hxy hxz hyz hVE hwalk
    classical
    by_cases hadj_v : G.Adj v x ∨ G.Adj v y ∨ G.Adj v z
    ·
      have hv_pos : 0 < G.degree v := by
        rw [← G.card_neighborFinset_eq_degree]
        rcases hadj_v with h | h | h
        · exact Finset.card_pos.mpr ⟨x, (mem_neighborFinset G v x).mpr h⟩
        · exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset G v y).mpr h⟩
        · exact Finset.card_pos.mpr ⟨z, (mem_neighborFinset G v z).mpr h⟩
      have hnot_k3 : ¬(G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧ ¬G.Adj v x ∧ ¬G.Adj v y ∧ ¬G.Adj v z) := by
        intro h; rcases hadj_v with h1 | h1 | h1
        · exact h.2.2.2.1 h1
        · exact h.2.2.2.2.1 h1
        · exact h.2.2.2.2.2 h1
      exact clean_even_g_four_choose_two G heven hvx hvy hvz hxy hxz hyz hVE hv_pos hnot_k3
    ·
      push Not at hadj_v
      rcases hadj_v with ⟨hnvx, hnvy, hnvz⟩
      obtain ⟨t, ht_mem, p, hp_len⟩ := hwalk
      have hvt : v ≠ t := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_mem
        rcases ht_mem with rfl | rfl | rfl; exact hvx; exact hvy; exact hvz
      let q := p.bypass
      have hq_path : q.IsPath := p.bypass_isPath
      have hq_len : q.length ≤ d := le_trans p.length_bypass_le_length hp_len
      cases hq_eq : q with
      | nil => exact absurd rfl hvt
      | @cons _ o _ hvo q' =>
        rw [hq_eq] at hq_path hq_len
        have hq'_lt : q'.length < d := by simp only [Walk.length_cons] at hq_len; omega
        have hv_not_q' : v ∉ q'.support := by
          have hnd := hq_path.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1
        have hov : o ≠ v := hvo.ne.symm
        have hox : o ≠ x := fun h => hnvx (h ▸ hvo)
        have hoy : o ≠ y := fun h => hnvy (h ▸ hvo)
        have hoz : o ≠ z := fun h => hnvz (h ▸ hvo)
        have hv_ev : Even (G.degree v) :=
          (Finset.mem_filter.mp (show v ∈ evenVerts G by rw [hVE]; simp)).2
        have ho_odd : Odd (G.degree o) := by
          rw [← Nat.not_even_iff_odd]; intro hev
          have hm : o ∈ ({v, x, y, z} : Finset W) :=
            hVE ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ o, hev⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · exact hov rfl
          · exact hox rfl
          · exact hoy rfl
          · exact hoz rfl
        set H := delEdges G {s(v, o)}
        obtain ⟨hdv, hdo_deg, hdu⟩ := degree_delSingle G hvo
        change H.degree v + 1 = G.degree v at hdv
        change H.degree o + 1 = G.degree o at hdo_deg
        change ∀ u : W, u ≠ v → u ≠ o → H.degree u = G.degree u at hdu
        have hv_oddH : Odd (H.degree v) := by rcases hv_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        have ho_evH : Even (H.degree o) := by rcases ho_odd with ⟨k, hk⟩; exact ⟨k, by omega⟩
        have hVE_H : evenVerts H = {o, x, y, z} := by
          ext u
          simp only [evenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          by_cases huv : u = v
          · subst u
            have hne : ¬ Even (H.degree v) := Nat.not_even_iff_odd.mpr hv_oddH
            simp [hne, hov.symm, hvx, hvy, hvz]
          · by_cases huo : u = o
            · subst u; simp [ho_evH]
            · rw [hdu u huv huo]
              have hmem : Even (G.degree u) ↔ u ∈ ({v, x, y, z} : Finset W) := by
                have hEv : Even (G.degree u) ↔ u ∈ evenVerts G := by
                  simp [evenVerts]
                rw [hEv, hVE]
              rw [hmem]; simp [huv, huo]
        obtain ⟨qH, hqH_len⟩ := walkTransferAvoidVert (o := o) q' hv_not_q'
        obtain ⟨L₀, hclean₀, hlen₀, hec₀_o⟩ :=
          ih q'.length hq'_lt H hox hoy hoz hxy hxz hyz hVE_H ⟨t, ht_mem, qH, le_of_eq hqH_len⟩

        have hle : H ≤ G := delEdges_le G {s(v, o)}
        let L₁ : List (PathPiece G) := L₀.map (PathPiece.map (homLe hle) (homLe_injective hle))
        have hL₁_len : L₁.length = L₀.length := List.length_map _
        have hL₁_disj : PairwiseEdgeDisj L₁ := hclean₀.1.1.map (homLe hle) (homLe_injective hle)
        have hL₁_u : edgeUnion L₁ = G.edgeSet \ {s(v, o)} := by
          rw [edgeUnion_map (homLe hle) (homLe_injective hle), hclean₀.1.2]
          ext e; simp only [Set.mem_image, H, delEdges_edgeSet, Set.mem_sdiff]
          constructor
          · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ a b => exact he'
          · intro he; induction e using Sym2.ind with | _ a b => exact ⟨s(a, b), he, by simp [homLe]⟩
        have hL₁_ec : ∀ u : W, endCount L₁ u = endCount L₀ u := fun u =>
          endCount_map_apply (homLe hle) (homLe_injective hle) L₀ u
        have hnot_vo : s(v, o) ∉ edgeUnion L₁ := by rw [hL₁_u]; simp
        have hZ_empty : Finset.univ.filter (fun u : W => G.Adj v u ∧ endCount L₁ u = 0) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rcases hu with ⟨hvu, hec0⟩
          rw [hL₁_ec] at hec0
          by_cases huo : u = o
          · subst u; omega
          · have huv : u ≠ v := hvu.ne.symm
            have hu_oddG : Odd (G.degree u) := by
              rw [← Nat.not_even_iff_odd]; intro hev
              have hm : u ∈ ({v, x, y, z} : Finset W) :=
                hVE ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hev⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl | rfl
              · exact huv rfl
              · exact hnvx hvu
              · exact hnvy hvu
              · exact hnvz hvu
            have hu_oddH : Odd (H.degree u) := by rwa [hdu u huv huo]
            have := hclean₀.2.1 u hu_oddH; omega
        have hsurp : (Finset.univ.filter (fun u : W => G.Adj v u ∧ endCount L₁ u = 0)).card <
            endCount L₁ o := by
          rw [hZ_empty, Finset.card_empty, hL₁_ec, hec₀_o]; omega
        obtain ⟨L, hL_len, hL_disj, hL_u, hL_ecv, hL_eco, hL_ecO⟩ :=
          absorb_uncovered_edge_of_nb_surplus L₁ hL₁_disj v o hvo hnot_vo hsurp
        have hL₁_ecv : endCount L₁ v = 1 := by rw [hL₁_ec]; exact hclean₀.2.1 v hv_oddH
        have hL₁_eco : endCount L₁ o = 2 := by rw [hL₁_ec]; exact hec₀_o
        refine ⟨L, ⟨⟨hL_disj, ?_⟩, ?_, ?_⟩, by omega, by omega⟩
        · rw [hL_u, hL₁_u]; ext e
          simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
          constructor
          · rintro (rfl | ⟨he, _⟩); exact hvo; exact he
          · intro he; by_cases h : e = s(v, o); exact Or.inl h; exact Or.inr ⟨he, h⟩
        · intro u hu_odd
          by_cases huo : u = o
          · subst u; omega
          · have huv : u ≠ v := fun h => (Nat.not_even_iff_odd.mpr hu_odd) (h ▸ hv_ev)
            rw [hL_ecO u huv huo, hL₁_ec]
            exact hclean₀.2.1 u (by rwa [hdu u huv huo])
        · intro u hu_ev
          by_cases huv : u = v
          · subst u; exact Or.inr (by omega)
          · have huo : u ≠ o := fun h => (Nat.not_even_iff_odd.mpr ho_odd) (h ▸ hu_ev)
            rw [hL_ecO u huv huo, hL₁_ec]
            exact hclean₀.2.2 u (by rwa [hdu u huv huo])

private theorem clean_even_g4_at_v_of_connected {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (heven : Even (Fintype.card W)) (hconn : G.Connected)
    {v x y z : W}
    (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hVE : evenVerts G = {v, x, y, z}) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧ L.length ≤ Fintype.card W / 2 ∧ endCount L v = 2 := by
  obtain ⟨p⟩ := hconn v x
  exact clean_even_g4_at_v_of_walk heven p.length G hvx hvy hvz hxy hxz hyz hVE ⟨x, by simp, p, le_rfl⟩

private lemma odd_card_evenVerts_of_odd_card {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (hodd : Odd (Fintype.card W)) :
    Odd (evenVerts B).card := by
  classical
  have hsum : Even (∑ v : W, B.degree v) := by
    rw [B.sum_degrees_eq_twice_card_edges]; exact ⟨B.edgeFinset.card, by omega⟩
  have hodd_card : Even (Finset.univ.filter (fun v : W => Odd (B.degree v))).card := by
    have hmod : (∑ v : W, B.degree v) % 2 =
        (Finset.univ.filter (fun v : W => Odd (B.degree v))).card % 2 := by
      have h1 : ∀ S : Finset W, (∑ v ∈ S, B.degree v) % 2 =
          (S.filter (fun v => Odd (B.degree v))).card % 2 := by
        intro S; induction S using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
          rw [Finset.sum_insert hx, Finset.filter_insert]
          by_cases hxo : Odd (B.degree x)
          · rw [if_pos hxo, Finset.card_insert_of_notMem (by simp [hx])]
            rcases hxo with ⟨k, hk⟩; omega
          · rw [if_neg hxo]
            have hxe : Even (B.degree x) := Nat.not_odd_iff_even.mp hxo
            rcases hxe with ⟨k, hk⟩; omega
      exact h1 Finset.univ
    rcases hsum with ⟨k, hk⟩
    exact Nat.even_iff.mpr (by omega)
  have hpart : (evenVerts B).card +
      (Finset.univ.filter (fun v : W => Odd (B.degree v))).card = Fintype.card W := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W))
      (p := fun v : W => Even (B.degree v))
    rw [Finset.card_univ] at h1
    have heq_f : Finset.univ.filter (fun v : W => ¬Even (B.degree v)) =
        Finset.univ.filter (fun v : W => Odd (B.degree v)) := by
      ext v; simp [Nat.not_even_iff_odd]
    rw [heq_f] at h1; exact h1
  rcases hodd with ⟨a, ha⟩
  rcases hodd_card with ⟨b, hb⟩
  exact ⟨a - b, by omega⟩

private lemma isEvenForest_of_card3_nonK3 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hVE : evenVerts B = {a, b, c})
    (hnon : ¬ B.Adj b c) :
    IsEvenForest B := by
  have hedge_a : ∀ u v : W, (evenSubgraph B).Adj u v → u = a ∨ v = a := by
    intro u v huv
    have hu : u ∈ ({a, b, c} : Finset W) := hVE ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv.2.1⟩
    have hv : v ∈ ({a, b, c} : Finset W) := hVE ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv.2.2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl
    · exact Or.inl rfl
    · rcases hv with rfl | rfl | rfl
      · exact Or.inr rfl
      · exact absurd huv.1 (B.loopless.irrefl _)
      · exact absurd huv.1 hnon
    · rcases hv with rfl | rfl | rfl
      · exact Or.inr rfl
      · exact absurd huv.1.symm hnon
      · exact absurd huv.1 (B.loopless.irrefl _)
  intro v p hp
  have hge3 : 3 ≤ p.length := hp.three_le_length
  have hadj01 := p.adj_getVert_succ (show 0 < p.length by omega)
  have hadj12 := p.adj_getVert_succ (show 1 < p.length by omega)
  have hadj23 := p.adj_getVert_succ (show 2 < p.length by omega)
  have hnd := hp.support_nodup
  have htail_get : ∀ i : ℕ, (hi : i < p.length) →
      p.support.tail[i]'(by rw [List.length_tail, Walk.length_support]; omega) = p.getVert (i + 1) := by
    intro i hi; rw [List.getElem_tail, Walk.getVert_eq_support_getElem p (by omega)]
  have hne_get : ∀ i j : ℕ, i < p.length → j < p.length → i ≠ j → p.getVert (i + 1) ≠ p.getVert (j + 1) := by
    intro i j hi hj hij heqv
    have hlt1 : i < p.support.tail.length := by rw [List.length_tail, Walk.length_support]; omega
    have hlt2 : j < p.support.tail.length := by rw [List.length_tail, Walk.length_support]; omega
    exact hij (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hlt1⟩) (a₂ := ⟨j, hlt2⟩)
      (by simpa only [htail_get i hi, htail_get j hj] using heqv)))
  have hget0 : p.getVert 0 = p.getVert p.length := by rw [Walk.getVert_zero, Walk.getVert_length]
  rcases hedge_a _ _ hadj01 with h0 | h1
  · have h1ne : p.getVert 1 ≠ a := fun h => hadj01.1.ne (h0.trans h.symm)
    rcases hedge_a _ _ hadj12 with h1' | h2'
    · exact h1ne h1'
    · exact hne_get 1 (p.length - 1) (by omega) (by omega) (by omega)
        (by simpa [show p.length - 1 + 1 = p.length by omega] using h2'.trans (h0.symm.trans hget0))
  · have h2ne : p.getVert 2 ≠ a := fun h => hadj12.1.ne (h1.trans h.symm)
    rcases hedge_a _ _ hadj23 with h2' | h3
    · exact h2ne h2'
    · by_cases hlen3 : p.length = 3
      · exact hadj01.1.ne ((hlen3 ▸ hget0).trans (h1.trans h3.symm).symm)
      · exact hne_get 0 2 (by omega) (by omega) (by omega) (h1.trans h3.symm)

private lemma clean_card3_K3_avoid_one {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hVE : evenVerts B = {a, b, c})
    (hbc_adj : B.Adj b c) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ endCount L a = 0 ∧ endCount L b = 2 ∧ endCount L c = 2 := by
  classical
  have ha_ev : Even (B.degree a) :=
    (Finset.mem_filter.mp (show a ∈ evenVerts B by rw [hVE]; simp)).2
  have hb_ev : Even (B.degree b) :=
    (Finset.mem_filter.mp (show b ∈ evenVerts B by rw [hVE]; simp)).2
  have hc_ev : Even (B.degree c) :=
    (Finset.mem_filter.mp (show c ∈ evenVerts B by rw [hVE]; simp)).2
  set H := delEdges B {s(b, c)}
  obtain ⟨hdb, hdc, hdo⟩ := degree_delSingle B hbc_adj
  change H.degree b + 1 = B.degree b at hdb
  change H.degree c + 1 = B.degree c at hdc
  change ∀ u : W, u ≠ b → u ≠ c → H.degree u = B.degree u at hdo
  have hb_oddH : Odd (H.degree b) := by rcases hb_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hc_oddH : Odd (H.degree c) := by rcases hc_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hVE_H : evenVerts H = {a} := by
    ext u
    simp only [evenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    by_cases hub : u = b
    · subst u; simp [Nat.not_even_iff_odd.mpr hb_oddH, hab.symm]
    · by_cases huc : u = c
      · subst u; simp [Nat.not_even_iff_odd.mpr hc_oddH, hac.symm]
      · rw [hdo u hub huc]
        have hEv : Even (B.degree u) ↔ u ∈ evenVerts B := by
          simp [evenVerts]
        rw [hEv, hVE]; simp [hub, huc]
  have hle2 : (evenVerts H).card ≤ 2 := by rw [hVE_H]; simp
  obtain ⟨L_H, hclean_H, hhalf_H⟩ :=
    halfClean_of_evenVerts_card_le_two H hle2 {a} (fun u hu => by
      rw [Finset.mem_singleton] at hu; subst u; rw [hdo a hab hac]; exact ha_ev)
  have ha_evH : Even (H.degree a) := by rw [hdo a hab hac]; exact ha_ev
  have heca : endCount L_H a = 0 := by
    rcases hclean_H.2.2 a ha_evH with h0 | h2
    · exact h0
    · exfalso
      have haS : a ∈ evenSupport H L_H := mem_evenSupport.mpr ⟨ha_evH, h2⟩
      have heq1 : ({a} ∩ evenSupport H L_H) = {a} := by
        ext u; simp only [Finset.mem_inter, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ haS⟩⟩
      rw [heq1, Finset.card_singleton] at hhalf_H; omega

  have hle : H ≤ B := delEdges_le B {s(b, c)}
  let L₁ : List (PathPiece B) := L_H.map (PathPiece.map (homLe hle) (homLe_injective hle))
  let Pbc : PathPiece B :=
    { fst := b, snd := c, walk := Walk.cons hbc_adj Walk.nil
      isPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hbc]), ne_ends := hbc }
  have hL₁_disj : PairwiseEdgeDisj L₁ := hclean_H.1.1.map (homLe hle) (homLe_injective hle)
  have hL₁_u : edgeUnion L₁ = B.edgeSet \ {s(b, c)} := by
    rw [edgeUnion_map (homLe hle) (homLe_injective hle), hclean_H.1.2]
    ext e; simp only [Set.mem_image, H, delEdges_edgeSet, Set.mem_sdiff]
    constructor
    · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ u w => exact he'
    · intro he; induction e using Sym2.ind with | _ u w => exact ⟨s(u, w), he, by simp [homLe]⟩
  have hL₁_ec : ∀ v : W, endCount L₁ v = endCount L_H v := fun v =>
    endCount_map_apply (homLe hle) (homLe_injective hle) L_H v
  have hP_edges : Pbc.walk.toSubgraph.edgeSet = {s(b, c)} := by ext e; simp [Pbc]
  have hpd : PairwiseEdgeDisj (Pbc :: L₁) := by
    rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun Q hQ => Set.disjoint_left.mpr (fun e heP heQ => ?_), hL₁_disj⟩
    rw [hP_edges, Set.mem_singleton_iff] at heP
    have heU : e ∈ edgeUnion L₁ := Set.mem_biUnion hQ heQ
    rw [hL₁_u, Set.mem_sdiff, Set.mem_singleton_iff] at heU; exact heU.2 heP
  have hu : edgeUnion (Pbc :: L₁) = B.edgeSet := by
    rw [edgeUnion_cons, hP_edges, hL₁_u]; ext e
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff]
    constructor
    · rintro (rfl | ⟨he, _⟩); exact hbc_adj; exact he
    · intro he; by_cases h : e = s(b, c); exact Or.inl h; exact Or.inr ⟨he, h⟩
  have hec : ∀ v : W, endCount (Pbc :: L₁) v = (if v = b ∨ v = c then 1 else 0) + endCount L_H v := fun v => by
    rw [endCount_cons, hL₁_ec]
  refine ⟨Pbc :: L₁, ⟨⟨hpd, hu⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro v hv_odd
    have hvb : v ≠ b := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hb_ev)
    have hvc : v ≠ c := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hc_ev)
    rw [hec v, if_neg (not_or.mpr ⟨hvb, hvc⟩), zero_add]
    exact hclean_H.2.1 v (by rwa [hdo v hvb hvc])
  · intro v hv_ev
    rw [hec v]
    by_cases hvb : v = b
    · subst v; rw [if_pos (Or.inl rfl), hclean_H.2.1 b hb_oddH]; exact Or.inr rfl
    · by_cases hvc : v = c
      · subst v; rw [if_pos (Or.inr rfl), hclean_H.2.1 c hc_oddH]; exact Or.inr rfl
      · rw [if_neg (not_or.mpr ⟨hvb, hvc⟩), zero_add]
        exact hclean_H.2.2 v (by rwa [hdo v hvb hvc])
  · rw [hec a, if_neg (not_or.mpr ⟨hab, hac⟩), zero_add, heca]
  · rw [hec b, if_pos (Or.inl rfl), hclean_H.2.1 b hb_oddH]
  · rw [hec c, if_pos (Or.inr rfl), hclean_H.2.1 c hc_oddH]

private def pendantGraph {W : Type*} (B : SimpleGraph W) (y : W) : SimpleGraph (Option W) where
  Adj u v := match u, v with
    | some a, some b => B.Adj a b
    | none, some b => b = y
    | some a, none => a = y
    | none, none => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun u => by cases u <;> simp⟩

private instance pendantGraphDecidableRel {W : Type*} [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (y : W) :
    DecidableRel (pendantGraph B y).Adj := fun u v => by
  cases u <;> cases v <;> unfold pendantGraph <;> dsimp only <;> infer_instance

private lemma pendantGraph_degree_none {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (y : W) :
    (pendantGraph B y).degree none = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (pendantGraph B y).neighborFinset none = {some y} := by
    ext u; rw [SimpleGraph.mem_neighborFinset]
    cases u <;> simp [pendantGraph]
  rw [heq, Finset.card_singleton]

private lemma pendantGraph_degree_some_y {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (y : W) :
    (pendantGraph B y).degree (some y) = B.degree y + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
  have heq : (pendantGraph B y).neighborFinset (some y) =
      insert none ((B.neighborFinset y).image Option.some) := by
    ext u; rw [SimpleGraph.mem_neighborFinset]
    cases u <;> simp [pendantGraph, SimpleGraph.mem_neighborFinset]
  rw [heq, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective W)]

private lemma pendantGraph_degree_some_ne {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] {y v : W} (hvy : v ≠ y) :
    (pendantGraph B y).degree (some v) = B.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
  have heq : (pendantGraph B y).neighborFinset (some v) =
      (B.neighborFinset v).image Option.some := by
    ext u; rw [SimpleGraph.mem_neighborFinset]
    cases u <;> simp [pendantGraph, SimpleGraph.mem_neighborFinset, hvy]
  rw [heq, Finset.card_image_of_injective _ (Option.some_injective W)]

private lemma pendantGraph_connected {W : Type*} {B : SimpleGraph W} (hconn : B.Connected) (y : W) :
    (pendantGraph B y).Connected := by
  have hlift : ∀ {a b : W}, B.Walk a b → (pendantGraph B y).Walk (some a) (some b) := by
    intro a b p; induction p with
    | nil => exact Walk.nil
    | cons h _ ih => exact Walk.cons (show (pendantGraph B y).Adj (some _) (some _) from h) ih
  have hreach_some : ∀ v : W, (pendantGraph B y).Reachable (some y) (some v) := fun v => by
    obtain ⟨p⟩ := hconn y v; exact ⟨hlift p⟩
  have hny : (pendantGraph B y).Adj none (some y) := rfl
  refine ⟨fun u v => ?_⟩
  cases u with
  | none =>
    cases v with
    | none => exact Reachable.refl _
    | some b => exact (Adj.reachable hny).trans (hreach_some b)
  | some a =>
    cases v with
    | none => exact (hreach_some a).symm.trans (Adj.reachable hny.symm)
    | some b => exact (hreach_some a).symm.trans (hreach_some b)

private def projectWalk {W : Type*} {B : SimpleGraph W} {y : W} :
    ∀ {a b : W} (p : (pendantGraph B y).Walk (some a) (some b)), none ∉ p.support → B.Walk a b
  | _, _, Walk.nil, _ => Walk.nil
  | _, _, @Walk.cons _ _ _ none _ _ rest, hnot =>
    False.elim (hnot (by simp [Walk.support_cons, rest.start_mem_support]))
  | _, _, @Walk.cons _ _ _ (some _) _ hadj rest, hnot =>
    Walk.cons (show B.Adj _ _ from hadj) (projectWalk rest (fun h => hnot (by simp [h])))

private lemma projectWalk_support {W : Type*} {B : SimpleGraph W} {y : W} :
    ∀ {a b : W} (p : (pendantGraph B y).Walk (some a) (some b)) (hnot : none ∉ p.support),
      (projectWalk p hnot).support.map Option.some = p.support
  | _, _, Walk.nil, _ => by simp [projectWalk]
  | _, _, @Walk.cons _ _ _ none _ _ rest, hnot =>
    False.elim (hnot (by simp [Walk.support_cons, rest.start_mem_support]))
  | _, _, @Walk.cons _ _ _ (some _) _ hadj rest, hnot => by
    simp only [projectWalk, Walk.support_cons, List.map_cons,
      projectWalk_support rest (fun h => hnot (by simp [h]))]

private lemma projectWalk_isPath {W : Type*} {B : SimpleGraph W} {y : W}
    {a b : W} (p : (pendantGraph B y).Walk (some a) (some b)) (hnot : none ∉ p.support)
    (hp : p.IsPath) : (projectWalk p hnot).IsPath := by
  rw [Walk.isPath_def]
  have hnd : ((projectWalk p hnot).support.map Option.some).Nodup := by
    rw [projectWalk_support p hnot]; exact hp.support_nodup
  exact List.Nodup.of_map Option.some hnd

private lemma projectWalk_edges {W : Type*} {B : SimpleGraph W} {y : W} :
    ∀ {a b : W} (p : (pendantGraph B y).Walk (some a) (some b)) (hnot : none ∉ p.support),
      (projectWalk p hnot).edges.map (Sym2.map Option.some) = p.edges
  | _, _, Walk.nil, _ => by simp [projectWalk]
  | _, _, @Walk.cons _ _ _ none _ _ rest, hnot =>
    False.elim (hnot (by simp [Walk.support_cons, rest.start_mem_support]))
  | _, _, @Walk.cons _ _ _ (some _) _ hadj rest, hnot => by
    simp only [projectWalk, Walk.edges_cons, List.map_cons, Sym2.map_mk,
      projectWalk_edges rest (fun h => hnot (by simp [h]))]

private lemma projectWalk_edgeSet {W : Type*} {B : SimpleGraph W} {y : W}
    {a b : W} (p : (pendantGraph B y).Walk (some a) (some b)) (hnot : none ∉ p.support)
    (e : Sym2 W) :
    e ∈ (projectWalk p hnot).toSubgraph.edgeSet ↔
      Sym2.map Option.some e ∈ p.toSubgraph.edgeSet := by
  simp only [Walk.mem_edges_toSubgraph, ← projectWalk_edges p hnot, List.mem_map]
  constructor
  · intro he; exact ⟨e, he, rfl⟩
  · rintro ⟨e', he', hmap⟩
    have hinj : Function.Injective (Sym2.map (Option.some : W → Option W)) :=
      Sym2.map.injective (Option.some_injective W)
    rwa [← hinj hmap]

private lemma none_not_mem_support_of_edge_not_mem {W : Type*} {B : SimpleGraph W} {y : W}
    (P : PathPiece (pendantGraph B y))
    (hnot : s(none, some y) ∉ P.walk.toSubgraph.edgeSet) :
    none ∉ P.walk.support := by
  rcases P with ⟨pf, ps, pw, php, phne⟩
  dsimp only at hnot ⊢
  intro hmem
  have hlen : 0 < pw.length := by
    cases pw with
    | nil => exact absurd rfl phne
    | cons _ _ => simp
  have hex : ∃ u, s(none, u) ∈ pw.edges := by
    have haux : ∀ {a b : Option W} (p : (pendantGraph B y).Walk a b),
        0 < p.length → none ∈ p.support → ∃ u, s(none, u) ∈ p.edges := by
      intro a b p; induction p with
      | nil => intro h; simp at h
      | @cons a u b hadj rest ih =>
        intro _ hmem'
        simp only [Walk.support_cons, List.mem_cons] at hmem'
        rcases hmem' with rfl | hrest
        · exact ⟨u, by simp⟩
        · cases rest with
          | nil =>
            simp only [Walk.support_nil, List.mem_singleton] at hrest
            subst hrest; exact ⟨a, by simp [Sym2.eq_swap]⟩
          | cons _ _ =>
            obtain ⟨w, hw⟩ := ih (by simp) hrest
            exact ⟨w, List.mem_cons_of_mem _ hw⟩
    exact haux pw hlen hmem
  obtain ⟨u, hu⟩ := hex
  have hadj : (pendantGraph B y).Adj none u := pw.adj_of_mem_edges hu
  cases u with
  | none => exact hadj
  | some b =>
    have hby : b = y := hadj
    subst hby
    exact hnot (by rw [Walk.mem_edges_toSubgraph]; exact hu)

private def projectPiece {W : Type*} {B : SimpleGraph W} {y : W} :
    (P : PathPiece (pendantGraph B y)) →
    (s(none, some y) ∉ P.walk.toSubgraph.edgeSet) →
    PathPiece B
  | ⟨none, _, w, _, _⟩, hnot =>
    False.elim (none_not_mem_support_of_edge_not_mem ⟨none, _, w, ‹_›, ‹_›⟩ hnot w.start_mem_support)
  | ⟨_, none, w, _, _⟩, hnot =>
    False.elim (none_not_mem_support_of_edge_not_mem ⟨_, none, w, ‹_›, ‹_›⟩ hnot w.end_mem_support)
  | ⟨some a, some b, w, hp, hne⟩, hnot =>
    have hns : none ∉ w.support :=
      none_not_mem_support_of_edge_not_mem ⟨some a, some b, w, hp, hne⟩ hnot
    { fst := a, snd := b
      walk := projectWalk w hns
      isPath := projectWalk_isPath w hns hp
      ne_ends := fun h => hne (congrArg Option.some h) }

private lemma projectPiece_ends {W : Type*} {B : SimpleGraph W} {y : W}
    (P : PathPiece (pendantGraph B y))
    (hnot : s(none, some y) ∉ P.walk.toSubgraph.edgeSet) :
    some (projectPiece P hnot).fst = P.fst ∧ some (projectPiece P hnot).snd = P.snd := by
  have hns : none ∉ P.walk.support := none_not_mem_support_of_edge_not_mem P hnot
  rcases P with ⟨u, v, w, hp, hne⟩
  dsimp only at hnot hns ⊢
  cases u with
  | none => exact absurd w.start_mem_support hns
  | some a =>
    cases v with
    | none => exact absurd w.end_mem_support hns
    | some b => exact ⟨rfl, rfl⟩

private lemma projectPiece_edgeSet {W : Type*} {B : SimpleGraph W} {y : W}
    (P : PathPiece (pendantGraph B y))
    (hnot : s(none, some y) ∉ P.walk.toSubgraph.edgeSet) (e : Sym2 W) :
    e ∈ (projectPiece P hnot).walk.toSubgraph.edgeSet ↔
      Sym2.map Option.some e ∈ P.walk.toSubgraph.edgeSet := by
  have hns : none ∉ P.walk.support := none_not_mem_support_of_edge_not_mem P hnot
  rcases P with ⟨u, v, w, hp, hne⟩
  dsimp only at hnot hns ⊢
  cases u with
  | none => exact absurd w.start_mem_support hns
  | some a =>
    cases v with
    | none => exact absurd w.end_mem_support hns
    | some b => exact projectWalk_edgeSet w hns e

private theorem decomp_card3_K3_odd_root {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hodd : Odd (Fintype.card W)) (hconn : B.Connected)
    {x y₀ z y : W} (hxy0 : x ≠ y₀) (hxz : x ≠ z) (hy0z : y₀ ≠ z)
    (hVE : evenVerts B = {x, y₀, z})
    (hy_odd : Odd (B.degree y)) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      endCount L y ≤ 3 ∧
      (∀ w : W, Odd (B.degree w) → w ≠ y → endCount L w = 1) ∧
      endCount L x + endCount L y₀ + endCount L z ≤ 2 := by
  classical
  let B' := pendantGraph B y
  have hcard' : Fintype.card (Option W) = Fintype.card W + 1 := Fintype.card_option
  have heven' : Even (Fintype.card (Option W)) := by
    rcases hodd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  have hconn' : B'.Connected := pendantGraph_connected hconn y
  have hy_notE : y ∉ evenVerts B := by
    simp [evenVerts, Nat.not_even_iff_odd.mpr hy_odd]
  have hyx : y ≠ x := fun h => hy_notE (by rw [hVE, h]; simp)
  have hyy0 : y ≠ y₀ := fun h => hy_notE (by rw [hVE, h]; simp)
  have hyz : y ≠ z := fun h => hy_notE (by rw [hVE, h]; simp)
  have hVE' : evenVerts B' = {some y, some x, some y₀, some z} := by
    ext u
    simp only [evenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    cases u with
    | none =>
      have h1 : B'.degree none = 1 := pendantGraph_degree_none B y
      simp [h1]
    | some v =>
      by_cases hvy : v = y
      · subst v
        have hdy : Even (B'.degree (some y)) := by
          rw [pendantGraph_degree_some_y B y]; rcases hy_odd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
        simp [hdy]
      · rw [pendantGraph_degree_some_ne B hvy]
        have hEv : Even (B.degree v) ↔ v ∈ evenVerts B := by
          simp [evenVerts]
        rw [hEv, hVE]; simp [hvy]
  obtain ⟨L', hclean', hlen', hec'_y⟩ :=
    clean_even_g4_at_v_of_connected B' heven' hconn'
      (by simp [hyx]) (by simp [hyy0]) (by simp [hyz])
      (by simp [hxy0]) (by simp [hxz]) (by simp [hy0z]) hVE'

  have hS'_le2 : 2 * (evenSupport B' L').card ≤ 4 := by
    have h4 : (evenVerts B').card = 4 := by
      rw [hVE', Finset.card_insert_of_notMem (by simp [hyx, hyy0, hyz]),
        Finset.card_insert_of_notMem (by simp [hxy0, hxz]), Finset.card_pair (by simp [hy0z])]
    exact h4 ▸ two_mul_evenSupport_le_of_clean_len heven' hclean' hlen'
  have hy_ev' : Even (B'.degree (some y)) := by
    rw [pendantGraph_degree_some_y B y]; rcases hy_odd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  have hyS' : some y ∈ evenSupport B' L' := mem_evenSupport.mpr ⟨hy_ev', hec'_y⟩
  have hsum3_le2 : endCount L' (some x) + endCount L' (some y₀) + endCount L' (some z) ≤ 2 := by
    have hx_ev' : Even (B'.degree (some x)) :=
      (Finset.mem_filter.mp (show some x ∈ evenVerts B' by rw [hVE']; simp)).2
    have hy0_ev' : Even (B'.degree (some y₀)) :=
      (Finset.mem_filter.mp (show some y₀ ∈ evenVerts B' by rw [hVE']; simp)).2
    have hz_ev' : Even (B'.degree (some z)) :=
      (Finset.mem_filter.mp (show some z ∈ evenVerts B' by rw [hVE']; simp)).2
    rcases hclean'.2.2 (some x) hx_ev' with hx0 | hx2 <;>
      rcases hclean'.2.2 (some y₀) hy0_ev' with hy00 | hy02 <;>
      rcases hclean'.2.2 (some z) hz_ev' with hz0 | hz2
    · omega
    · omega
    · omega
    · exfalso
      have hsub : ({some y, some y₀, some z} : Finset (Option W)) ⊆ evenSupport B' L' := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact hyS'
        · exact mem_evenSupport.mpr ⟨hy0_ev', hy02⟩
        · exact mem_evenSupport.mpr ⟨hz_ev', hz2⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hyy0, hyz]), Finset.card_pair (by simp [hy0z])] at hc
      omega
    · omega
    · exfalso
      have hsub : ({some y, some x, some z} : Finset (Option W)) ⊆ evenSupport B' L' := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact hyS'
        · exact mem_evenSupport.mpr ⟨hx_ev', hx2⟩
        · exact mem_evenSupport.mpr ⟨hz_ev', hz2⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hyx, hyz]), Finset.card_pair (by simp [hxz])] at hc
      omega
    · exfalso
      have hsub : ({some y, some x, some y₀} : Finset (Option W)) ⊆ evenSupport B' L' := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact hyS'
        · exact mem_evenSupport.mpr ⟨hx_ev', hx2⟩
        · exact mem_evenSupport.mpr ⟨hy0_ev', hy02⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hyx, hyy0]), Finset.card_pair (by simp [hxy0])] at hc
      omega
    · exfalso
      have hsub : ({some y, some x, some y₀} : Finset (Option W)) ⊆ evenSupport B' L' := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact hyS'
        · exact mem_evenSupport.mpr ⟨hx_ev', hx2⟩
        · exact mem_evenSupport.mpr ⟨hy0_ev', hy02⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hyx, hyy0]), Finset.card_pair (by simp [hxy0])] at hc
      omega

  have hpend_mem : s(none, some y) ∈ edgeUnion L' := by
    rw [hclean'.1.2]; exact rfl
  rcases Set.mem_iUnion₂.mp hpend_mem with ⟨P, hPL', hP_pend⟩
  obtain ⟨L1, L2, hL'_eq⟩ := List.append_of_mem hPL'
  let rest' : List (PathPiece B') := L1 ++ L2
  have hrest'_disj : PairwiseEdgeDisj rest' := by
    have hpd := hclean'.1.1; rw [hL'_eq] at hpd
    rw [PairwiseEdgeDisj, List.pairwise_append] at hpd ⊢
    refine ⟨hpd.1, (List.pairwise_cons.mp hpd.2.1).2, fun a ha b hb => hpd.2.2 a ha b (List.mem_cons_of_mem P hb)⟩
  have hrest'_no_pend : ∀ Q ∈ rest', s(none, some y) ∉ Q.walk.toSubgraph.edgeSet := by
    intro Q hQ hQp
    have hpd := hclean'.1.1; rw [hL'_eq] at hpd
    rw [PairwiseEdgeDisj, List.pairwise_append] at hpd
    rcases List.mem_append.mp hQ with h1 | h2
    · exact Set.disjoint_left.mp (hpd.2.2 Q h1 P (List.mem_cons_self)) hQp hP_pend
    · exact Set.disjoint_left.mp ((List.pairwise_cons.mp hpd.2.1).1 Q h2) hP_pend hQp
  have hrest'_disj_P : ∀ Q ∈ rest', Disjoint Q.walk.toSubgraph.edgeSet P.walk.toSubgraph.edgeSet := by
    intro Q hQ
    have hpd := hclean'.1.1; rw [hL'_eq] at hpd
    rw [PairwiseEdgeDisj, List.pairwise_append] at hpd
    rcases List.mem_append.mp hQ with h1 | h2
    · exact hpd.2.2 Q h1 P (List.mem_cons_self)
    · exact ((List.pairwise_cons.mp hpd.2.1).1 Q h2).symm

  let rest : List (PathPiece B) := rest'.pmap projectPiece hrest'_no_pend
  have hrest_ec : ∀ v : W, endCount rest v = endCount rest' (some v) := by
    intro v
    have haux : ∀ (l : List (PathPiece B'))
        (hl : ∀ Q ∈ l, s(none, some y) ∉ Q.walk.toSubgraph.edgeSet),
        endCount (l.pmap projectPiece hl) v = endCount l (some v) := by
      intro l; induction l with
      | nil => intro _; simp [endCount]
      | cons Q tl ih =>
        intro hl
        simp only [List.pmap, endCount_cons]
        have he := projectPiece_ends Q (hl Q List.mem_cons_self)
        have hiff : (v = (projectPiece Q (hl Q List.mem_cons_self)).fst ∨
            v = (projectPiece Q (hl Q List.mem_cons_self)).snd) ↔
            (some v = Q.fst ∨ some v = Q.snd) := by
          rw [← he.1, ← he.2]; simp
        rw [if_congr hiff rfl rfl, ih (fun R hR => hl R (List.mem_cons_of_mem Q hR))]
    exact haux rest' hrest'_no_pend
  have hrest_disj : PairwiseEdgeDisj rest := by
    have haux : ∀ (l : List (PathPiece B'))
        (hl : ∀ Q ∈ l, s(none, some y) ∉ Q.walk.toSubgraph.edgeSet),
        PairwiseEdgeDisj l →
        PairwiseEdgeDisj (l.pmap projectPiece hl) := by
      intro l; induction l with
      | nil => intro _ _; exact List.Pairwise.nil
      | cons Q tl ih =>
        intro hl hpd
        simp only [List.pmap]
        rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd ⊢
        refine ⟨fun R hR => ?_, ih (fun A hA => hl A (List.mem_cons_of_mem Q hA)) hpd.2⟩
        rcases List.mem_pmap.mp hR with ⟨A, hA, rfl⟩
        rw [Set.disjoint_left]; intro e he1 he2
        rw [projectPiece_edgeSet] at he1 he2
        exact Set.disjoint_left.mp (hpd.1 A hA) he1 he2
    exact haux rest' hrest'_no_pend hrest'_disj
  have hrest_edge : ∀ e : Sym2 W,
      e ∈ edgeUnion rest ↔ Sym2.map Option.some e ∈ edgeUnion rest' := by
    intro e
    simp only [edgeUnion, Set.mem_iUnion, rest, List.mem_pmap]
    constructor
    · rintro ⟨_, ⟨Q, hQ, rfl⟩, he⟩
      exact ⟨Q, hQ, (projectPiece_edgeSet Q (hrest'_no_pend Q hQ) e).mp he⟩
    · rintro ⟨Q, hQ, he⟩
      exact ⟨projectPiece Q (hrest'_no_pend Q hQ), ⟨Q, hQ, rfl⟩,
        (projectPiece_edgeSet Q (hrest'_no_pend Q hQ) e).mpr he⟩
  have hL'_ec_split : ∀ u : Option W,
      endCount L' u = (if u = P.fst ∨ u = P.snd then 1 else 0) + endCount rest' u := fun u => by
    have h1 : ∀ (a b : List (PathPiece B')), endCount (a ++ b) u = endCount a u + endCount b u := fun a b => by
      simp [endCount, List.countP_append]
    rw [hL'_eq, h1, endCount_cons, h1]; omega
  have hL'_u_split : ∀ e : Sym2 (Option W),
      e ∈ B'.edgeSet ↔ e ∈ P.walk.toSubgraph.edgeSet ∨ e ∈ edgeUnion rest' := fun e => by
    rw [← hclean'.1.2, hL'_eq]
    simp only [edgeUnion, Set.mem_iUnion, List.mem_append, List.mem_cons, rest']
    constructor
    · rintro ⟨Q, hQ1 | rfl | hQ2, he⟩
      · exact Or.inr ⟨Q, Or.inl hQ1, he⟩
      · exact Or.inl he
      · exact Or.inr ⟨Q, Or.inr hQ2, he⟩
    · rintro (he | ⟨Q, hQ1 | hQ2, he⟩)
      · exact ⟨P, Or.inr (Or.inl rfl), he⟩
      · exact ⟨Q, Or.inl hQ1, he⟩
      · exact ⟨Q, Or.inr (Or.inr hQ2), he⟩

  have hnone_end : P.fst = none ∨ P.snd = none := by
    by_contra hnot_end; push Not at hnot_end
    have hmem_s : none ∈ P.walk.support := by
      have hed : s(none, some y) ∈ P.walk.edges := by rwa [← Walk.mem_edges_toSubgraph]
      exact Walk.fst_mem_support_of_mem_edges P.walk hed
    have htwo : ∀ {a b : Option W} (p : B'.Walk a b),
        p.IsPath → none ∈ p.support → a ≠ none → b ≠ none → False := by
      intro a b p; induction p with
      | nil => intro _ hm ha _; simp at hm; exact ha hm.symm
      | @cons a u b hadj rest ih =>
        intro hp hm ha hb
        simp only [Walk.support_cons, List.mem_cons] at hm
        rcases hm with rfl | hrest
        · exact ha rfl
        · by_cases hu : u = none
          · subst hu
            cases rest with
            | nil => exact hb rfl
            | @cons _ w _ hadj2 _ =>
              have hnd := hp.support_nodup
              simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
              have haw : a = w := by
                cases a with
                | none => exact absurd hadj (by simp [B', pendantGraph])
                | some a' =>
                  cases w with
                  | none => exact absurd hadj2 (by simp [B', pendantGraph])
                  | some w' =>
                    have h1 : a' = y := hadj
                    have h2 : w' = y := hadj2
                    rw [h1, h2]
              exact hnd.1 (by simp [haw])
          · exact ih hp.of_cons hrest hu hb
    exact htwo P.walk P.isPath hmem_s hnot_end.1 hnot_end.2

  obtain ⟨b_end, wP, hwP_path, hwP_ne, hwP_edges, hwP_ends⟩ :
      ∃ (b_end : Option W) (wP : B'.Walk none b_end),
        wP.IsPath ∧ none ≠ b_end ∧
        wP.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∧
        (∀ u : Option W, (u = none ∨ u = b_end) ↔ (u = P.fst ∨ u = P.snd)) := by
    have haux : ∀ (P0 : PathPiece B'), P0.fst = none ∨ P0.snd = none →
        ∃ (b_end : Option W) (wP : B'.Walk none b_end),
          wP.IsPath ∧ none ≠ b_end ∧
          wP.toSubgraph.edgeSet = P0.walk.toSubgraph.edgeSet ∧
          (∀ u : Option W, (u = none ∨ u = b_end) ↔ (u = P0.fst ∨ u = P0.snd)) := by
      rintro ⟨pf, ps, pw, php, phne⟩ hne0
      dsimp only at hne0 ⊢
      rcases hne0 with rfl | rfl
      · exact ⟨ps, pw, php, phne, rfl, fun _ => Iff.rfl⟩
      · refine ⟨pf, pw.reverse, php.reverse, phne.symm, ?_, fun u => by rw [or_comm]⟩
        ext e; simp
    exact haux P hnone_end

  cases hwP_eq : wP with
  | nil => exact absurd rfl hwP_ne
  | @cons _ mid _ hmid tail =>
    rw [hwP_eq] at hwP_path hwP_edges
    have hmid_eq : mid = some y := by
      cases mid with
      | none => exact absurd hmid (by simp [B', pendantGraph])
      | some m => exact congrArg Option.some hmid
    subst hmid_eq
    have hnone_not_tail : none ∉ tail.support := by
      have hnd := hwP_path.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1
    cases hb_eq : b_end with
    | none => exact absurd hb_eq.symm hwP_ne
    | some t_end =>
      subst hb_eq

      by_cases hty : t_end = y
      ·
        have htail_nil : tail.edges = [] := by
          subst hty
          cases tail with
          | nil => rfl
          | cons _ _ =>
            exfalso
            have hnd := hwP_path.of_cons.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 (Walk.end_mem_support _)
        have hP_only : ∀ e : Sym2 W, Sym2.map Option.some e ∉ P.walk.toSubgraph.edgeSet := by
          intro e he
          rw [← hwP_edges, Walk.mem_edges_toSubgraph, Walk.edges_cons, htail_nil,
            List.mem_singleton] at he
          induction e using Sym2.ind with | _ a b =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at he
          rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
          · cases h1
          · cases h2
        have hrest_u : edgeUnion rest = B.edgeSet := by
          ext e; rw [hrest_edge e]
          have hBe : e ∈ B.edgeSet ↔ Sym2.map Option.some e ∈ B'.edgeSet := by
            induction e using Sym2.ind with | _ a b => rfl
          rw [hBe, hL'_u_split]; exact ⟨Or.inr, fun h => h.resolve_left (hP_only e)⟩
        have hec_y : endCount rest y = 1 := by
          rw [hrest_ec y]
          have h1 := hL'_ec_split (some y)
          have hcond : some y = P.fst ∨ some y = P.snd :=
            (hwP_ends (some y)).mp (Or.inr (congrArg Option.some hty.symm))
          rw [if_pos hcond, hec'_y] at h1; omega
        have hec_ne : ∀ v : W, v ≠ y → endCount rest v = endCount L' (some v) := fun v hvy => by
          rw [hrest_ec v]
          have h1 := hL'_ec_split (some v)
          have hcond : ¬(some v = P.fst ∨ some v = P.snd) := by
            rw [← hwP_ends (some v)]; simp [hty, hvy]
          rw [if_neg hcond, zero_add] at h1; exact h1.symm
        refine ⟨rest, ⟨hrest_disj, hrest_u⟩, by omega, ?_, ?_⟩
        · intro w hw_odd hwy
          rw [hec_ne w hwy]
          exact hclean'.2.1 (some w) (by rw [pendantGraph_degree_some_ne B hwy]; exact hw_odd)
        · rw [hec_ne x hyx.symm, hec_ne y₀ hyy0.symm, hec_ne z hyz.symm]; exact hsum3_le2
      ·
        let P_trim : PathPiece B :=
          { fst := y, snd := t_end
            walk := projectWalk tail hnone_not_tail
            isPath := projectWalk_isPath tail hnone_not_tail hwP_path.of_cons
            ne_ends := fun h => hty h.symm }
        have hP_trim_e : ∀ e : Sym2 W,
            e ∈ P_trim.walk.toSubgraph.edgeSet ↔ Sym2.map Option.some e ∈ P.walk.toSubgraph.edgeSet := fun e => by
          rw [projectWalk_edgeSet tail hnone_not_tail e, ← hwP_edges]
          simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons]
          constructor
          · exact Or.inr
          · rintro (heq | hmem)
            · exfalso; induction e using Sym2.ind with | _ a b =>
              simp only [Sym2.map_mk, Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · cases h1
              · cases h2
            · exact hmem
        have hpd : PairwiseEdgeDisj (P_trim :: rest) := by
          rw [PairwiseEdgeDisj, List.pairwise_cons]
          refine ⟨fun Q hQ => Set.disjoint_left.mpr (fun e he1 he2 => ?_), hrest_disj⟩
          rcases List.mem_pmap.mp hQ with ⟨Q', hQ', rfl⟩
          rw [hP_trim_e] at he1
          rw [projectPiece_edgeSet] at he2
          exact Set.disjoint_left.mp (hrest'_disj_P Q' hQ') he2 he1
        have hu : edgeUnion (P_trim :: rest) = B.edgeSet := by
          ext e; rw [edgeUnion_cons, Set.mem_union, hP_trim_e e, hrest_edge e]
          have hBe : e ∈ B.edgeSet ↔ Sym2.map Option.some e ∈ B'.edgeSet := by
            induction e using Sym2.ind with | _ a b => rfl
          rw [hBe, hL'_u_split]
        have hec_y : endCount (P_trim :: rest) y = 3 := by
          rw [endCount_cons, if_pos (Or.inl rfl), hrest_ec y]
          have h1 := hL'_ec_split (some y)
          have hcond : ¬(some y = P.fst ∨ some y = P.snd) := by
            rw [← hwP_ends (some y)]; simp [Ne.symm hty]
          rw [if_neg hcond, zero_add, hec'_y] at h1; omega
        have hec_ne : ∀ v : W, v ≠ y → endCount (P_trim :: rest) v = endCount L' (some v) := fun v hvy => by
          rw [endCount_cons, hrest_ec v]
          have h1 := hL'_ec_split (some v)
          have hiff : (v = y ∨ v = t_end) ↔ (some v = P.fst ∨ some v = P.snd) := by
            rw [← hwP_ends (some v)]; simp [hvy]
          rw [if_congr hiff rfl rfl]; exact h1.symm
        refine ⟨P_trim :: rest, ⟨hpd, hu⟩, by omega, ?_, ?_⟩
        · intro w hw_odd hwy
          rw [hec_ne w hwy]
          exact hclean'.2.1 (some w) (by rw [pendantGraph_degree_some_ne B hwy]; exact hw_odd)
        · rw [hec_ne x hyx.symm, hec_ne y₀ hyy0.symm, hec_ne z hyz.symm]; exact hsum3_le2

private lemma pTree_of_clean_card3_step {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    {x y₀ z : W} (hVE : evenVerts B = {x, y₀, z})
    (y : W) (t : W → ℕ) (ht : ∀ v : W, v ≠ y → t v ≤ 2)
    (L : List (PathPiece B)) (hclean : IsCleanDecomp B L)
    (hbound : ∑ v ∈ ({x, y₀, z} : Finset W).erase y, Nat.dist (endCount L v) (t v) ≤
      (({x, y₀, z} : Finset W).erase y).card) :
    IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card W ∧
      endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ Fintype.card W + 1 := by
  have hsub : ({x, y₀, z} : Finset W).erase y ⊆ Finset.univ.erase y :=
    Finset.erase_subset_erase y (Finset.subset_univ _)
  have hsplit : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) =
      (∑ v ∈ ({x, y₀, z} : Finset W).erase y, Nat.dist (endCount L v) (t v)) +
      (∑ v ∈ (Finset.univ.erase y) \ (({x, y₀, z} : Finset W).erase y), Nat.dist (endCount L v) (t v)) := by
    rw [← Finset.sum_sdiff hsub, add_comm]
  have hodd_sum : ∑ v ∈ (Finset.univ.erase y) \ (({x, y₀, z} : Finset W).erase y),
      Nat.dist (endCount L v) (t v) ≤
      ((Finset.univ.erase y) \ (({x, y₀, z} : Finset W).erase y)).card := by
    calc ∑ v ∈ (Finset.univ.erase y) \ (({x, y₀, z} : Finset W).erase y), Nat.dist (endCount L v) (t v)
      _ ≤ ∑ _v ∈ (Finset.univ.erase y) \ (({x, y₀, z} : Finset W).erase y), 1 := by
          refine Finset.sum_le_sum (fun v hv => ?_)
          rcases Finset.mem_sdiff.mp hv with ⟨hvU, hvNot⟩
          have hv_not3 : v ∉ ({x, y₀, z} : Finset W) := fun hm =>
            hvNot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hvU).1, hm⟩)
          have hv_odd : Odd (B.degree v) := by
            rw [← Nat.not_even_iff_odd]; intro hev
            exact hv_not3 (hVE ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hev⟩)
          rw [hclean.2.1 v hv_odd]
          have htv := ht v (Finset.mem_erase.mp hvU).1
          rw [Nat.dist]; omega
      _ = ((Finset.univ.erase y) \ (({x, y₀, z} : Finset W).erase y)).card := by simp
  have hcard_sum : (({x, y₀, z} : Finset W).erase y).card +
      ((Finset.univ.erase y) \ (({x, y₀, z} : Finset W).erase y)).card = Fintype.card W - 1 := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card hsub,
      Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
  have hcard_pos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨y⟩
  have hS_le : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ Fintype.card W - 1 := by omega
  have hey_le2 : endCount L y ≤ 2 := by
    rcases Nat.even_or_odd (B.degree y) with hy_ev | hy_odd
    · rcases hclean.2.2 y hy_ev with h | h <;> omega
    · rw [hclean.2.1 y hy_odd]; omega
  exact ⟨hclean.1, by omega, by omega⟩

private theorem pTree_of_evenVerts_card_three {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B)
    (hg3 : (evenVerts B).card = 3) :
    PTree B := by
  classical
  obtain ⟨x, y₀, z, hxy0, hxz, hy0z, hVE⟩ := Finset.card_eq_three.mp hg3
  by_cases hK3 : B.Adj x y₀ ∧ B.Adj x z ∧ B.Adj y₀ z
  ·
    have hodd : Odd (Fintype.card W) := by
      rcases Nat.even_or_odd (Fintype.card W) with hev | hodd
      · exfalso
        have hsum : Even (∑ v : W, B.degree v) := by
          rw [B.sum_degrees_eq_twice_card_edges]; exact ⟨B.edgeFinset.card, by omega⟩
        have hodd_c : Even (Finset.univ.filter (fun v : W => Odd (B.degree v))).card := by
          have hmod : (∑ v : W, B.degree v) % 2 =
              (Finset.univ.filter (fun v : W => Odd (B.degree v))).card % 2 := by
            have h1 : ∀ S : Finset W, (∑ v ∈ S, B.degree v) % 2 =
                (S.filter (fun v => Odd (B.degree v))).card % 2 := by
              intro S; induction S using Finset.induction_on with
              | empty => simp
              | @insert u s hu ih =>
                rw [Finset.sum_insert hu, Finset.filter_insert]
                by_cases huo : Odd (B.degree u)
                · rw [if_pos huo, Finset.card_insert_of_notMem (by simp [hu])]
                  rcases huo with ⟨k, hk⟩; omega
                · rw [if_neg huo]
                  have hue : Even (B.degree u) := Nat.not_odd_iff_even.mp huo
                  rcases hue with ⟨k, hk⟩; omega
            exact h1 Finset.univ
          rcases hsum with ⟨k, hk⟩; exact Nat.even_iff.mpr (by omega)
        have hpart : (evenVerts B).card +
            (Finset.univ.filter (fun v : W => Odd (B.degree v))).card = Fintype.card W := by
          have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W))
            (p := fun v : W => Even (B.degree v))
          rw [Finset.card_univ] at h1
          have heq_f : Finset.univ.filter (fun v : W => ¬Even (B.degree v)) =
              Finset.univ.filter (fun v : W => Odd (B.degree v)) := by
            ext v; simp [Nat.not_even_iff_odd]
          rw [heq_f] at h1; exact h1
        rcases hev with ⟨a, ha⟩; rcases hodd_c with ⟨b, hb⟩; omega
      · exact hodd

    have hL_x := clean_card3_K3_avoid_one B hxy0 hxz hy0z hVE hK3.2.2
    have hL_y0 := clean_card3_K3_avoid_one B hxy0.symm hy0z hxz
      (by rw [hVE]; ext u; simp [or_left_comm]) hK3.2.1
    have hL_z := clean_card3_K3_avoid_one B hxz.symm hy0z.symm hxy0
      (by rw [hVE]; ext u; simp [or_comm, or_left_comm]) hK3.1
    intro y t ht
    by_cases hy3 : y ∈ ({x, y₀, z} : Finset W)
    ·
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy3
      rcases hy3 with h | h | h
      · subst y
        have her : ({x, y₀, z} : Finset W).erase x = {y₀, z} := by
          ext u; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hne, rfl | rfl | rfl⟩; exact absurd rfl hne; exact Or.inl rfl; exact Or.inr rfl
          · rintro (rfl | rfl); exact ⟨hxy0.symm, Or.inr (Or.inl rfl)⟩; exact ⟨hxz.symm, Or.inr (Or.inr rfl)⟩
        have hty0 := ht y₀ hxy0.symm
        have htz := ht z hxz.symm
        by_cases h0 : t y₀ = 0
        · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_y0
          refine ⟨L, pTree_of_clean_card3_step B hVE x t ht L hc ?_⟩
          rw [her, Finset.sum_pair hy0z, Finset.card_pair hy0z, he0, he2b, h0]
          simp only [Nat.dist]; omega
        · by_cases h0' : t z = 0
          · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_z
            refine ⟨L, pTree_of_clean_card3_step B hVE x t ht L hc ?_⟩
            rw [her, Finset.sum_pair hy0z, Finset.card_pair hy0z, he2b, he0, h0']
            simp only [Nat.dist]; omega
          · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_x
            refine ⟨L, pTree_of_clean_card3_step B hVE x t ht L hc ?_⟩
            rw [her, Finset.sum_pair hy0z, Finset.card_pair hy0z, he2a, he2b]
            simp only [Nat.dist]; omega
      · subst y
        have her : ({x, y₀, z} : Finset W).erase y₀ = {x, z} := by
          ext u; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hne, rfl | rfl | rfl⟩; exact Or.inl rfl; exact absurd rfl hne; exact Or.inr rfl
          · rintro (rfl | rfl); exact ⟨hxy0, Or.inl rfl⟩; exact ⟨hy0z.symm, Or.inr (Or.inr rfl)⟩
        have htx := ht x hxy0
        have htz := ht z hy0z.symm
        by_cases h0 : t x = 0
        · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_x
          refine ⟨L, pTree_of_clean_card3_step B hVE y₀ t ht L hc ?_⟩
          rw [her, Finset.sum_pair hxz, Finset.card_pair hxz, he0, he2b, h0]
          simp only [Nat.dist]; omega
        · by_cases h0' : t z = 0
          · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_z
            refine ⟨L, pTree_of_clean_card3_step B hVE y₀ t ht L hc ?_⟩
            rw [her, Finset.sum_pair hxz, Finset.card_pair hxz, he2a, he0, h0']
            simp only [Nat.dist]; omega
          · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_y0
            refine ⟨L, pTree_of_clean_card3_step B hVE y₀ t ht L hc ?_⟩
            rw [her, Finset.sum_pair hxz, Finset.card_pair hxz, he2a, he2b]
            simp only [Nat.dist]; omega
      · subst y
        have her : ({x, y₀, z} : Finset W).erase z = {x, y₀} := by
          ext u; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hne, rfl | rfl | rfl⟩; exact Or.inl rfl; exact Or.inr rfl; exact absurd rfl hne
          · rintro (rfl | rfl); exact ⟨hxz, Or.inl rfl⟩; exact ⟨hy0z, Or.inr (Or.inl rfl)⟩
        have htx := ht x hxz
        have hty0 := ht y₀ hy0z
        by_cases h0 : t x = 0
        · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_x
          refine ⟨L, pTree_of_clean_card3_step B hVE z t ht L hc ?_⟩
          rw [her, Finset.sum_pair hxy0, Finset.card_pair hxy0, he0, he2a, h0]
          simp only [Nat.dist]; omega
        · by_cases h0' : t y₀ = 0
          · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_y0
            refine ⟨L, pTree_of_clean_card3_step B hVE z t ht L hc ?_⟩
            rw [her, Finset.sum_pair hxy0, Finset.card_pair hxy0, he2a, he0, h0']
            simp only [Nat.dist]; omega
          · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_z
            refine ⟨L, pTree_of_clean_card3_step B hVE z t ht L hc ?_⟩
            rw [her, Finset.sum_pair hxy0, Finset.card_pair hxy0, he2a, he2b]
            simp only [Nat.dist]; omega
    ·
      have hy_odd : Odd (B.degree y) := by
        rw [← Nat.not_even_iff_odd]; intro hev
        exact hy3 (hVE ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ y, hev⟩)
      have her : ({x, y₀, z} : Finset W).erase y = {x, y₀, z} := Finset.erase_eq_of_notMem hy3
      have hne_y : x ≠ y ∧ y₀ ≠ y ∧ z ≠ y := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy3
        exact ⟨Ne.symm hy3.1, Ne.symm hy3.2.1, Ne.symm hy3.2.2⟩
      have htx := ht x hne_y.1
      have hty0 := ht y₀ hne_y.2.1
      have htz := ht z hne_y.2.2
      have hsum3 : ∀ f : W → ℕ, ∑ v ∈ ({x, y₀, z} : Finset W), f v = f x + f y₀ + f z := fun f => by
        rw [Finset.sum_insert (by simp [hxy0, hxz]), Finset.sum_pair hy0z, add_assoc]
      have hcard3 : ({x, y₀, z} : Finset W).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy0, hxz]), Finset.card_pair hy0z]
      by_cases hall0 : t x = 0 ∧ t y₀ = 0 ∧ t z = 0
      ·
        obtain ⟨L, hpd, hey_le3, hodd_ec, hsum_le2⟩ :=
          decomp_card3_K3_odd_root B hodd h2c.2.1 hxy0 hxz hy0z hVE hy_odd
        have hsub : ({x, y₀, z} : Finset W) ⊆ Finset.univ.erase y := fun u hu =>
          Finset.mem_erase.mpr ⟨fun h => hy3 (h ▸ hu), Finset.mem_univ u⟩
        have hsplit : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) =
            (∑ v ∈ ({x, y₀, z} : Finset W), Nat.dist (endCount L v) (t v)) +
            (∑ v ∈ (Finset.univ.erase y) \ ({x, y₀, z} : Finset W), Nat.dist (endCount L v) (t v)) := by
          rw [← Finset.sum_sdiff hsub, add_comm]
        have h3_le2 : ∑ v ∈ ({x, y₀, z} : Finset W), Nat.dist (endCount L v) (t v) ≤ 2 := by
          rw [hsum3, hall0.1, hall0.2.1, hall0.2.2]
          simp only [Nat.dist]; omega
        have hodd_le : ∑ v ∈ (Finset.univ.erase y) \ ({x, y₀, z} : Finset W),
            Nat.dist (endCount L v) (t v) ≤
            ((Finset.univ.erase y) \ ({x, y₀, z} : Finset W)).card := by
          calc ∑ v ∈ (Finset.univ.erase y) \ ({x, y₀, z} : Finset W), Nat.dist (endCount L v) (t v)
            _ ≤ ∑ _v ∈ (Finset.univ.erase y) \ ({x, y₀, z} : Finset W), 1 := by
                refine Finset.sum_le_sum (fun v hv => ?_)
                rcases Finset.mem_sdiff.mp hv with ⟨hvU, hvNot⟩
                have hv_odd : Odd (B.degree v) := by
                  rw [← Nat.not_even_iff_odd]; intro hev
                  exact hvNot (hVE ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hev⟩)
                rw [hodd_ec v hv_odd (Finset.mem_erase.mp hvU).1]
                have htv := ht v (Finset.mem_erase.mp hvU).1; rw [Nat.dist]; omega
            _ = ((Finset.univ.erase y) \ ({x, y₀, z} : Finset W)).card := by simp
        have hcard_diff : ((Finset.univ.erase y) \ ({x, y₀, z} : Finset W)).card = Fintype.card W - 4 := by
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ y),
            Finset.card_univ, hcard3]; omega
        have hcard_ge4 : 4 ≤ Fintype.card W := by
          have h4 : (insert y ({x, y₀, z} : Finset W)).card ≤ Fintype.card W := Finset.card_le_univ _
          rw [Finset.card_insert_of_notMem hy3, hcard3] at h4; exact h4
        exact ⟨L, hpd, by omega, by omega⟩
      ·
        by_cases hx0 : t x = 0
        · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_x
          refine ⟨L, pTree_of_clean_card3_step B hVE y t ht L hc ?_⟩
          rw [her, hsum3, hcard3, he0, he2a, he2b, hx0]
          simp only [Nat.dist]; omega
        · by_cases hy00 : t y₀ = 0
          · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_y0
            refine ⟨L, pTree_of_clean_card3_step B hVE y t ht L hc ?_⟩
            rw [her, hsum3, hcard3, he0, he2a, he2b, hy00]
            simp only [Nat.dist]; omega
          · by_cases hz0 : t z = 0
            · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_z
              refine ⟨L, pTree_of_clean_card3_step B hVE y t ht L hc ?_⟩
              rw [her, hsum3, hcard3, he0, he2a, he2b, hz0]
              simp only [Nat.dist]; omega
            ·
              by_cases hx1 : t x = 1
              · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_x
                refine ⟨L, pTree_of_clean_card3_step B hVE y t ht L hc ?_⟩
                rw [her, hsum3, hcard3, he0, he2a, he2b, hx1]
                simp only [Nat.dist]; omega
              · by_cases hy01 : t y₀ = 1
                · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_y0
                  refine ⟨L, pTree_of_clean_card3_step B hVE y t ht L hc ?_⟩
                  rw [her, hsum3, hcard3, he0, he2a, he2b, hy01]
                  simp only [Nat.dist]; omega
                · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_z
                  refine ⟨L, pTree_of_clean_card3_step B hVE y t ht L hc ?_⟩
                  rw [her, hsum3, hcard3, he0, he2a, he2b]
                  simp only [Nat.dist]; omega
  ·
    push Not at hK3
    have hfor : IsEvenForest B := by
      by_cases h1 : ¬ B.Adj y₀ z
      · exact isEvenForest_of_card3_nonK3 B hxy0 hxz hy0z hVE h1
      · by_cases h2 : ¬ B.Adj x z
        · exact isEvenForest_of_card3_nonK3 B hxy0.symm hy0z hxz
            (by rw [hVE]; ext u; simp [or_left_comm]) h2
        · have h3 : ¬ B.Adj x y₀ := fun h => h1 (hK3 h (by tauto))
          exact isEvenForest_of_card3_nonK3 B hxz.symm hy0z.symm hxy0
            (by rw [hVE]; ext u; simp [or_comm, or_left_comm]) h3
    exact pTree_of_halfClean_twoConnected B h2c (halfClean_of_evenForest B hfor)

private theorem halfClean_of_evenVerts_card_four {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B)
    (hg4 : (evenVerts B).card = 4) :
    HalfClean B := by
  classical
  have heven : Even (Fintype.card W) := by
    rcases Nat.even_or_odd (Fintype.card W) with h | hodd
    · exact h
    · exfalso
      have := odd_card_evenVerts_of_odd_card B hodd
      rw [hg4] at this; rcases this with ⟨k, hk⟩; omega
  intro B₀ hB₀_ev
  have hB₀_sub : B₀ ⊆ evenVerts B := fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, hB₀_ev u hu⟩
  have hB₀_le4 : B₀.card ≤ 4 := hg4 ▸ Finset.card_le_card hB₀_sub
  by_cases h1 : B₀.card = 1
  · exact halfCleanAt_even_g4_card1 heven h2c hg4 hB₀_sub h1
  by_cases h04 : B₀.card = 0 ∨ B₀.card = 4
  · obtain ⟨v, hvE⟩ := Finset.card_pos.mp (by omega : 0 < (evenVerts B).card)
    have her3 : ((evenVerts B).erase v).card = 3 := by
      rw [Finset.card_erase_of_mem hvE, hg4]
    obtain ⟨x, y, z, hxy, hxz, hyz, her_eq⟩ := Finset.card_eq_three.mp her3
    have hvx : v ≠ x := (Finset.mem_erase.mp (her_eq.symm ▸ (by simp : x ∈ ({x, y, z} : Finset W)))).1.symm
    have hvy : v ≠ y := (Finset.mem_erase.mp (her_eq.symm ▸ (by simp : y ∈ ({x, y, z} : Finset W)))).1.symm
    have hvz : v ≠ z := (Finset.mem_erase.mp (her_eq.symm ▸ (by simp : z ∈ ({x, y, z} : Finset W)))).1.symm
    have hVE_eq : evenVerts B = {v, x, y, z} := by
      rw [← Finset.insert_erase hvE]; exact congrArg (insert v) her_eq
    obtain ⟨L, hclean, hlen, _⟩ :=
      clean_even_g4_at_v_of_connected B heven h2c.2.1 hvx hvy hvz hxy hxz hyz hVE_eq
    have hS_le2 : 2 * (evenSupport B L).card ≤ 4 :=
      hg4 ▸ two_mul_evenSupport_le_of_clean_len heven hclean hlen
    rcases h04 with h0 | h4
    · have hBe : B₀ = ∅ := Finset.card_eq_zero.mp h0
      exact ⟨L, hclean, by simp [hBe]⟩
    · have hinter : (B₀ ∩ evenSupport B L).card ≤ (evenSupport B L).card :=
        Finset.card_le_card Finset.inter_subset_right
      exact ⟨L, hclean, by omega⟩
  · have hcomp_pos : 0 < (evenVerts B \ B₀).card := by
      rw [Finset.card_sdiff_of_subset hB₀_sub]; omega
    obtain ⟨v, hv_sdiff⟩ := Finset.card_pos.mp hcomp_pos
    have hvE : v ∈ evenVerts B := (Finset.mem_sdiff.mp hv_sdiff).1
    have hvNot : v ∉ B₀ := (Finset.mem_sdiff.mp hv_sdiff).2
    have her3 : ((evenVerts B).erase v).card = 3 := by
      rw [Finset.card_erase_of_mem hvE, hg4]
    obtain ⟨x, y, z, hxy, hxz, hyz, her_eq⟩ := Finset.card_eq_three.mp her3
    have hvx : v ≠ x := (Finset.mem_erase.mp (her_eq.symm ▸ (by simp : x ∈ ({x, y, z} : Finset W)))).1.symm
    have hvy : v ≠ y := (Finset.mem_erase.mp (her_eq.symm ▸ (by simp : y ∈ ({x, y, z} : Finset W)))).1.symm
    have hvz : v ≠ z := (Finset.mem_erase.mp (her_eq.symm ▸ (by simp : z ∈ ({x, y, z} : Finset W)))).1.symm
    have hVE_eq : evenVerts B = {v, x, y, z} := by
      rw [← Finset.insert_erase hvE]; exact congrArg (insert v) her_eq
    obtain ⟨L, hclean, hlen, hecv⟩ :=
      clean_even_g4_at_v_of_connected B heven h2c.2.1 hvx hvy hvz hxy hxz hyz hVE_eq
    have hS_le2 : 2 * (evenSupport B L).card ≤ 4 :=
      hg4 ▸ two_mul_evenSupport_le_of_clean_len heven hclean hlen
    have hvS : v ∈ evenSupport B L := mem_evenSupport.mpr ⟨(Finset.mem_filter.mp hvE).2, hecv⟩
    have hsub : B₀ ∩ evenSupport B L ⊆ (evenSupport B L).erase v := fun w hw =>
      Finset.mem_erase.mpr ⟨fun h => hvNot (h ▸ (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩
    have hcard_le : (B₀ ∩ evenSupport B L).card ≤ (evenSupport B L).card - 1 := by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hvS] at hle; exact hle
    exact ⟨L, hclean, by omega⟩

private theorem pTree_of_evenVerts_card_four {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B)
    (hg4 : (evenVerts B).card = 4) :
    PTree B :=
  pTree_of_halfClean_twoConnected B h2c (halfClean_of_evenVerts_card_four B h2c hg4)

private theorem r2_h2_goal_of_pTree {k : ℕ} {B : SimpleGraph (Fin k)}
    (hPT : PTree B) (y : Fin k) (t : Fin k → ℕ) (ht : ∀ v, t v ≤ 2) :
    ∃ L : List (Fin k × Fin k × B.Subgraph),
      (∀ x ∈ L, x.1 ≠ x.2.1 ∧ ∃ p : B.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2) ∧
      L.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet) ∧
      (⋃ x ∈ L, x.2.2.edgeSet) = B.edgeSet ∧
      let e (v : Fin k) : ℕ := L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v))
      let S : ℕ := ∑ v ∈ Finset.univ.erase y, Int.natAbs ((e v : ℤ) - (t v : ℤ))
      S + 1 ≤ k ∧ e y + S ≤ k + 1 := by
  obtain ⟨L, ⟨hdisj, hedge⟩, hS1, hS2⟩ := hPT y t (fun v _ => ht v)
  let L' : List (Fin k × Fin k × B.Subgraph) :=
    L.map (fun P => (P.fst, P.snd, P.walk.toSubgraph))
  have hmem : ∀ x ∈ L', x.1 ≠ x.2.1 ∧ ∃ p : B.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨P, _, rfl⟩
    exact ⟨P.ne_ends, P.walk, P.isPath, rfl⟩
  have hdisj' : L'.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet) :=
    List.pairwise_map.mpr hdisj
  have hedge' : (⋃ x ∈ L', x.2.2.edgeSet) = B.edgeSet := by
    rw [← hedge]
    ext e
    simp only [L', edgeUnion, Set.mem_iUnion, List.mem_map, exists_prop]
    constructor
    · rintro ⟨_, ⟨P, hP, rfl⟩, he⟩; exact ⟨P, hP, he⟩
    · rintro ⟨P, hP, he⟩; exact ⟨(P.fst, P.snd, P.walk.toSubgraph), ⟨P, hP, rfl⟩, he⟩
  have hend : ∀ v : Fin k, L'.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) = endCount L v := by
    intro v
    simp only [L', endCount, List.countP_map]
    congr 1
    funext P
    simp only [Function.comp_apply]
    by_cases h : v = P.fst ∨ v = P.snd
    · have h' : P.fst = v ∨ P.snd = v := h.imp Eq.symm Eq.symm
      simp [h, h']
    · have h' : ¬(P.fst = v ∨ P.snd = v) := fun h'' => h (h''.imp Eq.symm Eq.symm)
      simp [h, h']
  have hsum : ∑ v ∈ Finset.univ.erase y,
      Int.natAbs ((L'.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) : ℤ) - (t v : ℤ)) =
      ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hend v]
    unfold Nat.dist
    omega
  refine ⟨L', hmem, hdisj', hedge', ?_, ?_⟩
  · dsimp only
    rw [hsum]
    simpa [Fintype.card_fin] using hS1
  · dsimp only
    rw [hsum, hend y]
    simpa [Fintype.card_fin] using hS2

end Helpers

def H1 : Prop :=
  ∀ (k : ℕ) (B : SimpleGraph (Fin k)) [DecidableRel B.Adj],
    5 ≤ k →
    k ≤ 9 →
    B.Connected →
    (∀ v : Fin k, (B.induce {x : Fin k | x ≠ v}).Connected) →
    5 ≤ (Finset.univ.filter (fun v : Fin k => Even (B.degree v))).card →
    (∃ v : Fin k, 3 ≤ B.degree v) →
    (Odd k → ∀ w a b : Fin k, B.degree w = 2 → B.Adj w a → B.Adj w b → a ≠ b → B.Adj a b) →
    (∃ v : Fin k, 6 ≤ B.degree v) →
    ∀ (y : Fin k) (t : Fin k → ℕ), (∀ v, t v ≤ 2) →
      ∃ L : List (Fin k × Fin k × B.Subgraph),
        (∀ x ∈ L, x.1 ≠ x.2.1 ∧ ∃ p : B.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2) ∧
        L.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet) ∧
        (⋃ x ∈ L, x.2.2.edgeSet) = B.edgeSet ∧
        let e (v : Fin k) : ℕ := L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v))
        let S : ℕ := ∑ v ∈ Finset.univ.erase y, Int.natAbs ((e v : ℤ) - (t v : ℤ))
        S + 1 ≤ k ∧ e y + S ≤ k + 1

def H2 : Prop :=
  ∀ (k : ℕ) (B : SimpleGraph (Fin k)) [DecidableRel B.Adj],
    10 ≤ k →
    B.Connected →
    (∀ v : Fin k, (B.induce {x : Fin k | x ≠ v}).Connected) →
    5 ≤ (Finset.univ.filter (fun v : Fin k => Even (B.degree v))).card →
    (∃ v : Fin k, 3 ≤ B.degree v) →
    (Odd k → ∀ w a b : Fin k, B.degree w = 2 → B.Adj w a → B.Adj w b → a ≠ b → B.Adj a b) →
    (∃ v : Fin k, 6 ≤ B.degree v) →
    ∀ (y : Fin k) (t : Fin k → ℕ), (∀ v, t v ≤ 2) →
      ∃ L : List (Fin k × Fin k × B.Subgraph),
        (∀ x ∈ L, x.1 ≠ x.2.1 ∧ ∃ p : B.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2) ∧
        L.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet) ∧
        (⋃ x ∈ L, x.2.2.edgeSet) = B.edgeSet ∧
        let e (v : Fin k) : ℕ := L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v))
        let S : ℕ := ∑ v ∈ Finset.univ.erase y, Int.natAbs ((e v : ℤ) - (t v : ℤ))
        S + 1 ≤ k ∧ e y + S ≤ k + 1

theorem main : H1 → H2 → OMA.R_Erdos583_erdos_583_R2.H2 := by
  intro h1 h2 k B _ hk5 hconn h2c hge3 hdeg3 hodd2 hΔ6 y t ht
  by_cases hg4 : (Finset.univ.filter (fun v : Fin k => Even (B.degree v))).card ≤ 4
  · have h2cB : IsTwoConnected B := ⟨by rw [Fintype.card_fin]; omega, hconn, h2c⟩
    have hPT : PTree B := by
      have hcases : (evenVerts B).card = 3 ∨ (evenVerts B).card = 4 := by
        change (Finset.univ.filter (fun v : Fin k => Even (B.degree v))).card = 3 ∨
          (Finset.univ.filter (fun v : Fin k => Even (B.degree v))).card = 4
        omega
      rcases hcases with h3 | h4
      · exact pTree_of_evenVerts_card_three B h2cB h3
      · exact pTree_of_evenVerts_card_four B h2cB h4
    exact r2_h2_goal_of_pTree hPT y t ht
  · have hge5 : 5 ≤ (Finset.univ.filter (fun v : Fin k => Even (B.degree v))).card := by omega
    by_cases hle9 : k ≤ 9
    · exact h1 k B hk5 hle9 hconn h2c hge5 hdeg3 hodd2 hΔ6 y t ht
    · exact h2 k B (by omega) hconn h2c hge5 hdeg3 hodd2 hΔ6 y t ht

end OMA.R_Erdos583_erdos_583_R2_H2_R1

import OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R3

-- Reduction opg-decomposing-a-connected-graph-into-paths.R3.H2.R1 of step opg-decomposing-a-connected-graph-into-paths.R3.H2
-- Credit: @sbkoth

/-
Reduces Gallai's path decomposition conjecture for non-Eulerian connected graphs on |V| ≥ 3
vertices by unconditionally proving the exact forest/tree decomposition theorem in Lean:
every finite acyclic graph G decomposes into oddCount(G) / 2 edge-disjoint simple paths
(hence 2 * m = oddCount(G) ≤ |V| ≤ |V| + 1).

The proof proceeds by strong induction on |E(G)|:
1. If E(G) is nonempty, take a longest simple path P from u to v (length ≥ 1).
2. By acyclicity and maximality, deg_G(u) = deg_G(v) = 1.
3. Deleting E(P) yields a strictly smaller acyclic graph G' where u and v drop to degree 0,
   internal vertices of P lose 2 from their degree, and vertices outside P keep their degree,
   so oddCount(G') + 2 = oddCount(G).
4. Lifting the IH path decomposition of G' via Walk.mapLe and prepending P finishes the step.

The remaining cyclic (¬ G.IsAcyclic) connected graphs with at least two odd-degree vertices
are split into:
- H1: semi-Eulerian cyclic graphs (exactly two odd-degree vertices).
- H2: cyclic graphs with more than two (i.e., at least four) odd-degree vertices.
-/

namespace OMA.R_opg_decomposing_a_connected_graph_into_paths_R3_H2_R1

open OMA.S_opg_decomposing_a_connected_graph_into_paths SimpleGraph
open scoped Classical

private lemma mem_support_of_mem_edges_left {V : Type*} {G : SimpleGraph V} {u v x : V}
    (w : G.Walk u v) {y : V} (he : s(x, y) ∈ w.edges) : x ∈ w.support :=
  w.fst_mem_support_of_mem_edges he

private lemma mem_support_of_mem_edges_right {V : Type*} {G : SimpleGraph V} {u v x : V}
    (w : G.Walk u v) {y : V} (he : s(y, x) ∈ w.edges) : x ∈ w.support :=
  w.fst_mem_support_of_mem_edges (by simpa [Sym2.eq_swap] using he)

private lemma exists_longest_path {V : Type} [Fintype V] (G : SimpleGraph V)
    (hne : G.edgeSet.Nonempty) :
    ∃ (u v : V) (P : G.Walk u v), P.IsPath ∧ 1 ≤ P.length ∧
      ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length := by
  obtain ⟨e, he⟩ := hne
  have hex1 : ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = 1 := by
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := by simpa [SimpleGraph.mem_edgeSet] using he
      exact ⟨a, b, Walk.cons hab Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hab]), rfl⟩
  let S : Finset ℕ := (Finset.range (Fintype.card V)).filter
    (fun k => ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = k)
  have hlen_lt : ∀ {u v : V} (p : G.Walk u v), p.IsPath → p.length < Fintype.card V := by
    intro u v p hp
    have hcard : p.support.length ≤ Fintype.card V := hp.support_nodup.length_le_card
    have hsup : p.support.length = p.length + 1 := p.length_support
    omega
  have h1S : 1 ∈ S := by
    obtain ⟨u, v, p, hp, hlen⟩ := hex1
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [← hlen]; exact hlen_lt p hp), u, v, p, hp, hlen⟩
  let L : ℕ := S.max' ⟨1, h1S⟩
  have hLS : L ∈ S := Finset.max'_mem S ⟨1, h1S⟩
  have h1L : 1 ≤ L := Finset.le_max' S 1 h1S
  obtain ⟨_, u, v, P, hP, hPlen⟩ := Finset.mem_filter.mp hLS
  refine ⟨u, v, P, hP, by omega, ?_⟩
  intro x y Q hQ
  rw [hPlen]
  apply Finset.le_max' S Q.length
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlen_lt Q hQ), x, y, Q, hQ, rfl⟩

private lemma start_unique_neighbor_of_maximal_path {V : Type} [Fintype V] {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {u w v : V} (huw : G.Adj u w) (rest : G.Walk w v)
    (hP : (Walk.cons huw rest).IsPath)
    (hmax : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ (Walk.cons huw rest).length) :
    G.neighborFinset u = {w} := by
  ext z
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
  constructor
  · intro huz
    by_contra hzw
    by_cases hz : z ∈ (Walk.cons huw rest).support
    · -- z is in rest.support and z ≠ w, forming a cycle with u.
      have hzu : z ≠ u := (G.ne_of_adj huz).symm
      have hz_rest : z ∈ rest.support := by
        simp only [Walk.support_cons, List.mem_cons] at hz
        exact hz.resolve_left hzu
      let q : G.Walk w z := rest.takeUntil z hz_rest
      have hq_path : q.IsPath := (Walk.IsPath.of_cons hP).takeUntil hz_rest
      have hu_not_rest : u ∉ rest.support := (List.nodup_cons.mp hP.support_nodup).1
      have hu_not_q : u ∉ q.support := fun huq =>
        hu_not_rest (rest.support_takeUntil_subset_support hz_rest huq)
      have hpath_uq : (Walk.cons huw q).IsPath := Walk.IsPath.cons hq_path hu_not_q
      have hne_edge : s(z, u) ∉ (Walk.cons huw q).edges := by
        simp only [Walk.edges_cons, List.mem_cons, not_or]
        constructor
        · intro heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hzu h1
          · exact hzw h1
        · intro hmem
          exact hu_not_q (mem_support_of_mem_edges_right q hmem)
      have hcyc : (Walk.cons huz.symm (Walk.cons huw q)).IsCycle :=
        { edges_nodup := List.nodup_cons.mpr ⟨hne_edge, hpath_uq.edges_nodup⟩
          ne_nil := by rintro ⟨⟩
          support_nodup := by
            simp only [Walk.support_cons, List.tail_cons]
            exact hpath_uq.support_nodup }
      exact hacyc _ hcyc
    · -- Extending P by edge u - z yields a strictly longer path.
      have hP' : (Walk.cons huz.symm (Walk.cons huw rest)).IsPath :=
        Walk.IsPath.cons hP hz
      have hle := hmax z v _ hP'
      simp only [Walk.length_cons] at hle
      omega
  · rintro rfl
    exact huw

private lemma edge_mem_path_start_iff {V : Type*} {G : SimpleGraph V} {u w v y : V}
    (huw : G.Adj u w) (rest : G.Walk w v) (hP : (Walk.cons huw rest).IsPath) :
    s(u, y) ∈ (Walk.cons huw rest).edges ↔ y = w := by
  have hu_not : u ∉ rest.support := (List.nodup_cons.mp hP.support_nodup).1
  simp only [Walk.edges_cons, List.mem_cons]
  constructor
  · rintro (heq | hmem)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (G.ne_of_adj huw)
    · exact absurd (mem_support_of_mem_edges_left rest hmem) hu_not
  · rintro rfl
    exact Or.inl rfl

private lemma neighbor_deleteEdges_internal {V : Type} [Fintype V] {G : SimpleGraph V}
    {u v x : V} (P : G.Walk u v) (hP : P.IsPath)
    (hx : x ∈ P.support) (hxu : x ≠ u) (hxv : x ≠ v) :
    ∃ a b : V, a ≠ b ∧ a ∈ G.neighborFinset x ∧ b ∈ G.neighborFinset x ∧
      (G.deleteEdges {e | e ∈ P.edges}).neighborFinset x =
        ((G.neighborFinset x).erase a).erase b := by
  let p1 : G.Walk u x := P.takeUntil x hx
  let p2 : G.Walk x v := P.dropUntil x hx
  have hspec : p1.append p2 = P := P.take_spec hx
  have hp1_path : p1.IsPath := hP.takeUntil hx
  have hp2_path : p2.IsPath := hP.dropUntil hx
  have hlen1 : 1 ≤ p1.length := by
    cases h : p1 with
    | nil => exact absurd rfl hxu.symm
    | cons _ _ => simp
  have hlen2 : 1 ≤ p2.length := by
    cases h : p2 with
    | nil => exact absurd rfl hxv
    | cons _ _ => simp
  -- Extract the edge of p1.reverse leaving x (to a) and of p2 leaving x (to b).
  have hr1 : ∃ (a : V) (hxa : G.Adj x a) (r1 : G.Walk a u), p1.reverse = Walk.cons hxa r1 := by
    cases h : p1.reverse with
    | nil => exact absurd rfl hxu
    | @cons _ a _ hxa r1 => exact ⟨a, hxa, r1, rfl⟩
  have hr2 : ∃ (b : V) (hxb : G.Adj x b) (r2 : G.Walk b v), p2 = Walk.cons hxb r2 := by
    cases h : p2 with
    | nil => exact absurd rfl hxv
    | @cons _ b _ hxb r2 => exact ⟨b, hxb, r2, rfl⟩
  obtain ⟨a, hxa, r1, hp1r⟩ := hr1
  obtain ⟨b, hxb, r2, hp2e⟩ := hr2
  have hp1r_path : (Walk.cons hxa r1).IsPath := hp1r ▸ hp1_path.reverse
  have hp2e_path : (Walk.cons hxb r2).IsPath := hp2e ▸ hp2_path
  have ha_mem_p1 : a ∈ p1.support := by
    have : a ∈ p1.reverse.support := by rw [hp1r]; simp
    simpa [Walk.support_reverse] using this
  have hb_mem_p2 : b ∈ p2.support := by rw [hp2e]; simp
  have hab : a ≠ b := by
    intro heq
    subst heq
    -- a is in both p1.support and p2.support, while p1.append p2 is a path and a ≠ x.
    have hnd : (p1.append p2).support.Nodup := hspec ▸ hP.support_nodup
    rw [Walk.support_append] at hnd
    have ha_in_tail : a ∈ p2.support.tail := by
      have hne : a ≠ x := (G.ne_of_adj hxa).symm
      rw [hp2e] at hb_mem_p2 ⊢
      simp only [Walk.support_cons, List.tail_cons]
      simp only [Walk.support_cons, List.mem_cons] at hb_mem_p2
      exact hb_mem_p2.resolve_left hne
    have hdisj := List.disjoint_of_nodup_append hnd
    exact hdisj ha_mem_p1 ha_in_tail
  refine ⟨a, b, hab, (SimpleGraph.mem_neighborFinset G x a).mpr hxa,
    (SimpleGraph.mem_neighborFinset G x b).mpr hxb, ?_⟩
  ext y
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq,
    Finset.mem_erase]
  have hedge : s(x, y) ∈ P.edges ↔ y = a ∨ y = b := by
    rw [← hspec, Walk.edges_append, List.mem_append]
    have h1 : s(x, y) ∈ p1.edges ↔ y = a := by
      rw [← List.mem_reverse, ← Walk.edges_reverse, hp1r]
      exact edge_mem_path_start_iff hxa r1 hp1r_path
    have h2 : s(x, y) ∈ p2.edges ↔ y = b := by
      rw [hp2e]
      exact edge_mem_path_start_iff hxb r2 hp2e_path
    rw [h1, h2]
  rw [hedge]
  tauto

private lemma forest_path_decomposition_aux (m_edges : ℕ) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet],
      G.edgeFinset.card = m_edges → G.IsAcyclic →
        ∃ m : ℕ, 2 * m = (Finset.univ.filter (fun v : V => Odd (G.degree v))).card ∧
          HasPathDecomposition G m := by
  induction m_edges using Nat.strong_induction_on with
  | h k ih =>
    intro V _ G _ hcard hacyc
    by_cases hemp : G.edgeSet = ∅
    · have hzero : ∀ v : V, G.degree v = 0 := by
        intro v
        rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
        have hmem : s(v, w) ∈ G.edgeSet := by simpa [SimpleGraph.mem_edgeSet] using hadj
        rw [hemp] at hmem
        exact Set.notMem_empty _ hmem
      refine ⟨0, ?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
      · have : (Finset.univ.filter (fun v : V => Odd (G.degree v))) = ∅ := by
          ext v; simp [hzero v]
        simp [this]
      · intro e he; rw [hemp] at he; exact (Set.notMem_empty _ he).elim
    · have hne : G.edgeSet.Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨u, v, P, hP, hPlen, hmax⟩ := exists_longest_path G hne
      have huv : u ≠ v := by
        intro heq
        subst heq
        have : P.length = 0 := by
          have := hP.support_nodup
          cases P with
          | nil => rfl
          | cons _ rest =>
            simp only [Walk.support_cons, List.nodup_cons] at this
            exact absurd (Walk.end_mem_support rest) this.1
        omega
      have hu_nb : ∃ (w1 : V) (huw1 : G.Adj u w1) (r1 : G.Walk w1 v), P = Walk.cons huw1 r1 := by
        cases h : P with
        | nil => simp [h] at hPlen
        | @cons _ w1 _ huw1 r1 => exact ⟨w1, huw1, r1, rfl⟩
      obtain ⟨w1, huw1, r1, hPe⟩ := hu_nb
      have hv_nb : ∃ (w2 : V) (hvw2 : G.Adj v w2) (r2 : G.Walk w2 u), P.reverse = Walk.cons hvw2 r2 := by
        cases h : P.reverse with
        | nil =>
          have : P.reverse.length = 0 := by simp [h]
          rw [Walk.length_reverse] at this; omega
        | @cons _ w2 _ hvw2 r2 => exact ⟨w2, hvw2, r2, rfl⟩
      obtain ⟨w2, hvw2, r2, hPre⟩ := hv_nb
      have hdeg_u_set : G.neighborFinset u = {w1} :=
        start_unique_neighbor_of_maximal_path hacyc huw1 r1 (hPe ▸ hP)
          (fun x y Q hQ => by rw [← hPe]; exact hmax x y Q hQ)
      have hdeg_v_set : G.neighborFinset v = {w2} :=
        start_unique_neighbor_of_maximal_path hacyc hvw2 r2 (hPre ▸ hP.reverse)
          (fun x y Q hQ => by
            rw [← hPre, Walk.length_reverse]
            exact hmax x y Q hQ)
      have hdeg_u : G.degree u = 1 := by simp [SimpleGraph.degree, hdeg_u_set]
      have hdeg_v : G.degree v = 1 := by simp [SimpleGraph.degree, hdeg_v_set]
      let G' : SimpleGraph V := G.deleteEdges {e | e ∈ P.edges}
      have hle : G' ≤ G := SimpleGraph.deleteEdges_le _
      have hacyc' : G'.IsAcyclic := hacyc.anti hle
      have hcard_lt : G'.edgeFinset.card < G.edgeFinset.card := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro e he
          exact Set.mem_toFinset.mpr (SimpleGraph.edgeSet_mono hle (Set.mem_toFinset.mp he))
        · intro heq
          have heG : s(u, w1) ∈ G.edgeFinset := by
            rw [SimpleGraph.mem_edgeFinset]
            simpa [SimpleGraph.mem_edgeSet] using huw1
          rw [← heq, SimpleGraph.mem_edgeFinset] at heG
          have : s(u, w1) ∉ P.edges := (by
            simpa [G', SimpleGraph.edgeSet_deleteEdges] using heG : _ ∧ s(u, w1) ∉ P.edges).2
          apply this
          rw [hPe]; simp
      have hdeg_u' : G'.degree u = 0 := by
        rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy
        simp only [G', SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq] at hy
        have hyG : y ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u y).mpr hy.1
        rw [hdeg_u_set, Finset.mem_singleton] at hyG
        subst hyG
        exact hy.2 (by rw [hPe]; simp)
      have hdeg_v' : G'.degree v = 0 := by
        rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy
        simp only [G', SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq] at hy
        have hyG : y ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v y).mpr hy.1
        rw [hdeg_v_set, Finset.mem_singleton] at hyG
        subst hyG
        have : s(v, y) ∈ P.reverse.edges := by rw [hPre]; simp
        rw [Walk.edges_reverse, List.mem_reverse] at this
        exact hy.2 this
      have hodd_iff : ∀ x : V, Odd (G'.degree x) ↔ Odd (G.degree x) ∧ x ≠ u ∧ x ≠ v := by
        intro x
        by_cases hxu : x = u
        · subst hxu; simp [hdeg_u']
        · by_cases hxv : x = v
          · subst hxv; simp [hdeg_v']
          · by_cases hx : x ∈ P.support
            · obtain ⟨a, b, hab, ha, hb, hnb⟩ := neighbor_deleteEdges_internal P hP hx hxu hxv
              have hdeg2 : G'.degree x + 2 = G.degree x := by
                simp only [SimpleGraph.degree, G'] at hnb ⊢
                rw [hnb]
                have hb' : b ∈ (G.neighborFinset x).erase a :=
                  Finset.mem_erase.mpr ⟨hab.symm, hb⟩
                have c1 := Finset.card_erase_add_one hb'
                have c2 := Finset.card_erase_add_one ha
                omega
              constructor
              · intro ho; refine ⟨?_, hxu, hxv⟩; obtain ⟨t, ht⟩ := ho; exact ⟨t + 1, by omega⟩
              · rintro ⟨ho, _, _⟩; obtain ⟨t, ht⟩ := ho; exact ⟨t - 1, by omega⟩
            · have hnb : G'.neighborFinset x = G.neighborFinset x := by
                ext y
                simp only [G', SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq]
                exact ⟨And.left, fun h => ⟨h, fun hm => hx (mem_support_of_mem_edges_left P hm)⟩⟩
              have hdeq : G'.degree x = G.degree x := by simp only [SimpleGraph.degree, hnb]
              simp [hdeq, hxu, hxv]
      have hfilter_eq : Finset.univ.filter (fun x : V => Odd (G'.degree x)) =
          ((Finset.univ.filter (fun x : V => Odd (G.degree x))).erase u).erase v := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hodd_iff]
        tauto
      have hodd_step : (Finset.univ.filter (fun x : V => Odd (G'.degree x))).card + 2 =
          (Finset.univ.filter (fun x : V => Odd (G.degree x))).card := by
        rw [hfilter_eq]
        have hu_in : u ∈ Finset.univ.filter (fun x : V => Odd (G.degree x)) := by
          simp [hdeg_u]
        have hv_in : v ∈ (Finset.univ.filter (fun x : V => Odd (G.degree x))).erase u := by
          simp [huv.symm, hdeg_v]
        have c1 := Finset.card_erase_add_one hv_in
        have c2 := Finset.card_erase_add_one hu_in
        omega
      obtain ⟨m', hm'_card, P', hP'_path, hP'_cov⟩ :=
        ih G'.edgeFinset.card (hcard ▸ hcard_lt) V G' rfl hacyc'
      have hm_eq : 2 * (m' + 1) = (Finset.univ.filter (fun v : V => Odd (G.degree v))).card := by
        have h1 : 2 * (m' + 1) = 2 * m' + 2 := by ring
        rw [h1, hm'_card, ← hodd_step]
        congr 1
        refine congrArg Finset.card ?_
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hd : ∀ (i1 i2 : Fintype (G'.neighborSet x)),
            @SimpleGraph.degree V G' x i1 = @SimpleGraph.degree V G' x i2 := by
          intro i1 i2
          simp only [SimpleGraph.degree]
          exact congrArg Finset.card (Finset.ext fun _ => by simp [SimpleGraph.mem_neighborFinset])
        rw [hd]
      refine ⟨m' + 1, hm_eq,
        Fin.cons (⟨u, v, P⟩ : Σ a b : V, G.Walk a b) (fun i => ⟨(P' i).1, (P' i).2.1, (P' i).2.2.mapLe hle⟩), ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact hP
        · intro j
          exact (hP'_path j).mapLe hle
      · intro e he
        have edges_mapLe : ∀ {a b : V} (w : G'.Walk a b),
            (w.mapLe hle).edges = w.edges := by
          intro a b w
          induction w with
          | nil => rfl
          | cons _ _ ih => simp [Walk.mapLe, ih]
        by_cases heP : e ∈ P.edges
        · refine ⟨0, ?_, ?_⟩
          · change e ∈ P.edges; exact heP
          · intro j hj
            refine Fin.cases (fun _ => rfl) (fun j' hj' => ?_) j hj
            change e ∈ ((P' j').2.2.mapLe hle).edges at hj'
            rw [edges_mapLe] at hj'
            have heG' : e ∈ G'.edgeSet := Walk.edges_subset_edgeSet _ hj'
            exact absurd heP (by simpa [G', SimpleGraph.edgeSet_deleteEdges] using heG' : _ ∧ e ∉ P.edges).2
        · have heG' : e ∈ G'.edgeSet := by
            simp only [G', SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_ofPred_eq]
            exact ⟨he, heP⟩
          obtain ⟨j, hj, huniq⟩ := hP'_cov e heG'
          refine ⟨j.succ, ?_, ?_⟩
          · change e ∈ ((P' j).2.2.mapLe hle).edges
            rw [edges_mapLe]; exact hj
          · intro i hi
            refine Fin.cases (fun h0 => absurd h0 heP) (fun i' hi' => ?_) i hi
            change e ∈ ((P' i').2.2.mapLe hle).edges at hi'
            rw [edges_mapLe] at hi'
            exact congrArg Fin.succ (huniq i' hi')

private lemma forest_gallai {V : Type} [Fintype V] (G : SimpleGraph V) (hacyc : G.IsAcyclic) :
    ∃ m : ℕ, 2 * m ≤ Fintype.card V + 1 ∧ HasPathDecomposition G m := by
  obtain ⟨m, hm, hdec⟩ := forest_path_decomposition_aux G.edgeFinset.card V G rfl hacyc
  have hle : (Finset.univ.filter (fun v : V => Odd (G.degree v))).card ≤ Fintype.card V :=
    Finset.card_filter_le Finset.univ _
  exact ⟨m, by omega, hdec⟩

/-- Cyclic connected graphs on |V| ≥ 3 with exactly two odd-degree vertices (semi-Eulerian). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → G.Connected → ¬ G.IsAcyclic →
    (∃ u v : V, u ≠ v ∧ Odd (G.degree u) ∧ Odd (G.degree v) ∧
      ∀ w : V, Odd (G.degree w) → w = u ∨ w = v) →
      ∃ m : ℕ, 2 * m ≤ Fintype.card V + 1 ∧ HasPathDecomposition G m

/-- Cyclic connected graphs on |V| ≥ 3 with more than two odd-degree vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → G.Connected → ¬ G.IsAcyclic →
    (¬ ∃ u v : V, ∀ w : V, Odd (G.degree w) → w = u ∨ w = v) →
      ∃ m : ℕ, 2 * m ≤ Fintype.card V + 1 ∧ HasPathDecomposition G m

theorem main : H1 → H2 → OMA.R_opg_decomposing_a_connected_graph_into_paths_R3.H2 := by
  intro h1 h2 V _ G hcard hc ⟨u, v, huv, hu, hv⟩
  by_cases hacyc : G.IsAcyclic
  · exact forest_gallai G hacyc
  · by_cases htwo : ∃ a b : V, ∀ w : V, Odd (G.degree w) → w = a ∨ w = b
    · obtain ⟨a, b, hab⟩ := htwo
      have hu_ab := hab u hu
      have hv_ab := hab v hv
      have hne_ab : a ≠ b := by
        intro heq; subst heq
        rcases hu_ab with rfl | rfl <;> rcases hv_ab with rfl | rfl <;> exact huv rfl
      exact h1 V G hcard hc hacyc ⟨a, b, hne_ab,
        by rcases hu_ab with rfl | rfl <;> rcases hv_ab with rfl | rfl <;>
           first | exact hu | exact hv | exact absurd rfl huv,
        by rcases hu_ab with rfl | rfl <;> rcases hv_ab with rfl | rfl <;>
           first | exact hu | exact hv | exact absurd rfl huv,
        hab⟩
    · exact h2 V G hcard hc hacyc htwo

end OMA.R_opg_decomposing_a_connected_graph_into_paths_R3_H2_R1

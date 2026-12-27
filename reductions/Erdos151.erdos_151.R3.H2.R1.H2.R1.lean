import OMAReductions.R_Erdos151_erdos_151_R3_H2_R1

-- Reduction Erdos151.erdos_151.R3.H2.R1.H2.R1 of step Erdos151.erdos_151.R3.H2.R1.H2
-- Credit: @ThatServerGuy

/-!
## Partial edge signings and the incidence of triangles

Call an edge active if it lies in a triangle. Colour some active edges
positive and some negative, so that each touched triangle has both signs.
Deleting all negative edges makes the positive edges maximal two-cliques.
Every old maximal clique of size at least two contains a new one, even in
the presence of arbitrarily large cliques. An extremal obstruction with
as few edges as possible therefore admits no such nonempty signing.

The first step isolates the incidence estimate for this obstruction.
The second asks for the remaining extremal bound under the resulting
Hall inequalities and minimality against arbitrary graphs of smaller size
on the same vertex set.
-/

namespace OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {P N : Finset (Sym2 (Fin n))}

private lemma on_pair {t : Finset (Fin n)} {x y : Fin n} :
    (s(x,y) ∈ t.sym2 ∧ ¬(s(x,y)).IsDiag) ↔ x ∈ t ∧ y ∈ t ∧ x ≠ y := by
  simp only [mk_mem_sym2_iff, Sym2.mk_isDiag_iff, and_assoc, ne_eq]

private lemma hit_pair {t : Finset (Fin n)} (h : (∃ e ∈ P, (e ∈ t.sym2 ∧ ¬(e).IsDiag))) :
    ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ s(x,y) ∈ P := by
  obtain ⟨e,he,hon⟩ := h
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨hx,hy,hne⟩ := on_pair.mp hon
    exact ⟨x,hx,y,hy,hne,he⟩

private lemma active_adj {x y : Fin n} (h : (∃ q ∈ G.cliqueFinset 3, (s(x,y) ∈ q.sym2 ∧ ¬(s(x,y)).IsDiag))) : G.Adj x y := by
  obtain ⟨t,ht,hon⟩ := h
  obtain ⟨hx,hy,hne⟩ := on_pair.mp hon
  exact ((G.isNClique_iff.mp (mem_cliqueFinset_iff.mp ht)).1) hx hy hne

private lemma subtriangle {t : Finset (Fin n)} {x y : Fin n}
    (hc : G.IsClique (t : Set (Fin n))) (hc3 : 3 ≤ t.card)
    (hs : ({x,y} : Finset (Fin n)) ⊆ t) (hne : x ≠ y) :
    ∃ q ∈ G.cliqueFinset 3, q ⊆ t ∧ (s(x,y) ∈ q.sym2 ∧ ¬(s(x,y)).IsDiag) := by
  obtain ⟨q,hp,hq,h3⟩ :=
    exists_subsuperset_card_eq hs (show ({x,y} : Finset (Fin n)).card ≤ 3 by
      rw [card_pair hne]; decide) hc3
  refine ⟨q, mem_cliqueFinset_iff.mpr (G.isNClique_iff.mpr ⟨?_,h3⟩), hq,
    on_pair.mpr ⟨hp (by simp),hp (by simp),hne⟩⟩
  exact fun _ hx _ hy hne' => hc (hq hx) (hq hy) hne'

private lemma untouched {t : Finset (Fin n)}
    (h : (G.deleteEdges N).IsClique (t : Set (Fin n))) : ¬ (∃ e ∈ N, (e ∈ t.sym2 ∧ ¬(e).IsDiag)) := by
  intro hh
  obtain ⟨x,hx,y,hy,hne,hxy⟩ := hit_pair hh
  exact (deleteEdges_adj.mp (h hx hy hne)).2 hxy

private lemma positive_maximal (hd : Disjoint P N)
    (hp : ∀ e ∈ P, (∃ q ∈ G.cliqueFinset 3, (e ∈ q.sym2 ∧ ¬(e).IsDiag)))
    (hb : ∀ t ∈ G.cliqueFinset 3, (∃ e ∈ P, (e ∈ t.sym2 ∧ ¬(e).IsDiag)) ↔ (∃ e ∈ N, (e ∈ t.sym2 ∧ ¬(e).IsDiag)))
    {x y : Fin n} (hxy : s(x,y) ∈ P) (hne : x ≠ y) :
    (G.deleteEdges N).IsBigMaximalClique {x,y} := by
  refine ⟨⟨?_, ?_⟩, (card_pair hne).ge⟩
  · change (G.deleteEdges N).IsClique (({x,y} : Finset (Fin n)) : Set (Fin n))
    rw [coe_insert, coe_singleton, isClique_pair]
    exact fun _ => deleteEdges_adj.mpr ⟨active_adj (hp _ hxy),disjoint_left.mp hd hxy⟩
  intro t hc hs
  by_cases h3 : 3 ≤ t.card
  · obtain ⟨q,hq,hqt,hon⟩ := subtriangle (IsClique.mono (deleteEdges_le _) hc) h3 hs hne
    obtain ⟨a,ha,b,hb',hne',hedge⟩ := hit_pair ((hb q hq).mp ⟨_,hxy,hon⟩)
    exact (untouched hc ⟨_,hedge,on_pair.mpr ⟨hqt ha,hqt hb',hne'⟩⟩).elim
  · exact (eq_of_subset_of_card_le hs (by rw [card_pair hne]; omega)).ge

private lemma negative_triangle {t : Finset (Fin n)} (ht : G.IsBigMaximalClique t)
    (hn : ∀ e ∈ N, (∃ q ∈ G.cliqueFinset 3, (e ∈ q.sym2 ∧ ¬(e).IsDiag))) (hit : (∃ e ∈ N, (e ∈ t.sym2 ∧ ¬(e).IsDiag))) :
    ∃ q ∈ G.cliqueFinset 3, q ⊆ t ∧ (∃ e ∈ N, (e ∈ q.sym2 ∧ ¬(e).IsDiag)) := by
  obtain ⟨x,hx,y,hy,hne,hxy⟩ := hit_pair hit
  have hs : ({x,y} : Finset (Fin n)) ⊆ t :=
    insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩
  have h3 : 3 ≤ t.card := by
    by_contra ho
    have eq := eq_of_subset_of_card_le hs (by rw [card_pair hne]; omega)
    obtain ⟨u,hu,hon⟩ := hn _ hxy
    obtain ⟨hx',hy',_⟩ := on_pair.mp hon
    obtain ⟨huc,h3⟩ := G.isNClique_iff.mp (mem_cliqueFinset_iff.mp hu)
    have hu' : t ⊆ u := eq ▸ insert_subset_iff.mpr ⟨hx', singleton_subset_iff.mpr hy'⟩
    have := card_le_card (ht.1.2 huc hu')
    omega
  obtain ⟨q,hq,hqt,hon⟩ := subtriangle ht.1.1 h3 hs hne
  exact ⟨q,hq,hqt,_,hxy,hon⟩

private lemma prune_cover (hd : Disjoint P N)
    (hp : ∀ e ∈ P, (∃ q ∈ G.cliqueFinset 3, (e ∈ q.sym2 ∧ ¬(e).IsDiag))) (hn : ∀ e ∈ N, (∃ q ∈ G.cliqueFinset 3, (e ∈ q.sym2 ∧ ¬(e).IsDiag)))
    (hb : ∀ t ∈ G.cliqueFinset 3, (∃ e ∈ P, (e ∈ t.sym2 ∧ ¬(e).IsDiag)) ↔ (∃ e ∈ N, (e ∈ t.sym2 ∧ ¬(e).IsDiag)))
    {X : Finset (Fin n)} (hX : (G.deleteEdges N).IsCliqueTransversal X) :
    G.IsCliqueTransversal X := by
  intro t ht
  by_cases hit : (∃ e ∈ N, (e ∈ t.sym2 ∧ ¬(e).IsDiag))
  · obtain ⟨q,hq,hqt,hh⟩ := negative_triangle ht hn hit
    obtain ⟨x,hx,y,hy,hne,hxy⟩ := hit_pair ((hb q hq).mpr hh)
    obtain ⟨z,hz,hX'⟩ := hX _ (positive_maximal hd hp hb hxy hne)
    have hs : ({x,y} : Finset (Fin n)) ⊆ q :=
      insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩
    exact ⟨z,hqt (hs hz),hX'⟩
  refine hX t ⟨⟨?_,fun _ hc => ht.1.2 (IsClique.mono (deleteEdges_le _) hc)⟩,ht.2⟩
  intro x hx y hy hne
  exact deleteEdges_adj.mpr ⟨ht.1.1 hx hy hne,
    fun hed => hit ⟨_,hed,on_pair.mpr ⟨hx,hy,hne⟩⟩⟩


private lemma signed_prune (hd : Disjoint P N)
    (hp : ∀ e ∈ P, ∃ q ∈ G.cliqueFinset 3, e ∈ q.sym2 ∧ ¬e.IsDiag)
    (hn : ∀ e ∈ N, ∃ q ∈ G.cliqueFinset 3, e ∈ q.sym2 ∧ ¬e.IsDiag)
    (ne : N.Nonempty)
    (hb : ∀ t ∈ G.cliqueFinset 3,
       (∃ e ∈ P, e ∈ t.sym2 ∧ ¬e.IsDiag) ↔ (∃ e ∈ N, e ∈ t.sym2 ∧ ¬e.IsDiag)) :
    ∃ J : SimpleGraph (Fin n), J < G ∧ G.cliqueTransversalNumber ≤ J.cliqueTransversalNumber := by
  let J := G.deleteEdges N
  refine ⟨J, lt_of_le_not_ge (deleteEdges_le _) ?_, ?_⟩
  · intro hle
    obtain ⟨e,he⟩ := ne
    induction e using Sym2.inductionOn with
    | _ x y => exact (deleteEdges_adj.mp (hle (active_adj (hn _ he)))).2 he
  · have hu : J.IsCliqueTransversal univ := by
      intro t ht
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < t.card from lt_of_lt_of_le (by decide) ht.2)
      exact ⟨x,hx,mem_univ x⟩
    obtain ⟨X,hX,eq⟩ := Nat.sInf_mem (s := {k | ∃ X, J.IsCliqueTransversal X ∧ X.card = k})
      ⟨_,univ,hu,rfl⟩
    exact Nat.sInf_le (s := {k | ∃ X, G.IsCliqueTransversal X ∧ X.card = k})
      ⟨X,prune_cover hd hp hn hb hX,eq⟩

private lemma degree_bound (G : SimpleGraph (Fin n))
    (bad : n - Erdos151.H n < G.cliqueTransversalNumber) (v : Fin n) :
    (univ.filter (G.Adj v)).card < Erdos151.H n := by
  let A := univ.filter (G.Adj v)
  have hit : G.IsCliqueTransversal Aᶜ := by
    intro t ht
    by_contra h
    have sub : t ⊆ A := by
      intro y hy
      by_contra e
      exact h ⟨y,hy,mem_compl.mpr e⟩
    have hi : G.IsClique (↑(insert v t) : Set (Fin n)) := by
      rw [Finset.coe_insert]
      exact ht.1.1.insert (fun z hz _ => (mem_filter.mp (sub hz)).2)
    have hv : v ∈ t := ht.1.2 hi (subset_insert _ _) (mem_insert_self _ _)
    exact (mem_filter.mp (sub hv)).2.ne rfl
  have hh : G.cliqueTransversalNumber ≤ (Aᶜ : Finset (Fin n)).card :=
    Nat.sInf_le (s := {k | ∃ X, G.IsCliqueTransversal X ∧ X.card = k}) ⟨Aᶜ,hit,rfl⟩
  rw [card_compl, Fintype.card_fin] at hh
  change A.card < _
  omega

/-- If no partial signing balances every triangle it touches, then
each set of active edges has at least as many incident triangles. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    let active := fun e : Sym2 (Fin n) => ∃ t ∈ G.cliqueFinset 3, e ∈ t.sym2 ∧ ¬e.IsDiag
    let hits := fun (X : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) =>
      ∃ e ∈ X, e ∈ t.sym2 ∧ ¬e.IsDiag
    (∀ P N : Finset (Sym2 (Fin n)), Disjoint P N →
      (∀ e ∈ P, active e) → (∀ e ∈ N, active e) → N.Nonempty →
      (∀ t ∈ G.cliqueFinset 3, hits P t ↔ hits N t) → False) →
    ∀ X : Finset (Sym2 (Fin n)), (∀ e ∈ X, active e) →
      X.card ≤ ((G.cliqueFinset 3).filter (hits X)).card

/-- Extremal graphs at a Ramsey jump. Minimality compares to every graph
on these vertices with fewer edges, including graphs obtained by rewiring. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 35 ≤ n → 12 ≤ Erdos151.H n →
    Erdos151.H n = Erdos151.H (n - 1) + 1 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∀ J : SimpleGraph (Fin n), J.edgeFinset.card < G.edgeFinset.card →
      J.cliqueTransversalNumber < G.cliqueTransversalNumber) →
    let active := fun e : Sym2 (Fin n) => ∃ t ∈ G.cliqueFinset 3, e ∈ t.sym2 ∧ ¬e.IsDiag
    let hits := fun (X : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) =>
      ∃ e ∈ X, e ∈ t.sym2 ∧ ¬e.IsDiag
    (∀ P N : Finset (Sym2 (Fin n)), Disjoint P N →
      (∀ e ∈ P, active e) → (∀ e ∈ N, active e) → N.Nonempty →
      (∀ t ∈ G.cliqueFinset 3, hits P t ↔ hits N t) → False) →
    (∀ X : Finset (Sym2 (Fin n)), (∀ e ∈ X, active e) →
      X.card ≤ ((G.cliqueFinset 3).filter (hits X)).card) →
    G.cliqueTransversalNumber ≤ n - Erdos151.H n

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R3_H2_R1.H2 := by
  intro hall bound m F hm hk hj _ _ _ _ _
  by_contra! counter
  let bad := fun e : ℕ => ∃ G : SimpleGraph (Fin (m + 1)),
    G.edgeFinset.card = e ∧ m + 1 - Erdos151.H (m + 1) < G.cliqueTransversalNumber
  have ex : ∃ e, bad e := ⟨_, F, rfl, counter⟩
  obtain ⟨G, he, hbad⟩ := Nat.find_spec ex
  have crit (J : SimpleGraph (Fin (m + 1))) (lt : J.edgeFinset.card < G.edgeFinset.card) :
      J.cliqueTransversalNumber < G.cliqueTransversalNumber := by
    by_contra! h
    have q := Nat.find_min' ex (m := J.edgeFinset.card) ⟨J,rfl,hbad.trans_le h⟩
    exact (lt.trans_eq he).not_ge q
  have rigid : ∀ P N : Finset (Sym2 (Fin (m+1))), Disjoint P N →
      (∀ e ∈ P, ∃ t ∈ G.cliqueFinset 3, e ∈ t.sym2 ∧ ¬e.IsDiag) →
      (∀ e ∈ N, ∃ t ∈ G.cliqueFinset 3, e ∈ t.sym2 ∧ ¬e.IsDiag) → N.Nonempty →
      (∀ t ∈ G.cliqueFinset 3,
        (∃ e ∈ P, e ∈ t.sym2 ∧ ¬e.IsDiag) ↔ (∃ e ∈ N, e ∈ t.sym2 ∧ ¬e.IsDiag)) → False := by
    intro P N hd hp hn ne hb
    obtain ⟨J,lt,le⟩ := signed_prune hd hp hn ne hb
    exact (crit J (card_lt_card (edgeFinset_ssubset_edgeFinset.mpr lt))).not_ge le
  exact hbad.not_ge (bound (m+1) G (by omega) hk (by simpa using hj)
    (degree_bound G hbad) crit rigid (hall (m+1) G rigid))


end OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1

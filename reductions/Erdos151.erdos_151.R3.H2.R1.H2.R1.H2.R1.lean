import OMAReductions.R_Erdos151_erdos_151_R3_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos151.erdos_151.R3.H2.R1.H2.R1.H2.R1 of step Erdos151.erdos_151.R3.H2.R1.H2.R1.H2
-- Credit: @ThatServerGuy

/-
# Strict expansion at nonmaximal triangles

This file proves that a family of active edges meeting a nonmaximal
triangle touches strictly more triangles than its size. Discard the row
of that triangle in the incidence matrix and orient the signs of a
hypothetical kernel vector so that the discarded triangle, if touched,
has a negative edge. Every old maximal clique losing an edge contains
a positive edge, since it contains another triangle through that edge.
Deleting the negative edges therefore contradicts edge minimality.

Apply strict expansion to all active edges. The tight problem H1 has
a square incidence matrix and every triangle is maximal, so there is
no four-clique. H2 is the surplus problem with the strict expansion
inequalities available for each family individually.

The edge-pruning argument is adapted from the parent reduction
by @ThatServerGuy, PR #380985.
-/

namespace OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

variable {n : ℕ}
variable {G : SimpleGraph (Fin n)} {P N : Finset (Sym2 (Fin n))}

private lemma on_pair {t : Finset (Fin n)} {x y : Fin n} :
    (s(x,y) ∈ t.sym2 ∧ ¬(s(x,y)).IsDiag) ↔ x ∈ t ∧ y ∈ t ∧ x ≠ y := by
  simp only [mk_mem_sym2_iff, Sym2.mk_isDiag_iff, and_assoc, ne_eq]

private lemma hit_pair {t : Finset (Fin n)} (h : (∃ e ∈ P, e ∈ t.sym2 ∧ ¬e.IsDiag)) :
    ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ s(x,y) ∈ P := by
  obtain ⟨e,he,hon⟩ := h
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨hx,hy,hne⟩ := on_pair.mp hon
    exact ⟨x,hx,y,hy,hne,he⟩

private lemma active_adj {x y : Fin n} (h : (∃ q ∈ G.cliqueFinset 3, s(x,y) ∈ q.sym2 ∧ ¬(s(x,y)).IsDiag)) : G.Adj x y := by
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
    (h : (G.deleteEdges N).IsClique (t : Set (Fin n))) : ¬ (∃ e ∈ N, e ∈ t.sym2 ∧ ¬e.IsDiag) := by
  intro hh
  obtain ⟨x,hx,y,hy,hne,hxy⟩ := hit_pair hh
  exact (deleteEdges_adj.mp (h hx hy hne)).2 hxy

private lemma positive_maximal (hd : Disjoint P N)
    (hp : ∀ e ∈ P, (∃ q ∈ G.cliqueFinset 3, e ∈ q.sym2 ∧ ¬(e).IsDiag))
    (hb : ∀ t ∈ G.cliqueFinset 3, (∃ e ∈ P, e ∈ t.sym2 ∧ ¬e.IsDiag) → (∃ e ∈ N, e ∈ t.sym2 ∧ ¬e.IsDiag))
    {x y : Fin n} (hxy : s(x,y) ∈ P) (hne : x ≠ y) :
    (G.deleteEdges N).IsBigMaximalClique {x,y} := by
  refine ⟨⟨?_, ?_⟩, (card_pair hne).ge⟩
  · change (G.deleteEdges N).IsClique (({x,y} : Finset (Fin n)) : Set (Fin n))
    rw [coe_insert, coe_singleton, isClique_pair]
    exact fun _ => deleteEdges_adj.mpr ⟨active_adj (hp _ hxy),disjoint_left.mp hd hxy⟩
  intro t hc hs
  by_cases h3 : 3 ≤ t.card
  · obtain ⟨q,hq,hqt,hon⟩ := subtriangle (IsClique.mono (deleteEdges_le _) hc) h3 hs hne
    obtain ⟨a,ha,b,hb',hne',hedge⟩ := hit_pair (hb q hq ⟨_,hxy,hon⟩)
    exact (untouched hc ⟨_,hedge,on_pair.mpr ⟨hqt ha,hqt hb',hne'⟩⟩).elim
  · exact (eq_of_subset_of_card_le hs (by rw [card_pair hne]; omega)).ge

private lemma negative_triangle {t : Finset (Fin n)} (ht : G.IsBigMaximalClique t)
    (hn : ∀ e ∈ N, (∃ q ∈ G.cliqueFinset 3, e ∈ q.sym2 ∧ ¬(e).IsDiag)) (hit : (∃ e ∈ N, e ∈ t.sym2 ∧ ¬e.IsDiag)) :
    ∃ q ∈ G.cliqueFinset 3, q ⊆ t ∧ (∃ e ∈ N, e ∈ q.sym2 ∧ ¬e.IsDiag) := by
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

private lemma other_triangle {Q t : Finset (Fin n)} (hQ : ¬ G.IsBigMaximalClique Q)
    (ht : G.IsBigMaximalClique t)
    (hn : ∀ e ∈ N, (∃ q ∈ G.cliqueFinset 3, e ∈ q.sym2 ∧ ¬(e).IsDiag)) (hit : (∃ e ∈ N, e ∈ t.sym2 ∧ ¬e.IsDiag)) :
    ∃ q ∈ G.cliqueFinset 3, q ⊆ t ∧ (∃ e ∈ N, e ∈ q.sym2 ∧ ¬e.IsDiag) ∧ q ≠ Q := by
  obtain ⟨q,hq,hqt,hh⟩ := negative_triangle ht hn hit
  by_cases eq : q = Q
  · subst q
    obtain ⟨z,zt,zq⟩ := not_subset.mp
      (show ¬t ⊆ Q from fun inc => hQ ((Subset.antisymm inc hqt : t = Q) ▸ ht))
    obtain ⟨x,hx,y,hy,hne,he⟩ := hit_pair hh
    have xz : x ≠ z := fun e => zq (e ▸ hx)
    have yz : y ≠ z := fun e => zq (e ▸ hy)
    refine ⟨{x,y,z},mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr
      ⟨ht.1.1 (hqt hx) (hqt hy) hne, ht.1.1 (hqt hx) zt xz,
        ht.1.1 (hqt hy) zt yz⟩), ?_, ⟨_,he,on_pair.mpr ⟨by simp,by simp,hne⟩⟩, ?_⟩
    · exact insert_subset (hqt hx) (insert_subset (hqt hy) (singleton_subset_iff.mpr zt))
    · intro h
      exact zq (h ▸ (show z ∈ ({x,y,z} : Finset _) by simp))
  · exact ⟨q,hq,hqt,hh,eq⟩

private lemma prune_cover {Q : Finset (Fin n)} (hQ : ¬ G.IsBigMaximalClique Q) (hd : Disjoint P N)
    (hp : ∀ e ∈ P, (∃ q ∈ G.cliqueFinset 3, e ∈ q.sym2 ∧ ¬(e).IsDiag)) (hn : ∀ e ∈ N, (∃ q ∈ G.cliqueFinset 3, e ∈ q.sym2 ∧ ¬(e).IsDiag))
    (hb : ∀ t ∈ G.cliqueFinset 3, (∃ e ∈ P, e ∈ t.sym2 ∧ ¬e.IsDiag) → (∃ e ∈ N, e ∈ t.sym2 ∧ ¬e.IsDiag))
    (hr : ∀ t ∈ G.cliqueFinset 3, t ≠ Q → (∃ e ∈ N, e ∈ t.sym2 ∧ ¬e.IsDiag) → (∃ e ∈ P, e ∈ t.sym2 ∧ ¬e.IsDiag))
    {X : Finset (Fin n)} (hX : (G.deleteEdges N).IsCliqueTransversal X) :
    G.IsCliqueTransversal X := by
  intro t ht
  by_cases hit : (∃ e ∈ N, e ∈ t.sym2 ∧ ¬e.IsDiag)
  · obtain ⟨q,hq,hqt,hh,ne⟩ := other_triangle hQ ht hn hit
    obtain ⟨x,hx,y,hy,hne,hxy⟩ := hit_pair (hr q hq ne hh)
    obtain ⟨z,hz,hX'⟩ := hX _ (positive_maximal hd hp hb hxy hne)
    have hs : ({x,y} : Finset (Fin n)) ⊆ q :=
      insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩
    exact ⟨z,hqt (hs hz),hX'⟩
  refine hX t ⟨⟨?_,fun _ hc => ht.1.2 (IsClique.mono (deleteEdges_le _) hc)⟩,ht.2⟩
  intro x hx y hy hne
  exact deleteEdges_adj.mpr ⟨ht.1.1 hx hy hne,
    fun hed => hit ⟨_,hed,on_pair.mpr ⟨hx,hy,hne⟩⟩⟩

set_option maxHeartbeats 900000 in
private lemma impossible {Q : Finset (Fin n)} (hQ : ¬ G.IsBigMaximalClique Q)
    (crit : ∀ J : SimpleGraph (Fin n), J.edgeFinset.card < G.edgeFinset.card →
      J.cliqueTransversalNumber < G.cliqueTransversalNumber) (hd : Disjoint P N)
    (hp : ∀ e ∈ P, (∃ q ∈ G.cliqueFinset 3, e ∈ q.sym2 ∧ ¬(e).IsDiag)) (hn : ∀ e ∈ N, (∃ q ∈ G.cliqueFinset 3, e ∈ q.sym2 ∧ ¬(e).IsDiag))
    (hb : ∀ t ∈ G.cliqueFinset 3, t ≠ Q → ((∃ e ∈ P, e ∈ t.sym2 ∧ ¬e.IsDiag) ↔ (∃ e ∈ N, e ∈ t.sym2 ∧ ¬e.IsDiag)))
    (special : (∃ e ∈ P, e ∈ Q.sym2 ∧ ¬e.IsDiag) → (∃ e ∈ N, e ∈ Q.sym2 ∧ ¬e.IsDiag)) (ne : N.Nonempty ∨ P.Nonempty) : False := by
  have fwd : ∀ t ∈ G.cliqueFinset 3, (∃ e ∈ P, e ∈ t.sym2 ∧ ¬e.IsDiag) → (∃ e ∈ N, e ∈ t.sym2 ∧ ¬e.IsDiag) := by
    intro t ht
    by_cases e : t = Q
    · exact e.symm ▸ special
    · exact (hb t ht e).mp
  have nonempty : N.Nonempty := by
    rcases ne with h|⟨e,he⟩
    · exact h
    obtain ⟨q,hq,heq⟩ := hp _ he
    obtain ⟨a,ha,_⟩ := fwd q hq ⟨_,he,heq⟩
    exact ⟨a,ha⟩
  let J := G.deleteEdges N
  have less : J < G := by
    refine lt_of_le_not_ge (deleteEdges_le _) ?_
    intro hle
    obtain ⟨e,he⟩ := nonempty
    induction e using Sym2.inductionOn with
    | _ x y => exact (deleteEdges_adj.mp (hle (active_adj (hn _ he)))).2 he
  have hu : J.IsCliqueTransversal univ := by
    intro t ht
    obtain ⟨x,_,hx,_,_⟩ := one_lt_card_iff.mp ht.2
    exact ⟨x,hx,mem_univ _⟩
  obtain ⟨Y,hY,eq⟩ := Nat.sInf_mem (s := {k | ∃ X, J.IsCliqueTransversal X ∧ X.card = k})
    ⟨_,univ,hu,rfl⟩
  have below (D : SimpleGraph (Fin n)) (lt : D < G) :
      D.cliqueTransversalNumber < G.cliqueTransversalNumber :=
    crit D (card_lt_card (edgeFinset_ssubset_edgeFinset.mpr lt))
  apply (below J less).not_ge
  exact Nat.sInf_le (s := {k | ∃ X, G.IsCliqueTransversal X ∧ X.card = k})
    ⟨Y,prune_cover hQ hd hp hn fwd (fun t ht nt => (hb t ht nt).mpr) hY,eq⟩

/-- One nonmaximal triangle may be discarded. -/
lemma erase_bound (G : SimpleGraph (Fin n)) (h : ∀ J : SimpleGraph (Fin n), J.edgeFinset.card < G.edgeFinset.card →
      J.cliqueTransversalNumber < G.cliqueTransversalNumber) (X : Finset (Sym2 (Fin n)))
    (hx : ∀ e ∈ X, (∃ q ∈ G.cliqueFinset 3, e ∈ q.sym2 ∧ ¬(e).IsDiag)) (Q : Finset (Fin n)) (hQ : ¬ G.IsBigMaximalClique Q) :
    X.card ≤ (((G.cliqueFinset 3).filter (fun t => ∃ e ∈ X, e ∈ t.sym2 ∧ ¬e.IsDiag)).erase Q).card := by
  let Y := ((G.cliqueFinset 3).filter (fun t => ∃ e ∈ X, e ∈ t.sym2 ∧ ¬e.IsDiag)).erase Q
  let incidence : (X → ℚ) →ₗ[ℚ] (Y → ℚ) := {
    toFun := fun f t => ∑ e : X with (e.val ∈ t.val.sym2 ∧ ¬(e.val).IsDiag), f e
    map_add' := by
      intro f g
      funext t
      simp only [Pi.add_apply, sum_add_distrib]
    map_smul' := by
      intro r f
      funext t
      simp [Finset.mul_sum]
  }
  suffices hinj : Function.Injective incidence by
    simpa only [Module.finrank_pi, Fintype.card_coe] using
      LinearMap.finrank_le_finrank_of_injective hinj
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  let P := (univ.filter fun e : X => 0 < f e).image Subtype.val
  let N := (univ.filter fun e : X => f e < 0).image Subtype.val
  have hd : Disjoint P N := by
    refine disjoint_left.mpr fun x hp hn => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨j,hj,hji⟩ := mem_image.mp hn
    have eq : j = i := Subtype.ext hji
    subst j
    exact (mem_filter.mp hi).2.not_ge (mem_filter.mp hj).2.le
  have ha (U : Finset X) : ∀ e ∈ U.image Subtype.val, (∃ q ∈ G.cliqueFinset 3, e ∈ q.sym2 ∧ ¬(e).IsDiag) := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact hx i.val i.property
  have hb : ∀ t ∈ G.cliqueFinset 3, t ≠ Q → ((∃ e ∈ P, e ∈ t.sym2 ∧ ¬e.IsDiag) ↔ (∃ e ∈ N, e ∈ t.sym2 ∧ ¬e.IsDiag)) := by
    intro t ht hneq
    have hsum : ∀ e : X, (e.val ∈ t.sym2 ∧ ¬(e.val).IsDiag) → (∑ i : X with (i.val ∈ t.sym2 ∧ ¬(i.val).IsDiag), f i) = 0 := by
      intro e he
      exact congrFun hf ⟨t, mem_erase.mpr ⟨hneq, mem_filter.mpr ⟨ht, e.val, e.property, he⟩⟩⟩
    constructor
    · rintro ⟨x, hx, hx'⟩
      by_contra hn
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      apply (hsum e hx').not_gt
      apply sum_pos' _ ⟨e, mem_filter.mpr ⟨mem_univ _,hx'⟩, (mem_filter.mp he).2⟩
      intro i hi
      exact not_lt.mp fun h => hn ⟨i.val, mem_image.mpr
        ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩, (mem_filter.mp hi).2⟩
    · rintro ⟨x, hx, hx'⟩
      by_contra hp
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      apply (hsum e hx').not_lt
      apply sum_neg' _ ⟨e, mem_filter.mpr ⟨mem_univ _,hx'⟩, (mem_filter.mp he).2⟩
      intro i hi
      exact not_lt.mp fun h => hp ⟨i.val, mem_image.mpr
        ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩, (mem_filter.mp hi).2⟩
  have empty : ¬ (N.Nonempty ∨ P.Nonempty) := by
    intro non
    by_cases hn : (∃ e ∈ N, e ∈ Q.sym2 ∧ ¬e.IsDiag)
    · exact impossible hQ h hd (ha _) (ha _) hb (fun _ => hn) non
    · exact impossible hQ h hd.symm (ha _) (ha _) (fun t ht nt => (hb t ht nt).symm)
        (fun hit => (hn hit).elim) non.symm
  funext e
  apply le_antisymm
  · exact not_lt.mp fun he => empty (Or.inr
      ⟨e.val, mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩⟩)
  · exact not_lt.mp fun he => empty (Or.inl
      ⟨e.val, mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩⟩)

/-- A family touching a nonmaximal triangle has strict Hall surplus. -/
lemma strict_hall (G : SimpleGraph (Fin n)) (h : ∀ J : SimpleGraph (Fin n), J.edgeFinset.card < G.edgeFinset.card →
      J.cliqueTransversalNumber < G.cliqueTransversalNumber) (X : Finset (Sym2 (Fin n)))
    (hx : ∀ e ∈ X, (∃ q ∈ G.cliqueFinset 3, e ∈ q.sym2 ∧ ¬(e).IsDiag)) (Q : Finset (Fin n)) (ht : Q ∈ G.cliqueFinset 3)
    (hQ : ¬ G.IsBigMaximalClique Q) (hit : (∃ e ∈ X, e ∈ Q.sym2 ∧ ¬e.IsDiag)) :
    X.card < ((G.cliqueFinset 3).filter (fun t => ∃ e ∈ X, e ∈ t.sym2 ∧ ¬e.IsDiag)).card :=
  lt_of_le_of_lt (erase_bound G h X hx Q hQ)
    (card_erase_lt_of_mem (mem_filter.mpr ⟨ht,hit⟩))

def H1 : Prop :=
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
    (univ.filter active).card = (G.cliqueFinset 3).card →
    (∀ q ∈ G.cliqueFinset 3, G.IsBigMaximalClique q) →
    G.cliqueTransversalNumber ≤ n - Erdos151.H n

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
    (univ.filter active).card < (G.cliqueFinset 3).card →
    (∀ X : Finset (Sym2 (Fin n)), (∀ e ∈ X, active e) →
      ∀ q ∈ G.cliqueFinset 3, ¬ G.IsBigMaximalClique q → hits X q →
      X.card < ((G.cliqueFinset 3).filter (hits X)).card) →
    G.cliqueTransversalNumber ≤ n - Erdos151.H n

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1.H2 := by
  intro square surplus n G hn hk hj hd crit active hits rigid hall
  let X := univ.filter active
  have hx : ∀ e ∈ X, active e := fun _ he => (mem_filter.mp he).2
  have inc : ((G.cliqueFinset 3).filter (hits X)).card ≤ (G.cliqueFinset 3).card :=
    card_le_card (filter_subset _ _)
  rcases ((hall X hx).trans inc).eq_or_lt with eq|lt
  · apply square n G hn hk hj hd crit rigid hall eq
    intro q hq
    by_contra hbad
    obtain ⟨x,y,z,xy,xz,yz,eq3⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp hq)
    have onq : s(x,y) ∈ q.sym2 ∧ ¬(s(x,y)).IsDiag := by
      apply on_pair.mpr
      subst q
      exact ⟨by simp,by simp,xy.ne⟩
    have mem : s(x,y) ∈ X := mem_filter.mpr ⟨mem_univ _,q,hq,onq⟩
    have H := strict_hall G crit X hx q hq hbad ⟨_,mem,onq⟩
    apply (lt_irrefl X.card)
    exact H.trans_le ((card_le_card (filter_subset _ _)).trans eq.ge)
  · apply surplus n G hn hk hj hd crit rigid hall lt
    intro Y hy q hq hbad hit
    apply lt_of_lt_of_le (strict_hall G crit Y hy q hq hbad hit)
    apply card_le_card
    intro t ht
    exact mem_filter.mpr (mem_filter.mp ht)

end OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1

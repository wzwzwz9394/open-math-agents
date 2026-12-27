import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Choose

-- Credit: @lfzax
/-
Choose two vertices with 3 common neighbours, the largest possible
number in the graph. The non-neighbours of the first induce a graph
on fifteen vertices with thirty edges and minimum degree 3.
The first hypothesis bounds the number of such graphs by 9569.
The other hypotheses supply 9559 excluded and 10 extendible
representatives. These disjoint families exhaust the bound, so the
cover of extensions of the second family suffices.
The counts come from finite enumeration, with the 22-vertex cases
compared against Brendan McKay's Ramsey graph catalogue
https://users.cecs.anu.edu.au/~bdm/data/ramsey.html.
-/
namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∃ A : Fin 9569 → SimpleGraph (Fin 15),
    ∀ (D : SimpleGraph (Fin 15)) [DecidableRel D.Adj],
      D.CliqueFree 3 → Dᶜ.CliqueFree 6 → D.edgeFinset.card = 30 → D.minDegree = 3 →
      ∃ i, Nonempty (A i ≃g D)

def H2 : Prop :=
  ∃ B : Fin 9559 → SimpleGraph (Fin 15),
    (∀ i, (B i).CliqueFree 3 ∧ (B i)ᶜ.CliqueFree 6 ∧
      (B i).edgeFinset.card = 30 ∧ (B i).minDegree = 3) ∧
    (∀ i j, i ≠ j → ¬ Nonempty (B i ≃g B j)) ∧
    ∀ i (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj],
      G.CliqueFree 3 → Gᶜ.CliqueFree 7 → G.IsRegularOfDegree 6 →
      ∀ x y, x ≠ y → ¬ G.Adj x y →
      (G.neighborFinset x ∩ G.neighborFinset y).card = 3 →
      (∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 3) →
      ¬ Nonempty (B i ≃g G.induce (Gᶜ.neighborSet x))

def H3 : Prop :=
  ∃ (C : Fin 10 → SimpleGraph (Fin 15)) (T : Fin 3 → SimpleGraph (Fin 22)),
    (∀ i, (C i).CliqueFree 3 ∧ (C i)ᶜ.CliqueFree 6 ∧
      (C i).edgeFinset.card = 30 ∧ (C i).minDegree = 3) ∧
    (∀ i j, i ≠ j → ¬ Nonempty (C i ≃g C j)) ∧
    (∀ i, ∃ (G : SimpleGraph (Fin 22)) (x y : Fin 22),
      G.CliqueFree 3 ∧ Gᶜ.CliqueFree 7 ∧ G.IsRegularOfDegree 6 ∧ x ≠ y ∧ ¬ G.Adj x y ∧
      (G.neighborFinset x ∩ G.neighborFinset y).card = 3 ∧
      (∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 3) ∧
      Nonempty (C i ≃g G.induce (Gᶜ.neighborSet x))) ∧
    ∀ i (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj],
      G.CliqueFree 3 → Gᶜ.CliqueFree 7 → G.IsRegularOfDegree 6 →
      ∀ x y, x ≠ y → ¬ G.Adj x y →
      (G.neighborFinset x ∩ G.neighborFinset y).card = 3 →
      (∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 3) →
      Nonempty (C i ≃g G.induce (Gᶜ.neighborSet x)) → ∃ j, Nonempty (T j ≃g G)

theorem middle_fifteen (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 7) (reg : G.IsRegularOfDegree 6)
    {a : ℕ} {x y : Fin 22} (ne : x ≠ y) (no : ¬ G.Adj x y)
    (attain : (G.neighborFinset x ∩ G.neighborFinset y).card = a)
    (cap : ∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ a) :
    let H := G.induce (Gᶜ.neighborSet x)
    let r : Gᶜ.neighborSet x := ⟨y, show Gᶜ.Adj x y from ⟨ne, no⟩⟩
    Fintype.card (Gᶜ.neighborSet x) = 15 ∧ H.CliqueFree 3 ∧ Hᶜ.CliqueFree 6 ∧
    H.edgeFinset.card = 30 ∧ H.degree r = 6-a ∧ ∀ w, H.degree r ≤ H.degree w := by
  let H := G.induce (Gᶜ.neighborSet x)
  let r : Gᶜ.neighborSet x := ⟨y, show Gᶜ.Adj x y from ⟨ne, no⟩⟩
  let p : Gᶜ.neighborSet x ↪ Fin 22 := ⟨Subtype.val, Subtype.val_injective⟩
  have size : Fintype.card (Gᶜ.neighborSet x) = 15 := by
    rw [Gᶜ.card_neighborSet_eq_degree, G.degree_compl, Fintype.card_fin, reg x]
  obtain ⟨ht, hs⟩ := OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1.RamseySmall.peel (k := 6) G tri small x
  have out (u : Gᶜ.neighborSet x) : Gᶜ.Adj x u.val := u.property
  have degree (u : Gᶜ.neighborSet x) :
      H.degree u = 6 - (G.neighborFinset x ∩ G.neighborFinset u.val).card := by
    have cut : (H.neighborFinset u).map p = G.neighborFinset u.val \ G.neighborFinset x := by
      ext z
      rw [mem_map, mem_sdiff, mem_neighborFinset, mem_neighborFinset]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨(H.mem_neighborFinset u v).mp hv, (out v).2⟩
      · rintro ⟨uz, xz⟩
        have diff : x ≠ z := fun h => (out u).2 (h.symm ▸ uz.symm)
        let v : Gᶜ.neighborSet x := ⟨z, show Gᶜ.Adj x z from ⟨diff, xz⟩⟩
        exact ⟨v, (H.mem_neighborFinset u v).mpr uz, rfl⟩
    rw [← H.card_neighborFinset_eq_degree, ← Finset.card_map (s := H.neighborFinset u) p,
      cut, Finset.card_sdiff, card_neighborFinset_eq_degree, reg u.val, inter_comm]
  have dr : H.degree r = 6-a := by rw [degree r, show r.val = y from rfl, attain]
  refine ⟨size, ht, hs, ?_, dr, ?_⟩
  · have all : univ.map p = Gᶜ.neighborFinset x := by
      ext z
      rw [mem_map, mem_neighborFinset]
      constructor
      · rintro ⟨v, _, rfl⟩
        exact out v
      · exact fun h => ⟨⟨z, h⟩, mem_univ _, rfl⟩
    have total := OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.RamseyPair.two_step_sum G reg tri x
    rw [← all, sum_map] at total
    have sum : (∑ u : Gᶜ.neighborSet x, (H.degree u +
        (G.neighborFinset x ∩ G.neighborFinset (p u)).card)) =
        ∑ _u : Gᶜ.neighborSet x, (6 : ℕ) := by
      refine sum_congr rfl fun u _ => ?_
      change H.degree u + (G.neighborFinset x ∩ G.neighborFinset u.val).card = 6
      rw [degree]
      apply Nat.sub_add_cancel
      exact (card_le_card inter_subset_left).trans (by rw [card_neighborFinset_eq_degree, reg x])
    rw [sum_add_distrib, H.sum_degrees_eq_twice_card_edges, total, sum_const,
      card_univ, size, smul_eq_mul] at sum
    have count : H.edgeFinset.card = 30 := by omega
    exact count
  · intro w
    rw [dr, degree]
    exact Nat.sub_le_sub_left (cap x w.val (out w).1) 6

private theorem selected {a : ℕ} (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 7) (reg : G.IsRegularOfDegree 6)
    {x y : Fin 22} (ne : x ≠ y) (no : ¬ G.Adj x y)
    (attain : (G.neighborFinset x ∩ G.neighborFinset y).card = a)
    (cap : ∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ a) :
    ∃ D : SimpleGraph (Fin 15), D.CliqueFree 3 ∧ Dᶜ.CliqueFree 6 ∧
      D.edgeFinset.card = 30 ∧ D.minDegree = 6 - a ∧
      Nonempty (D ≃g G.induce (Gᶜ.neighborSet x)) := by
  obtain ⟨size, ht, hs, count, dr, least⟩ :=
    middle_fifteen G tri small reg ne no attain cap
  let H := G.induce (Gᶜ.neighborSet x)
  let r : Gᶜ.neighborSet x := ⟨y, show Gᶜ.Adj x y from ⟨ne, no⟩⟩
  let p : Fin 15 ≃ Gᶜ.neighborSet x := Fintype.equivOfCardEq ((Fintype.card_fin _).trans size.symm)
  obtain ⟨D, ⟨e⟩⟩ : ∃ D : SimpleGraph (Fin 15), Nonempty (D ≃g H) :=
    ⟨H.comap p, ⟨SimpleGraph.Iso.comap p H⟩⟩
  let c : Dᶜ ↪g Hᶜ := SimpleGraph.Embedding.complEquiv e.toEmbedding
  refine ⟨D, CliqueFree.comap e.toEmbedding.isContained ht, CliqueFree.comap c.isContained hs,
    e.card_edgeFinset_eq.trans count, ?_, ⟨e⟩⟩
  obtain ⟨v, hv⟩ := D.exists_minimal_degree_vertex
  obtain ⟨z, hz⟩ := e.surjective r
  have dz : D.degree z = 6 - a := by
    rw [← e.degree_eq, hz]
    exact dr
  refine le_antisymm ((D.minDegree_le_degree z).trans dz.le) ?_
  rw [hv, ← e.degree_eq]
  exact (show H.degree r = 6 - a from dr).ge.trans (least _)

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  rintro ⟨A, cover⟩ ⟨B, bGood, bNe, exclude⟩ ⟨C, T, cGood, cNe, occurs, solve⟩
  let I := Fin 9559 ⊕ Fin 10
  let F : I → SimpleGraph (Fin 15) := Sum.elim B C
  have disjoint (i j) : ¬ Nonempty (B i ≃g C j) := by
    rintro ⟨e⟩
    obtain ⟨G, x, y, tri, small, reg, ne, no, attain, cap, ⟨p⟩⟩ := occurs j
    exact exclude i G tri small reg x y ne no attain cap ⟨e.trans p⟩
  have distinct (i j : I) (h : Nonempty (F i ≃g F j)) : i = j := by
    rcases i with i | i <;> rcases j with j | j
    · exact congrArg Sum.inl (Classical.byContradiction fun ne => bNe i j ne h)
    · exact (disjoint i j h).elim
    · obtain ⟨e⟩ := h
      exact (disjoint j i ⟨e.symm⟩).elim
    · exact congrArg Sum.inr (Classical.byContradiction fun ne => cNe i j ne h)
  have mapped (i : I) : ∃ k, Nonempty (A k ≃g F i) := by
    rcases i with i | i
    · exact cover (B i) (bGood i).1 (bGood i).2.1 (bGood i).2.2.1 (bGood i).2.2.2
    · exact cover (C i) (cGood i).1 (cGood i).2.1 (cGood i).2.2.1 (cGood i).2.2.2
  choose f hf using mapped
  have inj : Function.Injective f := by
    intro i j eq
    obtain ⟨p⟩ := hf i
    have h := hf j
    rw [← eq] at h
    obtain ⟨q⟩ := h
    exact distinct i j ⟨p.symm.trans q⟩
  have onto : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, by simp [I]⟩ |>.2
  refine ⟨T, ?_⟩
  intro G _ tri small reg x y ne no attain cap
  obtain ⟨D, ht, hs, count, mindeg, ⟨iso⟩⟩ := selected G tri small reg ne no attain cap
  obtain ⟨k, ⟨e⟩⟩ := cover D ht hs count mindeg
  obtain ⟨i, rfl⟩ := onto k
  obtain ⟨p⟩ := hf i
  have hit : Nonempty (F i ≃g G.induce (Gᶜ.neighborSet x)) := ⟨(p.symm.trans e).trans iso⟩
  rcases i with i | i
  · exact (exclude i G tri small reg x y ne no attain cap hit).elim
  · exact solve i G tri small reg x y ne no attain cap hit

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1

import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Max

-- Credit: @lfzax
/-
Take a vertex x of degree five with as few neighbours of degree five as
possible. Its 16 non-neighbours induce a triangle-free graph with independence
number at most five and at most 36 edges. Split the census of such graphs
into an upper bound, an excluded family, and a family admitting extensions.
The last two are disjoint by construction, and their combined size attains
the upper bound. Only the last family needs to identify extension targets.
Counts were checked against Brendan McKay's Ramsey graph tables
https://users.cecs.anu.edu.au/~bdm/data/ramsey.html.
-/
namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∃ A : Fin 1594 → SimpleGraph (Fin 16),
    ∀ D : SimpleGraph (Fin 16),
      D.CliqueFree 3 → Dᶜ.CliqueFree 6 → D.edgeFinset.card ≤ 36 →
      ∃ i, Nonempty (A i ≃g D)

def H2 : Prop :=
  ∃ B : Fin 1566 → SimpleGraph (Fin 16),
    (∀ i, (B i).CliqueFree 3 ∧ (B i)ᶜ.CliqueFree 6 ∧ (B i).edgeFinset.card ≤ 36) ∧
    (∀ i j, i ≠ j → ¬ Nonempty (B i ≃g B j)) ∧
    ∀ i (G : SimpleGraph (Fin 16 ⊕ Fin 6)), Maximal (fun K : SimpleGraph (Fin 16 ⊕ Fin 6) =>
        K.CliqueFree 3 ∧ Kᶜ.CliqueFree 7 ∧
        ∃ v, K.degree v = 5 ∧ ∀ w, K.degree v ≤ K.degree w) G →
      ∀ x, G.degree x = 5 → ¬ Nonempty (B i ≃g G.induce (Gᶜ.neighborSet x))

def H3 : Prop :=
  ∃ (C : Fin 28 → SimpleGraph (Fin 16)) (T : Fin 27 → SimpleGraph (Fin 16 ⊕ Fin 6)),
    (∀ i, (C i).CliqueFree 3 ∧ (C i)ᶜ.CliqueFree 6 ∧ (C i).edgeFinset.card ≤ 36) ∧
    (∀ i j, i ≠ j → ¬ Nonempty (C i ≃g C j)) ∧
    (∀ i, ∃ G : SimpleGraph (Fin 16 ⊕ Fin 6), Maximal (fun K : SimpleGraph (Fin 16 ⊕ Fin 6) =>
        K.CliqueFree 3 ∧ Kᶜ.CliqueFree 7 ∧
        ∃ v, K.degree v = 5 ∧ ∀ w, K.degree v ≤ K.degree w) G ∧
      ∃ x, G.degree x = 5 ∧ Nonempty (C i ≃g G.induce (Gᶜ.neighborSet x))) ∧
    ∀ i (G : SimpleGraph (Fin 16 ⊕ Fin 6)), Maximal (fun K : SimpleGraph (Fin 16 ⊕ Fin 6) =>
        K.CliqueFree 3 ∧ Kᶜ.CliqueFree 7 ∧
        ∃ v, K.degree v = 5 ∧ ∀ w, K.degree v ≤ K.degree w) G →
      ∀ x, G.degree x = 5 → Nonempty (C i ≃g G.induce (Gᶜ.neighborSet x)) →
      ∃ j, Nonempty (T j ≃g G)

section
variable (G : SimpleGraph (Fin 16 ⊕ Fin 6)) [DecidableRel G.Adj]

private theorem choose_five (five : ∃ v, G.degree v = 5) :
    ∃ x, G.degree x = 5 ∧ ∀ y, G.degree y = 5 →
      ((G.neighborFinset x).filter fun z => G.degree z = 5).card ≤
      ((G.neighborFinset y).filter fun z => G.degree z = 5).card := by
  obtain ⟨v, hv⟩ := five
  let L := univ.filter fun u => G.degree u = 5
  have present : v ∈ L := mem_filter.mpr ⟨mem_univ _, hv⟩
  obtain ⟨x, hx, least⟩ := L.exists_min_image
    (fun u => ((G.neighborFinset u).filter fun z => G.degree z = 5).card) ⟨v, present⟩
  exact ⟨x, (mem_filter.mp hx).2, fun y hy => least y (mem_filter.mpr ⟨mem_univ _, hy⟩)⟩

-- A degree-five neighbour of x has at least as many low neighbours as x.
-- All of them except x itself lie in the core.
private theorem low_in_core (tri : G.CliqueFree 3) (x : Fin 16 ⊕ Fin 6)
    (least : ∀ y, G.degree y = 5 →
      ((G.neighborFinset x).filter fun z => G.degree z = 5).card ≤
      ((G.neighborFinset y).filter fun z => G.degree z = 5).card) :
    ((G.neighborFinset x).filter fun z => G.degree z = 5).card ≤
      ((Gᶜ.neighborFinset x).filter fun z => G.degree z = 5).card + 1 := by
  by_cases pos : 0 < ((G.neighborFinset x).filter fun z => G.degree z = 5).card
  · obtain ⟨y, hy⟩ := card_pos.mp pos
    obtain ⟨hyx, dy⟩ := mem_filter.mp hy
    have xy := (G.mem_neighborFinset x y).mp hyx
    let L := (Gᶜ.neighborFinset x).filter fun z => G.degree z = 5
    have sub : ((G.neighborFinset y).filter fun z => G.degree z = 5) ⊆ insert x L := by
      intro z hz
      obtain ⟨hyz, dz⟩ := mem_filter.mp hz
      by_cases eq : z = x
      · exact mem_insert.mpr (.inl eq)
      have yz := (G.mem_neighborFinset y z).mp hyz
      exact mem_insert.mpr (.inr (mem_filter.mpr ⟨(Gᶜ.mem_neighborFinset x z).mpr
        ⟨Ne.symm eq, fun xz => tri {x, y, z} (is3Clique_triple_iff.mpr ⟨xy, xz, yz⟩)⟩, dz⟩))
    exact (least y dy).trans ((card_le_card sub).trans (card_insert_le x L))
  · omega

private theorem volume (lo : ∀ u, 5 ≤ G.degree u) (hi : ∀ u, G.degree u ≤ 6)
    (S : Finset (Fin 16 ⊕ Fin 6)) :
    (∑ u ∈ S, G.degree u) + (S.filter fun u => G.degree u = 5).card = S.card * 6 := by
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _u ∈ S, (6 : ℕ) := by
      apply Finset.sum_congr rfl
      intro u _
      have l := lo u
      have h := hi u
      split <;> omega
    _ = _ := by rw [sum_const, smul_eq_mul]

-- The edges from N(x) to the core account for every incident edge
-- of N(x) except the edges returning to x.
private theorem crossing (tri : G.CliqueFree 3) (x : Fin 16 ⊕ Fin 6) :
    (∑ z ∈ Gᶜ.neighborFinset x, ((G.neighborFinset x).filter fun u => G.Adj u z).card)
      + G.degree x = ∑ u ∈ G.neighborFinset x, G.degree u := by
  have swap :
      (∑ z ∈ Gᶜ.neighborFinset x, ((G.neighborFinset x).filter fun u => G.Adj u z).card) =
      ∑ u ∈ G.neighborFinset x, ((Gᶜ.neighborFinset x).filter fun z => G.Adj u z).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have count : G.degree x = ∑ _u ∈ G.neighborFinset x, (1 : ℕ) := by simp
  rw [swap, count, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  have xu := (G.mem_neighborFinset x u).mp hu
  have hx := (G.mem_neighborFinset u x).mpr xu.symm
  have eq : (Gᶜ.neighborFinset x).filter (fun z => G.Adj u z) = (G.neighborFinset u).erase x := by
    ext z
    rw [mem_filter, Gᶜ.mem_neighborFinset x z, G.compl_adj x z, mem_erase, G.mem_neighborFinset u z]
    exact ⟨fun h => ⟨h.1.1.symm, h.2⟩, fun h => ⟨⟨h.1.symm, fun xz =>
      tri {x, u, z} (is3Clique_triple_iff.mpr ⟨xu, xz, h.2⟩)⟩, h.2⟩⟩
  rw [eq, card_erase_of_mem hx, ← G.card_neighborFinset_eq_degree u]
  have : 0 < (G.neighborFinset u).card := card_pos.mpr ⟨x, hx⟩
  omega

private theorem internal_edges (x : Fin 16 ⊕ Fin 6) :
    (∑ y ∈ Gᶜ.neighborFinset x, ((Gᶜ.neighborFinset x).filter fun z => G.Adj y z).card) =
      2 * (G.induce (Gᶜ.neighborSet x)).edgeFinset.card := by
  let p : Gᶜ.neighborSet x ↪ (Fin 16 ⊕ Fin 6) := ⟨Subtype.val, fun _ _ h => Subtype.ext h⟩
  have eq : Gᶜ.neighborFinset x = univ.map p := by
    ext y
    rw [Gᶜ.mem_neighborFinset x y, mem_map]
    refine ⟨fun h => ⟨⟨y, h⟩, mem_univ _, rfl⟩, ?_⟩
    rintro ⟨z, _, rfl⟩
    exact z.property
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  simp only [eq, Finset.card_filter, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.card_filter, ← card_neighborFinset_eq_degree]
  apply congrArg Finset.card
  ext z
  rw [mem_filter, mem_neighborFinset]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

private theorem core_volume (x : Fin 16 ⊕ Fin 6) :
    2 * (G.induce (Gᶜ.neighborSet x)).edgeFinset.card +
      (∑ z ∈ Gᶜ.neighborFinset x, ((G.neighborFinset x).filter fun u => G.Adj u z).card) =
      ∑ z ∈ Gᶜ.neighborFinset x, G.degree z := by
  rw [← internal_edges G x, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  have no := ((Gᶜ.mem_neighborFinset x z).mp hz).2
  let P := (Gᶜ.neighborFinset x).filter fun u => G.Adj z u
  let Q := (G.neighborFinset x).filter fun u => G.Adj u z
  have apart : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro u hp hq
    exact ((Gᶜ.mem_neighborFinset x u).mp (mem_filter.mp hp).1).2
      ((G.mem_neighborFinset x u).mp (mem_filter.mp hq).1)
  have eq : P ∪ Q = G.neighborFinset z := by
    ext u
    rw [mem_union, G.mem_neighborFinset z u]
    constructor
    · rintro (hp | hq)
      · exact (mem_filter.mp hp).2
      · exact ((mem_filter.mp hq).2).symm
    intro zu
    by_cases xu : G.Adj x u
    · exact .inr (mem_filter.mpr ⟨(G.mem_neighborFinset x u).mpr xu, zu.symm⟩)
    have ne : x ≠ u := by rintro rfl; exact no zu.symm
    exact .inl (mem_filter.mpr ⟨(Gᶜ.mem_neighborFinset x u).mpr ⟨ne, xu⟩, zu⟩)
  change P.card + Q.card = G.degree z
  rw [← card_union_of_disjoint apart, eq, card_neighborFinset_eq_degree]

private theorem core_budget (tri : G.CliqueFree 3) (lo : ∀ u, 5 ≤ G.degree u)
    (hi : ∀ u, G.degree u ≤ 6) (x : Fin 16 ⊕ Fin 6) (dx : G.degree x = 5)
    (least : ∀ y, G.degree y = 5 →
      ((G.neighborFinset x).filter fun z => G.degree z = 5).card ≤
      ((G.neighborFinset y).filter fun z => G.degree z = 5).card) :
    (G.induce (Gᶜ.neighborSet x)).edgeFinset.card ≤ 36 := by
  have low := low_in_core G tri x least
  have n := volume G lo hi (G.neighborFinset x)
  have c := volume G lo hi (Gᶜ.neighborFinset x)
  rw [card_neighborFinset_eq_degree, dx] at n
  rw [card_neighborFinset_eq_degree, degree_compl, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, dx] at c
  have cut := crossing G tri x
  have inside := core_volume G x
  omega

end

variable {G : SimpleGraph (Fin 16 ⊕ Fin 6)}

private theorem transfer_edges (x : Fin 16 ⊕ Fin 6) (D : SimpleGraph (Fin 16))
    (e : D ≃g G.induce (Gᶜ.neighborSet x))
    (bound : (G.induce (Gᶜ.neighborSet x)).edgeFinset.card ≤ 36) :
    D.edgeFinset.card ≤ 36 := by
  rw [e.card_edgeFinset_eq]
  exact bound

theorem peel (maxG : Maximal (fun K : SimpleGraph (Fin 16 ⊕ Fin 6) =>
        K.CliqueFree 3 ∧ Kᶜ.CliqueFree 7 ∧
        ∃ v, K.degree v = 5 ∧ ∀ w, K.degree v ≤ K.degree w) G) :
    ∃ x, G.degree x = 5 ∧ ∃ D : SimpleGraph (Fin 16),
      D.CliqueFree 3 ∧ Dᶜ.CliqueFree 6 ∧ D.edgeFinset.card ≤ 36 ∧
      Nonempty (D ≃g G.induce (Gᶜ.neighborSet x)) := by
  obtain ⟨tri, small, v, dv, least⟩ := maxG.1
  have lo (w) : 5 ≤ G.degree w := dv.ge.trans (least w)
  have hi (w) : G.degree w ≤ 6 := Nat.le_of_lt_succ (OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1.RamseySmall.degree_lt G tri small w)
  obtain ⟨x, dx, best⟩ := choose_five G ⟨v, dv⟩
  have bound := core_budget G tri lo hi x dx best
  obtain ⟨ht, hs⟩ := OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1.RamseySmall.peel (k := 6) G tri small x
  let H := G.induce (Gᶜ.neighborSet x)
  let p : Fin 16 ≃ Gᶜ.neighborSet x := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Gᶜ.card_neighborSet_eq_degree x, G.degree_compl x,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, dx])
  let D := H.comap p
  let e : D ≃g H := SimpleGraph.Iso.comap p H
  let c : Dᶜ ↪g Hᶜ := SimpleGraph.Embedding.complEquiv e.toEmbedding
  exact ⟨x, dx, D, CliqueFree.comap e.toEmbedding.isContained ht,
    CliqueFree.comap c.isContained hs, transfer_edges (G := G) x D e bound, ⟨e⟩⟩

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨A, cover⟩ ⟨B, bGood, bNe, exclude⟩ ⟨C, T, cGood, cNe, occurs, solve⟩
  let I := Fin 1566 ⊕ Fin 28
  let F : I → SimpleGraph (Fin 16) := Sum.elim B C
  have disjoint (i j) : ¬ Nonempty (B i ≃g C j) := by
    rintro ⟨e⟩
    obtain ⟨G, mg, x, dx, ⟨p⟩⟩ := occurs j
    exact exclude i G mg x dx ⟨e.trans p⟩
  have distinct (i j : I) (h : Nonempty (F i ≃g F j)) : i = j := by
    rcases i with i | i <;> rcases j with j | j
    · exact congrArg Sum.inl (Classical.byContradiction fun ne => bNe i j ne h)
    · exact (disjoint i j h).elim
    · obtain ⟨e⟩ := h
      exact (disjoint j i ⟨e.symm⟩).elim
    · exact congrArg Sum.inr (Classical.byContradiction fun ne => cNe i j ne h)
  have mapped (i : I) : ∃ k, Nonempty (A k ≃g F i) := by
    rcases i with i | i
    · exact cover _ (bGood i).1 (bGood i).2.1 (bGood i).2.2
    · exact cover _ (cGood i).1 (cGood i).2.1 (cGood i).2.2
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
  intro G maxG
  obtain ⟨x, dx, D, tri, small, budget, ⟨iso⟩⟩ := peel maxG
  obtain ⟨k, ⟨e⟩⟩ := cover D tri small budget
  obtain ⟨i, rfl⟩ := onto k
  obtain ⟨p⟩ := hf i
  have hit : Nonempty (F i ≃g G.induce (Gᶜ.neighborSet x)) := ⟨(p.symm.trans e).trans iso⟩
  rcases i with i | i
  · exact (exclude i G maxG x dx hit).elim
  · exact solve i G maxG x dx hit

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

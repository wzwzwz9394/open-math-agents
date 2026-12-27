import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Tactic.Abel

-- Credit: @lfzax
/-
Split the six-regular case by the maximum number of common neighbours
of distinct vertices. A cut count bounds it by four. A maximum of at
most two would force strong regularity with parameters (22,6,0,2),
contradicted by a trace calculation modulo seven. The two upper bounds
count graphs up to isomorphism without marked vertices. Their sizes
were checked against Brendan McKay's 22-vertex Ramsey catalogue
https://users.cecs.anu.edu.au/~bdm/data/ramsey.html.
-/
namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∃ A : Fin 7 → SimpleGraph (Fin 22),
    ∀ (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj],
      G.CliqueFree 3 → Gᶜ.CliqueFree 7 → G.IsRegularOfDegree 6 →
      ∀ x y, x ≠ y → ¬ G.Adj x y →
      (G.neighborFinset x ∩ G.neighborFinset y).card = 4 →
      (∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 4) →
      ∃ i, Nonempty (A i ≃g G)

def H2 : Prop :=
  ∃ A : Fin 3 → SimpleGraph (Fin 22),
    ∀ (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj],
      G.CliqueFree 3 → Gᶜ.CliqueFree 7 → G.IsRegularOfDegree 6 →
      ∀ x y, x ≠ y → ¬ G.Adj x y →
      (G.neighborFinset x ∩ G.neighborFinset y).card = 3 →
      (∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 3) →
      ∃ i, Nonempty (A i ≃g G)

/- Common-neighbour bound for a regular Ramsey(3,7)-graph on 22 vertices.
If two nonadjacent roots have at least five common neighbours, the union of
their neighbourhoods has seven vertices and the exterior has thirteen.
The cut between them has at least 28 edges and at most 26. -/
namespace RamseyPair

open SimpleGraph Finset
open scoped Classical

theorem induced (G : SimpleGraph (Fin 22)) (tri : G.CliqueFree 3)
    {D : Finset (Fin 22)} {k : ℕ} (h : ∀ S : Finset (Fin 22), S ⊆ D → Gᶜ.IsNClique k S → False) :
    (G.induce (D : Set (Fin 22))).CliqueFree 3 ∧ (G.induce (D : Set (Fin 22)))ᶜ.CliqueFree k := by
  have eq : (G.induce (D : Set (Fin 22)))ᶜ = Gᶜ.induce (D : Set (Fin 22)) := by
    ext a b
    change (a ≠ b ∧ ¬G.Adj a.val b.val) ↔ (a.val ≠ b.val ∧ ¬G.Adj a.val b.val)
    exact ⟨fun t => ⟨fun e => t.1 (Subtype.ext e), t.2⟩,
      fun t => ⟨fun e => t.1 (congrArg Subtype.val e), t.2⟩⟩
  rw [eq, cliqueFree_induce_iff, cliqueFree_induce_iff]
  refine ⟨tri.cliqueFreeOn, ?_⟩
  intro S hS hc
  exact h S (fun _ hz => hS hz) hc

variable (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]

private theorem separate (tri : G.CliqueFree 3) {v u : Fin 22} (vu : G.Adj v u) :
    Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
  apply Finset.disjoint_left.mpr
  intro z hu hv
  exact tri {v, u, z} (is3Clique_triple_iff.mpr
    ⟨vu, (G.mem_neighborFinset v z).mp hv, (G.mem_neighborFinset u z).mp hu⟩)

-- On the far side of both roots there can be no independent five-set.
theorem exterior (small : Gᶜ.CliqueFree 7) {x y : Fin 22} (hne : x ≠ y)
    (hxy : ¬ G.Adj x y) :
    ∀ S : Finset (Fin 22), S ⊆ (({x, y} : Finset (Fin 22)) ∪ (G.neighborFinset x ∪ G.neighborFinset y))ᶜ → Gᶜ.IsNClique 5 S → False := by
  intro S hS ind
  have out (z : Fin 22) (hz : z ∈ S) : Gᶜ.Adj x z ∧ Gᶜ.Adj y z := by
    have hz' := hS hz
    simp only [mem_compl, mem_union, mem_insert, mem_singleton,
      mem_neighborFinset, not_or] at hz'
    exact ⟨⟨Ne.symm hz'.1.1, hz'.2.1⟩, ⟨Ne.symm hz'.1.2, hz'.2.2⟩⟩
  have first := ind.insert (a := y) (fun z hz => (out z hz).2)
  apply small (insert x (insert y S))
  apply first.insert
  intro z hz
  rcases mem_insert.mp hz with rfl | h
  · exact ⟨hne, hxy⟩
  · exact (out z h).1

-- Each exterior vertex has at most two neighbours among the other nine vertices.
-- Removing its closed neighbourhood leaves at most eight exterior vertices.
private theorem inward (reg : G.IsRegularOfDegree 6) (tri : G.CliqueFree 3)
    (P : Finset (Fin 22)) (size : P.card = 9) (h : ∀ S : Finset (Fin 22), S ⊆ Pᶜ → Gᶜ.IsNClique 5 S → False)
    (z : Fin 22) (hz : z ∈ Pᶜ) : (G.neighborFinset z ∩ P).card ≤ 2 := by
  let E := (P ∪ insert z (G.neighborFinset z))ᶜ
  have avoid4 : ∀ S : Finset (Fin 22), S ⊆ E → Gᶜ.IsNClique 4 S → False := by
    intro S sub hs
    have out (u : Fin 22) (hu : u ∈ S) : u ∉ P ∧ u ≠ z ∧ ¬ G.Adj z u := by
      have e : u ∈ E := sub hu
      simpa only [E, mem_compl, mem_union, mem_insert, mem_neighborFinset, not_or] using e
    apply h (insert z S)
    · exact insert_subset hz (fun u hu => mem_compl.mpr (out u hu).1)
    · exact hs.insert (fun u hu => ⟨Ne.symm (out u hu).2.1, (out u hu).2.2⟩)
  obtain ⟨ht, hi⟩ := induced G tri avoid4
  have bound : E.card ≤ 8 := by
    rw [← Fintype.card_coe E]
    exact OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1.RamseySmall.r34_card _ ht hi
  unfold E at bound
  rw [Finset.card_compl, Fintype.card_fin] at bound
  have total := card_union_add_card_inter P (insert z (G.neighborFinset z))
  have fresh : z ∉ G.neighborFinset z := fun h =>
    G.loopless.irrefl z ((G.mem_neighborFinset z z).mp h)
  rw [size, card_insert_of_notMem fresh, card_neighborFinset_eq_degree, reg z] at total
  have sub : G.neighborFinset z ∩ P ⊆ P ∩ insert z (G.neighborFinset z) := by
    intro u hu
    obtain ⟨a, b⟩ := mem_inter.mp hu
    exact mem_inter.mpr ⟨b, mem_insert.mpr (.inr a)⟩
  have lower := card_le_card sub
  omega

-- A neighbour u of x avoids seven vertices inside P. For a common neighbour
-- those are all of U. For a private neighbour use N(x) together with y.
private theorem outward (reg : G.IsRegularOfDegree 6) (tri : G.CliqueFree 3)
    (U P : Finset (Fin 22)) (seven : U.card = 7) (nine : P.card = 9) (up : U ⊆ P)
    {x y u : Fin 22} (hxy : ¬ G.Adj x y) (hu : G.Adj x u) (hy : y ∈ P)
    (defU : U = G.neighborFinset x ∪ G.neighborFinset y) :
    4 ≤ (G.neighborFinset u ∩ Pᶜ).card := by
  obtain ⟨T, sub, count, dis⟩ : ∃ T : Finset (Fin 22), T ⊆ P ∧ T.card = 7 ∧
      Disjoint (G.neighborFinset u) T := by
    by_cases yu : G.Adj y u
    · refine ⟨U, up, seven, ?_⟩
      rw [defU]
      apply Finset.disjoint_left.mpr
      intro z hz h
      rcases mem_union.mp h with h | h
      · exact Finset.disjoint_left.mp (separate G tri hu) hz h
      · exact Finset.disjoint_left.mp (separate G tri yu) hz h
    · refine ⟨insert y (G.neighborFinset x), insert_subset hy ?_, ?_, ?_⟩
      · intro z hz
        apply up
        rw [defU]
        exact mem_union.mpr (.inl hz)
      · have fresh : y ∉ G.neighborFinset x := fun hm => hxy ((G.mem_neighborFinset x y).mp hm)
        rw [card_insert_of_notMem fresh, card_neighborFinset_eq_degree, reg x]
      · apply Finset.disjoint_left.mpr
        intro z hz ht
        rcases mem_insert.mp ht with e | h
        · subst z
          exact yu ((G.mem_neighborFinset u y).mp hz).symm
        · exact Finset.disjoint_left.mp (separate G tri hu) hz h
  have split : G.neighborFinset u ⊆ (G.neighborFinset u ∩ Pᶜ) ∪ (P \ T) := by
    intro z hz
    apply mem_union.mpr
    by_cases hp : z ∈ P
    · exact .inr (mem_sdiff.mpr ⟨hp, Finset.disjoint_left.mp dis hz⟩)
    · exact .inl (mem_inter.mpr ⟨hz, mem_compl.mpr hp⟩)
  have bound := (card_le_card split).trans (card_union_le _ _)
  rw [card_neighborFinset_eq_degree, reg u, card_sdiff_of_subset sub, nine, count] at bound
  omega

private theorem cut (U D : Finset (Fin 22)) :
    (∑ u ∈ U, (G.neighborFinset u ∩ D).card) =
      ∑ z ∈ D, (G.neighborFinset z ∩ U).card := by
  have left (u : Fin 22) : G.neighborFinset u ∩ D = D.filter (fun z => G.Adj u z) := by
    ext z
    rw [mem_inter, mem_neighborFinset, mem_filter, and_comm]
  have right (z : Fin 22) : G.neighborFinset z ∩ U = U.filter (fun u => G.Adj u z) := by
    ext u
    rw [mem_inter, mem_neighborFinset, G.adj_comm z u, mem_filter, and_comm]
  calc
    _ = ∑ u ∈ U, (D.filter fun z => G.Adj u z).card :=
      sum_congr rfl fun u _ => congrArg Finset.card (left u)
    _ = ∑ z ∈ D, (U.filter fun u => G.Adj u z).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    _ = _ := sum_congr rfl fun z _ => congrArg Finset.card (right z).symm

theorem common_le (reg : G.IsRegularOfDegree 6) (tri : G.CliqueFree 3)
    (small : Gᶜ.CliqueFree 7) {x y : Fin 22} (hne : x ≠ y) :
    (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 4 := by
  by_cases hxy : G.Adj x y
  · rw [Finset.disjoint_iff_inter_eq_empty.mp (separate G tri hxy.symm)]
    simp
  by_contra! large
  let U := G.neighborFinset x ∪ G.neighborFinset y
  let P := ({x, y} : Finset (Fin 22)) ∪ U
  have up : U ⊆ P := fun _ h => mem_union.mpr (.inr h)
  have cap := card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
  rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, reg x, reg y] at cap
  have few : U.card ≤ 7 := by unfold U; omega
  have pcap : P.card ≤ 2 + U.card := by
    have le := card_union_le ({x, y} : Finset (Fin 22)) U
    rw [show ({x, y} : Finset (Fin 22)).card = 2 by simp [hne]] at le
    exact le
  have no5 : ∀ S : Finset (Fin 22), S ⊆ Pᶜ → Gᶜ.IsNClique 5 S → False := exterior G small hne hxy
  obtain ⟨ht, hi⟩ := induced G tri no5
  have bound : Pᶜ.card ≤ 13 := by
    rw [← Fintype.card_coe Pᶜ]
    exact OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1.RamseySmall.r35_card _ ht hi
  have sizes : U.card = 7 ∧ P.card = 9 ∧ Pᶜ.card = 13 := by
    have dc : Pᶜ.card = 22 - P.card := by rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨seven, nine, thirteen⟩ := sizes
  have send (u : Fin 22) (hu : u ∈ U) : 4 ≤ (G.neighborFinset u ∩ Pᶜ).card := by
    rcases mem_union.mp hu with h | h
    · exact outward G reg tri U P seven nine up hxy ((G.mem_neighborFinset x u).mp h)
        (mem_union.mpr (.inl (by simp))) rfl
    · exact outward G reg tri U P seven nine up (x := y) (y := x) (fun e => hxy e.symm)
        ((G.mem_neighborFinset y u).mp h) (mem_union.mpr (.inl (by simp))) (union_comm _ _)
  have receive (z : Fin 22) (hz : z ∈ Pᶜ) : (G.neighborFinset z ∩ U).card ≤ 2 := by
    have sub : G.neighborFinset z ∩ U ⊆ G.neighborFinset z ∩ P := by
      intro u hu
      exact mem_inter.mpr ⟨(mem_inter.mp hu).1, up (mem_inter.mp hu).2⟩
    exact (card_le_card sub).trans (inward G reg tri P nine no5 z hz)
  have count : (∑ _u ∈ U, (4 : ℕ)) ≤ ∑ _z ∈ Pᶜ, (2 : ℕ) := calc
    _ ≤ ∑ u ∈ U, (G.neighborFinset u ∩ Pᶜ).card := sum_le_sum send
    _ = ∑ z ∈ Pᶜ, (G.neighborFinset z ∩ U).card := cut G U Pᶜ
    _ ≤ _ := sum_le_sum receive
  simp only [sum_const, seven, thirteen, smul_eq_mul] at count
  omega

end RamseyPair

/- Averaging common-neighbour counts in a triangle-free 6-regular graph
on 22 vertices. The obstruction to strong regularity is a separate premise. -/
namespace RamseyPair

open SimpleGraph Finset

variable (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]

theorem card_common (x y : Fin 22) :
    Fintype.card (G.commonNeighbors x y) =
      (G.neighborFinset x ∩ G.neighborFinset y).card := by
  rw [← Set.toFinset_card]
  apply congrArg Finset.card
  ext z
  rw [Set.mem_toFinset, mem_commonNeighbors, mem_inter,
    G.mem_neighborFinset x z, G.mem_neighborFinset y z]

private theorem adjacent_zero (tri : G.CliqueFree 3) {x y : Fin 22} (xy : G.Adj x y) :
    (G.neighborFinset x ∩ G.neighborFinset y).card = 0 := by
  rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]
  apply Finset.disjoint_left.mpr
  intro z xz yz
  exact tri {x, y, z} (is3Clique_triple_iff.mpr
    ⟨xy, (G.mem_neighborFinset x z).mp xz, (G.mem_neighborFinset y z).mp yz⟩)

-- From x choose one of six first edges and any of five non-returning
-- second edges. The endpoint is a non-neighbour since there are no triangles.
theorem two_step_sum (reg : G.IsRegularOfDegree 6) (tri : G.CliqueFree 3) (x : Fin 22) :
    (∑ y ∈ Gᶜ.neighborFinset x, (G.neighborFinset x ∩ G.neighborFinset y).card) = 30 := by
  have by_end (y : Fin 22) : G.neighborFinset x ∩ G.neighborFinset y =
      (G.neighborFinset x).filter (fun u => G.Adj u y) := by
    ext u
    rw [mem_inter, mem_filter, G.mem_neighborFinset y u, G.adj_comm y u]
  have by_middle (u : Fin 22) (hu : u ∈ G.neighborFinset x) :
      (Gᶜ.neighborFinset x).filter (fun y => G.Adj u y) = (G.neighborFinset u).erase x := by
    have xu := (G.mem_neighborFinset x u).mp hu
    ext y
    rw [mem_filter, Gᶜ.mem_neighborFinset x y, G.compl_adj x y, mem_erase,
      G.mem_neighborFinset u y]
    constructor
    · exact fun h => ⟨Ne.symm h.1.1, h.2⟩
    · rintro ⟨ne, uy⟩
      exact ⟨⟨ne.symm, fun xy => tri {x, u, y}
        (is3Clique_triple_iff.mpr ⟨xu, xy, uy⟩)⟩, uy⟩
  calc
    _ = ∑ y ∈ Gᶜ.neighborFinset x,
        ((G.neighborFinset x).filter fun u => G.Adj u y).card :=
      sum_congr rfl fun y _ => congrArg Finset.card (by_end y)
    _ = ∑ u ∈ G.neighborFinset x,
        ((Gᶜ.neighborFinset x).filter fun y => G.Adj u y).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    _ = ∑ _u ∈ G.neighborFinset x, (5 : ℕ) := by
      apply Finset.sum_congr rfl
      intro u hu
      have hx := (G.mem_neighborFinset u x).mpr ((G.mem_neighborFinset x u).mp hu).symm
      rw [by_middle u hu, card_erase_of_mem hx, card_neighborFinset_eq_degree, reg u]
    _ = 30 := by rw [sum_const, card_neighborFinset_eq_degree, reg x, smul_eq_mul]

-- The fifteen summands are bounded by two and their sum is thirty.
theorem srg_of_common_le_two (reg : G.IsRegularOfDegree 6) (tri : G.CliqueFree 3)
    (le : ∀ x y : Fin 22, x ≠ y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2) :
    G.IsSRGWith 22 6 0 2 := by
  refine ⟨Fintype.card_fin 22, reg, ?_, ?_⟩
  · intro x y xy
    rw [card_common G x y]
    exact adjacent_zero G tri xy
  intro x y hne hxy
  have bound (z : Fin 22) (hz : z ∈ Gᶜ.neighborFinset x) :
      (G.neighborFinset x ∩ G.neighborFinset z).card ≤ 2 :=
    le x z ((Gᶜ.mem_neighborFinset x z).mp hz).1
  have total : (∑ z ∈ Gᶜ.neighborFinset x, (G.neighborFinset x ∩ G.neighborFinset z).card) =
      ∑ _z ∈ Gᶜ.neighborFinset x, (2 : ℕ) := by
    rw [two_step_sum G reg tri, sum_const, card_neighborFinset_eq_degree,
      G.degree_compl, Fintype.card_fin, reg x, smul_eq_mul]
  rw [card_common G x y]
  exact (Finset.sum_eq_sum_iff_of_le
    (f := fun z => (G.neighborFinset x ∩ G.neighborFinset z).card)
    (g := fun _ => (2 : ℕ)) bound).mp total y
    ((Gᶜ.mem_neighborFinset x y).mpr ⟨hne, hxy⟩)

-- Maximisation is over all distinct pairs, including adjacent pairs.
theorem choose_roots (reg : G.IsRegularOfDegree 6) (tri : G.CliqueFree 3)
    (small : Gᶜ.CliqueFree 7) (notSRG : ¬ G.IsSRGWith 22 6 0 2) :
    ∃ x y : Fin 22, x ≠ y ∧ ¬ G.Adj x y ∧
      ((G.neighborFinset x ∩ G.neighborFinset y).card = 3 ∨
       (G.neighborFinset x ∩ G.neighborFinset y).card = 4) ∧
      ∀ u v : Fin 22, u ≠ v →
        (G.neighborFinset u ∩ G.neighborFinset v).card ≤
          (G.neighborFinset x ∩ G.neighborFinset y).card := by
  let pairs := (univ : Finset (Fin 22 × Fin 22)).filter (fun p => p.1 ≠ p.2)
  have mem {u v : Fin 22} (ne : u ≠ v) : (u, v) ∈ pairs :=
    mem_filter.mpr ⟨mem_univ _, ne⟩
  let score (p : Fin 22 × Fin 22) := (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card
  obtain ⟨⟨x, y⟩, h, best⟩ := pairs.exists_max_image score ⟨(0, 1), mem (by decide)⟩
  have ne : x ≠ y := (mem_filter.mp h).2
  have top (u v : Fin 22) (hne : u ≠ v) : (G.neighborFinset u ∩ G.neighborFinset v).card ≤
      (G.neighborFinset x ∩ G.neighborFinset y).card := best (u, v) (mem hne)
  have low : 3 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card := by
    by_contra! few
    apply notSRG
    exact srg_of_common_le_two G reg tri (fun u v uv => (top u v uv).trans (by omega))
  have high := common_le G reg tri small ne
  refine ⟨x, y, ne, ?_, by omega, top⟩
  intro edge
  rw [adjacent_zero G tri edge] at low
  omega

end RamseyPair

/- The trace of the seventh power detects the impossible SRG parameters
   (22,6,0,2) without any eigenvalue or multiplicity calculation. -/
namespace RamseyPair
open Matrix SimpleGraph

theorem noSRG (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] :
    ¬ G.IsSRGWith 22 6 0 2 := by
  intro h
  let A := G.adjMatrix (ZMod 7)
  let B := 1 + A
  let J := (of 1 : Matrix (Fin 22) (Fin 22) (ZMod 7))
  have sq : B ^ 2 = (5 : ℕ) • (1 : Matrix (Fin 22) (Fin 22) (ZMod 7)) + (2 : ℕ) • J := by
    have j : J = 1 + A + Gᶜ.adjMatrix (ZMod 7) := by
      rw [← compl_adjMatrix_eq_adjMatrix_compl]
      exact (G.one_add_adjMatrix_add_compl_adjMatrix_eq_of_one _).symm
    dsimp only [B, A]
    rw [j, pow_two, add_mul, one_mul, mul_add, mul_one, ← pow_two,
      h.matrix_eq (α := ZMod 7)]
    unfold A
    abel
  have zero : J * B = 0 := by
    unfold B A
    rw [mul_add, mul_one]
    ext v w
    rw [Matrix.add_apply, mul_adjMatrix_apply]
    simp only [J, of_apply, Pi.one_apply, Finset.sum_const, card_neighborFinset_eq_degree,
      h.regular w, Matrix.zero_apply]
    decide +kernel
  have cube : B ^ 2 * B = (5 : ℕ) • B := by
    rw [sq, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, zero, smul_zero, add_zero]
  have step (k : ℕ) : B ^ (k + 3) = (5 : ℕ) • B ^ (k + 1) := by
    rw [pow_add, pow_succ B 2, cube, mul_smul_comm, pow_succ]
  have tr : trace B = (1 : ZMod 7) := by
    unfold B A
    rw [trace_add, trace_adjMatrix, add_zero, trace_one, Fintype.card_fin]
    decide +kernel
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have eq := ZMod.trace_pow_card B
  rw [step 4, step 2, step 0, pow_one, trace_smul, trace_smul, trace_smul, tr] at eq
  exact (by decide +kernel : ¬ (5 : ℕ) • ((5 : ℕ) • ((5 : ℕ) • (1 : ZMod 7))) = 1 ^ 7) eq

end RamseyPair

open RamseyPair

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  rintro ⟨four, c4⟩ ⟨three, c3⟩
  let B : Fin 7 ⊕ Fin 3 → SimpleGraph (Fin 22) := Sum.elim four three
  have cover (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
      (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 7) (reg : G.IsRegularOfDegree 6) :
      ∃ i, Nonempty (B i ≃g G) := by
    obtain ⟨x, y, ne, no, size, best⟩ := choose_roots G reg tri small (noSRG G)
    rcases size with h | h
    · rw [h] at best
      obtain ⟨i, hi⟩ := c3 G tri small reg x y ne no h best
      exact ⟨.inr i, hi⟩
    · rw [h] at best
      obtain ⟨i, hi⟩ := c4 G tri small reg x y ne no h best
      exact ⟨.inl i, hi⟩
  let p : Fin 22 ≃ Fin 16 ⊕ Fin 6 := Fintype.equivOfCardEq (by simp)
  let t : Fin 10 ≃ Fin 7 ⊕ Fin 3 := Fintype.equivOfCardEq (by simp)
  refine ⟨fun i => (B (t i)).comap p.symm, ?_⟩
  intro G _ tri small reg
  let e := SimpleGraph.Iso.comap p G
  let c : (G.comap p)ᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e.toEmbedding
  have regular : (G.comap p).IsRegularOfDegree 6 := by
    intro v
    rw [← e.degree_eq]
    exact reg _
  obtain ⟨i, ⟨f⟩⟩ := cover (G.comap p) (CliqueFree.comap e.toEmbedding.isContained tri)
    (CliqueFree.comap c.isContained small) regular
  obtain ⟨j, hj⟩ := t.surjective i
  refine ⟨j, ?_⟩
  change Nonempty ((B (t j)).comap p.symm ≃g G)
  rw [hj]
  exact ⟨(SimpleGraph.Iso.comap p.symm (B i)).trans (f.trans e)⟩

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1

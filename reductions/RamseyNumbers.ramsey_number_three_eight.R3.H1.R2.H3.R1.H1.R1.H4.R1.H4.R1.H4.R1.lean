import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs

-- Credit: @lfzax
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8ea7b1ad51853f1dadfb8a090b6324e4ce1f151/proofs/RamseyNumbers.ramsey_number_three_eight.R3.H2.R1.H2.lean
/- Four pairs meeting all seven labels have a unique repeated
endpoint. Place its two neighbours at 5 and 6. Among the nine triples
write A for those containing both neighbours, D for those containing
neither. The single occupancy classes each have size 4 - |A|.
When |A| = 1 count the triples of D containing one of the two
isolated edges. When |A| = 2 distinguish whether A uses a whole
isolated edge. This partitions the graph families by invariants. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ (A D Y Z : Finset (Finset (Fin 7))),
    let U : Finset (Fin 7) := {0,1,2,3,4}
    let P : Finset (Finset (Fin 7)) := {{0,5},{0,6},{1,2},{3,4}}
    let T := A ∪ D ∪ Y ∪ Z
    A ⊆ (U.image fun a => ({a,5,6} : Finset (Fin 7))) →
    D ⊆ U.powersetCard 3 →
    Y ⊆ ((U.powersetCard 2).image fun p => insert 5 p) →
    Z ⊆ ((U.powersetCard 2).image fun p => insert 6 p) →
    D.card = A.card + 1 → Y.card = 4 - A.card → Z.card = 4 - A.card →
    T.card = 9 →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) →
    A.card = 1 → (D.filter (fun t => {1,2} ⊆ t ∨ {3,4} ⊆ t)).card = 1 → False

def H2 : Prop :=
  ∀ (A D Y Z : Finset (Finset (Fin 7))),
    let U : Finset (Fin 7) := {0,1,2,3,4}
    let P : Finset (Finset (Fin 7)) := {{0,5},{0,6},{1,2},{3,4}}
    let T := A ∪ D ∪ Y ∪ Z
    A ⊆ (U.image fun a => ({a,5,6} : Finset (Fin 7))) →
    D ⊆ U.powersetCard 3 →
    Y ⊆ ((U.powersetCard 2).image fun p => insert 5 p) →
    Z ⊆ ((U.powersetCard 2).image fun p => insert 6 p) →
    D.card = A.card + 1 → Y.card = 4 - A.card → Z.card = 4 - A.card →
    T.card = 9 →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) →
    A.card = 1 → (D.filter (fun t => {1,2} ⊆ t ∨ {3,4} ⊆ t)).card ≠ 1 → False

def H3 : Prop :=
  ∀ (A D Y Z : Finset (Finset (Fin 7))),
    let U : Finset (Fin 7) := {0,1,2,3,4}
    let P : Finset (Finset (Fin 7)) := {{0,5},{0,6},{1,2},{3,4}}
    let T := A ∪ D ∪ Y ∪ Z
    A ⊆ (U.image fun a => ({a,5,6} : Finset (Fin 7))) →
    D ⊆ U.powersetCard 3 →
    Y ⊆ ((U.powersetCard 2).image fun p => insert 5 p) →
    Z ⊆ ((U.powersetCard 2).image fun p => insert 6 p) →
    D.card = A.card + 1 → Y.card = 4 - A.card → Z.card = 4 - A.card →
    T.card = 9 →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) →
    A.card = 2 → ¬ (({1,5,6} ∈ A ∧ {2,5,6} ∈ A) ∨ ({3,5,6} ∈ A ∧ {4,5,6} ∈ A)) → False

def H4 : Prop :=
  ∀ (A D Y Z : Finset (Finset (Fin 7))),
    let U : Finset (Fin 7) := {0,1,2,3,4}
    let P : Finset (Finset (Fin 7)) := {{0,5},{0,6},{1,2},{3,4}}
    let T := A ∪ D ∪ Y ∪ Z
    A ⊆ (U.image fun a => ({a,5,6} : Finset (Fin 7))) →
    D ⊆ U.powersetCard 3 →
    Y ⊆ ((U.powersetCard 2).image fun p => insert 5 p) →
    Z ⊆ ((U.powersetCard 2).image fun p => insert 6 p) →
    D.card = A.card + 1 → Y.card = 4 - A.card → Z.card = 4 - A.card →
    T.card = 9 →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) →
    (A.card = 0 ∨ (A.card = 2 ∧ (({1,5,6} ∈ A ∧ {2,5,6} ∈ A) ∨ ({3,5,6} ∈ A ∧ {4,5,6} ∈ A))) ∨ 3 ≤ A.card) → False

section
open Finset
namespace CountFive

theorem transport (T : Finset (Finset (Fin 7))) (σ : Equiv.Perm (Fin 7)) (a : Fin 7) :
    ((T.image fun t => t.map σ.toEmbedding).filter (fun t => a ∈ t)).card =
      (T.filter (fun t => σ.symm a ∈ t)).card := by
  rw [filter_image,card_image_of_injective _ (Finset.map_injective σ.toEmbedding)]
  simp only [mem_map_equiv]

end CountFive
end

section
open Finset SimpleGraph
namespace LocalLift

/-- Add an isolated vertex carrying all seven labels. An independent
set containing that vertex has at most six other vertices. -/
theorem lift (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (tri : F.CliqueFree 3) (noSeven : Fᶜ.CliqueFree 7)
    (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ I : Finset (Fin 20), Fᶜ.IsClique I → I.card ≤ (I.biUnion A).card) :
    ∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)),
      G.CliqueFree 3 ∧ (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      L 0 = univ ∧ (∀ i : Fin 20, L i.succ = A i) := by
  let G : SimpleGraph (Fin 21) :=
    { Adj := Fin.cases (fun _ => False) (fun i => Fin.cases False (F.Adj i))
      symm := ⟨by
        intro i j h
        cases i using Fin.cases with
        | zero => exact False.elim h
        | succ i =>
          cases j using Fin.cases with
          | zero => exact h
          | succ j => exact (show F.Adj i j from h).symm⟩
      loopless := ⟨by
        intro i
        cases i using Fin.cases with
        | zero => exact fun h => h
        | succ i => exact F.loopless.irrefl i⟩ }
  let L : Fin 21 → Finset (Fin 7) := Fin.cases univ A
  refine ⟨G,L,?_,?_,?_,rfl,fun _ => rfl⟩
  · intro C hc
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp hc
    cases x using Fin.cases with
    | zero => exact xy
    | succ x =>
      cases y using Fin.cases with
      | zero => exact xy
      | succ y =>
        cases z using Fin.cases with
        | zero => exact xz
        | succ z => exact tri {x,y,z} (is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩)
  · intro i j e
    cases i using Fin.cases with
    | zero => exact False.elim e
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim e
      | succ j => exact apart i j e
  intro I free
  let J := univ.filter (fun j : Fin 20 => j.succ ∈ I)
  have memJ (j : Fin 20) : j ∈ J ↔ j.succ ∈ I := by simp [J]
  have independent : Fᶜ.IsClique J := by
    intro x hx y hy ne
    exact ⟨ne,(free ((memJ x).mp hx) ((memJ y).mp hy) (fun e => ne (Fin.succ_inj.mp e))).2⟩
  let s : Fin 20 ↪ Fin 21 := ⟨Fin.succ,fun _ _ eq => Fin.succ_inj.mp eq⟩
  have memMap (j : Fin 20) : j.succ ∈ J.map s ↔ j.succ ∈ I := by
    change s j ∈ J.map s ↔ _
    rw [mem_map']
    exact memJ j
  have missing : (0 : Fin 21) ∉ J.map s := by
    intro h
    obtain ⟨j,_,eq⟩ := mem_map.mp h
    exact Fin.succ_ne_zero j eq
  by_cases hzero : (0 : Fin 21) ∈ I
  · have eq : I = insert 0 (J.map s) := by
      ext i
      refine Fin.cases (by simp [hzero]) (fun j => ?_) i
      simpa only [mem_insert,Fin.succ_ne_zero,false_or] using (memMap j).symm
    have big : (univ : Finset (Fin 7)) ⊆ I.biUnion L := by
      intro y _
      exact mem_biUnion.mpr ⟨0,hzero,show y ∈ (univ : Finset (Fin 7)) from mem_univ y⟩
    have le := (hall J independent).trans (card_le_univ _)
    rw [Fintype.card_fin] at le
    have ne : J.card ≠ 7 := fun h => noSeven J ⟨independent,h⟩
    apply le_trans _ (card_le_card big)
    rw [eq,card_insert_of_notMem missing,card_map,card_univ,Fintype.card_fin]
    omega
  · have eq : I = J.map s := by
      ext i
      exact Fin.cases (iff_of_false hzero missing) (fun j => (memMap j).symm) i
    have sub : J.biUnion A ⊆ I.biUnion L := by
      intro y hy
      obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
      exact mem_biUnion.mpr ⟨j.succ,(memJ j).mp hj,hy⟩
    have count : I.card = J.card := by rw [eq,card_map]
    exact count.trans_le ((hall J independent).trans (card_le_card sub))

end LocalLift
end

section
open Finset
namespace FullShape

/-- Four pairs covering seven labels consist of two incident edges
and two more edges on the four labels outside that path. -/
theorem fixed (P : Finset (Finset (Fin 7))) (pairs : ∀ p ∈ P, p.card = 2)
    (four : P.card = 4) (span : (P.biUnion fun p => p).card = 7) :
    ∃ σ : Equiv.Perm (Fin 7),
      P.image (fun p => p.map σ.toEmbedding) = {{0,1},{0,2},{3,4},{5,6}} := by
  have meet : ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ ∃ a, a ∈ p ∧ a ∈ q := by
    by_contra miss
    have dis : (P : Set (Finset (Fin 7))).PairwiseDisjoint (fun p => p) := by
      intro p hp q hq ne
      exact disjoint_left.mpr fun a ap aq => miss ⟨p,hp,q,hq,ne,a,ap,aq⟩
    have count : (P.biUnion fun p => p).card = P.card * 2 :=
      (card_biUnion dis).trans (sum_const_nat pairs)
    omega
  obtain ⟨p,hp,q,hq,ne,a,ap,aq⟩ := meet
  have hq' := mem_erase.mpr ⟨ne.symm,hq⟩
  have left : ((P.erase p).erase q).card = 2 := by
    rw [card_erase_of_mem hq',card_erase_of_mem hp,four]
  obtain ⟨r,s,_,tail⟩ := card_eq_two.mp left
  have shape : P = {p,q,r,s} := by rw [← tail,insert_erase hq',insert_erase hp]
  have other (t : Finset (Fin 7)) (ht : t ∈ P) (at' : a ∈ t) :
      ∃ b, t = {a,b} := by
    have one : (t.erase a).card = 1 := by rw [card_erase_of_mem at',pairs t ht]
    obtain ⟨b,eq⟩ := card_eq_one.mp one
    exact ⟨b,by rw [← eq,insert_erase at']⟩
  obtain ⟨b,rfl⟩ := other p hp ap
  obtain ⟨c,rfl⟩ := other q hq aq
  obtain ⟨d,e,_,rfl⟩ := card_eq_two.mp (pairs r (by rw [shape]; simp))
  obtain ⟨f,g,_,rfl⟩ := card_eq_two.mp (pairs s (by rw [shape]; simp))
  let v : Fin 7 → Fin 7 := ![a,b,c,d,e,f,g]
  have onto : Function.Surjective v := by
    intro x
    have all : P.biUnion (fun p => p) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin,span])
    have hx : x ∈ P.biUnion (fun p => p) := by rw [all]; exact mem_univ x
    obtain ⟨t,ht,xt⟩ := mem_biUnion.mp hx
    simp only [shape,mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> rw [mem_insert,mem_singleton] at xt
    · exact xt.elim (fun h => ⟨0,h.symm⟩) (fun h => ⟨1,h.symm⟩)
    · exact xt.elim (fun h => ⟨0,h.symm⟩) (fun h => ⟨2,h.symm⟩)
    · exact xt.elim (fun h => ⟨3,h.symm⟩) (fun h => ⟨4,h.symm⟩)
    · exact xt.elim (fun h => ⟨5,h.symm⟩) (fun h => ⟨6,h.symm⟩)
  let σ := (Equiv.ofBijective v ((Fintype.bijective_iff_surjective_and_card v).mpr ⟨onto,rfl⟩)).symm
  have back (i : Fin 7) : σ (v i) = i := σ.apply_symm_apply i
  have h0 : σ a = 0 := back 0
  have h1 : σ b = 1 := back 1
  have h2 : σ c = 2 := back 2
  have h3 : σ d = 3 := back 3
  have h4 : σ e = 4 := back 4
  have h5 : σ f = 5 := back 5
  have h6 : σ g = 6 := back 6
  exact ⟨σ,by simp [shape,h0,h1,h2,h3,h4,h5,h6]⟩

end FullShape
end

section
open Finset
namespace FullPlace

/-- Put the two neighbours of the centre in columns 5 and 6. -/
theorem fixed (P : Finset (Finset (Fin 7))) (pairs : ∀ p ∈ P, p.card = 2)
    (four : P.card = 4) (span : (P.biUnion fun p => p).card = 7) :
    ∃ σ : Equiv.Perm (Fin 7),
      P.image (fun p => p.map σ.toEmbedding) = {{0,5},{0,6},{1,2},{3,4}} := by
  obtain ⟨σ,hσ⟩ := FullShape.fixed P pairs four span
  let τ : Equiv.Perm (Fin 7) :=
    { toFun := ![0,5,6,1,2,3,4]
      invFun := ![0,3,4,5,6,1,2]
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  refine ⟨σ.trans τ,?_⟩
  calc
    _ = (P.image (fun p => p.map σ.toEmbedding)).image (fun p => p.map τ.toEmbedding) := by
      rw [image_image]
      apply image_congr
      intro p _
      change p.map (σ.trans τ).toEmbedding = (p.map σ.toEmbedding).map τ.toEmbedding
      rw [Finset.map_map]
      rfl
    _ = _ := by rw [hσ]; decide +kernel

end FullPlace
end

section
open Finset
namespace FullColumns

-- Each test runs over the 35 possible triples.
theorem triple_shape :
    ∀ t ∈ (univ : Finset (Fin 7)).powersetCard 3,
      (5 ∈ t → 6 ∈ t → t ∈ (({0,1,2,3,4} : Finset (Fin 7)).image fun a => ({a,5,6} : Finset (Fin 7)))) ∧
      (5 ∉ t → 6 ∉ t → t ∈ ({0,1,2,3,4} : Finset (Fin 7)).powersetCard 3) ∧
      (5 ∈ t → 6 ∉ t → t ∈ ((({0,1,2,3,4} : Finset (Fin 7)).powersetCard 2).image fun p => insert 5 p)) ∧
      (6 ∈ t → 5 ∉ t → t ∈ ((({0,1,2,3,4} : Finset (Fin 7)).powersetCard 2).image fun p => insert 6 p)) := by
  have a : ∀ t ∈ (univ : Finset (Fin 7)).powersetCard 3,
      5 ∈ t → 6 ∈ t → t ∈ (({0,1,2,3,4} : Finset (Fin 7)).image fun b => ({b,5,6} : Finset (Fin 7))) := by decide +kernel
  have d : ∀ t ∈ (univ : Finset (Fin 7)).powersetCard 3,
      5 ∉ t → 6 ∉ t → t ∈ ({0,1,2,3,4} : Finset (Fin 7)).powersetCard 3 := by decide +kernel
  have y : ∀ t ∈ (univ : Finset (Fin 7)).powersetCard 3,
      5 ∈ t → 6 ∉ t → t ∈ ((({0,1,2,3,4} : Finset (Fin 7)).powersetCard 2).image fun p => insert 5 p) := by decide +kernel
  have z : ∀ t ∈ (univ : Finset (Fin 7)).powersetCard 3,
      6 ∈ t → 5 ∉ t → t ∈ ((({0,1,2,3,4} : Finset (Fin 7)).powersetCard 2).image fun p => insert 6 p) := by decide +kernel
  intro t ht
  exact ⟨a t ht,d t ht,y t ht,z t ht⟩

/-- Split by the two exterior labels. Their eight incidences on nine
triples force one more triple using neither label than using both. -/
theorem split_columns (T : Finset (Finset (Fin 7))) (nine : T.card = 9)
    (size : ∀ t ∈ T, t.card = 3)
    (five : (T.filter fun t => 5 ∈ t).card = 4) (six : (T.filter fun t => 6 ∈ t).card = 4) :
    ∃ A D Y Z : Finset (Finset (Fin 7)),
      T = A ∪ D ∪ Y ∪ Z ∧
      A ⊆ (({0,1,2,3,4} : Finset (Fin 7)).image fun a => ({a,5,6} : Finset (Fin 7))) ∧
      D ⊆ ({0,1,2,3,4} : Finset (Fin 7)).powersetCard 3 ∧
      Y ⊆ ((({0,1,2,3,4} : Finset (Fin 7)).powersetCard 2).image fun p => insert 5 p) ∧
      Z ⊆ ((({0,1,2,3,4} : Finset (Fin 7)).powersetCard 2).image fun p => insert 6 p) ∧
      D.card = A.card + 1 ∧ Y.card = 4 - A.card ∧ Z.card = 4 - A.card ∧
      A.card ≤ 4 := by
  let O₅ := T.filter fun t => 5 ∈ t
  let O₆ := T.filter fun t => 6 ∈ t
  change O₅.card = 4 at five
  change O₆.card = 4 at six
  let A := O₅ ∩ O₆
  let D := T \ (O₅ ∪ O₆)
  let Y := O₅ \ O₆
  let Z := O₆ \ O₅
  have sub5 : O₅ ⊆ T := filter_subset _ _
  have sub6 : O₆ ⊆ T := filter_subset _ _
  have rule (t) (ht : t ∈ T) :=
    triple_shape t (mem_powersetCard.mpr ⟨subset_univ _,size t ht⟩)
  have partition : T = A ∪ D ∪ Y ∪ Z := by
    apply Subset.antisymm
    · intro t ht
      simp only [A,D,Y,Z,mem_union,mem_inter,mem_sdiff]
      by_cases h5 : t ∈ O₅ <;> by_cases h6 : t ∈ O₆ <;> simp [h5,h6,ht]
    · exact union_subset (union_subset (union_subset (inter_subset_left.trans sub5) sdiff_subset)
        (sdiff_subset.trans sub5)) (sdiff_subset.trans sub6)
  refine ⟨A,D,Y,Z,partition,?_,?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨h5,h6⟩ := mem_inter.mp ht
    exact (rule t (sub5 h5)).1 (mem_filter.mp h5).2 (mem_filter.mp h6).2
  · intro t ht
    obtain ⟨h,miss⟩ := mem_sdiff.mp ht
    exact (rule t h).2.1
      (fun ha => miss (mem_union.mpr (.inl (mem_filter.mpr ⟨h,ha⟩))))
      (fun ha => miss (mem_union.mpr (.inr (mem_filter.mpr ⟨h,ha⟩))))
  · intro t ht
    obtain ⟨h5,h6⟩ := mem_sdiff.mp ht
    exact (rule t (sub5 h5)).2.2.1 (mem_filter.mp h5).2
      (fun h => h6 (mem_filter.mpr ⟨sub5 h5,h⟩))
  · intro t ht
    obtain ⟨h6,h5⟩ := mem_sdiff.mp ht
    exact (rule t (sub6 h6)).2.2.2 (mem_filter.mp h6).2
      (fun h => h5 (mem_filter.mpr ⟨sub6 h6,h⟩))
  · have sub := union_subset sub5 sub6
    have bound := card_le_card sub
    have d : D.card = T.card - (O₅ ∪ O₆).card := card_sdiff_of_subset sub
    have total : (O₅ ∪ O₆).card + A.card = O₅.card + O₆.card :=
      card_union_add_card_inter _ _
    have y : Y.card + A.card = O₅.card := card_sdiff_add_card_inter _ _
    have z : Z.card + A.card = O₆.card := by
      have e := card_sdiff_add_card_inter O₆ O₅
      rw [inter_comm] at e
      exact e
    omega

end FullColumns
end

section
open Finset SimpleGraph CountFive
namespace LocalTransfer

theorem lift_family (F : SimpleGraph (Fin 20)) (B : Fin 20 → Finset (Fin 7)) (x : Fin 7 → Fin 20)
    (tri : F.CliqueFree 3) (noSeven : Fᶜ.CliqueFree 7)
    (apart : ∀ i j, F.Adj i j → Disjoint (B i) (B j))
    (hall : ∀ I : Finset (Fin 20), Fᶜ.IsClique I → I.card ≤ (I.biUnion B).card)
    (single : ∀ a, B (x a) = {a}) (σ : Equiv.Perm (Fin 7)) :
    let P := (univ.filter fun i => (B i).card = 2).image B
    let T := (univ.filter fun i => (B i).card = 3).image B
    ∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
    (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
    (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
    (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪ (P.image fun p => p.map σ.toEmbedding) ∪
      (T.image fun t => t.map σ.toEmbedding)), ∃ i, L i = r) := by
  intro P T
  obtain ⟨G,M,gtri,dis,ih,zero,row⟩ := LocalLift.lift F B tri noSeven apart hall
  let L : Fin 21 → Finset (Fin 7) := fun i => (M i).map σ.toEmbedding
  refine ⟨G,L,gtri,?_,?_,?_⟩
  · exact fun i j e => (disjoint_map _).mpr (dis i j e)
  · intro I hi
    have inclusion : (I.biUnion M).map σ.toEmbedding ⊆ I.biUnion L := by
      intro b hb
      obtain ⟨a,ha,ab⟩ := mem_map.mp hb
      obtain ⟨i,hI,hit⟩ := mem_biUnion.mp ha
      exact mem_biUnion.mpr ⟨i,hI,mem_map.mpr ⟨a,hit,ab⟩⟩
    have h := card_le_card inclusion
    rw [card_map] at h
    exact (ih I hi).trans h
  · intro r hr
    rcases mem_insert.mp hr with rfl|rest
    · refine ⟨0,?_⟩
      change (M 0).map σ.toEmbedding = univ
      rw [zero]
      exact eq_of_subset_of_card_le (subset_univ _) (le_of_eq (by rw [card_map]))
    rcases mem_union.mp rest with left|right
    · rcases mem_union.mp left with sing|pair
      · obtain ⟨a,_,rfl⟩ := mem_image.mp sing
        refine ⟨(x (σ.symm a)).succ,?_⟩
        change (M (x (σ.symm a)).succ).map σ.toEmbedding = {a}
        simp [row,single]
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp pair
        obtain ⟨i,_,rfl⟩ := mem_image.mp hp
        exact ⟨i.succ,by dsimp only [L]; rw [row]⟩
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp right
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      exact ⟨i.succ,by dsimp only [L]; rw [row]⟩

theorem convert_family (F : SimpleGraph (Fin 20)) (B : Fin 20 → Finset (Fin 7)) (x : Fin 7 → Fin 20)
    (tri : F.CliqueFree 3) (noSeven : Fᶜ.CliqueFree 7)
    (apart : ∀ i j, F.Adj i j → Disjoint (B i) (B j))
    (hall : ∀ I : Finset (Fin 20), Fᶜ.IsClique I → I.card ≤ (I.biUnion B).card)
    (single : ∀ a, B (x a) = {a})
    (few : ∀ z, (B z).card = 3 → (univ.filter (fun i => (B i).card = 2 ∧ B i ⊆ B z)).card ≤ 1)
    (σ : Equiv.Perm (Fin 7)) (Q : Finset (Finset (Fin 7))) :
    let P := (univ.filter fun i => (B i).card = 2).image B
    let T := (univ.filter fun i => (B i).card = 3).image B
    P.image (fun p => p.map σ.toEmbedding) = Q → T.card = 9 →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    ∃ V : Finset (Finset (Fin 7)), V.card = 9 ∧ (∀ t ∈ V, t.card = 3) ∧
      (∀ a, (Q.filter (fun p => a ∈ p)).card + (V.filter (fun t => a ∈ t)).card = 5) ∧
      (∀ t ∈ V, (Q.filter (fun p => p ⊆ t)).card ≤ 1) ∧
      (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
    (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
    (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
    (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪ Q ∪ V), ∃ i, L i = r)) := by
  intro P T base nine balance
  subst Q
  let V := T.image fun t => t.map σ.toEmbedding
  have cover := lift_family F B x tri noSeven apart hall single σ
  refine ⟨V,(card_image_of_injective _ (Finset.map_injective σ.toEmbedding)).trans nine,
    ?_,?_,?_,cover⟩
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    rw [card_map]
    exact (mem_filter.mp hi).2
  · intro a
    unfold V
    rw [transport P,transport T]
    exact balance (σ.symm a)
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    rw [filter_image,card_image_of_injective _ (Finset.map_injective σ.toEmbedding)]
    simp only [map_subset_map]
    change (((univ.filter (fun i => (B i).card = 2)).image B).filter (fun p => p ⊆ B i)).card ≤ 1
    rw [filter_image,filter_filter]
    exact card_image_le.trans (few i (mem_filter.mp hi).2)

end LocalTransfer
end

open CountFive LocalTransfer

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1.H4 := by
  intro first second third fourth F B x tri noSeven _sz apart hall _degree _inj
    single _links few P T four nine balance span
  have pairs (p) (hp : p ∈ P) : p.card = 2 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hi).2
  obtain ⟨σ,base⟩ := FullPlace.fixed P pairs four span
  let Q : Finset (Finset (Fin 7)) := {{0,5},{0,6},{1,2},{3,4}}
  obtain ⟨V,card,size,col,fewT,witness⟩ :=
    convert_family F B x tri noSeven apart hall single few σ Q base nine balance
  have outside5 : (V.filter fun t => 5 ∈ t).card = 4 := by
    have h : (Q.filter (fun p => 5 ∈ p)).card = 1 := by decide +kernel
    have t := col 5
    rw [h] at t
    omega
  have outside6 : (V.filter fun t => 6 ∈ t).card = 4 := by
    have h : (Q.filter (fun p => 6 ∈ p)).card = 1 := by decide +kernel
    have t := col 6
    rw [h] at t
    omega
  obtain ⟨A,D,Y,Z,rfl,sa,sd,sy,sz,c1,cy,cz,_hi⟩ :=
    FullColumns.split_columns V card size outside5 outside6
  by_cases one : A.card = 1
  · by_cases e : (D.filter (fun t => {1,2} ⊆ t ∨ {3,4} ⊆ t)).card = 1
    · exact first A D Y Z sa sd sy sz c1 cy cz card col fewT witness one e
    · exact second A D Y Z sa sd sy sz c1 cy cz card col fewT witness one e
  by_cases two : A.card = 2
  · by_cases pair : (({1,5,6} ∈ A ∧ {2,5,6} ∈ A) ∨ ({3,5,6} ∈ A ∧ {4,5,6} ∈ A))
    · exact fourth A D Y Z sa sd sy sz c1 cy cz card col fewT witness (.inr (.inl ⟨two,pair⟩))
    · exact third A D Y Z sa sd sy sz c1 cy cz card col fewT witness two pair
  by_cases zero : A.card = 0
  · exact fourth A D Y Z sa sd sy sz c1 cy cz card col fewT witness (.inl zero)
  exact fourth A D Y Z sa sd sy sz c1 cy cz card col fewT witness (.inr (.inr (by omega)))

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1

import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
import Mathlib.Algebra.BigOperators.Fin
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
import Mathlib.Data.List.Sublists
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs

-- Credit: @lfzax
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8ea7b1ad51853f1dadfb8a090b6324e4ce1f151/proofs/RamseyNumbers.ramsey_number_three_eight.R3.H2.R1.H2.lean
/- Relabel the four doubletons as the fixed path. The remaining
triples split into A (both outside labels), D (neither), Y (only the
first) and Z (only the second). Their sizes are determined by |A|.
In the largest class, |A| = 2, distinguish whether A uses the centre.
The graph is lifted by adjoining one isolated vertex with all labels.
This translates the independence bound into an ordinary Hall condition. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ (A D Y Z : Finset (Finset (Fin 7))),
    let U : Finset (Fin 7) := {0,1,2,3,4}
    let P : Finset (Finset (Fin 7)) := {{0,1},{0,2},{1,3},{2,4}}
    let T := A ∪ D ∪ Y ∪ Z
    A ⊆ (U.image fun a => ({a,5,6} : Finset (Fin 7))) →
    D ⊆ U.powersetCard 3 →
    Y ⊆ ((U.powersetCard 2).image fun p => insert 5 p) →
    Z ⊆ ((U.powersetCard 2).image fun p => insert 6 p) →
    A.card = D.card + 1 → Y.card = 5 - A.card → Z.card = 5 - A.card →
    T.card = 9 →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) →
    A.card = 1 → False

def H2 : Prop :=
  ∀ (A D Y Z : Finset (Finset (Fin 7))),
    let U : Finset (Fin 7) := {0,1,2,3,4}
    let P : Finset (Finset (Fin 7)) := {{0,1},{0,2},{1,3},{2,4}}
    let T := A ∪ D ∪ Y ∪ Z
    A ⊆ (U.image fun a => ({a,5,6} : Finset (Fin 7))) →
    D ⊆ U.powersetCard 3 →
    Y ⊆ ((U.powersetCard 2).image fun p => insert 5 p) →
    Z ⊆ ((U.powersetCard 2).image fun p => insert 6 p) →
    A.card = D.card + 1 → Y.card = 5 - A.card → Z.card = 5 - A.card →
    T.card = 9 →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) →
    A.card = 2 → {0,5,6} ∈ A → False

def H3 : Prop :=
  ∀ (A D Y Z : Finset (Finset (Fin 7))),
    let U : Finset (Fin 7) := {0,1,2,3,4}
    let P : Finset (Finset (Fin 7)) := {{0,1},{0,2},{1,3},{2,4}}
    let T := A ∪ D ∪ Y ∪ Z
    A ⊆ (U.image fun a => ({a,5,6} : Finset (Fin 7))) →
    D ⊆ U.powersetCard 3 →
    Y ⊆ ((U.powersetCard 2).image fun p => insert 5 p) →
    Z ⊆ ((U.powersetCard 2).image fun p => insert 6 p) →
    A.card = D.card + 1 → Y.card = 5 - A.card → Z.card = 5 - A.card →
    T.card = 9 →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) →
    A.card = 2 → {0,5,6} ∉ A → False

def H4 : Prop :=
  ∀ (A D Y Z : Finset (Finset (Fin 7))),
    let U : Finset (Fin 7) := {0,1,2,3,4}
    let P : Finset (Finset (Fin 7)) := {{0,1},{0,2},{1,3},{2,4}}
    let T := A ∪ D ∪ Y ∪ Z
    A ⊆ (U.image fun a => ({a,5,6} : Finset (Fin 7))) →
    D ⊆ U.powersetCard 3 →
    Y ⊆ ((U.powersetCard 2).image fun p => insert 5 p) →
    Z ⊆ ((U.powersetCard 2).image fun p => insert 6 p) →
    A.card = D.card + 1 → Y.card = 5 - A.card → Z.card = 5 - A.card →
    T.card = 9 →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) →
    3 ≤ A.card → False

section
open Finset
namespace CountFive

theorem place (U : Finset (Fin 7)) (five : U.card = 5) :
    ∃ σ : Equiv.Perm (Fin 7), U.map σ.toEmbedding = ({0,1,2,3,4} : Finset (Fin 7)) :=
  Equiv.Perm.exists_map_finset_eq U ({0,1,2,3,4} : Finset (Fin 7)) (five.trans (by decide))

theorem transport (T : Finset (Finset (Fin 7))) (σ : Equiv.Perm (Fin 7)) (a : Fin 7) :
    ((T.image fun t => t.map σ.toEmbedding).filter (fun t => a ∈ t)).card =
      (T.filter (fun t => σ.symm a ∈ t)).card := by
  rw [filter_image,card_image_of_injective _ (Finset.map_injective σ.toEmbedding)]
  simp only [mem_map_equiv]

theorem support (P : Finset (Finset (Fin 7))) (σ : Equiv.Perm (Fin 7)) :
    (P.image fun t => t.map σ.toEmbedding).biUnion (fun t => t) =
      (P.biUnion fun t => t).map σ.toEmbedding := by
  ext a
  rw [mem_map_equiv]
  constructor
  · intro h
    obtain ⟨p,hp,ap⟩ := mem_biUnion.mp h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    exact mem_biUnion.mpr ⟨t,ht,mem_map_equiv.mp ap⟩
  · intro h
    obtain ⟨t,ht,at'⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨t.map σ.toEmbedding,mem_image.mpr ⟨t,ht,rfl⟩,mem_map_equiv.mpr at'⟩

/-- Relabel the five incident labels, preserving triangle-freeness and
the number of labels of degree two. -/
theorem norm_pre (P : Finset (Finset (Fin 7))) (pairs : ∀ p ∈ P, p.card = 2)
    (four : P.card = 4) (five : (P.biUnion (fun p => p)).card = 5)
    (h : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c →
      {a,b} ∈ P → {a,c} ∈ P → {b,c} ∈ P → False) :
    ∃ σ : Equiv.Perm (Fin 7),
      let Q := P.image fun p => p.map σ.toEmbedding
      Q ∈ (({0,1,2,3,4} : Finset (Fin 7)).powersetCard 2).powersetCard 4 ∧
      Q.biUnion (fun p => p) = ({0,1,2,3,4} : Finset (Fin 7)) ∧
      (∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c →
        {a,b} ∈ Q → {a,c} ∈ Q → {b,c} ∈ Q → False) ∧
      (({0,1,2,3,4} : Finset (Fin 7)).filter fun a => (Q.filter fun p => a ∈ p).card = 2).card =
        ((P.biUnion (fun p => p)).filter fun a => (P.filter fun p => a ∈ p).card = 2).card := by
  obtain ⟨σ,labels⟩ := place _ five
  let Q := P.image fun p => p.map σ.toEmbedding
  have same : Q.biUnion (fun p => p) = ({0,1,2,3,4} : Finset (Fin 7)) := (support P σ).trans labels
  have sub : Q ⊆ ({0,1,2,3,4} : Finset (Fin 7)).powersetCard 2 := by
    intro q hq
    have inside : q ⊆ ({0,1,2,3,4} : Finset (Fin 7)) := by
      rw [← same]
      exact fun _ hit => mem_biUnion.mpr ⟨q,hq,hit⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact mem_powersetCard.mpr ⟨inside,(card_map _).trans (pairs p hp)⟩
  have count : Q.card = 4 :=
    (card_image_of_injective _ (Finset.map_injective σ.toEmbedding)).trans four
  have degrees : (({0,1,2,3,4} : Finset (Fin 7)).filter fun a => (Q.filter fun p => a ∈ p).card = 2).card =
        ((P.biUnion (fun p => p)).filter fun a => (P.filter fun p => a ∈ p).card = 2).card := by
    rw [← labels,filter_map,card_map]
    simp only [Q,Function.comp_def,transport,Equiv.coe_toEmbedding,Equiv.symm_apply_apply]
  refine ⟨σ,mem_powersetCard.mpr ⟨sub,count⟩,same,?_,degrees⟩
  have back (a b : Fin 7) (edge : {a,b} ∈ P.image (fun p => p.map σ.toEmbedding)) :
      {σ.symm a,σ.symm b} ∈ P := by
    obtain ⟨p,hp,eq⟩ := mem_image.mp edge
    have original : p = {σ.symm a,σ.symm b} := by
      apply Finset.map_injective σ.toEmbedding
      rw [eq]
      simp
    exact original ▸ hp
  intro a b c ab ac bc x y z
  exact h (σ.symm a) (σ.symm b) (σ.symm c)
    (fun e => ab (σ.symm.injective e)) (fun e => ac (σ.symm.injective e))
    (fun e => bc (σ.symm.injective e)) (back a b x) (back a c y) (back b c z)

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

/-- Split by the two exterior labels. Their ten incidences on nine
triples force one more triple using both labels than using neither. -/
theorem split_columns (T : Finset (Finset (Fin 7))) (nine : T.card = 9)
    (size : ∀ t ∈ T, t.card = 3)
    (five : (T.filter fun t => 5 ∈ t).card = 5) (six : (T.filter fun t => 6 ∈ t).card = 5) :
    ∃ A D Y Z : Finset (Finset (Fin 7)),
      T = A ∪ D ∪ Y ∪ Z ∧
      A ⊆ (({0,1,2,3,4} : Finset (Fin 7)).image fun a => ({a,5,6} : Finset (Fin 7))) ∧
      D ⊆ ({0,1,2,3,4} : Finset (Fin 7)).powersetCard 3 ∧
      Y ⊆ ((({0,1,2,3,4} : Finset (Fin 7)).powersetCard 2).image fun p => insert 5 p) ∧
      Z ⊆ ((({0,1,2,3,4} : Finset (Fin 7)).powersetCard 2).image fun p => insert 6 p) ∧
      A.card = D.card + 1 ∧ Y.card = 5 - A.card ∧ Z.card = 5 - A.card ∧
      1 ≤ A.card ∧ A.card ≤ 5 := by
  let O₅ := T.filter fun t => 5 ∈ t
  let O₆ := T.filter fun t => 6 ∈ t
  change O₅.card = 5 at five
  change O₆.card = 5 at six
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
namespace LocalShape

set_option maxRecDepth 48000 in
set_option maxHeartbeats 30000000 in
private theorem good :
  let U : Finset (Fin 7) := {0,1,2,3,4}
  let edges : List (Finset (Fin 7)) :=
    [{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}]
  let ws : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1737498,
    1738842,1737442,1741012,1741859,0,1738954,1742083,1738338,1740963,1742356,1738506,0,1742979,1741075,1742867,162,1742468,0,
    1737428,1741026,1745443,1741082,0,1753178,0,1745667,1753290,1737379,1749090,1749524,1737491,211,1753619,1749258,1753731,0,
    1749636,0,0,0,0,1738961,1742104,0,1745688,1753297,0,217,1738401,1749153,1738513,1749265,0,1738324,
    1744995,1742370,1737827,1749076,1749538,218,1738835,1753171,1742874,1753626,0,1747011,0,1754634,1754179,1751050,0,1750084,
    0,0,0,1738513,0,1743000,1737953,210,1750049,1738961,1747032,0,1754641,0,1751057,0,0,0,
    1745121,1746465,161,1749265,1753752,0,1753297,1754200,1751057,0,1754641,0,0,0,0,1742496,1749664,1750112,
    219,1738380,1737995,1738891,1745163,1749132,1753227,0,1742594,1749762,1746955,1754123,1750028,1743042,0,1751106,1753794,1754690,
    0,0,1738401,1738009,1738905,0,0,203,0,1746696,1750273,0,1747144,0,1751169,0,1754753,1745177,
    1749153,1753241,0,1746689,1750280,0,154,0,0,1754312,1754753,0,1751169,0,0,1742608,1749776,0,
    0,1750280,1746969,1754137,1750049,1747137,0,1751176,1754305,1754760,0,1750273,105,0,0,0,0,1743056,
    0,1751120,0,1751176,0,1753808,1754704,0,1754760,0,0,0 ]
  let table := (edges.sublistsLen 4).zip ws
  let twos (Q : Finset (Finset (Fin 7))) :=
    (U.filter fun a => (Q.filter fun p => a ∈ p).card = 2).card
  let shape (n : ℕ) : Finset (Finset (Fin 7)) :=
    if n = 1 then {{0,1},{0,2},{0,3},{1,4}} else {{0,1},{0,2},{1,3},{2,4}}
  let pt (x : ℕ) : Fin 7 := ⟨x % 7,Nat.mod_lt _ (by decide)⟩
  let decode (w : ℕ) (i : Fin 7) : Fin 7 := pt ((w >>> (3*i.val)) % 8)
  let check (Q : Finset (Finset (Fin 7))) (w : ℕ) : Bool :=
    if w = 0 then decide (Q.biUnion (fun p => p) ≠ U ∨ (twos Q ≠ 1 ∧ twos Q ≠ 3))
    else if w < 343 then
      let a := pt w
      let b := pt (w / 7)
      let c := pt (w / 49)
      decide (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ {a,b} ∈ Q ∧ {a,c} ∈ Q ∧ {b,c} ∈ Q)
    else decide (((univ : Finset (Fin 7)).image (decode w)).card =
        (univ : Finset (Fin 7)).card ∧
      Q.image (fun p => p.image (decode w)) = shape (twos Q))
  table.all (fun r => check r.1.toFinset r.2) = true := by
  decide +kernel

/- On the five incident labels, the number of vertices of degree two
distinguishes the fork and the path. Each row gives a reason for
exclusion or a permutation to the required shape. -/
set_option maxRecDepth 48000 in
set_option maxHeartbeats 30000000 in
theorem fixed (P : Finset (Finset (Fin 7))) (k : ℕ) (types : k = 1 ∨ k = 3) :
    let U : Finset (Fin 7) := {0,1,2,3,4}
    P ∈ (U.powersetCard 2).powersetCard 4 →
    P.biUnion (fun p => p) = U →
    (∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c →
      {a,b} ∈ P → {a,c} ∈ P → {b,c} ∈ P → False) →
    (U.filter fun a => (P.filter fun p => a ∈ p).card = 2).card = k →
    ∃ σ : Equiv.Perm (Fin 7), P.image (fun p => p.map σ.toEmbedding) =
      if k = 1 then {{0,1},{0,2},{0,3},{1,4}} else {{0,1},{0,2},{1,3},{2,4}} := by
  intro U inside span clear count
  let edges : List (Finset (Fin 7)) :=
    [{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}]
  let ws : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1737498,
    1738842,1737442,1741012,1741859,0,1738954,1742083,1738338,1740963,1742356,1738506,0,1742979,1741075,1742867,162,1742468,0,
    1737428,1741026,1745443,1741082,0,1753178,0,1745667,1753290,1737379,1749090,1749524,1737491,211,1753619,1749258,1753731,0,
    1749636,0,0,0,0,1738961,1742104,0,1745688,1753297,0,217,1738401,1749153,1738513,1749265,0,1738324,
    1744995,1742370,1737827,1749076,1749538,218,1738835,1753171,1742874,1753626,0,1747011,0,1754634,1754179,1751050,0,1750084,
    0,0,0,1738513,0,1743000,1737953,210,1750049,1738961,1747032,0,1754641,0,1751057,0,0,0,
    1745121,1746465,161,1749265,1753752,0,1753297,1754200,1751057,0,1754641,0,0,0,0,1742496,1749664,1750112,
    219,1738380,1737995,1738891,1745163,1749132,1753227,0,1742594,1749762,1746955,1754123,1750028,1743042,0,1751106,1753794,1754690,
    0,0,1738401,1738009,1738905,0,0,203,0,1746696,1750273,0,1747144,0,1751169,0,1754753,1745177,
    1749153,1753241,0,1746689,1750280,0,154,0,0,1754312,1754753,0,1751169,0,0,1742608,1749776,0,
    0,1750280,1746969,1754137,1750049,1747137,0,1751176,1754305,1754760,0,1750273,105,0,0,0,0,1743056,
    0,1751120,0,1751176,0,1753808,1754704,0,1754760,0,0,0 ]
  let table := (edges.sublistsLen 4).zip ws
  let twos (Q : Finset (Finset (Fin 7))) :=
    (U.filter fun a => (Q.filter fun p => a ∈ p).card = 2).card
  let shape (n : ℕ) : Finset (Finset (Fin 7)) :=
    if n = 1 then {{0,1},{0,2},{0,3},{1,4}} else {{0,1},{0,2},{1,3},{2,4}}
  let pt (x : ℕ) : Fin 7 := ⟨x % 7,Nat.mod_lt _ (by decide)⟩
  let decode (w : ℕ) (i : Fin 7) : Fin 7 := pt ((w >>> (3*i.val)) % 8)
  let check (Q : Finset (Finset (Fin 7))) (w : ℕ) : Bool :=
    if w = 0 then decide (Q.biUnion (fun p => p) ≠ U ∨ (twos Q ≠ 1 ∧ twos Q ≠ 3))
    else if w < 343 then
      let a := pt w
      let b := pt (w / 7)
      let c := pt (w / 49)
      decide (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ {a,b} ∈ Q ∧ {a,c} ∈ Q ∧ {b,c} ∈ Q)
    else decide (((univ : Finset (Fin 7)).image (decode w)).card =
        (univ : Finset (Fin 7)).card ∧
      Q.image (fun p => p.image (decode w)) = shape (twos Q))
  have allEdges : edges.toFinset = U.powersetCard 2 := by
    dsimp only [edges,U]
    decide +kernel
  obtain ⟨sub,four⟩ := mem_powersetCard.mp inside
  rw [← allEdges] at sub
  let xs := edges.filter fun e => decide (e ∈ P)
  have selected : xs.toFinset = P := by
    ext e
    simp only [xs,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨List.mem_toFinset.mp (sub h),h⟩⟩
  have nd : edges.Nodup := by dsimp only [edges]; decide +kernel
  have unique : xs.Nodup := nd.filter _
  have len : xs.length = 4 := by
    rw [← List.toFinset_card_of_nodup unique,selected,four]
  have found : xs ∈ edges.sublistsLen 4 := List.mem_sublistsLen.mpr ⟨List.filter_sublist,len⟩
  have cover : table.map Prod.fst = edges.sublistsLen 4 := by
    apply List.map_fst_zip
    rw [List.length_sublistsLen]
    dsimp only [edges,ws]
    decide +kernel
  have valid : table.all (fun r => check r.1.toFinset r.2) = true := good
  rw [← cover] at found
  obtain ⟨⟨ys,w⟩,mem,eq⟩ := List.mem_map.mp found
  change ys = xs at eq
  subst ys
  have ok : check xs.toFinset w = true := List.all_eq_true.mp valid (xs,w) mem
  rw [selected] at ok
  change twos P = k at count
  unfold check at ok
  split at ok
  · obtain ⟨h1,h3⟩ := (of_decide_eq_true ok).resolve_left (not_not.mpr span)
    rw [count] at h1 h3
    exact False.elim (types.elim h1 h3)
  split at ok
  · obtain ⟨ab,ac,bc,x,y,z⟩ := of_decide_eq_true ok
    exact False.elim (clear _ _ _ ab ac bc x y z)
  obtain ⟨inj,hit⟩ := of_decide_eq_true ok
  rw [card_image_iff] at inj
  have f : Function.Injective (decode w) := fun {i j} eq =>
    inj (mem_univ i) (mem_univ j) eq
  let σ := Equiv.ofBijective (decode w)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨f,rfl⟩)
  refine ⟨σ,?_⟩
  simp only [map_eq_image]
  rw [count] at hit
  exact hit

end LocalShape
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
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro first withCenter withoutCenter large F B x tri noSeven _sz apart hall _degree _inj
    single links few P T four nine balance five U _n d _counts degrees
  have edge (a b) (ne : a ≠ b) (h : {a,b} ∈ P) : F.Adj (x a) (x b) := by
    obtain ⟨i,_,eq⟩ := mem_image.mp h
    exact links a b ne ⟨i,eq⟩
  have clear : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c →
      {a,b} ∈ P → {a,c} ∈ P → {b,c} ∈ P → False := by
    intro a b c ab ac bc p q r
    exact tri {x a,x b,x c} (is3Clique_triple_iff.mpr
      ⟨edge a b ab p,edge a c ac q,edge b c bc r⟩)
  have pairs (p) (hp : p ∈ P) : p.card = 2 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hi).2
  obtain ⟨σ,sub,span,clean,deg⟩ := norm_pre P pairs four five clear
  have count : d 2 = 3 := degrees.2.1
  obtain ⟨τ,hit⟩ := LocalShape.fixed _ 3 (Or.inr rfl) sub span clean (deg.trans count)
  let Q : Finset (Finset (Fin 7)) := {{0,1},{0,2},{1,3},{2,4}}
  have base : P.image (fun p => p.map (σ.trans τ).toEmbedding) = Q := by
    rw [image_image] at hit
    change _ = Q at hit
    rw [← hit]
    apply image_congr
    intro p _
    simp only [Function.comp_apply,Finset.map_map]
    rfl
  obtain ⟨V,card,size,col,fewT,witness⟩ :=
    convert_family F B x tri noSeven apart hall single few (σ.trans τ) Q base nine balance
  have outside5 : (V.filter fun t => 5 ∈ t).card = 5 := by
    have zero : (Q.filter (fun p => 5 ∈ p)).card = 0 := by decide +kernel
    simpa only [zero,zero_add] using col 5
  have outside6 : (V.filter fun t => 6 ∈ t).card = 5 := by
    have zero : (Q.filter (fun p => 6 ∈ p)).card = 0 := by decide +kernel
    simpa only [zero,zero_add] using col 6
  obtain ⟨A,D,Y,Z,rfl,sa,sd,sy,sz,c1,cy,cz,lo,_hi⟩ := split_columns V card size outside5 outside6
  by_cases one : A.card = 1
  · exact first A D Y Z sa sd sy sz c1 cy cz card col fewT witness one
  by_cases two : A.card = 2
  · by_cases center : {0,5,6} ∈ A
    · exact withCenter A D Y Z sa sd sy sz c1 cy cz card col fewT witness two center
    · exact withoutCenter A D Y Z sa sd sy sz c1 cy cz card col fewT witness two center
  exact large A D Y Z sa sd sy sz c1 cy cz card col fewT witness (by omega)

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1

import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.SplitIfs

-- Credit: @lfzax
/- Classify the four pairs by their degrees on their five labels.
The three degree sequences are those of a star, a fork and a path.
The singleton edges rule out triangles. For each case the two remaining
labels give the counts of triples meeting the five labels in 1, 2 or
3 places. This leaves only one free count in the triple distribution. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)) (x : Fin 7 → Fin 20),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card) →
    (∀ i, F.degree i + (A i).card = 7) →
    Function.Injective A → (∀ a, A (x a) = {a}) →
    (∀ a b : Fin 7, a ≠ b → (∃ i, A i = {a,b}) → F.Adj (x a) (x b)) →
    (∀ z, (A z).card = 3 → (univ.filter (fun i => (A i).card = 2 ∧ A i ⊆ A z)).card ≤ 1) →
    let P := (univ.filter (fun i => (A i).card = 2)).image A
    let T := (univ.filter (fun i => (A i).card = 3)).image A
    P.card = 4 → T.card = 9 →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun p => a ∈ p)).card = 5) →
    (P.biUnion (fun p => p)).card = 5 → let U := P.biUnion (fun p => p)
    let n := fun j : ℕ => (T.filter (fun t => (t ∩ U).card = j)).card
    let d := fun j : ℕ => (U.filter fun a => (P.filter fun p => a ∈ p).card = j).card
    (n 1 = n 3 + 1 ∧ n 2 = 2 * (5 - n 1) ∧ 1 ≤ n 1 ∧ n 1 ≤ 5) →
    (d 1 = 4 ∧ d 2 = 0 ∧ d 3 = 0 ∧ d 4 = 1) → False

def H2 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)) (x : Fin 7 → Fin 20),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card) →
    (∀ i, F.degree i + (A i).card = 7) →
    Function.Injective A → (∀ a, A (x a) = {a}) →
    (∀ a b : Fin 7, a ≠ b → (∃ i, A i = {a,b}) → F.Adj (x a) (x b)) →
    (∀ z, (A z).card = 3 → (univ.filter (fun i => (A i).card = 2 ∧ A i ⊆ A z)).card ≤ 1) →
    let P := (univ.filter (fun i => (A i).card = 2)).image A
    let T := (univ.filter (fun i => (A i).card = 3)).image A
    P.card = 4 → T.card = 9 →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun p => a ∈ p)).card = 5) →
    (P.biUnion (fun p => p)).card = 5 → let U := P.biUnion (fun p => p)
    let n := fun j : ℕ => (T.filter (fun t => (t ∩ U).card = j)).card
    let d := fun j : ℕ => (U.filter fun a => (P.filter fun p => a ∈ p).card = j).card
    (n 1 = n 3 + 1 ∧ n 2 = 2 * (5 - n 1) ∧ 1 ≤ n 1 ∧ n 1 ≤ 5) →
    (d 1 = 3 ∧ d 2 = 1 ∧ d 3 = 1 ∧ d 4 = 0) → False

def H3 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)) (x : Fin 7 → Fin 20),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card) →
    (∀ i, F.degree i + (A i).card = 7) →
    Function.Injective A → (∀ a, A (x a) = {a}) →
    (∀ a b : Fin 7, a ≠ b → (∃ i, A i = {a,b}) → F.Adj (x a) (x b)) →
    (∀ z, (A z).card = 3 → (univ.filter (fun i => (A i).card = 2 ∧ A i ⊆ A z)).card ≤ 1) →
    let P := (univ.filter (fun i => (A i).card = 2)).image A
    let T := (univ.filter (fun i => (A i).card = 3)).image A
    P.card = 4 → T.card = 9 →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun p => a ∈ p)).card = 5) →
    (P.biUnion (fun p => p)).card = 5 → let U := P.biUnion (fun p => p)
    let n := fun j : ℕ => (T.filter (fun t => (t ∩ U).card = j)).card
    let d := fun j : ℕ => (U.filter fun a => (P.filter fun p => a ∈ p).card = j).card
    (n 1 = n 3 + 1 ∧ n 2 = 2 * (5 - n 1) ∧ 1 ≤ n 1 ∧ n 1 ≤ 5) →
    (d 1 = 2 ∧ d 2 = 3 ∧ d 3 = 0 ∧ d 4 = 0) → False

namespace Counts

/-- Four pairs with a union of size five have eight incidences.
The three degrees in excess of one can be distributed in three ways. -/
theorem pair_shape (P : Finset (Finset (Fin 7)))
    (pairs : ∀ p ∈ P, p.card = 2) (four : P.card = 4)
    (five : (P.biUnion (fun p => p)).card = 5) :
    let U := P.biUnion (fun p => p)
    let n := fun j : ℕ => (U.filter fun a => (P.filter fun p => a ∈ p).card = j).card
    (n 1 = 4 ∧ n 2 = 0 ∧ n 3 = 0 ∧ n 4 = 1) ∨
    (n 1 = 3 ∧ n 2 = 1 ∧ n 3 = 1 ∧ n 4 = 0) ∨
    (n 1 = 2 ∧ n 2 = 3 ∧ n 3 = 0 ∧ n 4 = 0) := by
  intro U n
  let deg := fun a : Fin 7 => (P.filter fun p => a ∈ p).card
  have bounds (a) (ha : a ∈ U) : 1 ≤ deg a ∧ deg a ≤ 4 := by
    obtain ⟨p,hp,ha⟩ := mem_biUnion.mp ha
    exact ⟨card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,ha⟩⟩,(card_filter_le _ _).trans_eq four⟩
  have sum_deg : (∑ a ∈ U, deg a) = 8 := by
    calc
      _ = ∑ a ∈ U, ∑ p ∈ P, if a ∈ p then (1 : ℕ) else 0 := by
        simp only [deg,sum_boole,Nat.cast_id]
      _ = ∑ p ∈ P, ∑ a ∈ U, if a ∈ p then (1 : ℕ) else 0 := sum_comm
      _ = ∑ _p ∈ P, (2 : ℕ) := by
        apply sum_congr rfl
        intro p hp
        have sub : p ⊆ U := fun _ ha => mem_biUnion.mpr ⟨p,hp,ha⟩
        simp only [sum_boole,Nat.cast_id,filter_mem_eq_inter,inter_eq_right.mpr sub,pairs p hp]
      _ = 8 := by rw [sum_const,four]; decide
  have count : (∑ _a ∈ U, (1 : ℕ)) = ∑ a ∈ U,
      ((if deg a = 1 then 1 else 0) + (if deg a = 2 then 1 else 0) +
       (if deg a = 3 then 1 else 0) + (if deg a = 4 then 1 else 0)) := by
    apply sum_congr rfl
    intro a ha
    have := bounds a ha
    split_ifs <;> omega
  have weighted : (∑ a ∈ U, deg a) = ∑ a ∈ U,
      ((if deg a = 1 then 1 else 0) + 2 * (if deg a = 2 then 1 else 0) +
       3 * (if deg a = 3 then 1 else 0) + 4 * (if deg a = 4 then 1 else 0)) := by
    apply sum_congr rfl
    intro a ha
    have := bounds a ha
    split_ifs <;> omega
  change U.card = 5 at five
  simp only [sum_add_distrib,← mul_sum,sum_boole,Nat.cast_id,sum_const,five,
    show (5 : ℕ) • (1 : ℕ) = 5 by decide,sum_deg] at count weighted
  change 5 = n 1 + n 2 + n 3 + n 4 at count
  change 8 = n 1 + 2 * n 2 + 3 * n 3 + 4 * n 4 at weighted
  omega

/-- Each triple meets the five labels. The two outside columns contribute
ten incidences to nine triples, so there is one more triple using both
outside labels than there are triples using neither. -/
theorem column_shape (U : Finset (Fin 7)) (T : Finset (Finset (Fin 7)))
    (hU : U.card = 5) (hT : T.card = 9) (size : ∀ t ∈ T, t.card = 3)
    (cols : ∀ a ∉ U, (T.filter (fun t => a ∈ t)).card = 5) :
    let n := fun j : ℕ => (T.filter (fun t => (t ∩ U).card = j)).card
    n 1 = n 3 + 1 ∧ n 2 = 2 * (5 - n 1) ∧ 1 ≤ n 1 ∧ n 1 ≤ 5 := by
  intro n
  have two : (univ \ U).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ U),card_univ,Fintype.card_fin,hU]
  have parts (t) (ht : t ∈ T) :
      (t \ U).card ≤ 2 ∧ (t \ U).card + (t ∩ U).card = 3 := by
    have sub : t \ U ⊆ univ \ U := fun _ h =>
      mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp h).2⟩
    exact ⟨(card_le_card sub).trans_eq two,(card_sdiff_add_card_inter t U).trans (size t ht)⟩
  have weight : (∑ t ∈ T, (t \ U).card) = 10 := by
    calc
      _ = ∑ t ∈ T, ∑ a ∈ univ \ U, if a ∈ t then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro t _
        have eq : ((univ \ U).filter fun a => a ∈ t) = t \ U := by
          ext a
          simp [and_comm]
        simp only [sum_boole,Nat.cast_id,eq]
      _ = ∑ a ∈ univ \ U, ∑ t ∈ T, if a ∈ t then (1 : ℕ) else 0 := sum_comm
      _ = ∑ _a ∈ univ \ U, (5 : ℕ) := by
        apply sum_congr rfl
        intro a ha
        simp only [sum_boole,Nat.cast_id,cols a (mem_sdiff.mp ha).2]
      _ = 10 := by rw [sum_const,two]; decide
  have total : (∑ _t ∈ T, (1 : ℕ)) = ∑ t ∈ T,
      ((if (t ∩ U).card = 1 then 1 else 0) + (if (t ∩ U).card = 2 then 1 else 0)
        + (if (t ∩ U).card = 3 then 1 else 0)) := by
    apply sum_congr rfl
    intro t ht
    obtain ⟨le,eq⟩ := parts t ht
    split_ifs <;> omega
  have diff : (∑ t ∈ T, ((t \ U).card + if (t ∩ U).card = 3 then 1 else 0)) =
      ∑ t ∈ T, ((1 : ℕ) + if (t ∩ U).card = 1 then 1 else 0) := by
    apply sum_congr rfl
    intro t ht
    obtain ⟨le,eq⟩ := parts t ht
    split_ifs <;> omega
  simp only [sum_add_distrib,sum_boole,Nat.cast_id,sum_const,hT,
    show (9 : ℕ) • (1 : ℕ) = 9 by decide,weight] at total diff
  change 9 = n 1 + n 2 + n 3 at total
  change 10 + n 3 = 9 + n 1 at diff
  omega

end Counts

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro star fork path F A x tri noSeven sz apart hall degree inj hx edges few P T four nine balance five
  let U := P.biUnion (fun p => p)
  have pairs (p) (hp : p ∈ P) : p.card = 2 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hi).2
  have triples (t) (ht : t ∈ T) : t.card = 3 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp hi).2
  have outside (a) (ha : a ∉ U) : (T.filter (fun t => a ∈ t)).card = 5 := by
    have emp : P.filter (fun p => a ∈ p) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨mem,hit⟩ := mem_filter.mp hp
      exact ha (mem_biUnion.mpr ⟨p,mem,hit⟩)
    simpa only [emp,card_empty,zero_add] using balance a
  have shape := Counts.column_shape U T five nine triples outside
  rcases Counts.pair_shape P pairs four five with h|h|h
  · exact star F A x tri noSeven sz apart hall degree inj hx edges few four nine balance five shape h
  · exact fork F A x tri noSeven sz apart hall degree inj hx edges few four nine balance five shape h
  · exact path F A x tri noSeven sz apart hall degree inj hx edges few four nine balance five shape h

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1

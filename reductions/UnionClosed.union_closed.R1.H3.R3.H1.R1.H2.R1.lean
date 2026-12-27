import OMAReductions.R_UnionClosed_union_closed_R1_H3_R3_H1_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_UnionClosed_union_closed_R1_H3_R3_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ (m : ℕ), m ≤ 300 → ∀ (A : Finset (Finset (Fin m))), ∅ ∈ A →
    UnionClosed.IsUnionClosed A → (∀ X ∈ A, X.card ≠ 1 ∧ X.card ≠ 2) →
    (∃ X ∈ A, X.card = 3) →
    2 * ((univ.image (fun i : Fin m ↦ A.filter (fun X ↦ i ∈ X))).erase ∅).card < A.card →
    ∃ i : Fin m, A.card ≤ 2 * (A.filter (fun X => i ∈ X)).card

def H2 : Prop :=
  ∀ (m : ℕ), 300 < m → ∀ (A : Finset (Finset (Fin m))), ∅ ∈ A →
    UnionClosed.IsUnionClosed A → (∀ X ∈ A, X.card ≠ 1 ∧ X.card ≠ 2) →
    (∃ X ∈ A, X.card = 3) →
    2 * ((univ.image (fun i : Fin m ↦ A.filter (fun X ↦ i ∈ X))).erase ∅).card < A.card →
    ∃ i : Fin m, A.card ≤ 2 * (A.filter (fun X => i ∈ X)).card

theorem main : H1 → H2 → OMA.R_UnionClosed_union_closed_R1_H3_R3_H1_R1.H2 := by
  intro h1 h2 m
  by_cases h : m ≤ 300
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_UnionClosed_union_closed_R1_H3_R3_H1_R1_H2_R1

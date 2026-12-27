import OMAReductions.R_mo_490051_R1_H2_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_490051_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (F : Finset (Finset (Fin n))), 12 ≤ n →
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (¬ (∃ B ∈ F, ∃ k ∈ B, ∀ A ∈ F, k ∉ A → Disjoint A B)) →
    (∀ A ∈ F, A.Nonempty → 4 ≤ A.card) →
    (∃ A ∈ F, A.Nonempty ∧ 2 * A.card ≤ n) →
    (∀ A ∈ F, A.Nonempty → 5 ≤ A.card) →
    (∃ W ∈ F, W.card = 5) →
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (F : Finset (Finset (Fin n))), 12 ≤ n →
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (¬ (∃ B ∈ F, ∃ k ∈ B, ∀ A ∈ F, k ∉ A → Disjoint A B)) →
    (∀ A ∈ F, A.Nonempty → 4 ≤ A.card) →
    (∃ A ∈ F, A.Nonempty ∧ 2 * A.card ≤ n) →
    (∀ A ∈ F, A.Nonempty → 5 ≤ A.card) →
    (∃ W ∈ F, W.card = 5) →
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card

theorem main : H1 → H2 → OMA.R_mo_490051_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_490051_R1_H2_R1_H2_R1_H2_R1

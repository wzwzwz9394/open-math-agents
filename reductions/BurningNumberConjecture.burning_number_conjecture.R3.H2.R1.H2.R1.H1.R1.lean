import OMAReductions.R_BurningNumberConjecture_burning_number_conjecture_R3_H2_R1_H2_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_BurningNumberConjecture_burning_number_conjecture_R3_H2_R1_H2_R1_H1_R1

open SimpleGraph BurningNumberConjecture
open BurningNumberConjecture SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (k : ℕ), k ≤ 300 → ∀ (V : Type) [Fintype V] (T : SimpleGraph V), T.IsTree → 4 ≤ k →
    (∃ u v, u ≠ v ∧ 3 ≤ (T.neighborSet u).ncard ∧ 3 ≤ (T.neighborSet v).ncard ∧
      ∀ w, w ≠ u → w ≠ v → (T.neighborSet w).ncard ≤ 2) →
    k ≤ {v | (T.neighborSet v).Subsingleton}.ncard →
    {v | (T.neighborSet v).Subsingleton}.ncard + (k - 1)^2 + 1 < Fintype.card V →
    Fintype.card V ≤ k^2 →
    (∀ u x y : V, (∀ v, T.Adj x v ↔ v = u) → (∀ v, T.Adj y v ↔ v = u) → x = y) →
    (∀ p m s : ℕ, p + m + s = k → 2 ≤ m → m < k →
      ∀ (a : Fin p → V) (C : Set V), (T.induce C).Connected → C.ncard ≤ m ^ 2 →
        s < {v | (∀ i, k ≤ T.dist (a i) v + i.val) ∧ ∀ u ∈ C, s < T.dist u v}.ncard) →
    ∃ f : Fin k → V, IsBurningSequence T f

def H2 : Prop :=
  ∀ (k : ℕ), 300 < k → ∀ (V : Type) [Fintype V] (T : SimpleGraph V), T.IsTree → 4 ≤ k →
    (∃ u v, u ≠ v ∧ 3 ≤ (T.neighborSet u).ncard ∧ 3 ≤ (T.neighborSet v).ncard ∧
      ∀ w, w ≠ u → w ≠ v → (T.neighborSet w).ncard ≤ 2) →
    k ≤ {v | (T.neighborSet v).Subsingleton}.ncard →
    {v | (T.neighborSet v).Subsingleton}.ncard + (k - 1)^2 + 1 < Fintype.card V →
    Fintype.card V ≤ k^2 →
    (∀ u x y : V, (∀ v, T.Adj x v ↔ v = u) → (∀ v, T.Adj y v ↔ v = u) → x = y) →
    (∀ p m s : ℕ, p + m + s = k → 2 ≤ m → m < k →
      ∀ (a : Fin p → V) (C : Set V), (T.induce C).Connected → C.ncard ≤ m ^ 2 →
        s < {v | (∀ i, k ≤ T.dist (a i) v + i.val) ∧ ∀ u ∈ C, s < T.dist u v}.ncard) →
    ∃ f : Fin k → V, IsBurningSequence T f

theorem main : H1 → H2 → OMA.R_BurningNumberConjecture_burning_number_conjecture_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 k
  by_cases h : k ≤ 300
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_BurningNumberConjecture_burning_number_conjecture_R3_H2_R1_H2_R1_H1_R1

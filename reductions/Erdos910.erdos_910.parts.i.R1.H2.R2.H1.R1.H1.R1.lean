import OMAReductions.R_Erdos910_erdos_910_parts_i_R1_H2_R2_H1_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R2_H1_R1_H1_R1

open Set Cardinal
open scoped Cardinal
open OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R2

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    Cardinal.mk {Y : Set (EuclideanSpace ℝ (Fin n)) // Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} ≤ 𝔠 →
    (∀ K ⊆ X, IsCompact K → K.Countable) →
    ∀ p ∈ X, IsTotallyDisconnected (X \ {p}) →
    (∃ F : ℕ → Set (EuclideanSpace ℝ (Fin n)), (⋃ i, F i) = X ∧
      (∀ i, F i ⊆ X ∧ IsConnected (F i) ∧ (F i).Nontrivial ∧ p ∈ F i ∧
        closure (F i) ∩ X ⊆ F i ∧ closure (X \ F i) ∩ F i ⊆ {p}) ∧
      Pairwise (fun i j => F i ∩ F j = {p}) ∧
      ∀ I : Set ℕ, I.Nonempty → Nonempty (↥(⋃ i ∈ I, F i) ≃ₜ X)) →
    (∀ Y ⊆ X, IsConnected Y → Y.Nontrivial →
      ∀ K ⊆ Y, IsCompact K → ∀ D ⊆ K, p ∉ D →
        IsConnected (Y \ D) ∧ Nonempty (↥(Y \ D) ≃ₜ Y)) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    Cardinal.mk {Y : Set (EuclideanSpace ℝ (Fin n)) // Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} ≤ 𝔠 →
    (∀ K ⊆ X, IsCompact K → K.Countable) →
    ∀ p ∈ X, IsTotallyDisconnected (X \ {p}) →
    (∃ F : ℕ → Set (EuclideanSpace ℝ (Fin n)), (⋃ i, F i) = X ∧
      (∀ i, F i ⊆ X ∧ IsConnected (F i) ∧ (F i).Nontrivial ∧ p ∈ F i ∧
        closure (F i) ∩ X ⊆ F i ∧ closure (X \ F i) ∩ F i ⊆ {p}) ∧
      Pairwise (fun i j => F i ∩ F j = {p}) ∧
      ∀ I : Set ℕ, I.Nonempty → Nonempty (↥(⋃ i ∈ I, F i) ≃ₜ X)) →
    (∀ Y ⊆ X, IsConnected Y → Y.Nontrivial →
      ∀ K ⊆ Y, IsCompact K → ∀ D ⊆ K, p ∉ D →
        IsConnected (Y \ D) ∧ Nonempty (↥(Y \ D) ≃ₜ Y)) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

theorem main : H1 → H2 → OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R2_H1_R1_H1_R1

import OMAReductions.R_Erdos774_erdos_774_R1_H2_R1

/-!
Split H2 at δ = 0.
-/

namespace OMA.R_Erdos774_erdos_774_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ δ : ℝ, δ ≤ 0 → 0 < δ → ∃ r k : ℕ, 3 ≤ r ∧ 0 < k ∧ ∀ F : Finset ℕ,
    (∀ T ⊆ F, T.card ≤ r → Set.IsDissociated (↑T : Set ℕ)) →
    (∀ w : ℕ → ℝ, (∀ n ∈ F, 0 ≤ w n) →
      ∃ S ⊆ F, Set.IsDissociated (↑S : Set ℕ) ∧
        (∑ n ∈ S, w n) ≥ δ * (∑ n ∈ F, w n)) →
    ∃ D : Fin k → Set ℕ, (∀ i, Set.IsDissociated (D i)) ∧
      (↑F : Set ℕ) ⊆ ⋃ i, D i

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → 0 < δ → ∃ r k : ℕ, 3 ≤ r ∧ 0 < k ∧ ∀ F : Finset ℕ,
    (∀ T ⊆ F, T.card ≤ r → Set.IsDissociated (↑T : Set ℕ)) →
    (∀ w : ℕ → ℝ, (∀ n ∈ F, 0 ≤ w n) →
      ∃ S ⊆ F, Set.IsDissociated (↑S : Set ℕ) ∧
        (∑ n ∈ S, w n) ≥ δ * (∑ n ∈ F, w n)) →
    ∃ D : Fin k → Set ℕ, (∀ i, Set.IsDissociated (D i)) ∧
      (↑F : Set ℕ) ⊆ ⋃ i, D i

theorem main : H1 → H2 → OMA.R_Erdos774_erdos_774_R1_H2_R1.H2 := by
  intro h1 h2 δ
  rcases le_or_gt δ 0 with hle | hgt
  · exact h1 δ hle
  · exact h2 δ hgt

end OMA.R_Erdos774_erdos_774_R1_H2_R1_H2_R1

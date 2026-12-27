import OMAReductions.R_CarmichaelTotient_carchimaelTotient_bound_R1

/-!
Split H2 on 0 ∈ S.
-/

namespace OMA.R_CarmichaelTotient_carchimaelTotient_bound_R1_H2_R1

open Nat

def H1 : Prop :=
  ∀ S : Set ℕ, 0 ∈ S → (∀ T : Finset ℕ, (∀ q ∈ T, q ∈ S) →
      (6 * ∏ q ∈ T, q + 1).Prime → 6 * ∏ q ∈ T, q + 1 ∈ S) →
    (∀ T : Finset ℕ, (∀ q ∈ T, q ∈ S) →
      (18 * ∏ q ∈ T, q + 1).Prime → 18 * ∏ q ∈ T, q + 1 ∈ S) →
    ∃ F : Finset ℕ, (∀ p ∈ F, p ∈ S) ∧ 10 ^ (10 ^ 10) ≤ 108 * ∏ p ∈ F, p ^ 2

def H2 : Prop :=
  ∀ S : Set ℕ, 0 ∉ S → (∀ T : Finset ℕ, (∀ q ∈ T, q ∈ S) →
      (6 * ∏ q ∈ T, q + 1).Prime → 6 * ∏ q ∈ T, q + 1 ∈ S) →
    (∀ T : Finset ℕ, (∀ q ∈ T, q ∈ S) →
      (18 * ∏ q ∈ T, q + 1).Prime → 18 * ∏ q ∈ T, q + 1 ∈ S) →
    ∃ F : Finset ℕ, (∀ p ∈ F, p ∈ S) ∧ 10 ^ (10 ^ 10) ≤ 108 * ∏ p ∈ F, p ^ 2

theorem main : H1 → H2 → OMA.R_CarmichaelTotient_carchimaelTotient_bound_R1.H2 := by
  intro h1 h2 S
  by_cases h : 0 ∈ S
  · exact h1 S h
  · exact h2 S h

end OMA.R_CarmichaelTotient_carchimaelTotient_bound_R1_H2_R1

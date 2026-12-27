import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1_H2_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1_H2_R2_H2_R1

open Finset

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (A : Finset ℕ), 12 ≤ n → Erdos542.IsLcmFree n A →
    (∀ a ∈ A, n < a*a) → (∃ a ∈ A, 4*a ≤ n) →
    1024 ≤ n → (∃ a ∈ A, 10*a ≤ n) →
    (∑ a ∈ A, ((n % a : ℕ) : ℚ)/a) ≤ ((Erdos542.uncovered n A).card : ℚ)

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (A : Finset ℕ), 12 ≤ n → Erdos542.IsLcmFree n A →
    (∀ a ∈ A, n < a*a) → (∃ a ∈ A, 4*a ≤ n) →
    1024 ≤ n → (∃ a ∈ A, 10*a ≤ n) →
    (∑ a ∈ A, ((n % a : ℕ) : ℚ)/a) ≤ ((Erdos542.uncovered n A).card : ℚ)

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1_H2_R2.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1_H2_R2_H2_R1

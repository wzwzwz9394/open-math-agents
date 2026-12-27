import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1

/-!
Split H2 at q = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ q j k : ℕ, q ≤ 300 → q.Prime → q ≠ 2 → 1 ≤ j → q ^ j < 2 ^ k → 2 ^ k < 2 * q ^ j →
    2 ^ k * q ≠ q ^ j * (q + 1) →
    ∀ (M a : ℕ) (T : Finset ℕ), max 5 k ≤ a →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p →
      (T.filter (fun p => ordCompl[2] (1 + p) = 1)).card ≤ M →
      (T.filter (fun p => q ∣ 1 + p)).card ≤ j →
      (∀ r ∈ T, ∀ p₁ ∈ T, ∀ p₂ ∈ T, r ∣ 1 + p₁ → r ∣ 1 + p₂ → p₁ = p₂) →
      ∃ rank : ℕ → ℕ, (∀ p ∈ T, rank p ≤ j * (2 ^ k - q ^ j)) ∧
        ∀ p ∈ T, ∀ r ∈ T, r ∣ p + 1 → rank r < rank p

def H2 : Prop :=
  ∀ q j k : ℕ, 300 < q → q.Prime → q ≠ 2 → 1 ≤ j → q ^ j < 2 ^ k → 2 ^ k < 2 * q ^ j →
    2 ^ k * q ≠ q ^ j * (q + 1) →
    ∀ (M a : ℕ) (T : Finset ℕ), max 5 k ≤ a →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p →
      (T.filter (fun p => ordCompl[2] (1 + p) = 1)).card ≤ M →
      (T.filter (fun p => q ∣ 1 + p)).card ≤ j →
      (∀ r ∈ T, ∀ p₁ ∈ T, ∀ p₂ ∈ T, r ∣ 1 + p₁ → r ∣ 1 + p₂ → p₁ = p₂) →
      ∃ rank : ℕ → ℕ, (∀ p ∈ T, rank p ≤ j * (2 ^ k - q ^ j)) ∧
        ∀ p ∈ T, ∀ r ∈ T, r ∣ p + 1 → rank r < rank p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 q j k
  by_cases h : q ≤ 300
  · exact h1 q j k h
  · exact h2 q j k (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1

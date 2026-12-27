import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H2_R1

/-!
Split H1 at q = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ q j k : ℕ, q ≤ 300 → q.Prime → q ≠ 2 → 1 ≤ j → q ^ j < 2 ^ k → 2 ^ k < 2 * q ^ j →
    2 ^ k * q ≠ q ^ j * (q + 1) →
    ∃ J : ℕ, ∀ (a : ℕ) (T : Finset ℕ), max 5 k ≤ a →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p →
      ∑ p ∈ T, (p + 1).factorization 2 = a + 1 - k →
      (∀ p ∈ T, ordCompl[2] (p + 1) = 1 → 3 ≤ (p + 1).factorization 2 → ∃ r ∈ T, p ∣ 1 + r) →
      ∀ p ∈ T, ordCompl[2] (p + 1) = 1 → (p + 1).factorization 2 ≤ J

def H2 : Prop :=
  ∀ q j k : ℕ, 300 < q → q.Prime → q ≠ 2 → 1 ≤ j → q ^ j < 2 ^ k → 2 ^ k < 2 * q ^ j →
    2 ^ k * q ≠ q ^ j * (q + 1) →
    ∃ J : ℕ, ∀ (a : ℕ) (T : Finset ℕ), max 5 k ≤ a →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p →
      ∑ p ∈ T, (p + 1).factorization 2 = a + 1 - k →
      (∀ p ∈ T, ordCompl[2] (p + 1) = 1 → 3 ≤ (p + 1).factorization 2 → ∃ r ∈ T, p ∣ 1 + r) →
      ∀ p ∈ T, ordCompl[2] (p + 1) = 1 → (p + 1).factorization 2 ≤ J

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 q j k
  by_cases h : q ≤ 300
  · exact h1 q j k h
  · exact h2 q j k (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1

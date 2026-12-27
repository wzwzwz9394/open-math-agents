import OMAReductions.R_OeisA67720_prime_add_one_of_a_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_OeisA67720_prime_add_one_of_a_R2_H2_R1

def H1 : Prop :=
  ∀ k p a : ℕ, k ≤ 300 → 3 ≤ k → p.Prime → Odd p → 2 ≤ a → k + 1 = p ^ a →
    (k ^ 2 + 1).totient = k * (k + 1).totient →
    Squarefree (k ^ 2 + 1) →
    3 ≤ (k ^ 2 + 1).primeFactors.card →
    (k ^ 2 + 1).primeFactors.card < 2 * a →
    (∀ q ∈ (k ^ 2 + 1).primeFactors, p < q ∧ q % 4 = 1) →
    (∃ q ∈ (k ^ 2 + 1).primeFactors, p ∣ q - 1) →
    64 ∣ k * (k + 1).totient → False

def H2 : Prop :=
  ∀ k p a : ℕ, 300 < k → 3 ≤ k → p.Prime → Odd p → 2 ≤ a → k + 1 = p ^ a →
    (k ^ 2 + 1).totient = k * (k + 1).totient →
    Squarefree (k ^ 2 + 1) →
    3 ≤ (k ^ 2 + 1).primeFactors.card →
    (k ^ 2 + 1).primeFactors.card < 2 * a →
    (∀ q ∈ (k ^ 2 + 1).primeFactors, p < q ∧ q % 4 = 1) →
    (∃ q ∈ (k ^ 2 + 1).primeFactors, p ∣ q - 1) →
    64 ∣ k * (k + 1).totient → False

theorem main : H1 → H2 → OMA.R_OeisA67720_prime_add_one_of_a_R2.H2 := by
  intro h1 h2 k p a
  by_cases h : k ≤ 300
  · exact h1 k p a h
  · exact h2 k p a (Nat.lt_of_not_ge h)

end OMA.R_OeisA67720_prime_add_one_of_a_R2_H2_R1

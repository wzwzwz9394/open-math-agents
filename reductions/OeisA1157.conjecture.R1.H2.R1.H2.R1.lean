import OMAReductions.R_OeisA1157_conjecture_R1_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_OeisA1157_conjecture_R1_H2_R1_H2_R1

open ArithmeticFunction Finset
open OMA.R_OeisA1157_conjecture_R1

def H1 : Prop :=
  ∀ k n m : ℕ, k ≤ 300 → 2 ≤ k → Odd n → Odd m → 3 ∣ n → 3 ∣ m →
    n.factorization 3 ≠ m.factorization 3 →
    ¬ n ∣ m → ¬ m ∣ n → n.primeFactors ≠ m.primeFactors →
    2 ≤ n.primeFactors.card → 2 ≤ m.primeFactors.card →
    (∀ p ∈ n.primeFactors, p ∈ m.primeFactors → n.factorization p ≠ m.factorization p) →
    (∀ p : ℕ, p.Prime → n.factorization p < m.factorization p →
      p ^ (k * (m.factorization p - n.factorization p)) ∣ sigma k (m / p ^ m.factorization p)) →
    (∀ p : ℕ, p.Prime → m.factorization p < n.factorization p →
      p ^ (k * (n.factorization p - m.factorization p)) ∣ sigma k (n / p ^ n.factorization p)) →
    sigma k n * m ^ k ≠ sigma k m * n ^ k

def H2 : Prop :=
  ∀ k n m : ℕ, 300 < k → 2 ≤ k → Odd n → Odd m → 3 ∣ n → 3 ∣ m →
    n.factorization 3 ≠ m.factorization 3 →
    ¬ n ∣ m → ¬ m ∣ n → n.primeFactors ≠ m.primeFactors →
    2 ≤ n.primeFactors.card → 2 ≤ m.primeFactors.card →
    (∀ p ∈ n.primeFactors, p ∈ m.primeFactors → n.factorization p ≠ m.factorization p) →
    (∀ p : ℕ, p.Prime → n.factorization p < m.factorization p →
      p ^ (k * (m.factorization p - n.factorization p)) ∣ sigma k (m / p ^ m.factorization p)) →
    (∀ p : ℕ, p.Prime → m.factorization p < n.factorization p →
      p ^ (k * (n.factorization p - m.factorization p)) ∣ sigma k (n / p ^ n.factorization p)) →
    sigma k n * m ^ k ≠ sigma k m * n ^ k

theorem main : H1 → H2 → OMA.R_OeisA1157_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 k n m
  by_cases h : k ≤ 300
  · exact h1 k n m h
  · exact h2 k n m (Nat.lt_of_not_ge h)

end OMA.R_OeisA1157_conjecture_R1_H2_R1_H2_R1

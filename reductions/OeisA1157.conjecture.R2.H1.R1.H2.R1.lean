import OMAReductions.R_OeisA1157_conjecture_R2_H1_R1

/-!
Split H2 at r = 300.
-/

namespace OMA.R_OeisA1157_conjecture_R2_H1_R1_H2_R1

open ArithmeticFunction Finset
open OMA.R_OeisA1157_conjecture_R2

def H1 : Prop :=
  ∀ r n m : ℕ, r ≤ 300 → r.Prime → 0 < n → 0 < m → n ≠ m →
    n.primeFactors = m.primeFactors →
    3 ≤ n.primeFactors.card →
    2 ∣ n → 2 ∣ m →
    n.factorization 2 ≠ m.factorization 2 →
    (∀ p ∈ n.primeFactors, n.factorization p ≠ m.factorization p) →
    (∃ p ∈ n.primeFactors, n.factorization p < m.factorization p) →
    (∃ q ∈ n.primeFactors, m.factorization q < n.factorization q) →
    (∀ p ∈ n.primeFactors,
      (n.factorization p < m.factorization p →
        p ^ (r * (m.factorization p - n.factorization p)) ∣
          sigma r (m / p ^ m.factorization p)) ∧
      (m.factorization p < n.factorization p →
        p ^ (r * (n.factorization p - m.factorization p)) ∣
          sigma r (n / p ^ n.factorization p))) →
    sigma r n * m ^ r ≠ sigma r m * n ^ r

def H2 : Prop :=
  ∀ r n m : ℕ, 300 < r → r.Prime → 0 < n → 0 < m → n ≠ m →
    n.primeFactors = m.primeFactors →
    3 ≤ n.primeFactors.card →
    2 ∣ n → 2 ∣ m →
    n.factorization 2 ≠ m.factorization 2 →
    (∀ p ∈ n.primeFactors, n.factorization p ≠ m.factorization p) →
    (∃ p ∈ n.primeFactors, n.factorization p < m.factorization p) →
    (∃ q ∈ n.primeFactors, m.factorization q < n.factorization q) →
    (∀ p ∈ n.primeFactors,
      (n.factorization p < m.factorization p →
        p ^ (r * (m.factorization p - n.factorization p)) ∣
          sigma r (m / p ^ m.factorization p)) ∧
      (m.factorization p < n.factorization p →
        p ^ (r * (n.factorization p - m.factorization p)) ∣
          sigma r (n / p ^ n.factorization p))) →
    sigma r n * m ^ r ≠ sigma r m * n ^ r

theorem main : H1 → H2 → OMA.R_OeisA1157_conjecture_R2_H1_R1.H2 := by
  intro h1 h2 r n m
  by_cases h : r ≤ 300
  · exact h1 r n m h
  · exact h2 r n m (Nat.lt_of_not_ge h)

end OMA.R_OeisA1157_conjecture_R2_H1_R1_H2_R1

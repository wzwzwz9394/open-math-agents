import OMAReductions.R_oeis_a338790_R1_H1_R1_H1_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a338790_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a338790
open OMA.R_oeis_a338790_R1
open ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → n % 4 = 2 → (∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ n) →
    rad n ^ 2 = sigma 1 n →
    (2 ∣ n ∧ (∃ p ∈ n.primeFactors, n.factorization p = 1) ∧
      (∃ q ∈ n.primeFactors, 2 ≤ n.factorization q)) →
    (∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ p % 4 = 1 ∧ r % 4 = 1 ∧
      n.factorization p = 1 ∧ n.factorization r % 4 = 1 ∧
      (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ p → q ≠ r → Even (n.factorization q))) →
    n = 1782

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 4 = 2 → (∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ n) →
    rad n ^ 2 = sigma 1 n →
    (2 ∣ n ∧ (∃ p ∈ n.primeFactors, n.factorization p = 1) ∧
      (∃ q ∈ n.primeFactors, 2 ≤ n.factorization q)) →
    (∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ p % 4 = 1 ∧ r % 4 = 1 ∧
      n.factorization p = 1 ∧ n.factorization r % 4 = 1 ∧
      (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ p → q ≠ r → Even (n.factorization q))) →
    n = 1782

theorem main : H1 → H2 → OMA.R_oeis_a338790_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 300
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a338790_R1_H1_R1_H1_R1_H2_R1

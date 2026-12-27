import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R2_H2_R1

open scoped ArithmeticFunction.sigma
open Nat ArithmeticFunction OeisA56777

def H1 : Prop :=
  ∀ n p q a : ℕ, n ≤ 300 → Odd n → A n →
    3 ≤ n.primeFactors.card →
    4 ≤ n.primeFactorsList.length →
    (5 ≤ n.primeFactorsList.length ∨ 5 ≤ (n + 12).primeFactorsList.length) →
    8 ∣ n.totient →
    (n + 12).totient % 8 = 4 →
    1 ≤ (n.primeFactors.filter fun r => Odd (n.factorization r)).card →
    ¬ 3 ∣ n →
    p.Prime → q.Prime → 7 ≤ p → p < q → p % 4 = 3 → q % 4 = 3 → 3 ≤ a →
    n + 12 = p ^ a * q →
    False

def H2 : Prop :=
  ∀ n p q a : ℕ, 300 < n → Odd n → A n →
    3 ≤ n.primeFactors.card →
    4 ≤ n.primeFactorsList.length →
    (5 ≤ n.primeFactorsList.length ∨ 5 ≤ (n + 12).primeFactorsList.length) →
    8 ∣ n.totient →
    (n + 12).totient % 8 = 4 →
    1 ≤ (n.primeFactors.filter fun r => Odd (n.factorization r)).card →
    ¬ 3 ∣ n →
    p.Prime → q.Prime → 7 ≤ p → p < q → p % 4 = 3 → q % 4 = 3 → 3 ≤ a →
    n + 12 = p ^ a * q →
    False

theorem main : H1 → H2 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R2.H2 := by
  intro h1 h2 n p q a
  by_cases h : n ≤ 300
  · exact h1 n p q a h
  · exact h2 n p q a (Nat.lt_of_not_ge h)

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R2_H2_R1

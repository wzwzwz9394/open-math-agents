import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H2_R1

/-!
Split H4 at n = 300.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H2_R1_H4_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ n p q r s t : ℕ, n ≤ 300 → n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.sort = [3, 7, p, q, r, s, t] →
    3 ≤ n.factorization 3 → n.factorization 3 ≤ 29 → n.factorization 7 ≤ 16 →
    ((p = 11 ∧ q ≤ if n.factorization 7 = 1 then 61 else 101) ∨
      (p = 13 ∧ q ≤ if n.factorization 7 = 1 then 47 else 67) ∨
      (p = 17 ∧ q ≤ if n.factorization 7 = 1 then 37 else 47) ∨
      (p = 19 ∧ q ≤ if n.factorization 7 = 1 then 31 else 43) ∨
      (p = 23 ∧ q ≤ if n.factorization 7 = 1 then 29 else 37) ∨
      (p = 29 ∧ q = 31 ∧ 2 ≤ n.factorization 7)) →
    (p = 11 → q = 13 → n.factorization 3 = 3 ∧ n.factorization 7 = 1 ∧
      n.factorization 11 = 1 ∧ n.factorization 13 = 1 ∧ 182 < r) →
    n.Pseudoperfect

def H2 : Prop :=
  ∀ n p q r s t : ℕ, 300 < n → n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.sort = [3, 7, p, q, r, s, t] →
    3 ≤ n.factorization 3 → n.factorization 3 ≤ 29 → n.factorization 7 ≤ 16 →
    ((p = 11 ∧ q ≤ if n.factorization 7 = 1 then 61 else 101) ∨
      (p = 13 ∧ q ≤ if n.factorization 7 = 1 then 47 else 67) ∨
      (p = 17 ∧ q ≤ if n.factorization 7 = 1 then 37 else 47) ∨
      (p = 19 ∧ q ≤ if n.factorization 7 = 1 then 31 else 43) ∨
      (p = 23 ∧ q ≤ if n.factorization 7 = 1 then 29 else 37) ∨
      (p = 29 ∧ q = 31 ∧ 2 ≤ n.factorization 7)) →
    (p = 11 → q = 13 → n.factorization 3 = 3 ∧ n.factorization 7 = 1 ∧
      n.factorization 11 = 1 ∧ n.factorization 13 = 1 ∧ 182 < r) →
    n.Pseudoperfect

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 n p q r s t
  by_cases h : n ≤ 300
  · exact h1 n p q r s t h
  · exact h2 n p q r s t (Nat.lt_of_not_ge h)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H2_R1_H4_R1

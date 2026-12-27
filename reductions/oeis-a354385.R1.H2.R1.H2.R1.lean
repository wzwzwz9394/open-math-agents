import OMAReductions.R_oeis_a354385_R1_H2_R1

/-!
Split H2 at i = 300.
-/

namespace OMA.R_oeis_a354385_R1_H2_R1_H2_R1

open OMA.S_oeis_a354385 OMA.R_oeis_a354385_R1

def H1 : Prop :=
  ∀ i A e : ℕ, i ≤ 300 → 0 < e → ∃ B : ℕ, ∀ n k : ℕ,
    Odd n → 4 ≤ n.primeFactors.card → B ≤ midCount n →
    k = Nat.log 2 (midCount n) + 1 → n ≤ (8*k)^(A*k) →
    k ≤ A*(n.primeFactors.filter (fun p =>
      8*k ≤ p^3 ∧ p^e ≤ (8*k)^A ∧ n.factorization p = e)).card →
    (∀ p ∈ n.primeFactors, ∃ d ∈ n.divisors, ¬ p ∣ d ∧ n ≤ 2*d^2 ∧ d^2 < 2*n) →
    n < 15^(midCount n-1) →
    (∀ p f s : ℕ, p.Prime → 0 < f → n = p^f*s → p^f ≤ 2*s ∧ midCount n ≤ s.divisors.card) →
    (∀ j < i, Nat.nth Nat.Prime (j+1) ∣ n) → ¬ Nat.nth Nat.Prime (i+1) ∣ n →
    ∃ y < n, Odd y ∧ midCount y = midCount n

def H2 : Prop :=
  ∀ i A e : ℕ, 300 < i → 0 < e → ∃ B : ℕ, ∀ n k : ℕ,
    Odd n → 4 ≤ n.primeFactors.card → B ≤ midCount n →
    k = Nat.log 2 (midCount n) + 1 → n ≤ (8*k)^(A*k) →
    k ≤ A*(n.primeFactors.filter (fun p =>
      8*k ≤ p^3 ∧ p^e ≤ (8*k)^A ∧ n.factorization p = e)).card →
    (∀ p ∈ n.primeFactors, ∃ d ∈ n.divisors, ¬ p ∣ d ∧ n ≤ 2*d^2 ∧ d^2 < 2*n) →
    n < 15^(midCount n-1) →
    (∀ p f s : ℕ, p.Prime → 0 < f → n = p^f*s → p^f ≤ 2*s ∧ midCount n ≤ s.divisors.card) →
    (∀ j < i, Nat.nth Nat.Prime (j+1) ∣ n) → ¬ Nat.nth Nat.Prime (i+1) ∣ n →
    ∃ y < n, Odd y ∧ midCount y = midCount n

theorem main : H1 → H2 → OMA.R_oeis_a354385_R1_H2_R1.H2 := by
  intro h1 h2 i A e
  by_cases h : i ≤ 300
  · exact h1 i A e h
  · exact h2 i A e (Nat.lt_of_not_ge h)

end OMA.R_oeis_a354385_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a228947_R1_H3_R3

/-!
Split H2 at m = 300.
-/

namespace OMA.R_oeis_a228947_R1_H3_R3_H2_R1

open ArithmeticFunction Finset

def H1 : Prop :=
  ∀ m : ℕ, Odd m → m ≤ 300 → 4 ≤ m.primeFactors.card →
    ∀ l ∈ m.primeFactors, Odd l →
    (∀ q ∈ m.primeFactors, ∃ a : ℕ, 0 < a ∧ 2*m.factorization q+1 = l^a) →
    (∀ q ∈ m.primeFactors.erase l, l ∣ q-1) →
    l < m.primeFactors.card →
    l^2 ≤ 2*m.factorization l+1 →
    (∑ q ∈ m.primeFactors.erase l, (2*m.factorization q+1).factorization l) =
      2*m.factorization l →
    sigma 1 (m^2) ≠ m^2 + Nat.totient (m^2)

def H2 : Prop :=
  ∀ m : ℕ, Odd m → 300 < m → 4 ≤ m.primeFactors.card →
    ∀ l ∈ m.primeFactors, Odd l →
    (∀ q ∈ m.primeFactors, ∃ a : ℕ, 0 < a ∧ 2*m.factorization q+1 = l^a) →
    (∀ q ∈ m.primeFactors.erase l, l ∣ q-1) →
    l < m.primeFactors.card →
    l^2 ≤ 2*m.factorization l+1 →
    (∑ q ∈ m.primeFactors.erase l, (2*m.factorization q+1).factorization l) =
      2*m.factorization l →
    sigma 1 (m^2) ≠ m^2 + Nat.totient (m^2)

theorem main : H1 → H2 → OMA.R_oeis_a228947_R1_H3_R3.H2 := by
  intro h1 h2 m hg
  by_cases h : m ≤ 300
  · exact h1 m hg h
  · exact h2 m hg (Nat.lt_of_not_ge h)

end OMA.R_oeis_a228947_R1_H3_R3_H2_R1

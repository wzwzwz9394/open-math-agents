import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H3_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H3_R1_H2_R1

open scoped ArithmeticFunction.sigma
open Nat ArithmeticFunction

def H1 : Prop :=
  ∀ p q m : ℕ, p ≤ 300 → p.Prime → q.Prime → Odd p → Odd q → p ≠ q →
    m.primeFactorsList.length = 5 → Odd m → ¬ Squarefree m →
    (p^2*q + 12 = m ∨ m + 12 = p^2*q) →
    (p^2*q).totient + m = m.totient + p^2*q → σ 1 (p^2*q) + m = σ 1 m + p^2*q →
    (p^2*q).Coprime m → (∀ r : ℕ, r.Prime → m ≠ r^5) →
    (∀ d : ℕ, d ∣ m → d ∣ m.totient →
      d ∣ p+q-1 ∧ d ∣ (p^2*(p-1)+12) * (p^2*(p-1)-12)) →
    (∃ r s t : ℕ, r.Prime ∧ s.Prime ∧ t.Prime ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t ∧
      m = r^2*s^2*t) → False

def H2 : Prop :=
  ∀ p q m : ℕ, 300 < p → p.Prime → q.Prime → Odd p → Odd q → p ≠ q →
    m.primeFactorsList.length = 5 → Odd m → ¬ Squarefree m →
    (p^2*q + 12 = m ∨ m + 12 = p^2*q) →
    (p^2*q).totient + m = m.totient + p^2*q → σ 1 (p^2*q) + m = σ 1 m + p^2*q →
    (p^2*q).Coprime m → (∀ r : ℕ, r.Prime → m ≠ r^5) →
    (∀ d : ℕ, d ∣ m → d ∣ m.totient →
      d ∣ p+q-1 ∧ d ∣ (p^2*(p-1)+12) * (p^2*(p-1)-12)) →
    (∃ r s t : ℕ, r.Prime ∧ s.Prime ∧ t.Prime ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t ∧
      m = r^2*s^2*t) → False

theorem main : H1 → H2 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H3_R1.H2 := by
  intro h1 h2 p q m
  by_cases h : p ≤ 300
  · exact h1 p q m h
  · exact h2 p q m (Nat.lt_of_not_ge h)

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H3_R1_H2_R1

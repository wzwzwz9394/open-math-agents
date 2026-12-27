import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R2

/-!
Split H2 at u = 300.
-/

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R2_H2_R1

open Finset ArithmeticFunction OeisA56777
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ u r s j d : ℕ, u ≤ 300 → Odd u → ¬3 ∣ u →
    r.Prime → s.Prime → r ≠ s → 7 ≤ r → 11 ≤ s → r%4 = 3 → s%8 = 3 → 1 ≤ j → d%4 = 1 →
    u+12 = r^(2*j)*s^d → (u+12).totient = u.totient+12 → σ 1 (u+12) = σ 1 u+12 →
    3 ≤ (u.primeFactors.filter fun p => Odd (u.factorization p)).card →
    (∀ B J : ℕ, B^3 ≤ u → J ≤ r^(2*j+1) → J ≤ s^(d+1) →
      J*(B*u) ≤ 2*(u+12)^2+J*(u+12)) → False

def H2 : Prop :=
  ∀ u r s j d : ℕ, 300 < u → Odd u → ¬3 ∣ u →
    r.Prime → s.Prime → r ≠ s → 7 ≤ r → 11 ≤ s → r%4 = 3 → s%8 = 3 → 1 ≤ j → d%4 = 1 →
    u+12 = r^(2*j)*s^d → (u+12).totient = u.totient+12 → σ 1 (u+12) = σ 1 u+12 →
    3 ≤ (u.primeFactors.filter fun p => Odd (u.factorization p)).card →
    (∀ B J : ℕ, B^3 ≤ u → J ≤ r^(2*j+1) → J ≤ s^(d+1) →
      J*(B*u) ≤ 2*(u+12)^2+J*(u+12)) → False

theorem main : H1 → H2 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R2.H2 := by
  intro h1 h2 u r s j d
  by_cases h : u ≤ 300
  · exact h1 u r s j d h
  · exact h2 u r s j d (Nat.lt_of_not_ge h)

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R2_H2_R1

import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1_H1_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ a t s : ℕ, a ≤ 300 → a+1 = 2*t → t.Prime → t%4 = 3 → Nat.Coprime 2 s →
    ¬3 ∣ s → 2 ≤ s.primeFactors.card → (∀ p ∈ s.primeFactors, 2^(a+1)-1 < p) →
    2^(a+1)-1 ∣ 2*s^2+10 → sigma 1 (2^a*s^2) ≠ 2*(2^a*s^2)+5

def H2 : Prop :=
  ∀ a t s : ℕ, 300 < a → a+1 = 2*t → t.Prime → t%4 = 3 → Nat.Coprime 2 s →
    ¬3 ∣ s → 2 ≤ s.primeFactors.card → (∀ p ∈ s.primeFactors, 2^(a+1)-1 < p) →
    2^(a+1)-1 ∣ 2*s^2+10 → sigma 1 (2^a*s^2) ≠ 2*(2^a*s^2)+5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1.H1 := by
  intro h1 h2 a t s
  by_cases h : a ≤ 300
  · exact h1 a t s h
  · exact h2 a t s (Nat.lt_of_not_ge h)

end OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1_H1_R1

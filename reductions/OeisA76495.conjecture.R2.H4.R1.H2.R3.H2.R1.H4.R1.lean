import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1

/-!
Split H4 at a = 300.
-/

namespace OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1_H4_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ a e t k s : ℕ, a ≤ 300 → 3 ≤ a → 0 < e → Odd t → ¬5 ∣ t → a+1 = 2^e*t →
    Nat.Coprime 2 s → ¬3 ∣ s → 2 ≤ s.primeFactors.card → 11 ≤ k → k%3 = 2 →
    (∀ u : ℕ, k ≠ 2*u^2) → (∀ u : ℕ, k ≠ 5*u^2) →
    (∀ u : ℕ, k = 11*u^2 → a=3 ∨ a=7 ∨ (e=1 ∧ ((t.Prime ∧ (t%20=3 ∨ t%20=9)) ∨
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p%20=3 ∧ q%20=3 ∧ t=p*q))) →
    (∀ u : ℕ, k = 14*u^2 → ∀ d : ℕ, d ∣ t → 1 < d → d%12=1) →
    (∀ u : ℕ, k = 17*u^2 → a=3) → 2^(a+1)-1 ∣ k*s^2+10 →
    sigma 1 (2^a*s^2) ≠ k*(2^a*s^2)+5

def H2 : Prop :=
  ∀ a e t k s : ℕ, 300 < a → 3 ≤ a → 0 < e → Odd t → ¬5 ∣ t → a+1 = 2^e*t →
    Nat.Coprime 2 s → ¬3 ∣ s → 2 ≤ s.primeFactors.card → 11 ≤ k → k%3 = 2 →
    (∀ u : ℕ, k ≠ 2*u^2) → (∀ u : ℕ, k ≠ 5*u^2) →
    (∀ u : ℕ, k = 11*u^2 → a=3 ∨ a=7 ∨ (e=1 ∧ ((t.Prime ∧ (t%20=3 ∨ t%20=9)) ∨
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p%20=3 ∧ q%20=3 ∧ t=p*q))) →
    (∀ u : ℕ, k = 14*u^2 → ∀ d : ℕ, d ∣ t → 1 < d → d%12=1) →
    (∀ u : ℕ, k = 17*u^2 → a=3) → 2^(a+1)-1 ∣ k*s^2+10 →
    sigma 1 (2^a*s^2) ≠ k*(2^a*s^2)+5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1.H4 := by
  intro h1 h2 a e t k s
  by_cases h : a ≤ 300
  · exact h1 a e t k s h
  · exact h2 a e t k s (Nat.lt_of_not_ge h)

end OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1_H4_R1

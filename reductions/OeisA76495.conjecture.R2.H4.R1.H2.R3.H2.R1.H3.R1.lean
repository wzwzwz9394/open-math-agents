import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1

/-!
Split H3 at a = 300.
-/

namespace OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1_H3_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ a e u s : ℕ, a ≤ 300 → 3 ≤ a → 0 < u → a+1=2^e → Nat.Coprime 2 s →
    ¬3 ∣ s → 2 ≤ s.primeFactors.card → 2^(a+1)-1 ∣ 5*u^2*s^2+10 →
    (∀ d : ℕ, 5*d ∣ sigma 1 (2^a*s^2) → jacobiSym (-2) d ≠ -1) →
    sigma 1 (2^a*s^2) ≠ 5*u^2*(2^a*s^2)+5

def H2 : Prop :=
  ∀ a e u s : ℕ, 300 < a → 3 ≤ a → 0 < u → a+1=2^e → Nat.Coprime 2 s →
    ¬3 ∣ s → 2 ≤ s.primeFactors.card → 2^(a+1)-1 ∣ 5*u^2*s^2+10 →
    (∀ d : ℕ, 5*d ∣ sigma 1 (2^a*s^2) → jacobiSym (-2) d ≠ -1) →
    sigma 1 (2^a*s^2) ≠ 5*u^2*(2^a*s^2)+5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1.H3 := by
  intro h1 h2 a e u s
  by_cases h : a ≤ 300
  · exact h1 a e u s h
  · exact h2 a e u s (Nat.lt_of_not_ge h)

end OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1_H3_R1

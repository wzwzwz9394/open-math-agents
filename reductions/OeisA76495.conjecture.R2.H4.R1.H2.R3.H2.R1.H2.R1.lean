import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1_H2_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ a e t u s : ℕ, a ≤ 300 → 3 ≤ a → 1 < u → a+1 = 2^e*t → (e = 1 ∨ e = 2) →
    (t=1 ∨ (t.Prime ∧ t%4=3)) → Nat.Coprime 2 s → ¬3 ∣ s → 2 ≤ s.primeFactors.card →
    2^(a+1)-1 ∣ 2*u^2*s^2+10 → sigma 1 (2^a*s^2) ≠ 2*u^2*(2^a*s^2)+5

def H2 : Prop :=
  ∀ a e t u s : ℕ, 300 < a → 3 ≤ a → 1 < u → a+1 = 2^e*t → (e = 1 ∨ e = 2) →
    (t=1 ∨ (t.Prime ∧ t%4=3)) → Nat.Coprime 2 s → ¬3 ∣ s → 2 ≤ s.primeFactors.card →
    2^(a+1)-1 ∣ 2*u^2*s^2+10 → sigma 1 (2^a*s^2) ≠ 2*u^2*(2^a*s^2)+5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1.H2 := by
  intro h1 h2 a e t u s
  by_cases h : a ≤ 300
  · exact h1 a e t u s h
  · exact h2 a e t u s (Nat.lt_of_not_ge h)

end OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1_H2_R1

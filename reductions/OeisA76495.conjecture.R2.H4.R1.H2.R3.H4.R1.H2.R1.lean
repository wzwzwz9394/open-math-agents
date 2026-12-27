import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H4_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H4_R1_H2_R1

open Finset Real
open ArithmeticFunction (sigma sigma_one_apply isMultiplicative_sigma sigma_one_apply_prime_pow)

def H1 : Prop :=
  ∀ a s k : ℕ, a ≤ 300 → 20 ∣ a+1 → Nat.Coprime 2 s → Nat.Coprime 209715 s →
    455 ≤ k → 5 ∣ k → 10^200 ≤ s.primeFactors.card →
    2^(a+1)-1 ∣ k*s^2+10 → sigma 1 (2^a*s^2) ≠ k*(2^a*s^2)+5

def H2 : Prop :=
  ∀ a s k : ℕ, 300 < a → 20 ∣ a+1 → Nat.Coprime 2 s → Nat.Coprime 209715 s →
    455 ≤ k → 5 ∣ k → 10^200 ≤ s.primeFactors.card →
    2^(a+1)-1 ∣ k*s^2+10 → sigma 1 (2^a*s^2) ≠ k*(2^a*s^2)+5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H4_R1.H2 := by
  intro h1 h2 a s k
  by_cases h : a ≤ 300
  · exact h1 a s k h
  · exact h2 a s k (Nat.lt_of_not_ge h)

end OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H4_R1_H2_R1

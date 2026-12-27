import OMAReductions.R_oeis_a074208_R1

/-!
Split H1 at ε = 0.
-/

namespace OMA.R_oeis_a074208_R1_H1_R1

open OMA.S_oeis_a074208 (a)
open Asymptotics Filter
open scoped Classical BigOperators

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ m : ℕ, 1 < m ∧ n ∣ (∑ d ∈ m.divisors, d) - m ∧ (m : ℝ) ≤ A * (n : ℝ) ^ (2 + ε)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ m : ℕ, 1 < m ∧ n ∣ (∑ d ∈ m.divisors, d) - m ∧ (m : ℝ) ≤ A * (n : ℝ) ^ (2 + ε)

theorem main : H1 → H2 → OMA.R_oeis_a074208_R1.H1 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_oeis_a074208_R1_H1_R1

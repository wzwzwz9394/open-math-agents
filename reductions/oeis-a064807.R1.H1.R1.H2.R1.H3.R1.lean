import OMAReductions.R_oeis_a064807_R1_H1_R1_H2_R1
import Mathlib

open ArithmeticFunction

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a064807_R1_H1_R1_H2_R1_H3_R1

def H1 : Prop := ∀ n : ℕ, 0 < n → (n % 72 = 13 ∨ n % 72 = 49) → n = 13 → ¬ n ∣ sigma 1 n
def H2 : Prop := ∀ n : ℕ, 0 < n → (n % 72 = 13 ∨ n % 72 = 49) → n ≠ 13 → ¬ n ∣ sigma 1 n
theorem main : H1 → H2 → OMA.R_oeis_a064807_R1_H1_R1_H2_R1.H3 := by
  intro hA hB n
  intro h1
  intro h2
  by_cases h : n = 13
  · exact hA n h1 h2 h
  · exact hB n h1 h2 h
end OMA.R_oeis_a064807_R1_H1_R1_H2_R1_H3_R1

import OMAReductions.R_oeis_a083339_R1_H1_R1
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a083339_R1_H1_R1_H2_R1

def H1 : Prop := ∀ k : ℕ, 3 ≤ k → k = 3 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 2 ^ k
def H2 : Prop := ∀ k : ℕ, 3 ≤ k → k ≠ 3 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 2 ^ k
theorem main : H1 → H2 → OMA.R_oeis_a083339_R1_H1_R1.H2 := by
  intro hA hB k
  intro h1
  by_cases h : k = 3
  · exact hA k h1 h
  · exact hB k h1 h
end OMA.R_oeis_a083339_R1_H1_R1_H2_R1

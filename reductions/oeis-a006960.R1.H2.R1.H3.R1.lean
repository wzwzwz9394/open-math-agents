import OMAReductions.R_oeis_a006960_R1_H2_R1
import Mathlib

open OMA.S_oeis_a006960

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a006960_R1_H2_R1_H3_R1

def H1 : Prop := ∀ k : ℕ, 200 < k → k % 2 = 1 → k = 201 → ¬ IsPalindrome (revAdd^[k] 196)
def H2 : Prop := ∀ k : ℕ, 200 < k → k % 2 = 1 → k ≠ 201 → ¬ IsPalindrome (revAdd^[k] 196)
theorem main : H1 → H2 → OMA.R_oeis_a006960_R1_H2_R1.H3 := by
  intro hA hB k
  intro h1
  intro h2
  by_cases h : k = 201
  · exact hA k h1 h2 h
  · exact hB k h1 h2 h
end OMA.R_oeis_a006960_R1_H2_R1_H3_R1

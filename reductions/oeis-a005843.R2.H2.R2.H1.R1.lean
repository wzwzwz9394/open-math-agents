import OMAReductions.R_oeis_a005843_R2_H2_R2
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a005843_R2_H2_R2_H1_R1

def H1 : Prop := ∀ n : ℕ, 51 < n → n = 52 → ∃ p ≤ n, p.Prime ∧ 2*n < (2*n-p).minFac ^ 3
def H2 : Prop := ∀ n : ℕ, 51 < n → n ≠ 52 → ∃ p ≤ n, p.Prime ∧ 2*n < (2*n-p).minFac ^ 3
theorem main : H1 → H2 → OMA.R_oeis_a005843_R2_H2_R2.H1 := by
  intro hA hB n
  intro h1
  by_cases h : n = 52
  · exact hA n h1 h
  · exact hB n h1 h
end OMA.R_oeis_a005843_R2_H2_R2_H1_R1

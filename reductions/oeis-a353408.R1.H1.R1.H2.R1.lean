import OMAReductions.R_oeis_a353408_R1_H1_R1
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a353408_R1_H1_R1_H2_R1

def H1 : Prop := ∀ p : ℕ, p.Prime → p % 12 = 11 → 23 ≤ p → p = 23 → ∀ N : ℕ, ∃ q : ℕ, N < q ∧ q.Prime ∧ ((p + q) / 2).Prime
def H2 : Prop := ∀ p : ℕ, p.Prime → p % 12 = 11 → 23 ≤ p → p ≠ 23 → ∀ N : ℕ, ∃ q : ℕ, N < q ∧ q.Prime ∧ ((p + q) / 2).Prime
theorem main : H1 → H2 → OMA.R_oeis_a353408_R1_H1_R1.H2 := by
  intro hA hB p
  intro h1
  intro h2
  intro h3
  by_cases h : p = 23
  · exact hA p h1 h2 h3 h
  · exact hB p h1 h2 h3 h
end OMA.R_oeis_a353408_R1_H1_R1_H2_R1

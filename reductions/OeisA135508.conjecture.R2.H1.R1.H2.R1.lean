import OMAReductions.R_OeisA135508_conjecture_R2_H1_R1
import Mathlib

open OeisA135508 OMA.R_OeisA135508_conjecture_R2

/-! Split at the least admissible value. -/

namespace OMA.R_OeisA135508_conjecture_R2_H1_R1_H2_R1

def H1 : Prop := ∀ q : ℕ, q.Prime → 1000000 < q → q = 1000001 → ∃ r d : ℕ, r.Prime ∧ r ≤ q^3 ∧ q ∣ r+2 ∧ d.Prime ∧ 3 ≤ d ∧ d ∣ r-2 ∧ d^3 ≤ r-2
def H2 : Prop := ∀ q : ℕ, q.Prime → 1000000 < q → q ≠ 1000001 → ∃ r d : ℕ, r.Prime ∧ r ≤ q^3 ∧ q ∣ r+2 ∧ d.Prime ∧ 3 ≤ d ∧ d ∣ r-2 ∧ d^3 ≤ r-2
theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R2_H1_R1.H2 := by
  intro hA hB q
  intro h1
  intro h2
  by_cases h : q = 1000001
  · exact hA q h1 h2 h
  · exact hB q h1 h2 h
end OMA.R_OeisA135508_conjecture_R2_H1_R1_H2_R1

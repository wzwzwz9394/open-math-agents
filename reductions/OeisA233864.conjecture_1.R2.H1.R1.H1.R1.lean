import OMAReductions.R_OeisA233864_conjecture_1_R2_H1_R1
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_OeisA233864_conjecture_1_R2_H1_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 4891 < n → n ≤ 1000000000000000000 → n = 4892 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ 9781 ∧ p + q = 2 * (2 * n - 1)
def H2 : Prop := ∀ n : ℕ, 4891 < n → n ≤ 1000000000000000000 → n ≠ 4892 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ 9781 ∧ p + q = 2 * (2 * n - 1)
theorem main : H1 → H2 → OMA.R_OeisA233864_conjecture_1_R2_H1_R1.H1 := by
  intro hA hB n
  intro h1
  intro h2
  by_cases h : n = 4892
  · exact hA n h1 h2 h
  · exact hB n h1 h2 h
end OMA.R_OeisA233864_conjecture_1_R2_H1_R1_H1_R1

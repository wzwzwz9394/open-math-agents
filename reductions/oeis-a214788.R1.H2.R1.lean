import OMAReductions.R_oeis_a214788_R1
import Mathlib

open OMA.S_oeis_a214788

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a214788_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 1000 < n → (n : ℤ) - 3 = (b n : ℤ) → n = 1001 → n = 8 ∨ n.Prime
def H2 : Prop := ∀ n : ℕ, 1000 < n → (n : ℤ) - 3 = (b n : ℤ) → n ≠ 1001 → n = 8 ∨ n.Prime
theorem main : H1 → H2 → OMA.R_oeis_a214788_R1.H2 := by
  intro hA hB n
  intro h1
  intro h2
  by_cases h : n = 1001
  · exact hA n h1 h2 h
  · exact hB n h1 h2 h
end OMA.R_oeis_a214788_R1_H2_R1

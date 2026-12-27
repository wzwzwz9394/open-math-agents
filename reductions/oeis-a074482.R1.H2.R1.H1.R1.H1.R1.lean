import OMAReductions.R_oeis_a074482_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a074482

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a074482_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 16 ≤ n → n = 16 → ∀ N : ℕ, ∃ k ≥ N, 8*(b n k/(k+n+1)+1) ≤ k+n
def H2 : Prop := ∀ n : ℕ, 16 ≤ n → n ≠ 16 → ∀ N : ℕ, ∃ k ≥ N, 8*(b n k/(k+n+1)+1) ≤ k+n
theorem main : H1 → H2 → OMA.R_oeis_a074482_R1_H2_R1_H1_R1.H1 := by
  intro hA hB n
  intro h1
  by_cases h : n = 16
  · exact hA n h1 h
  · exact hB n h1 h
end OMA.R_oeis_a074482_R1_H2_R1_H1_R1_H1_R1

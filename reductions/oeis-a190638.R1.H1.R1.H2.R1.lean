import OMAReductions.R_oeis_a190638_R1_H1_R1
import Mathlib

open OMA.S_oeis_a190638
open OMA.R_oeis_a190638_R1 (cast_mod_dvd)

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a190638_R1_H1_R1_H2_R1

def H1 : Prop := ∀ m : ℕ, ¬ 3 ∣ m → 3 ≤ m.primeFactors.card → m = 4 → ¬ isTerm (3 * m)
def H2 : Prop := ∀ m : ℕ, ¬ 3 ∣ m → 3 ≤ m.primeFactors.card → m ≠ 4 → ¬ isTerm (3 * m)
theorem main : H1 → H2 → OMA.R_oeis_a190638_R1_H1_R1.H2 := by
  intro hA hB m
  intro h1
  intro h2
  by_cases h : m = 4
  · exact hA m h1 h2 h
  · exact hB m h1 h2 h
end OMA.R_oeis_a190638_R1_H1_R1_H2_R1

import OMAReductions.R_oeis_a231903_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a231903.R1.H2.R1 at n = 387; the finite range is checked by computation. -/

namespace OMA.R_oeis_a231903_R1_H2_R1_H2_R1

open OMA.R_oeis_a231903_R1_H2_R1
open OMA.S_oeis_a231903

def H1 : Prop := ∀ n : ℕ, 362 < n → n ≤ 387 → Even n → n % 6 ≠ 0 → numReps n ≠ 1

def H2 : Prop := ∀ n : ℕ, 387 < n → Even n → n % 6 ≠ 0 → numReps n ≠ 1

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a231903_R1_H2_R1.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 387
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_oeis_a231903_R1_H2_R1_H2_R1

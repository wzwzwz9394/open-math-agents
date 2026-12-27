import OMAReductions.R_oeis_a237588_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a237588.R1.H1.R1.H2.R1.H2.R1 at n = 325; the finite range is checked by computation. -/

namespace OMA.R_oeis_a237588_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.R_oeis_a237588_R1_H1_R1_H2_R1_H2_R1
open ArithmeticFunction OMA.S_oeis_a237588

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 325 → Odd n → 1 < n → IsSquare n → ¬ 3 ∣ n → 99 * 99 < n → a n ≠ 0

def H2 : Prop := ∀ n : ℕ, 325 < n → Odd n → 1 < n → IsSquare n → ¬ 3 ∣ n → 99 * 99 < n → a n ≠ 0

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a237588_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 325
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_oeis_a237588_R1_H1_R1_H2_R1_H2_R1_H2_R1

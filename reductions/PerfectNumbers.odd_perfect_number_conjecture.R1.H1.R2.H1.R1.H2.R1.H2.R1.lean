import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H1_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of PerfectNumbers.odd_perfect_number_conjecture.R1.H1.R2.H1.R1.H2.R1 at t = 325; the finite range is checked by computation. -/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H1_R1_H2_R1_H2_R1

open OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H1_R1_H2_R1
open ArithmeticFunction

def H1 : Prop := ∀ t : ℕ, 300 < t → t ≤ 325 → Odd t → ¬ 3 ∣ t → ¬ 13 ∣ t → sigma 1 (61 * t) ≠ 78 * t

def H2 : Prop := ∀ t : ℕ, 325 < t → Odd t → ¬ 3 ∣ t → ¬ 13 ∣ t → sigma 1 (61 * t) ≠ 78 * t

theorem H1_holds : H1 := by
  intro t hlo hhi
  interval_cases t <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H1_R1_H2_R1.H2 := by
  intro hA hB t hlo
  by_cases hle : t ≤ 325
  · exact hA t (by omega) hle
  · exact hB t (by omega)

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H1_R1_H2_R1_H2_R1

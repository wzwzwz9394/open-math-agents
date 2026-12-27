import OMAReductions.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H1_R1
import Mathlib

/-! Threshold split of H2 of oeis-a246914.R1.H2.R1.H1.R2.H2.R1.H1.R1 at p = 325; the finite range is checked by computation. -/

namespace OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1

open OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H1_R1
open ArithmeticFunction

def H1 : Prop := ∀ p : ℕ, 300 < p → p ≤ 325 → p.Prime → ¬ 3 ∣ 2 * p + 1 → 28 ≤ (2 * p + 1).primeFactors.card → sigma 1 (2 * p + 1) ≠ p * 9 + 3

def H2 : Prop := ∀ p : ℕ, 325 < p → p.Prime → ¬ 3 ∣ 2 * p + 1 → 28 ≤ (2 * p + 1).primeFactors.card → sigma 1 (2 * p + 1) ≠ p * 9 + 3

theorem H1_holds : H1 := by
  intro p hlo hhi
  interval_cases p <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H1_R1.H2 := by
  intro hA hB p hlo
  by_cases hle : p ≤ 325
  · exact hA p (by omega) hle
  · exact hB p (by omega)

end OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1

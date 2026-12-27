import OMAReductions.R_mo_487119_R2_H2_R1
import Mathlib

/-! Threshold split of H2 of mo-487119.R2.H2.R1 at k = 325; the finite range is checked by computation. -/

namespace OMA.R_mo_487119_R2_H2_R1_H2_R1

open OMA.R_mo_487119_R2_H2_R1
open OMA.S_mo_487119 (finalB)

def H1 : Prop := ∀ k : ℕ, 300 < k → k ≤ 325 → k % 2 = 1 → k ≠ 1 → k ≠ 5 → finalB k = k → k.Prime ∧ (2 * k - 1).Prime ∧ (3 * k - 2).Prime

def H2 : Prop := ∀ k : ℕ, 325 < k → k % 2 = 1 → k ≠ 1 → k ≠ 5 → finalB k = k → k.Prime ∧ (2 * k - 1).Prime ∧ (3 * k - 2).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi
  interval_cases k <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_mo_487119_R2_H2_R1.H2 := by
  intro hA hB k hlo
  by_cases hle : k ≤ 325
  · exact hA k (by omega) hle
  · exact hB k (by omega)

end OMA.R_mo_487119_R2_H2_R1_H2_R1

import OMAReductions.R_oeis_a136863_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a136863.R1.H1.R1.H2.R1 at v = 34; the finite range is checked by computation. -/

namespace OMA.R_oeis_a136863_R1_H1_R1_H2_R1_H2_R1

open OMA.R_oeis_a136863_R1_H1_R1_H2_R1
open OMA.S_oeis_a136863

def H1 : Prop := ∀ v : ℕ, 9 < v → v ≤ 34 → v % 10 ^ 5 = 71407 → UsesDigits v → ¬ UsesDigits (2 * (7 + 10 * v) + 10 * (7 + 10 * v) ^ 2)

def H2 : Prop := ∀ v : ℕ, 34 < v → v % 10 ^ 5 = 71407 → UsesDigits v → ¬ UsesDigits (2 * (7 + 10 * v) + 10 * (7 + 10 * v) ^ 2)

theorem H1_holds : H1 := by
  intro v hlo hhi
  interval_cases v <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a136863_R1_H1_R1_H2_R1.H2 := by
  intro hA hB v hlo
  by_cases hle : v ≤ 34
  · exact hA v (by omega) hle
  · exact hB v (by omega)

end OMA.R_oeis_a136863_R1_H1_R1_H2_R1_H2_R1

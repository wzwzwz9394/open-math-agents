import OMAReductions.R_OeisA236998_conjecture_1_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of OeisA236998.conjecture_1.R1.H2.R1 at n = 125; the finite range is checked by computation. -/

namespace OMA.R_OeisA236998_conjecture_1_R1_H2_R1_H2_R1

open OMA.R_OeisA236998_conjecture_1_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 100 < n → n ≤ 125 → n ≠ 101 → 0 < OeisA236998.a n

def H2 : Prop := ∀ n : ℕ, 125 < n → n ≠ 101 → 0 < OeisA236998.a n

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_OeisA236998_conjecture_1_R1_H2_R1.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 125
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_OeisA236998_conjecture_1_R1_H2_R1_H2_R1

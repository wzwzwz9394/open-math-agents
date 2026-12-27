import OMAReductions.R_OeisA104320_conjecture_R2_H1_R1
import Mathlib

/-! Threshold split of H2 of OeisA104320.conjecture.R2.H1.R1 at n = 340; the finite range is checked by computation. -/

namespace OMA.R_OeisA104320_conjecture_R2_H1_R1_H2_R1

open OMA.R_OeisA104320_conjecture_R2_H1_R1
open OeisA104320

def H1 : Prop := ∀ n : ℕ, 315 < n → n ≤ 340 → Even n → 0 < a n

def H2 : Prop := ∀ n : ℕ, 340 < n → Even n → 0 < a n

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_OeisA104320_conjecture_R2_H1_R1.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 340
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_OeisA104320_conjecture_R2_H1_R1_H2_R1

import OMAReductions.R_OeisA2326_conjecture2_R1_H2_R2_H1_R1
import Mathlib

/-! Threshold split of H2 of OeisA2326.conjecture2.R1.H2.R2.H1.R1 at p = 325; the finite range is checked by computation. -/

namespace OMA.R_OeisA2326_conjecture2_R1_H2_R2_H1_R1_H2_R1

open OMA.R_OeisA2326_conjecture2_R1_H2_R2_H1_R1

def H1 : Prop := ∀ p : ℕ, 300 < p → p ≤ 325 → p.Prime → (p % 8 = 1 ∨ p % 8 = 7) → p ^ 2 ∣ 2 ^ (p / 2) - 1 → ¬ p ^ 3 ∣ 2 ^ (p / 2) - 1

def H2 : Prop := ∀ p : ℕ, 325 < p → p.Prime → (p % 8 = 1 ∨ p % 8 = 7) → p ^ 2 ∣ 2 ^ (p / 2) - 1 → ¬ p ^ 3 ∣ 2 ^ (p / 2) - 1

theorem H1_holds : H1 := by
  intro p hlo hhi
  interval_cases p <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_OeisA2326_conjecture2_R1_H2_R2_H1_R1.H2 := by
  intro hA hB p hlo
  by_cases hle : p ≤ 325
  · exact hA p (by omega) hle
  · exact hB p (by omega)

end OMA.R_OeisA2326_conjecture2_R1_H2_R2_H1_R1_H2_R1

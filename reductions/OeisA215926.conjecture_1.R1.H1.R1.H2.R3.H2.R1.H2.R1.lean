import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3_H2_R1
import Mathlib

/-! Threshold split of H2 of OeisA215926.conjecture_1.R1.H1.R1.H2.R3.H2.R1 at b = 325; the finite range is checked by computation. -/

namespace OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3_H2_R1_H2_R1

open OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3_H2_R1
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop := ∀ b : ℕ, 300 < b → b ≤ 325 → Odd b → 1 < b → b.primeFactors.card = 6 → 1 + σ 1 (b ^ 2) ≠ 2 * b ^ 2

def H2 : Prop := ∀ b : ℕ, 325 < b → Odd b → 1 < b → b.primeFactors.card = 6 → 1 + σ 1 (b ^ 2) ≠ 2 * b ^ 2

theorem H1_holds : H1 := by
  intro b hlo hhi
  interval_cases b <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3_H2_R1.H2 := by
  intro hA hB b hlo
  by_cases hle : b ≤ 325
  · exact hA b (by omega) hle
  · exact hB b (by omega)

end OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3_H2_R1_H2_R1

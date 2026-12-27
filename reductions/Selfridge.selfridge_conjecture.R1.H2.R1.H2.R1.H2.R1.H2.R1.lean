import OMAReductions.R_Selfridge_selfridge_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of Selfridge.selfridge_conjecture.R1.H2.R1.H2.R1.H2.R1 at r = 327; the finite range is checked by computation. -/

namespace OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ r : ℕ, 302 < r → r ≤ 327 → (2 * r + 3).Prime → ((2 * r + 3) ^ 2 ∣ 2 ^ (r + 1) - 1 ∨ (2 * r + 3) ^ 2 ∣ 2 ^ (r + 1) + 1) → ¬ (2 * r + 3) ^ 2 ∣ (r + 1).fib ∧ ¬ (2 * r + 3) ^ 2 ∣ r.fib + (r + 2).fib ∧ ¬ (2 * r + 3) ^ 2 ∣ (r + 2).fib ∧ ¬ (2 * r + 3) ^ 2 ∣ (r + 1).fib + (r + 3).fib

def H2 : Prop := ∀ r : ℕ, 327 < r → (2 * r + 3).Prime → ((2 * r + 3) ^ 2 ∣ 2 ^ (r + 1) - 1 ∨ (2 * r + 3) ^ 2 ∣ 2 ^ (r + 1) + 1) → ¬ (2 * r + 3) ^ 2 ∣ (r + 1).fib ∧ ¬ (2 * r + 3) ^ 2 ∣ r.fib + (r + 2).fib ∧ ¬ (2 * r + 3) ^ 2 ∣ (r + 2).fib ∧ ¬ (2 * r + 3) ^ 2 ∣ (r + 1).fib + (r + 3).fib

theorem H1_holds : H1 := by
  intro r hlo hhi
  interval_cases r <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hA hB r hlo
  by_cases hle : r ≤ 327
  · exact hA r (by omega) hle
  · exact hB r (by omega)

end OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

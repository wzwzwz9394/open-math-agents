import OMAReductions.R_Selfridge_selfridge_conjecture_R1_H2_R2_H1_R1
import Mathlib

/-! Threshold split of H2 of Selfridge.selfridge_conjecture.R1.H2.R2.H1.R1 at prime = 325; the finite range is checked by computation. -/

namespace OMA.R_Selfridge_selfridge_conjecture_R1_H2_R2_H1_R1_H2_R1

open OMA.R_Selfridge_selfridge_conjecture_R1_H2_R2_H1_R1
open QuadraticAlgebra

def H1 : Prop := ∀ prime : ℕ, 300 < prime → prime ≤ 325 → prime.Prime → prime ≠ 2 → (prime ≡ 2 [MOD 5] ∨ prime ≡ 3 [MOD 5]) → (2 ^ (prime - 1) ≡ 1 [MOD prime ^ 3]) → ¬ prime ^ 3 ∣ (prime + 1).fib

def H2 : Prop := ∀ prime : ℕ, 325 < prime → prime.Prime → prime ≠ 2 → (prime ≡ 2 [MOD 5] ∨ prime ≡ 3 [MOD 5]) → (2 ^ (prime - 1) ≡ 1 [MOD prime ^ 3]) → ¬ prime ^ 3 ∣ (prime + 1).fib

theorem H1_holds : H1 := by
  intro prime hlo hhi
  interval_cases prime <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_Selfridge_selfridge_conjecture_R1_H2_R2_H1_R1.H2 := by
  intro hA hB prime hlo
  by_cases hle : prime ≤ 325
  · exact hA prime (by omega) hle
  · exact hB prime (by omega)

end OMA.R_Selfridge_selfridge_conjecture_R1_H2_R2_H1_R1_H2_R1

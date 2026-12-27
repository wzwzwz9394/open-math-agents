import OMAReductions.R_mse_2615963_R3_H2_R4_H2_R1
import Mathlib

/-! Threshold split of H2 of mse-2615963.R3.H2.R4.H2.R1 at n = 326; the finite range is checked by computation. -/

namespace OMA.R_mse_2615963_R3_H2_R4_H2_R1_H2_R1

open OMA.R_mse_2615963_R3_H2_R4_H2_R1
open OMA.R_mse_2615963_R3

def H1 : Prop := ∀ n : ℕ, 301 < n → n ≤ 326 → ¬ n.Prime → Squarefree n → Odd n → 5 ≤ n.primeFactors.card → n % 4 = 3 → (∀ p ∈ n.primeFactors, (p % 4 = 3 ∧ ¬ ((p + 1) ∣ (n - 1)) ∧ (2 * (p - 1) * p) ∣ (n / p - 1)) ∨ (p % 4 = 1 ∧ ¬ ((p - 1) ∣ (n - 1)) ∧ (2 * (p + 1) * p) ∣ (n / p + 1))) → False

def H2 : Prop := ∀ n : ℕ, 326 < n → ¬ n.Prime → Squarefree n → Odd n → 5 ≤ n.primeFactors.card → n % 4 = 3 → (∀ p ∈ n.primeFactors, (p % 4 = 3 ∧ ¬ ((p + 1) ∣ (n - 1)) ∧ (2 * (p - 1) * p) ∣ (n / p - 1)) ∨ (p % 4 = 1 ∧ ¬ ((p - 1) ∣ (n - 1)) ∧ (2 * (p + 1) * p) ∣ (n / p + 1))) → False

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_mse_2615963_R3_H2_R4_H2_R1.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 326
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_mse_2615963_R3_H2_R4_H2_R1_H2_R1

import OMAReductions.R_oeis_a074777_R1_H1_R2_H1_R1
import Mathlib

/-! Threshold split of H2 of oeis-a074777.R1.H1.R2.H1.R1 at n = 325; the finite range is checked by computation. -/

namespace OMA.R_oeis_a074777_R1_H1_R2_H1_R1_H2_R1

open OMA.R_oeis_a074777_R1_H1_R2_H1_R1
open ArithmeticFunction Finset
open ArithmeticFunction Finset
open ArithmeticFunction Finset
open ArithmeticFunction
open ArithmeticFunction Finset Nat
open ArithmeticFunction Finset Nat OddTotient

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 325 → 2 * sigma 1 (Nat.totient n) = n → ∀ p ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors.erase 2, ordCompl[2] (p-1) ≠ ordCompl[2] (q-1) → ¬ (3 ∣ ordCompl[2] (p-1) ∧ 3 ∣ ordCompl[2] (q-1))

def H2 : Prop := ∀ n : ℕ, 325 < n → 2 * sigma 1 (Nat.totient n) = n → ∀ p ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors.erase 2, ordCompl[2] (p-1) ≠ ordCompl[2] (q-1) → ¬ (3 ∣ ordCompl[2] (p-1) ∧ 3 ∣ ordCompl[2] (q-1))

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a074777_R1_H1_R2_H1_R1.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 325
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_oeis_a074777_R1_H1_R2_H1_R1_H2_R1

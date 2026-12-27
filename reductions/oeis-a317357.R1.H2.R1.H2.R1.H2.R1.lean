import OMAReductions.R_oeis_a317357_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a317357.R1.H2.R1.H2.R1 at m = 325; the finite range is checked by computation. -/

namespace OMA.R_oeis_a317357_R1_H2_R1_H2_R1_H2_R1

open OMA.R_oeis_a317357_R1_H2_R1_H2_R1
open Finset

def H1 : Prop := ∀ m : ℕ, 300 < m → m ≤ 325 → ¬ m.Prime → Squarefree m → (∀ p ∈ m.primeFactors, m / p ≡ 1 [MOD p]) → ¬ m.primeFactors.lcm (fun p => p - 1) ∣ m - 1

def H2 : Prop := ∀ m : ℕ, 325 < m → ¬ m.Prime → Squarefree m → (∀ p ∈ m.primeFactors, m / p ≡ 1 [MOD p]) → ¬ m.primeFactors.lcm (fun p => p - 1) ∣ m - 1

theorem H1_holds : H1 := by
  intro m hlo hhi
  interval_cases m <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a317357_R1_H2_R1_H2_R1.H2 := by
  intro hA hB m hlo
  by_cases hle : m ≤ 325
  · exact hA m (by omega) hle
  · exact hB m (by omega)

end OMA.R_oeis_a317357_R1_H2_R1_H2_R1_H2_R1

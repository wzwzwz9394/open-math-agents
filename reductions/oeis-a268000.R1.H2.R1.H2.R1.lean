import OMAReductions.R_oeis_a268000_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a268000.R1.H2.R1 at k = 327; the finite range is checked by computation. -/

namespace OMA.R_oeis_a268000_R1_H2_R1_H2_R1

open OMA.R_oeis_a268000_R1_H2_R1
open Finset

def H1 : Prop := ∀ k : ℕ, 302 < k → k ≤ 327 → Odd k → Squarefree k → (∀ p ∈ k.primeFactors, (p - 1) ∣ (k - 1) ∧ p ∣ k / p - 1) → k.Prime

def H2 : Prop := ∀ k : ℕ, 327 < k → Odd k → Squarefree k → (∀ p ∈ k.primeFactors, (p - 1) ∣ (k - 1) ∧ p ∣ k / p - 1) → k.Prime

theorem H1_holds : H1 := by
  intro k hlo hhi
  interval_cases k <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a268000_R1_H2_R1.H2 := by
  intro hA hB k hlo
  by_cases hle : k ≤ 327
  · exact hA k (by omega) hle
  · exact hB k (by omega)

end OMA.R_oeis_a268000_R1_H2_R1_H2_R1

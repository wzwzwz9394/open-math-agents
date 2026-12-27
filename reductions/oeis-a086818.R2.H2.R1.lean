import OMAReductions.R_oeis_a086818_R2
import Mathlib

/-! Threshold split of H2 of oeis-a086818.R2 at candidate = 136; the finite range is checked by computation. -/

namespace OMA.R_oeis_a086818_R2_H2_R1

open OMA.R_oeis_a086818_R2
open OMA.S_oeis_a086818
open OMA.S_oeis_a086818

def H1 : Prop := ∀ candidate : ℕ, 111 < candidate → candidate ≤ 136 → Squarefree candidate → (Nat.digits 10 candidate).count 1 = 3 → (∃ digit ∈ Nat.digits 10 candidate, 2 ≤ digit) → ∃ witness < candidate, Squarefree witness ∧ (Nat.digits 10 witness).count 1 = 3 ∧ (∀ digit ∈ Nat.digits 10 witness, digit = 0 ∨ digit = 1) ∧ (Nat.digits 10 candidate).count 0 < (Nat.digits 10 witness).count 0

def H2 : Prop := ∀ candidate : ℕ, 136 < candidate → Squarefree candidate → (Nat.digits 10 candidate).count 1 = 3 → (∃ digit ∈ Nat.digits 10 candidate, 2 ≤ digit) → ∃ witness < candidate, Squarefree witness ∧ (Nat.digits 10 witness).count 1 = 3 ∧ (∀ digit ∈ Nat.digits 10 witness, digit = 0 ∨ digit = 1) ∧ (Nat.digits 10 candidate).count 0 < (Nat.digits 10 witness).count 0

theorem H1_holds : H1 := by
  intro candidate hlo hhi
  interval_cases candidate <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a086818_R2.H2 := by
  intro hA hB candidate hlo
  by_cases hle : candidate ≤ 136
  · exact hA candidate (by omega) hle
  · exact hB candidate (by omega)

end OMA.R_oeis_a086818_R2_H2_R1

import OMAReductions.R_oeis_a054414_R1
import Mathlib

/-! Threshold split of H2 of oeis-a054414.R1 at k = 1048; the finite range is checked by computation. -/

namespace OMA.R_oeis_a054414_R1_H2_R1

open OMA.R_oeis_a054414_R1
open OMA.S_oeis_a054414
open OMA.S_oeis_a054414

def H1 : Prop := ∀ k : ℕ, 1023 < k → k ≤ 1048 → k % 486 ∈ ([15, 45, 89, 101, 135, 143, 153, 155, 159, 177, 231, 243, 245, 251, 263, 267, 269, 299, 305, 315, 317, 323, 369, 393, 405, 407, 429, 431, 459, 461, 483, 485] : List ℕ) → 0 ∈ Nat.digits 3 (2^k)

def H2 : Prop := ∀ k : ℕ, 1048 < k → k % 486 ∈ ([15, 45, 89, 101, 135, 143, 153, 155, 159, 177, 231, 243, 245, 251, 263, 267, 269, 299, 305, 315, 317, 323, 369, 393, 405, 407, 429, 431, 459, 461, 483, 485] : List ℕ) → 0 ∈ Nat.digits 3 (2^k)

theorem H1_holds : H1 := by
  intro k hlo hhi
  interval_cases k <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a054414_R1.H2 := by
  intro hA hB k hlo
  by_cases hle : k ≤ 1048
  · exact hA k (by omega) hle
  · exact hB k (by omega)

end OMA.R_oeis_a054414_R1_H2_R1

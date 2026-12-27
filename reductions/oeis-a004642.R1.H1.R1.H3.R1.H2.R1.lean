import OMAReductions.R_oeis_a004642_R1_H1_R1_H3_R1
import Mathlib

/-! Threshold split of H2 of oeis-a004642.R1.H1.R1.H3.R1 at n = 40; the finite range is checked by computation. -/

namespace OMA.R_oeis_a004642_R1_H1_R1_H3_R1_H2_R1

open OMA.R_oeis_a004642_R1_H1_R1_H3_R1

def H1 : Prop := ∀ n : ℕ, 15 < n → n ≤ 40 → n % 39366 ∈ [5248, 6706, 15454, 19828, 22744, 28576, 31492, 35866, 3802, 6718, 12550, 15466, 16924, 19840, 25672, 28588, 890, 8180, 12554, 21302, 22760, 25676, 27134, 35882, 6794, 11168, 18458, 22832, 31580, 33038, 35954, 37412] → 0 ∈ Nat.digits 3 (2 ^ n)

def H2 : Prop := ∀ n : ℕ, 40 < n → n % 39366 ∈ [5248, 6706, 15454, 19828, 22744, 28576, 31492, 35866, 3802, 6718, 12550, 15466, 16924, 19840, 25672, 28588, 890, 8180, 12554, 21302, 22760, 25676, 27134, 35882, 6794, 11168, 18458, 22832, 31580, 33038, 35954, 37412] → 0 ∈ Nat.digits 3 (2 ^ n)

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a004642_R1_H1_R1_H3_R1.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 40
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_oeis_a004642_R1_H1_R1_H3_R1_H2_R1

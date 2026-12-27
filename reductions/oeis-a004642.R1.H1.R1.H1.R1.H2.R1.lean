import OMAReductions.R_oeis_a004642_R1_H1_R1_H1_R1
import Mathlib

/-! Threshold split of H2 of oeis-a004642.R1.H1.R1.H1.R1 at n = 40; the finite range is checked by computation. -/

namespace OMA.R_oeis_a004642_R1_H1_R1_H1_R1_H2_R1

open OMA.R_oeis_a004642_R1_H1_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 15 < n → n ≤ 40 → n % 39366 ∈ [8834, 10292, 13208, 14666, 21956, 23414, 26330, 27788, 98, 7388, 11762, 20510, 21968, 24884, 26342, 35090, 16142, 17600, 20516, 21974, 29264, 30722, 33638, 35096, 1606, 7438, 10354, 11812, 14728, 20560, 23476, 38056] → 0 ∈ Nat.digits 3 (2 ^ n)

def H2 : Prop := ∀ n : ℕ, 40 < n → n % 39366 ∈ [8834, 10292, 13208, 14666, 21956, 23414, 26330, 27788, 98, 7388, 11762, 20510, 21968, 24884, 26342, 35090, 16142, 17600, 20516, 21974, 29264, 30722, 33638, 35096, 1606, 7438, 10354, 11812, 14728, 20560, 23476, 38056] → 0 ∈ Nat.digits 3 (2 ^ n)

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a004642_R1_H1_R1_H1_R1.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 40
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_oeis_a004642_R1_H1_R1_H1_R1_H2_R1

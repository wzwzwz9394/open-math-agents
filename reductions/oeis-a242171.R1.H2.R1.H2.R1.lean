import OMAReductions.R_oeis_a242171_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a242171.R1.H2.R1 at n = 1025; the finite range is checked by computation. -/

namespace OMA.R_oeis_a242171_R1_H2_R1_H2_R1

open OMA.R_oeis_a242171_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 1000 < n → n ≤ 1025 → (Nat.gcd (numDerangements n / (n-1)) (∏ k ∈ Finset.Ico 5 (n-3), numDerangements k / (k-1)))^4 ≤ numDerangements n / (n-1)

def H2 : Prop := ∀ n : ℕ, 1025 < n → (Nat.gcd (numDerangements n / (n-1)) (∏ k ∈ Finset.Ico 5 (n-3), numDerangements k / (k-1)))^4 ≤ numDerangements n / (n-1)

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a242171_R1_H2_R1.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 1025
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_oeis_a242171_R1_H2_R1_H2_R1

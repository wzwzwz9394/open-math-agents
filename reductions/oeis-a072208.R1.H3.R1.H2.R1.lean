import OMAReductions.R_oeis_a072208_R1_H3_R1
import Mathlib

/-! Threshold split of H2 of oeis-a072208.R1.H3.R1 at k = 11025; the finite range is checked by computation. -/

namespace OMA.R_oeis_a072208_R1_H3_R1_H2_R1

open OMA.R_oeis_a072208_R1_H3_R1

def H1 : Prop := ∀ k : ℕ, 11000 < k → k ≤ 11025 → (Nat.digits 10 ((Nat.factorial k / 10 ^ (k / 4)) % 10 ^ 1024)).count 8 ≤ 54 → (Nat.digits 10 (Nat.factorial k)).count 8 ≠ 54

def H2 : Prop := ∀ k : ℕ, 11025 < k → (Nat.digits 10 ((Nat.factorial k / 10 ^ (k / 4)) % 10 ^ 1024)).count 8 ≤ 54 → (Nat.digits 10 (Nat.factorial k)).count 8 ≠ 54

theorem H1_holds : H1 := by
  intro k hlo hhi
  interval_cases k <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a072208_R1_H3_R1.H2 := by
  intro hA hB k hlo
  by_cases hle : k ≤ 11025
  · exact hA k (by omega) hle
  · exact hB k (by omega)

end OMA.R_oeis_a072208_R1_H3_R1_H2_R1

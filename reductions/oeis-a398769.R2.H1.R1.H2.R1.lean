import OMAReductions.R_oeis_a398769_R2_H1_R1
import Mathlib

/-! Threshold split of H2 of oeis-a398769.R2.H1.R1 at k = 325; the finite range is checked by computation. -/

namespace OMA.R_oeis_a398769_R2_H1_R1_H2_R1

open OMA.R_oeis_a398769_R2_H1_R1

def H1 : Prop := ∀ k : ℕ, 300 < k → k ≤ 325 → k % 2 = 1 → (Nat.digits 10 k).prod * (Nat.digits 10 k).sum ∣ k → 5 ∈ Nat.digits 10 k → 1 ∈ Nat.digits 10 k

def H2 : Prop := ∀ k : ℕ, 325 < k → k % 2 = 1 → (Nat.digits 10 k).prod * (Nat.digits 10 k).sum ∣ k → 5 ∈ Nat.digits 10 k → 1 ∈ Nat.digits 10 k

theorem H1_holds : H1 := by
  intro k hlo hhi
  interval_cases k <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a398769_R2_H1_R1.H2 := by
  intro hA hB k hlo
  by_cases hle : k ≤ 325
  · exact hA k (by omega) hle
  · exact hB k (by omega)

end OMA.R_oeis_a398769_R2_H1_R1_H2_R1

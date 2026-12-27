import OMAReductions.R_oeis_a363097_R1
import Mathlib

/-! Threshold split of H2 of oeis-a363097.R1 at k = 27; the finite range is checked by computation. -/

namespace OMA.R_oeis_a363097_R1_H2_R1

open OMA.R_oeis_a363097_R1
open OMA.S_oeis_a363097
open OMA.S_oeis_a363097 (a)

def H1 : Prop := ∀ k : ℕ, 2 < k → k ≤ 27 → Odd (a k) → 4 * (a k).totient < a k → k + 1 < 4 * (a k).totient

def H2 : Prop := ∀ k : ℕ, 27 < k → Odd (a k) → 4 * (a k).totient < a k → k + 1 < 4 * (a k).totient

theorem H1_holds : H1 := by
  intro k hlo hhi
  interval_cases k <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a363097_R1.H2 := by
  intro hA hB k hlo
  by_cases hle : k ≤ 27
  · exact hA k (by omega) hle
  · exact hB k (by omega)

end OMA.R_oeis_a363097_R1_H2_R1

import OMAReductions.R_oeis_a261302_R2_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a261302.R2.H2.R1.H2.R1 at n = 425; the finite range is checked by computation. -/

namespace OMA.R_oeis_a261302_R2_H2_R1_H2_R1_H2_R1

open OMA.R_oeis_a261302_R2_H2_R1_H2_R1
open OMA.S_oeis_a261302 (a)

def H1 : Prop := ∀ n : ℕ, 400 < n → n ≤ 425 → 3 ≤ a n → 2 * n + 1 < a n ^ 2 → 3 * a n ≤ 2 * n + 1 → a (n - 1) = a n + 1 → Nat.gcd (a (n - 1)) (2 * (n - 1) + 1) = 1 → ¬ a n ∣ (2 * n + 1)

def H2 : Prop := ∀ n : ℕ, 425 < n → 3 ≤ a n → 2 * n + 1 < a n ^ 2 → 3 * a n ≤ 2 * n + 1 → a (n - 1) = a n + 1 → Nat.gcd (a (n - 1)) (2 * (n - 1) + 1) = 1 → ¬ a n ∣ (2 * n + 1)

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a261302_R2_H2_R1_H2_R1.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 425
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_oeis_a261302_R2_H2_R1_H2_R1_H2_R1

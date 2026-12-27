import OMAReductions.R_oeis_a186254_R1_H2_R1_H1_R1
import Mathlib

/-! Threshold split of H2 of oeis-a186254.R1.H2.R1.H1.R1 at n = 327; the finite range is checked by computation. -/

namespace OMA.R_oeis_a186254_R1_H2_R1_H1_R1_H2_R1

open OMA.R_oeis_a186254_R1_H2_R1_H1_R1
open OMA.S_oeis_a186254
open OMA.S_oeis_a186254

def H1 : Prop := ∀ n : ℕ, 302 < n → n ≤ 327 → u 2 n = 0 → u 2 (n - 1) ≠ 0 → Nat.gcd (u 2 (n - 1)) (2 * n - 1) ≠ 1 → (2 * n + 1).Prime

def H2 : Prop := ∀ n : ℕ, 327 < n → u 2 n = 0 → u 2 (n - 1) ≠ 0 → Nat.gcd (u 2 (n - 1)) (2 * n - 1) ≠ 1 → (2 * n + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a186254_R1_H2_R1_H1_R1.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 327
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_oeis_a186254_R1_H2_R1_H1_R1_H2_R1

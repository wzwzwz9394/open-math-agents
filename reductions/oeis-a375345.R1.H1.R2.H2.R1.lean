import OMAReductions.R_oeis_a375345_R1_H1_R2
import Mathlib

/-! Threshold split of H2 of oeis-a375345.R1.H1.R2 at n = 152; the finite range is checked by computation. -/

namespace OMA.R_oeis_a375345_R1_H1_R2_H2_R1

open OMA.R_oeis_a375345_R1_H1_R2
open OMA.S_oeis_a375345

def H1 : Prop := ∀ n : ℕ, 127 < n → n ≤ 152 → 8 * a375345 n ≤ 8 * (b n (n / 3) + (n - 1 - n / 3)) + n

def H2 : Prop := ∀ n : ℕ, 152 < n → 8 * a375345 n ≤ 8 * (b n (n / 3) + (n - 1 - n / 3)) + n

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a375345_R1_H1_R2.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 152
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_oeis_a375345_R1_H1_R2_H2_R1

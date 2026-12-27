import OMAReductions.R_oeis_a088054_R1
import Mathlib

/-! Threshold split of H2 of oeis-a088054.R1 at n = 29; the finite range is checked by computation. -/

namespace OMA.R_oeis_a088054_R1_H2_R1

open OMA.R_oeis_a088054_R1
open OMA.S_oeis_a088054

def H1 : Prop := ∀ n : ℕ, 4 < n → n ≤ 29 → Odd n → ¬ (n + 2).Prime → (n.factorial - 1).Prime → ¬ (n.factorial + 1).Prime

def H2 : Prop := ∀ n : ℕ, 29 < n → Odd n → ¬ (n + 2).Prime → (n.factorial - 1).Prime → ¬ (n.factorial + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a088054_R1.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 29
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_oeis_a088054_R1_H2_R1

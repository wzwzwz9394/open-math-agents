import OMAReductions.R_oeis_a084562_R2_H3_R1
import Mathlib

/-! Threshold split of H2 of oeis-a084562.R2.H3.R1 at n = 325; the finite range is checked by computation. -/

namespace OMA.R_oeis_a084562_R2_H3_R1_H2_R1

open OMA.R_oeis_a084562_R2_H3_R1

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 325 → Even n → 20000 < n → 3 ≤ OMA.S_oeis_a084562.numPartitions n

def H2 : Prop := ∀ n : ℕ, 325 < n → Even n → 20000 < n → 3 ≤ OMA.S_oeis_a084562.numPartitions n

theorem H1_holds : H1 := by
  intro n hlo hhi
  intros
  omega

theorem main : H1 → H2 → OMA.R_oeis_a084562_R2_H3_R1.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 325
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_oeis_a084562_R2_H3_R1_H2_R1

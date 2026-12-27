import OMAReductions.R_oeis_a039986_R1_H3_R1
import Mathlib

/-! Threshold split of H2 of oeis-a039986.R1.H3.R1 at p = 325; the finite range is checked by computation. -/

namespace OMA.R_oeis_a039986_R1_H3_R1_H2_R1

open OMA.R_oeis_a039986_R1_H3_R1
open OMA.S_oeis_a039986

def H1 : Prop := ∀ p : ℕ, 300 < p → p ≤ 325 → 10 ^ 8 ≤ p → InA039986 p → (Nat.digits 10 p).toFinset.card < 4

def H2 : Prop := ∀ p : ℕ, 325 < p → 10 ^ 8 ≤ p → InA039986 p → (Nat.digits 10 p).toFinset.card < 4

theorem H1_holds : H1 := by
  intro p hlo hhi
  interval_cases p <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a039986_R1_H3_R1.H2 := by
  intro hA hB p hlo
  by_cases hle : p ≤ 325
  · exact hA p (by omega) hle
  · exact hB p (by omega)

end OMA.R_oeis_a039986_R1_H3_R1_H2_R1

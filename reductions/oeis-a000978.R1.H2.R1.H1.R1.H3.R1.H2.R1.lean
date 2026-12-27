import OMAReductions.R_oeis_a000978_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-! Threshold split of H2 of oeis-a000978.R1.H2.R1.H1.R1.H3.R1 at p = 325; the finite range is checked by computation. -/

namespace OMA.R_oeis_a000978_R1_H2_R1_H1_R1_H3_R1_H2_R1

open OMA.R_oeis_a000978_R1_H2_R1_H1_R1_H3_R1
open OMA.S_oeis_a000978

def H1 : Prop := ∀ p : ℕ, 300 < p → p ≤ 325 → p.Prime → 79 ≤ p → p % 4 = 3 → S (W p) (p - 1) = S (W p) 0 → ¬ (W p).Prime → 2 * p ∣ (W p).minFac - 1 → (W p).minFac % 8 = 1 → S (W p).minFac (p - 1) = S (W p).minFac 0 → (W p).minFac ^ 2 ≤ W p → False

def H2 : Prop := ∀ p : ℕ, 325 < p → p.Prime → 79 ≤ p → p % 4 = 3 → S (W p) (p - 1) = S (W p) 0 → ¬ (W p).Prime → 2 * p ∣ (W p).minFac - 1 → (W p).minFac % 8 = 1 → S (W p).minFac (p - 1) = S (W p).minFac 0 → (W p).minFac ^ 2 ≤ W p → False

theorem H1_holds : H1 := by
  intro p hlo hhi
  interval_cases p <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a000978_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro hA hB p hlo
  by_cases hle : p ≤ 325
  · exact hA p (by omega) hle
  · exact hB p (by omega)

end OMA.R_oeis_a000978_R1_H2_R1_H1_R1_H3_R1_H2_R1

import OMAReductions.R_oeis_a001013_R2_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a001013.R2.H2.R1 at a = 25; the finite range is checked by computation. -/

namespace OMA.R_oeis_a001013_R2_H2_R1_H2_R1

open OMA.R_oeis_a001013_R2_H2_R1
open OMA.S_oeis_a001013

def H1 : Prop := ∀ a : ℕ, 0 < a → a ≤ 25 → ¬ IsPrimePow (16*a) → ¬ IsPrimePow (16*a-1) → (7 : ℕ).factorial ∣ (16*a)*(16*a-1) → IsJordanPolya ((16*a)*(16*a-1)) → IsJordanPolya (16*a)

def H2 : Prop := ∀ a : ℕ, 25 < a → ¬ IsPrimePow (16*a) → ¬ IsPrimePow (16*a-1) → (7 : ℕ).factorial ∣ (16*a)*(16*a-1) → IsJordanPolya ((16*a)*(16*a-1)) → IsJordanPolya (16*a)

theorem H1_holds : H1 := by
  intro a hlo hhi
  interval_cases a <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a001013_R2_H2_R1.H2 := by
  intro hA hB a hlo
  by_cases hle : a ≤ 25
  · exact hA a (by omega) hle
  · exact hB a (by omega)

end OMA.R_oeis_a001013_R2_H2_R1_H2_R1

import OMAReductions.R_oeis_a056777_R1_H2_R1_H1_R1
import Mathlib

/-! Threshold split of H2 of oeis-a056777.R1.H2.R1.H1.R1 at v = 326; the finite range is checked by computation. -/

namespace OMA.R_oeis_a056777_R1_H2_R1_H1_R1_H2_R1

open OMA.R_oeis_a056777_R1_H2_R1_H1_R1
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop := ∀ v : ℕ, 301 < v → v ≤ 326 → Odd v → ¬ IsPrimePow v → v.totient * sigma 1 v + 4*v + 12 ≤ v^2 → (v+6).totient = v.totient+12 → sigma 1 (v+6) = sigma 1 v+4 → False

def H2 : Prop := ∀ v : ℕ, 326 < v → Odd v → ¬ IsPrimePow v → v.totient * sigma 1 v + 4*v + 12 ≤ v^2 → (v+6).totient = v.totient+12 → sigma 1 (v+6) = sigma 1 v+4 → False

theorem H1_holds : H1 := by
  intro v hlo hhi
  interval_cases v <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a056777_R1_H2_R1_H1_R1.H2 := by
  intro hA hB v hlo
  by_cases hle : v ≤ 326
  · exact hA v (by omega) hle
  · exact hB v (by omega)

end OMA.R_oeis_a056777_R1_H2_R1_H1_R1_H2_R1

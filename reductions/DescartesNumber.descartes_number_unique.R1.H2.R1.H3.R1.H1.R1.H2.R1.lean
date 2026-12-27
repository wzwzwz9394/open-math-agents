import OMAReductions.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-! Threshold split of H2 of DescartesNumber.descartes_number_unique.R1.H2.R1.H3.R1.H1.R1 at m = 325; the finite range is checked by computation. -/

namespace OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H3_R1_H1_R1_H2_R1

open OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H3_R1_H1_R1
open ArithmeticFunction Finset DescartesNumber

def H1 : Prop := ∀ m : ℕ, 300 < m → m ≤ 325 → IsDescartesFactorization m 9 → IsSquare m → ¬ 3 ∣ m → 5 ∣ m → 5 * sigma 1 m = 9 * m → 9 ∣ sigma 1 m → ¬ 27 ∣ sigma 1 m → 6 ≤ m.primeFactors.card → 2613444058225 ≤ m → False

def H2 : Prop := ∀ m : ℕ, 325 < m → IsDescartesFactorization m 9 → IsSquare m → ¬ 3 ∣ m → 5 ∣ m → 5 * sigma 1 m = 9 * m → 9 ∣ sigma 1 m → ¬ 27 ∣ sigma 1 m → 6 ≤ m.primeFactors.card → 2613444058225 ≤ m → False

theorem H1_holds : H1 := by
  intro m hlo hhi
  intros
  omega

theorem main : H1 → H2 → OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro hA hB m hlo
  by_cases hle : m ≤ 325
  · exact hA m (by omega) hle
  · exact hB m (by omega)

end OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H3_R1_H1_R1_H2_R1

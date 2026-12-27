import OMAReductions.R_oeis_a364654_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a364654.R1.H2.R1.H2.R1 at t = 350; the finite range is checked by computation. -/

namespace OMA.R_oeis_a364654_R1_H2_R1_H2_R1_H2_R1

open OMA.R_oeis_a364654_R1_H2_R1_H2_R1
open OMA.S_oeis_a364654

def H1 : Prop := ∀ t : ℕ, 325 < t → t ≤ 350 → 29 ∣ t → t % 43 ∈ ([0, 2, 12, 14, 29, 31, 41] : List ℕ) → t % 49 ∈ ([12, 17, 20, 29, 32, 37] : List ℕ) → IsTerm t → ¬ IsTerm (3*t)

def H2 : Prop := ∀ t : ℕ, 350 < t → 29 ∣ t → t % 43 ∈ ([0, 2, 12, 14, 29, 31, 41] : List ℕ) → t % 49 ∈ ([12, 17, 20, 29, 32, 37] : List ℕ) → IsTerm t → ¬ IsTerm (3*t)

theorem H1_holds : H1 := by
  intro t hlo hhi
  interval_cases t <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a364654_R1_H2_R1_H2_R1.H2 := by
  intro hA hB t hlo
  by_cases hle : t ≤ 350
  · exact hA t (by omega) hle
  · exact hB t (by omega)

end OMA.R_oeis_a364654_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_mo_299705_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of mo-299705.R1.H1.R1.H2.R1 at m = 325; the finite range is checked by computation. -/

namespace OMA.R_mo_299705_R1_H1_R1_H2_R1_H2_R1

open OMA.R_mo_299705_R1_H1_R1_H2_R1

def H1 : Prop := ∀ m : ℕ, 300 < m → m ≤ 325 → m % 4 = 0 → m % 20 ≠ 8 → m % 42 ≠ 4 → m % 42 ≠ 16 → m % 42 ≠ 22 → m % 42 ≠ 30 → m % 110 ≠ 40 → m % 110 ≠ 64 → m % 156 ≠ 30 → m % 156 ≠ 44 → m % 156 ≠ 108 → m % 272 ≠ 96 → m % 272 ≠ 108 → m % 272 ≠ 244 → m % 272 ≠ 252 → m % 8 = 4 → ¬ (OMA.S_mo_299705.f m).Prime

def H2 : Prop := ∀ m : ℕ, 325 < m → m % 4 = 0 → m % 20 ≠ 8 → m % 42 ≠ 4 → m % 42 ≠ 16 → m % 42 ≠ 22 → m % 42 ≠ 30 → m % 110 ≠ 40 → m % 110 ≠ 64 → m % 156 ≠ 30 → m % 156 ≠ 44 → m % 156 ≠ 108 → m % 272 ≠ 96 → m % 272 ≠ 108 → m % 272 ≠ 244 → m % 272 ≠ 252 → m % 8 = 4 → ¬ (OMA.S_mo_299705.f m).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi
  interval_cases m <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_mo_299705_R1_H1_R1_H2_R1.H2 := by
  intro hA hB m hlo
  by_cases hle : m ≤ 325
  · exact hA m (by omega) hle
  · exact hB m (by omega)

end OMA.R_mo_299705_R1_H1_R1_H2_R1_H2_R1

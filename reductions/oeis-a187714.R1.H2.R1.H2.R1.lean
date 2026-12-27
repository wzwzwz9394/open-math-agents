import OMAReductions.R_oeis_a187714_R1_H2_R1
import Mathlib

open OMA.S_oeis_a187714

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a187714_R1_H2_R1_H2_R1

def H1 : Prop := ∀ m : ℕ, 3574347584857104403 ≤ m → m < 7148695169714208807 → 3 ∣ m → m % 4 = 3 → m = 3574347584857104411 → ¬ IsRiesel m
def H2 : Prop := ∀ m : ℕ, 3574347584857104403 ≤ m → m < 7148695169714208807 → 3 ∣ m → m % 4 = 3 → m ≠ 3574347584857104411 → ¬ IsRiesel m
theorem main : H1 → H2 → OMA.R_oeis_a187714_R1_H2_R1.H2 := by
  intro hA hB m
  intro h1
  intro h2
  intro h3
  intro h4
  by_cases h : m = 3574347584857104411
  · exact hA m h1 h2 h3 h4 h
  · exact hB m h1 h2 h3 h4 h
end OMA.R_oeis_a187714_R1_H2_R1_H2_R1

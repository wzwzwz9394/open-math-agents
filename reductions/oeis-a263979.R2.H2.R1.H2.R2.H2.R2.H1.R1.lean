import OMAReductions.R_oeis_a263979_R2_H2_R1_H2_R2_H2_R2

/-!
Split H1 at t = 0.
-/

namespace OMA.R_oeis_a263979_R2_H2_R1_H2_R2_H2_R2_H1_R1

open Finset MeasureTheory
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ t : ℝ, t ≤ 0 → 8000000000 ≤ t →
    |(∑ p ∈ Icc 0 ⌊t⌋₊, if p.Prime ∧ p % 4 = 1 then 2 * Real.log p else 0) - t| ≤ t / 8000

def H2 : Prop :=
  ∀ t : ℝ, 0 < t → 8000000000 ≤ t →
    |(∑ p ∈ Icc 0 ⌊t⌋₊, if p.Prime ∧ p % 4 = 1 then 2 * Real.log p else 0) - t| ≤ t / 8000

theorem main : H1 → H2 → OMA.R_oeis_a263979_R2_H2_R1_H2_R2_H2_R2.H1 := by
  intro h1 h2 t
  rcases le_or_gt t 0 with hle | hgt
  · exact h1 t hle
  · exact h2 t hgt

end OMA.R_oeis_a263979_R2_H2_R1_H2_R2_H2_R2_H1_R1

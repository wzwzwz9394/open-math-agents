import OMAReductions.R_Erdos1083_erdos_1083_R1_H2_R2

/-!
Split H1 at ε = 0.
-/

namespace OMA.R_Erdos1083_erdos_1083_R1_H2_R2_H1_R1

open Filter
open scoped EuclideanGeometry

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∀ᶠ n : ℕ in atTop,
    (n : ℝ) ^ ((2 : ℝ) / 4 - ε) ≤ (minimalDistinctDistances (ℝ^4) n : ℝ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∀ᶠ n : ℕ in atTop,
    (n : ℝ) ^ ((2 : ℝ) / 4 - ε) ≤ (minimalDistinctDistances (ℝ^4) n : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos1083_erdos_1083_R1_H2_R2.H1 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_Erdos1083_erdos_1083_R1_H2_R2_H1_R1

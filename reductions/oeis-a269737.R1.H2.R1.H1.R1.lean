import OMAReductions.R_oeis_a269737_R1_H2_R1

/-!
Split H1 at ε = 0.
-/

namespace OMA.R_oeis_a269737_R1_H2_R1_H1_R1

open Finset Filter OMA.S_oeis_a269737

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
    (∑ j ∈ range N, (gapStep j : ℝ) * ∑ i ∈ range N,
      if j ≤ i then (1 / ((i:ℝ)+1)) / Real.sqrt ((i:ℝ)+1) else 0)
    ≤ ε * ∑ i ∈ range N, (1 / ((i:ℝ)+1))

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
    (∑ j ∈ range N, (gapStep j : ℝ) * ∑ i ∈ range N,
      if j ≤ i then (1 / ((i:ℝ)+1)) / Real.sqrt ((i:ℝ)+1) else 0)
    ≤ ε * ∑ i ∈ range N, (1 / ((i:ℝ)+1))

theorem main : H1 → H2 → OMA.R_oeis_a269737_R1_H2_R1.H1 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_oeis_a269737_R1_H2_R1_H1_R1

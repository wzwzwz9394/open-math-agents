import OMAReductions.R_Erdos1030_erdos_1030_R2_H1_R1

/-!
Split H1 at ε = 0.
-/

namespace OMA.R_Erdos1030_erdos_1030_R2_H1_R1_H1_R1

open Filter SimpleGraph
open scoped Topology

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∀ᶠ k : ℕ in atTop,
    (1 - ε) * (SimpleGraph.classicalRamsey (k + 1) k : ℝ) ^ 2 ≤
      (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) * (SimpleGraph.classicalRamsey k k : ℝ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∀ᶠ k : ℕ in atTop,
    (1 - ε) * (SimpleGraph.classicalRamsey (k + 1) k : ℝ) ^ 2 ≤
      (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) * (SimpleGraph.classicalRamsey k k : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos1030_erdos_1030_R2_H1_R1.H1 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_Erdos1030_erdos_1030_R2_H1_R1_H1_R1

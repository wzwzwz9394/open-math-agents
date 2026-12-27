import OMAReductions.R_oeis_a276656_R1

/-!
Split H3 at b = 0.
-/

namespace OMA.R_oeis_a276656_R1_H3_R1

open Filter Topology
open OMA.S_oeis_a276656

def H1 : Prop :=
  ∀ b : ℝ, b ≤ 0 → 1 < b → ∀ᶠ n : ℕ in atTop,
    nthZetaImag n / (2 * Real.pi) ≤ b * ((n : ℝ) / Real.log (n : ℝ))

def H2 : Prop :=
  ∀ b : ℝ, 0 < b → 1 < b → ∀ᶠ n : ℕ in atTop,
    nthZetaImag n / (2 * Real.pi) ≤ b * ((n : ℝ) / Real.log (n : ℝ))

theorem main : H1 → H2 → OMA.R_oeis_a276656_R1.H3 := by
  intro h1 h2 b
  rcases le_or_gt b 0 with hle | hgt
  · exact h1 b hle
  · exact h2 b hgt

end OMA.R_oeis_a276656_R1_H3_R1

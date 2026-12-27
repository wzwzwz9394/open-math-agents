import OMAReductions.R_oeis_a276656_R1

/-!
Split H2 at a = 0.
-/

namespace OMA.R_oeis_a276656_R1_H2_R1

open Filter Topology
open OMA.S_oeis_a276656

def H1 : Prop :=
  ∀ a : ℝ, a ≤ 0 → a < 1 → ∀ᶠ n : ℕ in atTop,
    a * ((n : ℝ) / Real.log (n : ℝ)) ≤ nthZetaImag n / (2 * Real.pi)

def H2 : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → ∀ᶠ n : ℕ in atTop,
    a * ((n : ℝ) / Real.log (n : ℝ)) ≤ nthZetaImag n / (2 * Real.pi)

theorem main : H1 → H2 → OMA.R_oeis_a276656_R1.H2 := by
  intro h1 h2 a
  rcases le_or_gt a 0 with hle | hgt
  · exact h1 a hle
  · exact h2 a hgt

end OMA.R_oeis_a276656_R1_H2_R1

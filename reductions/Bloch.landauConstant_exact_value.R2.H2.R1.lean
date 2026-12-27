import OMAReductions.R_Bloch_landauConstant_exact_value_R2

/-!
Split H2 at B = 0.
-/

namespace OMA.R_Bloch_landauConstant_exact_value_R2_H2_R1

open Metric Set Filter Complex Polynomial
open scoped BigOperators NNReal ENNReal Pointwise Topology

def H1 : Prop :=
  ∀ B : ℝ, B ≤ 0 → B < Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6) →
    ∀ p : ℂ[X], p.coeff 1 = 1 →
      (∀ j, ∃ x y : ℚ, p.coeff j = (x : ℂ) + (y : ℂ)*Complex.I) →
      ∃ c : ℂ, ball c B ⊆ p.eval '' ball (0 : ℂ) 1

def H2 : Prop :=
  ∀ B : ℝ, 0 < B → B < Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6) →
    ∀ p : ℂ[X], p.coeff 1 = 1 →
      (∀ j, ∃ x y : ℚ, p.coeff j = (x : ℂ) + (y : ℂ)*Complex.I) →
      ∃ c : ℂ, ball c B ⊆ p.eval '' ball (0 : ℂ) 1

theorem main : H1 → H2 → OMA.R_Bloch_landauConstant_exact_value_R2.H2 := by
  intro h1 h2 B
  rcases le_or_gt B 0 with hle | hgt
  · exact h1 B hle
  · exact h2 B hgt

end OMA.R_Bloch_landauConstant_exact_value_R2_H2_R1

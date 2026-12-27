import OMAReductions.R_OeisA38098_conjecture1_R1_H2_R1

/-!
Split H2 at T = 0.
-/

namespace OMA.R_OeisA38098_conjecture1_R1_H2_R1_H2_R1

open Real

def H1 : Prop :=
  ∀ T : ℝ, T ≤ 0 → 2 ≤ T → T ≤ 100 →
    |(∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) -
      (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8)| <
      0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588

def H2 : Prop :=
  ∀ T : ℝ, 0 < T → 2 ≤ T → T ≤ 100 →
    |(∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) -
      (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8)| <
      0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588

theorem main : H1 → H2 → OMA.R_OeisA38098_conjecture1_R1_H2_R1.H2 := by
  intro h1 h2 T
  rcases le_or_gt T 0 with hle | hgt
  · exact h1 T hle
  · exact h2 T hgt

end OMA.R_OeisA38098_conjecture1_R1_H2_R1_H2_R1

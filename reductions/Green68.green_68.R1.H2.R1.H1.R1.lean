import OMAReductions.R_Green68_green_68_R1_H2_R1

/-!
Split H1 at ε = 0.
-/

namespace OMA.R_Green68_green_68_R1_H2_R1_H1_R1

open Green68

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ε < 1 → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost 2 A →
      ε * p < (A.card : ℝ) ∧ (A.card : ℝ) ≤ (1 : ℝ) / 2 * p →
        ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ 3 ∧
          (numOffCurve F A : ℝ) ≤ ε * p

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ε < 1 → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost 2 A →
      ε * p < (A.card : ℝ) ∧ (A.card : ℝ) ≤ (1 : ℝ) / 2 * p →
        ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ 3 ∧
          (numOffCurve F A : ℝ) ≤ ε * p

theorem main : H1 → H2 → OMA.R_Green68_green_68_R1_H2_R1.H1 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_Green68_green_68_R1_H2_R1_H1_R1

import OMAReductions.R_Bugeaud08_problem_10_8_R1_H2_R1

/-!
Split H2 at ξ = 0.
-/

namespace OMA.R_Bugeaud08_problem_10_8_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (ξ : ℝ), ξ ≤ 0 → ∀ (p : ℕ), 0 ≤ ξ → ξ < 1 → p.Prime →
    (∃ k : ℕ, 1 ≤ k ∧ ∀ q : ℕ, 1 ≤ q → 1 ≤ (k : ℝ) * ((q : ℝ) * distToNearestInt (q * ξ))) →
    ∀ m : ℕ, 1 ≤ m → ∃ q : ℕ, 1 ≤ q ∧
      (m : ℝ) * ((q : ℝ) * ((padicNorm p q : ℚ) : ℝ) * distToNearestInt (q * ξ)) < 1

def H2 : Prop :=
  ∀ (ξ : ℝ), 0 < ξ → ∀ (p : ℕ), 0 ≤ ξ → ξ < 1 → p.Prime →
    (∃ k : ℕ, 1 ≤ k ∧ ∀ q : ℕ, 1 ≤ q → 1 ≤ (k : ℝ) * ((q : ℝ) * distToNearestInt (q * ξ))) →
    ∀ m : ℕ, 1 ≤ m → ∃ q : ℕ, 1 ≤ q ∧
      (m : ℝ) * ((q : ℝ) * ((padicNorm p q : ℚ) : ℝ) * distToNearestInt (q * ξ)) < 1

theorem main : H1 → H2 → OMA.R_Bugeaud08_problem_10_8_R1_H2_R1.H2 := by
  intro h1 h2 ξ
  rcases le_or_gt ξ 0 with hle | hgt
  · exact h1 ξ hle
  · exact h2 ξ hgt

end OMA.R_Bugeaud08_problem_10_8_R1_H2_R1_H2_R1

import OMAReductions.R_RiemannZetaValues_irrational_seven_R1

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_RiemannZetaValues_irrational_seven_R1_H2_R1

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∃ (p : ℤ) (q : ℕ),
    0 < |(q : ℝ) * (∑' n : ℕ, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 7) - (p : ℝ)| ∧
    |(q : ℝ) * (∑' n : ℕ, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 7) - (p : ℝ)| < ε

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∃ (p : ℤ) (q : ℕ),
    0 < |(q : ℝ) * (∑' n : ℕ, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 7) - (p : ℝ)| ∧
    |(q : ℝ) * (∑' n : ℕ, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 7) - (p : ℝ)| < ε

theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_seven_R1.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_RiemannZetaValues_irrational_seven_R1_H2_R1

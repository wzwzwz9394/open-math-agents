import OMAReductions.R_OeisA2407_conjecture_R2

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_OeisA2407_conjecture_R2_H2_R1

open scoped ArithmeticFunction ArithmeticFunction.Moebius BigOperators

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∀ N : ℕ, ∃ B ≥ N,
    0 ≤ ε * B +
      ∑ k ∈ Finset.Ico B (2 * B),
        ∑ d ∈ (3 * k * (k + 1) + 1).divisors.filter (fun d => B < d ^ 2),
          -((μ d : ℝ) * Real.log d)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∀ N : ℕ, ∃ B ≥ N,
    0 ≤ ε * B +
      ∑ k ∈ Finset.Ico B (2 * B),
        ∑ d ∈ (3 * k * (k + 1) + 1).divisors.filter (fun d => B < d ^ 2),
          -((μ d : ℝ) * Real.log d)

theorem main : H1 → H2 → OMA.R_OeisA2407_conjecture_R2.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_OeisA2407_conjecture_R2_H2_R1

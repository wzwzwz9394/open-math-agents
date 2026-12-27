import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε →
    ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧
      ∀ (N : ℕ) (V T : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
        2 ≤ N → T₀ ≤ T → (N : ℝ) < T → 0 < V →
        2 * (N : ℝ) ^ (7 / 5 : ℝ) < V ^ 2 → V ≤ (N : ℝ) →
        (∀ n, ‖b n‖ ≤ 1) →
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) →
        (∀ x ∈ W, 0 ≤ x ∧ x ≤ T) →
        (∀ t ∈ W, V ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), b n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖) →
        (W.card : ℝ) ≤ C * T ^ ε *
          ((N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ) +
            (N : ℝ) ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ) +
            T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ))

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε →
    ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧
      ∀ (N : ℕ) (V T : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
        2 ≤ N → T₀ ≤ T → (N : ℝ) < T → 0 < V →
        2 * (N : ℝ) ^ (7 / 5 : ℝ) < V ^ 2 → V ≤ (N : ℝ) →
        (∀ n, ‖b n‖ ≤ 1) →
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) →
        (∀ x ∈ W, 0 ≤ x ∧ x ≤ T) →
        (∀ t ∈ W, V ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), b n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖) →
        (W.card : ℝ) ≤ C * T ^ ε *
          ((N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ) +
            (N : ℝ) ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ) +
            T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ))

theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1

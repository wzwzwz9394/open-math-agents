import OMAReductions.R_DensityHypothesis_density_hypothesis_zeta_zeros_R3

/-!
Split H2 at δ = 0.
-/

namespace OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R3_H2_R1

def H1 : Prop :=
  ∀ δ : ℝ, δ ≤ 0 → 0 < δ →
    ∃ B : ℝ, 0 < B ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → 2 ≤ T →
      ∃ a : ℕ → ℂ, ∀ S : Finset ℂ,
      (∀ s ∈ S, σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T) →
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s.im - t.im|) →
      (∑ s ∈ S, ‖1 - ((s - 1) / s) * riemannZeta s *
        (∑ n ∈ Finset.range ⌊T⌋₊, a n / ((n : ℂ) + 1) ^ s)‖ ^ 2) ≤
        B * T ^ (2 * (1 - σ) + δ)

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → 0 < δ →
    ∃ B : ℝ, 0 < B ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → 2 ≤ T →
      ∃ a : ℕ → ℂ, ∀ S : Finset ℂ,
      (∀ s ∈ S, σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T) →
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s.im - t.im|) →
      (∑ s ∈ S, ‖1 - ((s - 1) / s) * riemannZeta s *
        (∑ n ∈ Finset.range ⌊T⌋₊, a n / ((n : ℂ) + 1) ^ s)‖ ^ 2) ≤
        B * T ^ (2 * (1 - σ) + δ)

theorem main : H1 → H2 → OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R3.H2 := by
  intro h1 h2 δ
  rcases le_or_gt δ 0 with hle | hgt
  · exact h1 δ hle
  · exact h2 δ hgt

end OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R3_H2_R1

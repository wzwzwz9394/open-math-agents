import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1

/-!
Split H2 at q = 0.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H2_R1

open Complex Set Finset
open scoped BigOperators Interval ComplexConjugate
open Complex Finset Filter
open scoped BigOperators
open Complex Filter Set MeasureTheory Asymptotics Finset PhragmenLindelof MeromorphicOn
open scoped BigOperators Topology ArithmeticFunction.Moebius ComplexOrder
open Complex Filter Asymptotics Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ q : ℚ, q ≤ 0 → 4 / 5 ≤ q → q < 1 → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K,
      (Complex.zeroCountOn riemannZeta
        {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧
          (2 : ℝ) ^ k < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 1)} : ℝ) ≤
        C * ((2 : ℝ) ^ k) ^ (3 * (1 - (q : ℝ)) / (3 * (q : ℝ) - 1) + δ)

def H2 : Prop :=
  ∀ q : ℚ, 0 < q → 4 / 5 ≤ q → q < 1 → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K,
      (Complex.zeroCountOn riemannZeta
        {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧
          (2 : ℝ) ^ k < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 1)} : ℝ) ≤
        C * ((2 : ℝ) ^ k) ^ (3 * (1 - (q : ℝ)) / (3 * (q : ℝ) - 1) + δ)

theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1.H2 := by
  intro h1 h2 q
  rcases le_or_gt q 0 with hle | hgt
  · exact h1 q hle
  · exact h2 q hgt

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H2_R1

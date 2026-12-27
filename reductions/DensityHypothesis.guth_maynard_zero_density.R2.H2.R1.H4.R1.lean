import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1

/-!
Split H4 at q = 0.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H4_R1

open Complex Set Finset
open scoped BigOperators Interval ComplexConjugate
open Complex Finset Filter
open scoped BigOperators
open Complex Filter Set MeasureTheory Asymptotics Finset PhragmenLindelof MeromorphicOn
open scoped BigOperators Topology ArithmeticFunction.Moebius ComplexOrder
open Complex Filter Asymptotics Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ q : ℚ, q ≤ 0 → 7 / 10 < q → q < 4 / 5 → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K,
      (Complex.zeroCountOn riemannZeta
        {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧
          (2 : ℝ) ^ k < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 1) ∧
          ∀ j : ℕ, ((2 : ℝ) ^ k) ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j →
            (2 : ℝ) ^ j ≤ ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) * (Real.log ((2 : ℝ) ^ k)) ^ 2 →
            ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
              ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * ((2 : ℝ) ^ k) ^ (1 / 100 : ℝ)),
                (ArithmeticFunction.moebius d : ℂ)) *
                (Real.exp (-(n : ℝ) / ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ)) : ℂ)) *
              (n : ℂ) ^ (-z)‖ < 1 / (3 * Real.log ((2 : ℝ) ^ k))} : ℝ) ≤
        C * ((2 : ℝ) ^ k) ^ (2 - 2 * (q : ℝ) + δ)

def H2 : Prop :=
  ∀ q : ℚ, 0 < q → 7 / 10 < q → q < 4 / 5 → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K,
      (Complex.zeroCountOn riemannZeta
        {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧
          (2 : ℝ) ^ k < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 1) ∧
          ∀ j : ℕ, ((2 : ℝ) ^ k) ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j →
            (2 : ℝ) ^ j ≤ ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) * (Real.log ((2 : ℝ) ^ k)) ^ 2 →
            ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
              ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * ((2 : ℝ) ^ k) ^ (1 / 100 : ℝ)),
                (ArithmeticFunction.moebius d : ℂ)) *
                (Real.exp (-(n : ℝ) / ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ)) : ℂ)) *
              (n : ℂ) ^ (-z)‖ < 1 / (3 * Real.log ((2 : ℝ) ^ k))} : ℝ) ≤
        C * ((2 : ℝ) ^ k) ^ (2 - 2 * (q : ℝ) + δ)

theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1.H4 := by
  intro h1 h2 q
  rcases le_or_gt q 0 with hle | hgt
  · exact h1 q hle
  · exact h2 q hgt

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H4_R1

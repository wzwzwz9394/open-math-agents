import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1

/-!
Split H1 at w = 0.
-/

namespace OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H1_R1

open Erdos100
open scoped EuclideanGeometry

def H1 : Prop :=
  ∀ w : ℝ, w ≤ 0 → ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    (∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      ∀ p ∈ A, ∀ q ∈ A, |a * (p 0 - q 0) + b * (p 1 - q 1)| ≤ w) →
    (n : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²)

def H2 : Prop :=
  ∀ w : ℝ, 0 < w → ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    (∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      ∀ p ∈ A, ∀ q ∈ A, |a * (p 0 - q 0) + b * (p 1 - q 1)| ≤ w) →
    (n : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²)

theorem main : H1 → H2 → OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 w
  rcases le_or_gt w 0 with hle | hgt
  · exact h1 w hle
  · exact h2 w hgt

end OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H1_R1

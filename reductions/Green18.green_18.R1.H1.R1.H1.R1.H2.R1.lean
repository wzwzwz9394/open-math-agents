import OMAReductions.R_Green18_green_18_R1_H1_R1_H1_R1

/-!
Split H2 at α = 1.
-/

namespace OMA.R_Green18_green_18_R1_H1_R1_H1_R1_H2_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ α > (0 : ℝ), α ≤ 1 → α ≤ 1 / 2 → ∃ D : ℕ, 2 ≤ D ∧
    ∃ c > (0 : ℝ), ∃ m₀ : ℕ,
      ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (A : Finset (G × G)),
        (∃ a b : G, a * b ≠ b * a) →
        Even (Fintype.card G) →
        (∀ K : Subgroup G, (∀ a b : K, a * b = b * a) → D < K.index) →
        Fintype.card G ≥ m₀ →
        (A.card : ℝ) ≥ α * (Fintype.card G) ^ 2 →
        (Green18.numNaiveCorners A : ℝ) ≥ c * (Fintype.card G) ^ 3

def H2 : Prop :=
  ∀ α > (0 : ℝ), 1 < α → α ≤ 1 / 2 → ∃ D : ℕ, 2 ≤ D ∧
    ∃ c > (0 : ℝ), ∃ m₀ : ℕ,
      ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (A : Finset (G × G)),
        (∃ a b : G, a * b ≠ b * a) →
        Even (Fintype.card G) →
        (∀ K : Subgroup G, (∀ a b : K, a * b = b * a) → D < K.index) →
        Fintype.card G ≥ m₀ →
        (A.card : ℝ) ≥ α * (Fintype.card G) ^ 2 →
        (Green18.numNaiveCorners A : ℝ) ≥ c * (Fintype.card G) ^ 3

theorem main : H1 → H2 → OMA.R_Green18_green_18_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 α hpos
  rcases le_or_gt α 1 with hle | hgt
  · exact h1 α hpos hle
  · exact h2 α hpos hgt

end OMA.R_Green18_green_18_R1_H1_R1_H1_R1_H2_R1

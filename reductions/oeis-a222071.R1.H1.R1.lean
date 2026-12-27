import OMAReductions.R_oeis_a222071_R1

/-!
Split H1 at δ = 0.
-/

namespace OMA.R_oeis_a222071_R1_H1_R1

open OMA.S_oeis_a222071 MeasureTheory Filter

def H1 : Prop :=
  ∀ δ : ℝ, δ ≤ 0 → 0 < δ → ∃ L : ℝ, 0 < L ∧ ∀ G : Finset (EuclideanSpace ℝ (Fin 7)),
    IsSpherePacking 7 (G : Set _) → ∀ a : EuclideanSpace ℝ (Fin 7),
    (∀ x ∈ G, ∀ i, x i ∈ Set.Icc (a i) (a i + L)) →
    (G.card : ℝ) ≤ (1/16 + δ) * L ^ 7

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → 0 < δ → ∃ L : ℝ, 0 < L ∧ ∀ G : Finset (EuclideanSpace ℝ (Fin 7)),
    IsSpherePacking 7 (G : Set _) → ∀ a : EuclideanSpace ℝ (Fin 7),
    (∀ x ∈ G, ∀ i, x i ∈ Set.Icc (a i) (a i + L)) →
    (G.card : ℝ) ≤ (1/16 + δ) * L ^ 7

theorem main : H1 → H2 → OMA.R_oeis_a222071_R1.H1 := by
  intro h1 h2 δ
  rcases le_or_gt δ 0 with hle | hgt
  · exact h1 δ hle
  · exact h2 δ hgt

end OMA.R_oeis_a222071_R1_H1_R1

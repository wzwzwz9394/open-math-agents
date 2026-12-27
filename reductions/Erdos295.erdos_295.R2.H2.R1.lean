import OMAReductions.R_Erdos295_erdos_295_R2

/-!
Split H2 at C = 0.
-/

namespace OMA.R_Erdos295_erdos_295_R2_H2_R1

open Filter Erdos295

def H1 : Prop :=
  ∀ C : ℝ, C ≤ 0 → ∃ B : ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
    (k N : ℝ) - (Real.exp 1 - 1) * N ≤ C →
    ∃ (Y : ℕ) (S : Finset ℕ), N ≤ Y ∧ (∀ y ∈ S, N ≤ y ∧ y ≤ Y) ∧
      (∑ y ∈ S, 1 / (y : ℝ)) = 1 ∧ (S.card : ℝ) ≤ k N + B ∧
      Real.log (3 * (Y : ℝ)) ≤ δ * N

def H2 : Prop :=
  ∀ C : ℝ, 0 < C → ∃ B : ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
    (k N : ℝ) - (Real.exp 1 - 1) * N ≤ C →
    ∃ (Y : ℕ) (S : Finset ℕ), N ≤ Y ∧ (∀ y ∈ S, N ≤ y ∧ y ≤ Y) ∧
      (∑ y ∈ S, 1 / (y : ℝ)) = 1 ∧ (S.card : ℝ) ≤ k N + B ∧
      Real.log (3 * (Y : ℝ)) ≤ δ * N

theorem main : H1 → H2 → OMA.R_Erdos295_erdos_295_R2.H2 := by
  intro h1 h2 C
  rcases le_or_gt C 0 with hle | hgt
  · exact h1 C hle
  · exact h2 C hgt

end OMA.R_Erdos295_erdos_295_R2_H2_R1

import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R2_H1_R1_H1_R1

/-!
Split H1 at ε = 0.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R2_H1_R1_H1_R1_H1_R1

open Filter

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∀ᶠ j : ℕ in atTop,
    ∃ (M : ℕ) (δ : ℝ), M ≤ 4 ^ j ∧
      M ^ 6 ≤ 2 ^ ((Nat.log2 (j + 1)) ^ 100) ∧
      100 ≤ δ * M ∧ (j : ℝ) * (8 * δ) ≤ ε ∧
      ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 M → δ * M < B.card →
        ∃ x ∈ B, ∃ y ∈ B, x < y ∧ 2 * y - x ∈ B

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∀ᶠ j : ℕ in atTop,
    ∃ (M : ℕ) (δ : ℝ), M ≤ 4 ^ j ∧
      M ^ 6 ≤ 2 ^ ((Nat.log2 (j + 1)) ^ 100) ∧
      100 ≤ δ * M ∧ (j : ℝ) * (8 * δ) ≤ ε ∧
      ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 M → δ * M < B.card →
        ∃ x ∈ B, ∃ y ∈ B, x < y ∧ 2 * y - x ∈ B

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R2_H1_R1_H1_R1_H1_R1

import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R1

/-!
Split H1 at γ = 0.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R1_H1_R1

open Filter Real

def H1 : Prop :=
  ∀ γ : ℝ, γ ≤ 0 → 0 < γ → ∀ᶠ N : ℕ in atTop,
    ∀ q : ℕ, (q : ℝ) ≤ 4 * log (N : ℝ) ^ (3 : ℝ) → ∀ c : ℕ → Fin q,
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ (∃ j, ∀ x ∈ A, c x = j) ∧
        (N : ℝ)^2 / exp (log (N : ℝ) ^ γ) <
          (((A ×ˢ Finset.Icc 1 N).filter fun p =>
            p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A).card : ℝ)

def H2 : Prop :=
  ∀ γ : ℝ, 0 < γ → 0 < γ → ∀ᶠ N : ℕ in atTop,
    ∀ q : ℕ, (q : ℝ) ≤ 4 * log (N : ℝ) ^ (3 : ℝ) → ∀ c : ℕ → Fin q,
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ (∃ j, ∀ x ∈ A, c x = j) ∧
        (N : ℝ)^2 / exp (log (N : ℝ) ^ γ) <
          (((A ×ˢ Finset.Icc 1 N).filter fun p =>
            p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R1.H1 := by
  intro h1 h2 γ
  rcases le_or_gt γ 0 with hle | hgt
  · exact h1 γ hle
  · exact h2 γ hgt

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R1_H1_R1

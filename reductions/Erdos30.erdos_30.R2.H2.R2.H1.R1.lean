import OMAReductions.R_Erdos30_erdos_30_R2_H2_R2

/-!
Split H1 at δ = 0.
-/

namespace OMA.R_Erdos30_erdos_30_R2_H2_R2_H1_R1

open Filter

def H1 : Prop :=
  ∀ δ : ℝ, δ ≤ 0 → (21 : ℝ) / 40 < δ → δ ≤ 1 → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n : ℝ) - (n : ℝ) ^ δ / 12 ≤ (p : ℝ)

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → (21 : ℝ) / 40 < δ → δ ≤ 1 → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n : ℝ) - (n : ℝ) ^ δ / 12 ≤ (p : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H2_R2.H1 := by
  intro h1 h2 δ
  rcases le_or_gt δ 0 with hle | hgt
  · exact h1 δ hle
  · exact h2 δ hgt

end OMA.R_Erdos30_erdos_30_R2_H2_R2_H1_R1

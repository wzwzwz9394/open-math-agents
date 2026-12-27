import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1

/-!
Split H1 at δ = 0.
-/

namespace OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H1_R1

open Filter

def H1 : Prop :=
  ∀ δ : ℝ, δ ≤ 0 → (21 : ℝ) / 40 < δ → δ ≤ 1 → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    (n : ℝ) ^ δ / 16 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ δ / 8)

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → (21 : ℝ) / 40 < δ → δ ≤ 1 → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    (n : ℝ) ^ δ / 16 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ δ / 8)

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 δ
  rcases le_or_gt δ 0 with hle | hgt
  · exact h1 δ hle
  · exact h2 δ hgt

end OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H1_R1

import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H1_R1

/-!
Split H1 at γ = 0.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H1_R1_H1_R1

open Filter Real

def H1 : Prop :=
  ∀ γ : ℝ, γ ≤ 0 → 0 < γ → ∀ᶠ N : ℕ in atTop,
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ 4 * log (N : ℝ) ^ (3 : ℝ) →
      ∃ M : ℕ, 0 < M ∧ 4 * M ≤ N ∧
        16 * (q : ℝ) * (M : ℝ)^3 < exp (log (N : ℝ) ^ γ) ∧
        ∀ b : ℕ → Fin q, ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a + 2*d ≤ M ∧
          b a = b (a+d) ∧ b a = b (a+2*d)

def H2 : Prop :=
  ∀ γ : ℝ, 0 < γ → 0 < γ → ∀ᶠ N : ℕ in atTop,
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ 4 * log (N : ℝ) ^ (3 : ℝ) →
      ∃ M : ℕ, 0 < M ∧ 4 * M ≤ N ∧
        16 * (q : ℝ) * (M : ℝ)^3 < exp (log (N : ℝ) ^ γ) ∧
        ∀ b : ℕ → Fin q, ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a + 2*d ≤ M ∧
          b a = b (a+d) ∧ b a = b (a+2*d)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H1_R1.H1 := by
  intro h1 h2 γ
  rcases le_or_gt γ 0 with hle | hgt
  · exact h1 γ hle
  · exact h2 γ hgt

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H1_R1_H1_R1

import OMAReductions.R_Erdos773_erdos_773_R1_H2_R2

/-!
Split H1 at ε = 0.
-/

namespace OMA.R_Erdos773_erdos_773_R1_H2_R2_H1_R1

open Filter

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ε < (1 / 2 : ℝ) → ∀ᶠ k : ℕ in atTop,
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ k) ∧
      ((2 ^ k : ℕ) : ℝ) ^ (1 - ε) ≤ (A.card : ℝ) ∧
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ε < (1 / 2 : ℝ) → ∀ᶠ k : ℕ in atTop,
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ k) ∧
      ((2 ^ k : ℕ) : ℝ) ^ (1 - ε) ≤ (A.card : ℝ) ∧
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem main : H1 → H2 → OMA.R_Erdos773_erdos_773_R1_H2_R2.H1 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_Erdos773_erdos_773_R1_H2_R2_H1_R1

import OMAReductions.R_Erdos30_erdos_30_R3_H2_R1_H2_R2

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    ∃ M : ℕ, 0 < M ∧ M ≤ m ^ 2 ∧ ∃ (A : Finset ℕ) (F : Finset (ℕ × ℕ)),
      (∀ a ∈ A, a < M) ∧ IsSidon (A : Set ℕ) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        b < a → d < c → a - b ≤ c - d → (a - b) + (c - d) = M → (a, b) ∈ F) ∧
      (m : ℝ) - (m : ℝ) ^ ε ≤ (A.card : ℝ) - (F.card : ℝ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    ∃ M : ℕ, 0 < M ∧ M ≤ m ^ 2 ∧ ∃ (A : Finset ℕ) (F : Finset (ℕ × ℕ)),
      (∀ a ∈ A, a < M) ∧ IsSidon (A : Set ℕ) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        b < a → d < c → a - b ≤ c - d → (a - b) + (c - d) = M → (a, b) ∈ F) ∧
      (m : ℝ) - (m : ℝ) ^ ε ≤ (A.card : ℝ) - (F.card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R2.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R2_H2_R1

import OMAReductions.R_Erdos30_erdos_30_R3_H2_R1_H2_R1

/-!
Split H1 at ε = 0.
-/

namespace OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → (21 : ℝ) / 40 < ε → ε < 1 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ (m : ℝ) - (m : ℝ) ^ ε ≤ (p : ℝ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → (21 : ℝ) / 40 < ε → ε < 1 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ (m : ℝ) - (m : ℝ) ^ ε ≤ (p : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R1_H1_R1

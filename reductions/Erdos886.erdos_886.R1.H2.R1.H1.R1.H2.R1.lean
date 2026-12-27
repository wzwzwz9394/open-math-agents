import OMAReductions.R_Erdos886_erdos_886_R1_H2_R1_H1_R1

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_Erdos886_erdos_886_R1_H2_R1_H1_R1_H2_R1

open Filter Finset Real Erdos886

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ε < 1 / 4 →
    ∃ M K : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      Even n → Squarefree n →
      (∀ m : ℕ, m ∣ n → m.divisors.card ≤ M →
        (m : ℝ) < (n : ℝ) ^ (1 - 4 * ε + δ)) →
      (∀ p : ℕ, p.Prime → p ∣ n →
        (p : ℝ) < (n : ℝ) ^ ((1 - 4 * ε) / (2 - 4 * ε) + δ)) →
      (Erdos886Divisors n ε 1).card ≤ K

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ε < 1 / 4 →
    ∃ M K : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      Even n → Squarefree n →
      (∀ m : ℕ, m ∣ n → m.divisors.card ≤ M →
        (m : ℝ) < (n : ℝ) ^ (1 - 4 * ε + δ)) →
      (∀ p : ℕ, p.Prime → p ∣ n →
        (p : ℝ) < (n : ℝ) ^ ((1 - 4 * ε) / (2 - 4 * ε) + δ)) →
      (Erdos886Divisors n ε 1).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos886_erdos_886_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_Erdos886_erdos_886_R1_H2_R1_H1_R1_H2_R1

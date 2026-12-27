import OMAReductions.R_Erdos936_erdos_936_variants_factorial_add_one_R1_H3_R1

/-!
Split H1 at ε = 0.
-/

namespace OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)

theorem main : H1 → H2 → OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R1_H3_R1.H1 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R1_H3_R1_H1_R1

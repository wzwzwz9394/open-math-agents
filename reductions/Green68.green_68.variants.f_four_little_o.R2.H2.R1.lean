import OMAReductions.R_Green68_green_68_variants_f_four_little_o_R2

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_Green68_green_68_variants_f_four_little_o_R2_H2_R1

open Green68

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ (A : Finset (Fin 4 → ZMod p)), MeetsLinesInAtMost 2 A →
    (¬ ∃ C : Finset (ZMod p), C.card ≤ 10 ∧ ∀ x ∈ A, x 0 ∈ C) →
    (A.card : ℝ) ≤ ε * (p : ℝ) ^ 3

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ (A : Finset (Fin 4 → ZMod p)), MeetsLinesInAtMost 2 A →
    (¬ ∃ C : Finset (ZMod p), C.card ≤ 10 ∧ ∀ x ∈ A, x 0 ∈ C) →
    (A.card : ℝ) ≤ ε * (p : ℝ) ^ 3

theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_f_four_little_o_R2.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_Green68_green_68_variants_f_four_little_o_R2_H2_R1

import OMAReductions.R_mo_83550_R1

/-!
Split H2 at C = 0.
-/

namespace OMA.R_mo_83550_R1_H2_R1

def H1 : Prop :=
  ∀ C : ℝ, C ≤ 0 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℤ,
    C ≤ (n : ℝ) ^ 2 * |(n : ℝ) - m * Real.pi|

def H2 : Prop :=
  ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℤ,
    C ≤ (n : ℝ) ^ 2 * |(n : ℝ) - m * Real.pi|

theorem main : H1 → H2 → OMA.R_mo_83550_R1.H2 := by
  intro h1 h2 C
  rcases le_or_gt C 0 with hle | hgt
  · exact h1 C hle
  · exact h2 C hgt

end OMA.R_mo_83550_R1_H2_R1

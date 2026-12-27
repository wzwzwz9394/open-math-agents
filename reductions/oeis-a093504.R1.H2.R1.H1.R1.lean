import OMAReductions.R_oeis_a093504_R1_H2_R1

/-!
Split H1 at x = 0.
-/

namespace OMA.R_oeis_a093504_R1_H2_R1_H1_R1

open OMA.S_oeis_a093504

def H1 : Prop :=
  ∀ x : ℝ, x ≤ 0 → 2 ≤ x → ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + (Real.log x) ^ 2

def H2 : Prop :=
  ∀ x : ℝ, 0 < x → 2 ≤ x → ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + (Real.log x) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a093504_R1_H2_R1.H1 := by
  intro h1 h2 x
  rcases le_or_gt x 0 with hle | hgt
  · exact h1 x hle
  · exact h2 x hgt

end OMA.R_oeis_a093504_R1_H2_R1_H1_R1

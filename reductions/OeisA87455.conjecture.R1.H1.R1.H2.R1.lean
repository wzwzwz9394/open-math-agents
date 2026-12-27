import OMAReductions.R_OeisA87455_conjecture_R1_H1_R1

/-!
Split H2 at a = 0.
-/

namespace OMA.R_OeisA87455_conjecture_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ a b c : ℤ, a ≤ 0 → b ≠ 0 → 0 < c →
    (a : ℝ) * (2 * Real.log 10 * Real.pi) +
      (b : ℝ) * (Real.log 3 * Real.pi) +
      (c : ℝ) * (2 * Real.log 10 * Real.arctan (Real.sqrt 2)) ≠ 0

def H2 : Prop :=
  ∀ a b c : ℤ, 0 < a → b ≠ 0 → 0 < c →
    (a : ℝ) * (2 * Real.log 10 * Real.pi) +
      (b : ℝ) * (Real.log 3 * Real.pi) +
      (c : ℝ) * (2 * Real.log 10 * Real.arctan (Real.sqrt 2)) ≠ 0

theorem main : H1 → H2 → OMA.R_OeisA87455_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 a b c
  rcases le_or_gt a 0 with hle | hgt
  · exact h1 a b c hle
  · exact h2 a b c hgt

end OMA.R_OeisA87455_conjecture_R1_H1_R1_H2_R1

import OMAReductions.R_OeisA7918_conjecture2_R2_H2_R1_H1_R1

/-!
Split H2 at x = 0.
-/

namespace OMA.R_OeisA7918_conjecture2_R2_H2_R1_H1_R1_H2_R1

open Real Chebyshev

def H1 : Prop :=
  ∀ x : ℝ, x ≤ 0 → 100000000 ≤ x →
    |Chebyshev.theta x - x| ≤ x / Real.log x ^ 3

def H2 : Prop :=
  ∀ x : ℝ, 0 < x → 100000000 ≤ x →
    |Chebyshev.theta x - x| ≤ x / Real.log x ^ 3

theorem main : H1 → H2 → OMA.R_OeisA7918_conjecture2_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 x
  rcases le_or_gt x 0 with hle | hgt
  · exact h1 x hle
  · exact h2 x hgt

end OMA.R_OeisA7918_conjecture2_R2_H2_R1_H1_R1_H2_R1

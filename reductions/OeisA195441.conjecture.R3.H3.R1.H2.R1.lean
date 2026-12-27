import OMAReductions.R_OeisA195441_conjecture_R3_H3_R1

/-!
Split H2 at x = 0.
-/

namespace OMA.R_OeisA195441_conjecture_R3_H3_R1_H2_R1

def H1 : Prop :=
  ∀ x : ℝ, x ≤ 0 → 3594641 ≤ x →
    |Chebyshev.theta x - x| ≤ x / (5 * (Real.log x) ^ 2)

def H2 : Prop :=
  ∀ x : ℝ, 0 < x → 3594641 ≤ x →
    |Chebyshev.theta x - x| ≤ x / (5 * (Real.log x) ^ 2)

theorem main : H1 → H2 → OMA.R_OeisA195441_conjecture_R3_H3_R1.H2 := by
  intro h1 h2 x
  rcases le_or_gt x 0 with hle | hgt
  · exact h1 x hle
  · exact h2 x hgt

end OMA.R_OeisA195441_conjecture_R3_H3_R1_H2_R1

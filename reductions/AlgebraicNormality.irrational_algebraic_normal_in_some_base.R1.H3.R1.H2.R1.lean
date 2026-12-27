import OMAReductions.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H3_R1

/-!
Split H2 at x = 0.
-/

namespace OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H3_R1_H2_R1

open AlgebraicNormality NormalNumber Polynomial

def H1 : Prop :=
  ∀ x : ℝ, x ≤ 0 → IsIntegral ℤ x → Irrational x → 4 ≤ (minpoly ℚ x).natDegree →
    ∃ b : ℕ, 2 ≤ b ∧ IsNormalInBase b x

def H2 : Prop :=
  ∀ x : ℝ, 0 < x → IsIntegral ℤ x → Irrational x → 4 ≤ (minpoly ℚ x).natDegree →
    ∃ b : ℕ, 2 ≤ b ∧ IsNormalInBase b x

theorem main : H1 → H2 → OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H3_R1.H2 := by
  intro h1 h2 x
  rcases le_or_gt x 0 with hle | hgt
  · exact h1 x hle
  · exact h2 x hgt

end OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H3_R1_H2_R1

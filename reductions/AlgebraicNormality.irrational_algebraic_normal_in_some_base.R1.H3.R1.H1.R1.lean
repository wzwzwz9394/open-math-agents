import OMAReductions.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H3_R1

/-!
Split H1 at x = 0.
-/

namespace OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H3_R1_H1_R1

open AlgebraicNormality NormalNumber Polynomial

def H1 : Prop :=
  ∀ x : ℝ, x ≤ 0 → IsIntegral ℤ x → Irrational x → (minpoly ℚ x).natDegree = 3 →
    ∃ b : ℕ, 2 ≤ b ∧ IsNormalInBase b x

def H2 : Prop :=
  ∀ x : ℝ, 0 < x → IsIntegral ℤ x → Irrational x → (minpoly ℚ x).natDegree = 3 →
    ∃ b : ℕ, 2 ≤ b ∧ IsNormalInBase b x

theorem main : H1 → H2 → OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H3_R1.H1 := by
  intro h1 h2 x
  rcases le_or_gt x 0 with hle | hgt
  · exact h1 x hle
  · exact h2 x hgt

end OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H3_R1_H1_R1

import OMAReductions.R_oeis_a282863_R1_H2_R1

namespace OMA.R_oeis_a282863_R1_H2_R1_H2_R1

/-- The extension from 401 through 40000. -/
def H1 : Prop := ∀ n : ℕ, 400 < n → n ≤ 40000 →
  ∃ x y z w : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧
    ∃ m : ℤ, (72 * x^3 + (y - z)^3 : ℤ) = (2 * m)^2

/-- Remaining inputs beyond the verified range. -/
def H2 : Prop := ∀ n : ℕ, 40000 < n →
  ∃ x y z w : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧
    ∃ m : ℤ, (72 * x^3 + (y - z)^3 : ℤ) = (2 * m)^2

theorem main : H1 → H2 → OMA.R_oeis_a282863_R1_H2_R1.H2 := by
  intro first rest n hlo
  exact (le_or_gt n 40000).elim (first n hlo) (rest n)

end OMA.R_oeis_a282863_R1_H2_R1_H2_R1

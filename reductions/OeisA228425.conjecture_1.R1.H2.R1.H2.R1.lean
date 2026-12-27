import OMAReductions.R_OeisA228425_conjecture_1_R1_H2_R1

/-!
Split H2 at m = 0.
-/

namespace OMA.R_OeisA228425_conjecture_1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℤ, m ≤ 0 → 101 ≤ m ∨ m ≤ -101 →
    ∃ t : ℤ, (if 0 < m then 1 - 2 * m ≤ t ∧ t < m else m < t ∧ t ≤ -2 * m - 2) ∧
      ∃ p : ℕ, Nat.Prime p ∧ 2 * (p : ℤ) = 2 * (3 * m ^ 2 + m) + t * (3 * t + 1)

def H2 : Prop :=
  ∀ m : ℤ, 0 < m → 101 ≤ m ∨ m ≤ -101 →
    ∃ t : ℤ, (if 0 < m then 1 - 2 * m ≤ t ∧ t < m else m < t ∧ t ≤ -2 * m - 2) ∧
      ∃ p : ℕ, Nat.Prime p ∧ 2 * (p : ℤ) = 2 * (3 * m ^ 2 + m) + t * (3 * t + 1)

theorem main : H1 → H2 → OMA.R_OeisA228425_conjecture_1_R1_H2_R1.H2 := by
  intro h1 h2 m
  rcases le_or_gt m 0 with hle | hgt
  · exact h1 m hle
  · exact h2 m hgt

end OMA.R_OeisA228425_conjecture_1_R1_H2_R1_H2_R1

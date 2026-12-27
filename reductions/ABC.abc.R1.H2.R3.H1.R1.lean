import OMAReductions.R_ABC_abc_R1_H2_R3

/-!
Split H1 at ε = 0.
-/

namespace OMA.R_ABC_abc_R1_H2_R3_H1_R1

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ε ≤ 1 → ∃ B : ℕ, ∀ (X z : ℕ) (Y : ℤ),
    2 ≤ X → 0 < z → Even z → 0 < Y → X.Coprime z → B < ABC.radical z →
    Y ^ 2 + 27 * (z : ℤ) ^ 2 = 4 * (X : ℤ) ^ 3 →
    (∃ r s t : ℤ, r + s + t = 0 ∧ r * s + s * t + t * r = -3 * (X : ℤ) ∧ r * s * t = Y) →
    2 * (X : ℝ) ≤ ((ABC.radical z : ℝ) ^ (1 + ε)) ^ 2

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ε ≤ 1 → ∃ B : ℕ, ∀ (X z : ℕ) (Y : ℤ),
    2 ≤ X → 0 < z → Even z → 0 < Y → X.Coprime z → B < ABC.radical z →
    Y ^ 2 + 27 * (z : ℤ) ^ 2 = 4 * (X : ℤ) ^ 3 →
    (∃ r s t : ℤ, r + s + t = 0 ∧ r * s + s * t + t * r = -3 * (X : ℤ) ∧ r * s * t = Y) →
    2 * (X : ℝ) ≤ ((ABC.radical z : ℝ) ^ (1 + ε)) ^ 2

theorem main : H1 → H2 → OMA.R_ABC_abc_R1_H2_R3.H1 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_ABC_abc_R1_H2_R3_H1_R1

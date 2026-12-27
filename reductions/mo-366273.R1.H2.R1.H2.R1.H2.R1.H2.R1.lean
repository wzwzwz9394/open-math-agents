import OMAReductions.R_mo_366273_R1_H2_R1_H2_R1_H2_R1

/-!
Split H2 at a = 0.
-/

namespace OMA.R_mo_366273_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_mo_366273

def H1 : Prop :=
  ∀ a z d : ℤ, a ≤ 0 → Odd d → z ≠ 0 → z ≠ 1 →
    (¬ ∃ u v : ℤ, (6 * a + 4) * d ^ 2 + 4 * (2 * a + 1) * (4 * a + 3) ^ 2 = g u + g v) →
    ∃ x y w : ℤ,
      g z + (6 * a + 4) * d ^ 2 + 4 * (2 * a + 1) * (4 * a + 3) ^ 2 = g x + g y + g w

def H2 : Prop :=
  ∀ a z d : ℤ, 0 < a → Odd d → z ≠ 0 → z ≠ 1 →
    (¬ ∃ u v : ℤ, (6 * a + 4) * d ^ 2 + 4 * (2 * a + 1) * (4 * a + 3) ^ 2 = g u + g v) →
    ∃ x y w : ℤ,
      g z + (6 * a + 4) * d ^ 2 + 4 * (2 * a + 1) * (4 * a + 3) ^ 2 = g x + g y + g w

theorem main : H1 → H2 → OMA.R_mo_366273_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 a z d
  rcases le_or_gt a 0 with hle | hgt
  · exact h1 a z d hle
  · exact h2 a z d hgt

end OMA.R_mo_366273_R1_H2_R1_H2_R1_H2_R1_H2_R1

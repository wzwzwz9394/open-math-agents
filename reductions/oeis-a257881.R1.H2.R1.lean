import OMAReductions.R_oeis_a257881_R1

/-!
Split H2 at a = 0.
-/

namespace OMA.R_oeis_a257881_R1_H2_R1

open OMA.S_oeis_a257881

def H1 : Prop :=
  ∀ a d z : ℤ, a ≤ 0 → 0 ≤ a → 0 ≤ d → 0 < z → ∃ n : ℕ, y a d n = z

def H2 : Prop :=
  ∀ a d z : ℤ, 0 < a → 0 ≤ a → 0 ≤ d → 0 < z → ∃ n : ℕ, y a d n = z

theorem main : H1 → H2 → OMA.R_oeis_a257881_R1.H2 := by
  intro h1 h2 a d z
  rcases le_or_gt a 0 with hle | hgt
  · exact h1 a d z hle
  · exact h2 a d z hgt

end OMA.R_oeis_a257881_R1_H2_R1

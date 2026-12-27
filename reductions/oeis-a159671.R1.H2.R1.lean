import OMAReductions.R_oeis_a159671_R1

/-!
Split H2 at r = 0.
-/

namespace OMA.R_oeis_a159671_R1_H2_R1

open OMA.S_oeis_a159671

def H1 : Prop :=
  ∀ r : ℝ, r ≤ 0 → r < Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6) → r ∈ landauRadii

def H2 : Prop :=
  ∀ r : ℝ, 0 < r → r < Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6) → r ∈ landauRadii

theorem main : H1 → H2 → OMA.R_oeis_a159671_R1.H2 := by
  intro h1 h2 r
  rcases le_or_gt r 0 with hle | hgt
  · exact h1 r hle
  · exact h2 r hgt

end OMA.R_oeis_a159671_R1_H2_R1

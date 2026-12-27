import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1

/-!
Split H2 at t = 0.
-/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ t : ℝ, t ≤ 0 → Real.exp 40 ≤ t → |Chebyshev.psi t - t| ≤ 3 * t / (Real.log t) ^ 3

def H2 : Prop :=
  ∀ t : ℝ, 0 < t → Real.exp 40 ≤ t → |Chebyshev.psi t - t| ≤ 3 * t / (Real.log t) ^ 3

theorem main : H1 → H2 → OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1.H2 := by
  intro h1 h2 t
  rcases le_or_gt t 0 with hle | hgt
  · exact h1 t hle
  · exact h2 t hgt

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1_H2_R1

import OMAReductions.R_oeis_a342070_R2

/-!
Split H1 at t = 0.
-/

namespace OMA.R_oeis_a342070_R2_H1_R1

open Real MeasureTheory

def H1 : Prop :=
  ∀ t : ℝ, t ≤ 0 → 758711 ≤ t → |Chebyshev.theta t - t| ≤ 0.024 * t / Real.log t

def H2 : Prop :=
  ∀ t : ℝ, 0 < t → 758711 ≤ t → |Chebyshev.theta t - t| ≤ 0.024 * t / Real.log t

theorem main : H1 → H2 → OMA.R_oeis_a342070_R2.H1 := by
  intro h1 h2 t
  rcases le_or_gt t 0 with hle | hgt
  · exact h1 t hle
  · exact h2 t hgt

end OMA.R_oeis_a342070_R2_H1_R1

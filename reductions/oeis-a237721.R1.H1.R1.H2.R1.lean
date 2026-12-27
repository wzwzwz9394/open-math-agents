import OMAReductions.R_oeis_a237721_R1_H1_R1

/-!
Split H2 at z = 0.
-/

namespace OMA.R_oeis_a237721_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ z : ℝ, z ≤ 0 → 73.2 ≤ z →
    64 * Real.pi ^ 2 * (Chebyshev.psi z - z) ^ 2 < z * (Real.log z) ^ 4

def H2 : Prop :=
  ∀ z : ℝ, 0 < z → 73.2 ≤ z →
    64 * Real.pi ^ 2 * (Chebyshev.psi z - z) ^ 2 < z * (Real.log z) ^ 4

theorem main : H1 → H2 → OMA.R_oeis_a237721_R1_H1_R1.H2 := by
  intro h1 h2 z
  rcases le_or_gt z 0 with hle | hgt
  · exact h1 z hle
  · exact h2 z hgt

end OMA.R_oeis_a237721_R1_H1_R1_H2_R1

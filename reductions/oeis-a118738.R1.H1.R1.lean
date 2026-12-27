import OMAReductions.R_oeis_a118738_R1

/-!
Split H1 at eps = 0.
-/

namespace OMA.R_oeis_a118738_R1_H1_R1

open Filter Topology

def H1 : Prop :=
  ∀ eps : ℝ, eps ≤ 0 → 0 < eps →
    ∀ᶠ n : ℕ in atTop,
      (OMA.S_oeis_a118738.a n : ℝ) / n ≤ Real.logb 4 5 + eps

def H2 : Prop :=
  ∀ eps : ℝ, 0 < eps → 0 < eps →
    ∀ᶠ n : ℕ in atTop,
      (OMA.S_oeis_a118738.a n : ℝ) / n ≤ Real.logb 4 5 + eps

theorem main : H1 → H2 → OMA.R_oeis_a118738_R1.H1 := by
  intro h1 h2 eps
  rcases le_or_gt eps 0 with hle | hgt
  · exact h1 eps hle
  · exact h2 eps hgt

end OMA.R_oeis_a118738_R1_H1_R1

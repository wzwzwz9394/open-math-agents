import OMAReductions.R_Erdos5_erdos_5_R1_H1_R1_H2_R1

/-!
Split H2 at d = 0.
-/

namespace OMA.R_Erdos5_erdos_5_R1_H1_R1_H2_R1_H2_R1

open Filter Set

def H1 : Prop :=
  ∀ d : ℝ, d ≤ 0 → 0 < d → d ≤ 1 / 4 →
    d ∈ Erdos5.limitPointSet ∨ 2 * d ∈ Erdos5.limitPointSet ∨
      3 * d ∈ Erdos5.limitPointSet

def H2 : Prop :=
  ∀ d : ℝ, 0 < d → 0 < d → d ≤ 1 / 4 →
    d ∈ Erdos5.limitPointSet ∨ 2 * d ∈ Erdos5.limitPointSet ∨
      3 * d ∈ Erdos5.limitPointSet

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 d
  rcases le_or_gt d 0 with hle | hgt
  · exact h1 d hle
  · exact h2 d hgt

end OMA.R_Erdos5_erdos_5_R1_H1_R1_H2_R1_H2_R1

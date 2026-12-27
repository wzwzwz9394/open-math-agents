import OMAReductions.R_Erdos5_erdos_5_R1_H1_R1_H2_R1

/-!
Split H3 at b = 0.
-/

namespace OMA.R_Erdos5_erdos_5_R1_H1_R1_H2_R1_H3_R1

open Filter Set

def H1 : Prop :=
  ∀ b : ℝ, b ≤ 0 → b ∈ Erdos5.limitPointSet → 0 < b →
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, t ∈ Erdos5.limitPointSet → 0 < t → t < r →
      ∃ᶠ n : ℕ in atTop, Erdos5.normalizedGap n ∈ Icc (b - 2 * t) (b - t)

def H2 : Prop :=
  ∀ b : ℝ, 0 < b → b ∈ Erdos5.limitPointSet → 0 < b →
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, t ∈ Erdos5.limitPointSet → 0 < t → t < r →
      ∃ᶠ n : ℕ in atTop, Erdos5.normalizedGap n ∈ Icc (b - 2 * t) (b - t)

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 b
  rcases le_or_gt b 0 with hle | hgt
  · exact h1 b hle
  · exact h2 b hgt

end OMA.R_Erdos5_erdos_5_R1_H1_R1_H2_R1_H3_R1

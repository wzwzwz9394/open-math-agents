import OMAReductions.R_Green43_green_43_variants_general_exponent_R1

/-!
Split H2 at α = 0.
-/

namespace OMA.R_Green43_green_43_variants_general_exponent_R1_H2_R1

def H1 : Prop :=
  ∀ α : ℝ, α ≤ 0 → α < 1 → ∃ β : ℝ, α < β ∧ β < 1 ∧ Green43.SievedLowerBoundExp β

def H2 : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∃ β : ℝ, α < β ∧ β < 1 ∧ Green43.SievedLowerBoundExp β

theorem main : H1 → H2 → OMA.R_Green43_green_43_variants_general_exponent_R1.H2 := by
  intro h1 h2 α
  rcases le_or_gt α 0 with hle | hgt
  · exact h1 α hle
  · exact h2 α hgt

end OMA.R_Green43_green_43_variants_general_exponent_R1_H2_R1

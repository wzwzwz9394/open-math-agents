import OMAReductions.R_Bugeaud61_problem_10_61_R1_H2_R1

/-!
Split H2 at α = 0.
-/

namespace OMA.R_Bugeaud61_problem_10_61_R1_H2_R1_H2_R1

open Bugeaud61

def H1 : Prop :=
  ∀ α : ℝ, α ≤ 0 → IsPisot α → 2 < α → (minpoly ℚ α).natDegree = 3 →
    (¬ ∃ b : ℤ, α = (b : ℝ)) → (¬ ∃ m : ℕ, α ^ 3 = (m : ℝ) * α ^ 2 + 1) →
    ∀ ξ ∈ pisotCantorSet α, ¬ IsEquidistributedModuloOne (fun n : ℕ => ξ * α ^ (n + 1))

def H2 : Prop :=
  ∀ α : ℝ, 0 < α → IsPisot α → 2 < α → (minpoly ℚ α).natDegree = 3 →
    (¬ ∃ b : ℤ, α = (b : ℝ)) → (¬ ∃ m : ℕ, α ^ 3 = (m : ℝ) * α ^ 2 + 1) →
    ∀ ξ ∈ pisotCantorSet α, ¬ IsEquidistributedModuloOne (fun n : ℕ => ξ * α ^ (n + 1))

theorem main : H1 → H2 → OMA.R_Bugeaud61_problem_10_61_R1_H2_R1.H2 := by
  intro h1 h2 α
  rcases le_or_gt α 0 with hle | hgt
  · exact h1 α hle
  · exact h2 α hgt

end OMA.R_Bugeaud61_problem_10_61_R1_H2_R1_H2_R1

import OMAReductions.R_mo_173442_R1

/-!
Split H2 at α = 0.
-/

namespace OMA.R_mo_173442_R1_H2_R1

open OMA.S_mo_173442

def H1 : Prop :=
  ∀ α : ℝ, α ≤ 0 → 0 < α → Irrational α → IsAlgebraic ℚ α →
    (∀ a b c : ℤ, a ≠ 0 → (a : ℝ) * α ^ 2 + (b : ℝ) * α + (c : ℝ) ≠ 0) →
    ∃ n : ℕ, ⌊(11 : ℝ) ^ (n + 1) * α⌋ % 11 = 10

def H2 : Prop :=
  ∀ α : ℝ, 0 < α → 0 < α → Irrational α → IsAlgebraic ℚ α →
    (∀ a b c : ℤ, a ≠ 0 → (a : ℝ) * α ^ 2 + (b : ℝ) * α + (c : ℝ) ≠ 0) →
    ∃ n : ℕ, ⌊(11 : ℝ) ^ (n + 1) * α⌋ % 11 = 10

theorem main : H1 → H2 → OMA.R_mo_173442_R1.H2 := by
  intro h1 h2 α
  rcases le_or_gt α 0 with hle | hgt
  · exact h1 α hle
  · exact h2 α hgt

end OMA.R_mo_173442_R1_H2_R1

import OMAReductions.R_mo_334975_R1_H2_R1

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_mo_334975_R1_H2_R1_H2_R1

open Filter
open OMA.S_mo_334975 (curvesUpTo)

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∀ᶠ X : ℝ in atTop,
    (curvesUpTo X ∩ {p : ℤ × ℤ | p.1 < 0 ∧ p.2 ≠ 0}).encard ≤ ⌊ε * X⌋₊

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∀ᶠ X : ℝ in atTop,
    (curvesUpTo X ∩ {p : ℤ × ℤ | p.1 < 0 ∧ p.2 ≠ 0}).encard ≤ ⌊ε * X⌋₊

theorem main : H1 → H2 → OMA.R_mo_334975_R1_H2_R1.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_mo_334975_R1_H2_R1_H2_R1

import OMAReductions.R_mo_464189_R1

/-!
Split H3 at ε = 0.
-/

namespace OMA.R_mo_464189_R1_H3_R1

open OMA.S_mo_464189 (ZerosAt)

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → (∀ t : ℝ, 0 < t → t < ε → IsEmpty (ZerosAt t)) →
    ∀ t : ℝ, ε ≤ t → ∀ z : ZerosAt t, deriv riemannZeta z.val ≠ 0

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → (∀ t : ℝ, 0 < t → t < ε → IsEmpty (ZerosAt t)) →
    ∀ t : ℝ, ε ≤ t → ∀ z : ZerosAt t, deriv riemannZeta z.val ≠ 0

theorem main : H1 → H2 → OMA.R_mo_464189_R1.H3 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_mo_464189_R1_H3_R1

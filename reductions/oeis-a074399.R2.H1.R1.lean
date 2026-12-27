import OMAReductions.R_oeis_a074399_R2

/-!
Split H1 at δ = 0.
-/

namespace OMA.R_oeis_a074399_R2_H1_R1

open OMA.S_oeis_a074399

def H1 : Prop :=
  ∀ δ : ℝ, δ ≤ 0 → 0 < δ → δ ≤ 1 → ∀ B : ℕ, ∃ Y n D v : ℕ, B < n ∧ 3 ≤ n ∧
    0 < D ∧ 0 < v ∧ Squarefree D ∧ D*v ∈ Nat.smoothNumbers (Y+1) ∧
    (2*n+1)^2 = 4*D*v^2+1 ∧ (Y : ℝ)^((2+δ)⁻¹) < Real.log (n : ℝ)

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → 0 < δ → δ ≤ 1 → ∀ B : ℕ, ∃ Y n D v : ℕ, B < n ∧ 3 ≤ n ∧
    0 < D ∧ 0 < v ∧ Squarefree D ∧ D*v ∈ Nat.smoothNumbers (Y+1) ∧
    (2*n+1)^2 = 4*D*v^2+1 ∧ (Y : ℝ)^((2+δ)⁻¹) < Real.log (n : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a074399_R2.H1 := by
  intro h1 h2 δ
  rcases le_or_gt δ 0 with hle | hgt
  · exact h1 δ hle
  · exact h2 δ hgt

end OMA.R_oeis_a074399_R2_H1_R1

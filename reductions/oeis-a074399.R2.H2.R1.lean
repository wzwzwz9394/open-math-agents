import OMAReductions.R_oeis_a074399_R2

/-!
Split H2 at δ = 0.
-/

namespace OMA.R_oeis_a074399_R2_H2_R1

open OMA.S_oeis_a074399

def H1 : Prop :=
  ∀ δ : ℝ, δ ≤ 0 → 0 < δ → δ ≤ 1 → ∃ B : ℕ, ∀ Y D n v : ℕ, B < n → 3 ≤ n →
    0 < D → 0 < v → Squarefree D → D*v ∈ Nat.smoothNumbers (Y+1) →
    (2*n+1)^2 = 4*D*v^2+1 →
    (¬ ∃ m t : ℕ, 0 < m ∧ m < n ∧ 0 < t ∧ (2*m+1)^2 = 4*D*t^2+1) →
    Real.log (n : ℝ) ≤ (Y : ℝ)^((2-δ)⁻¹)

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → 0 < δ → δ ≤ 1 → ∃ B : ℕ, ∀ Y D n v : ℕ, B < n → 3 ≤ n →
    0 < D → 0 < v → Squarefree D → D*v ∈ Nat.smoothNumbers (Y+1) →
    (2*n+1)^2 = 4*D*v^2+1 →
    (¬ ∃ m t : ℕ, 0 < m ∧ m < n ∧ 0 < t ∧ (2*m+1)^2 = 4*D*t^2+1) →
    Real.log (n : ℝ) ≤ (Y : ℝ)^((2-δ)⁻¹)

theorem main : H1 → H2 → OMA.R_oeis_a074399_R2.H2 := by
  intro h1 h2 δ
  rcases le_or_gt δ 0 with hle | hgt
  · exact h1 δ hle
  · exact h2 δ hgt

end OMA.R_oeis_a074399_R2_H2_R1

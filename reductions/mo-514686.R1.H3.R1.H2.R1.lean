import OMAReductions.R_mo_514686_R1_H3_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_514686_R1_H3_R1_H2_R1

open Polynomial

def H1 : Prop :=
  ∀ n : ℕ, Odd n → n ≤ 300 → 3 < n → ¬ n.Prime → ∀ (u : ℝ), 1 < u → ∀ ζ : ℂ,
    IsPrimitiveRoot ζ n → ∀ w : Fin n → ℂ,
    (∀ j, (w j)^2 - 2 * (u : ℂ) * w j + ζ ^ (j : ℕ) = 0) →
    (∀ j, 1 < ‖w j‖) → (∏ j, w j) = 2 ^ n →
    ∀ P : Polynomial ℚ, P ≠ 0 → P.natDegree < Nat.choose (n-1) ((n-1)/2) →
      aeval (u^n) P ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, Odd n → 300 < n → 3 < n → ¬ n.Prime → ∀ (u : ℝ), 1 < u → ∀ ζ : ℂ,
    IsPrimitiveRoot ζ n → ∀ w : Fin n → ℂ,
    (∀ j, (w j)^2 - 2 * (u : ℂ) * w j + ζ ^ (j : ℕ) = 0) →
    (∀ j, 1 < ‖w j‖) → (∏ j, w j) = 2 ^ n →
    ∀ P : Polynomial ℚ, P ≠ 0 → P.natDegree < Nat.choose (n-1) ((n-1)/2) →
      aeval (u^n) P ≠ 0

theorem main : H1 → H2 → OMA.R_mo_514686_R1_H3_R1.H2 := by
  intro h1 h2 n hg
  by_cases h : n ≤ 300
  · exact h1 n hg h
  · exact h2 n hg (Nat.lt_of_not_ge h)

end OMA.R_mo_514686_R1_H3_R1_H2_R1

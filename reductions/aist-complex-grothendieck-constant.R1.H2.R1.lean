import OMAReductions.R_aist_complex_grothendieck_constant_R1

/-!
Split H2 at K = 0.
-/

namespace OMA.R_aist_complex_grothendieck_constant_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ K : ℝ, K ≤ 0 → 81 * Real.sqrt 3 / 137 ≤ K → K ≤ 14 / 10 →
    ∃ (m n d : ℕ) (a : Fin m → Fin n → ℂ)
      (x : Fin m → Fin d → ℂ) (y : Fin n → Fin d → ℂ),
      (∀ i, ∑ k, ‖x i k‖ ^ 2 ≤ 1) ∧
      (∀ j, ∑ k, ‖y j k‖ ^ 2 ≤ 1) ∧
      ∀ s : Fin m → ℂ, ∀ t : Fin n → ℂ,
        (∀ i, ‖s i‖ = 1) → (∀ j, ‖t j‖ = 1) →
        K * ‖∑ i, ∑ j, a i j * s i * t j‖ <
          ‖∑ i, ∑ j, a i j * ∑ k, starRingEnd ℂ (x i k) * y j k‖

def H2 : Prop :=
  ∀ K : ℝ, 0 < K → 81 * Real.sqrt 3 / 137 ≤ K → K ≤ 14 / 10 →
    ∃ (m n d : ℕ) (a : Fin m → Fin n → ℂ)
      (x : Fin m → Fin d → ℂ) (y : Fin n → Fin d → ℂ),
      (∀ i, ∑ k, ‖x i k‖ ^ 2 ≤ 1) ∧
      (∀ j, ∑ k, ‖y j k‖ ^ 2 ≤ 1) ∧
      ∀ s : Fin m → ℂ, ∀ t : Fin n → ℂ,
        (∀ i, ‖s i‖ = 1) → (∀ j, ‖t j‖ = 1) →
        K * ‖∑ i, ∑ j, a i j * s i * t j‖ <
          ‖∑ i, ∑ j, a i j * ∑ k, starRingEnd ℂ (x i k) * y j k‖

theorem main : H1 → H2 → OMA.R_aist_complex_grothendieck_constant_R1.H2 := by
  intro h1 h2 K
  rcases le_or_gt K 0 with hle | hgt
  · exact h1 K hle
  · exact h2 K hgt

end OMA.R_aist_complex_grothendieck_constant_R1_H2_R1

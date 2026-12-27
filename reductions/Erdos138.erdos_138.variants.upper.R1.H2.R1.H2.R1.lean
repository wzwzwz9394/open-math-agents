import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1_H2_R1

/-!
Split H2 at d = 300.
-/

namespace OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R1_H2_R1

open Finset
open scoped Classical BigOperators

def H1 : Prop :=
  ∀ (d : ℕ), d ≤ 300 → 1 ≤ d → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
    ∀ (L : ℕ), (2 / ε) ^ (2 ^ (2 ^ (d + 4))) ≤ (L : ℝ) →
      ∀ (φ : Fin (d + 1) → ℝ),
        ∃ (m : ℕ) (b r M : Fin m → ℕ),
          (∀ s, 1 ≤ r s ∧ 1 ≤ M s ∧ (L : ℝ) ^ (((2 : ℝ) ^ (2 ^ (d + 4)))⁻¹) ≤ (M s : ℝ)) ∧
          (∀ s, ∀ j ∈ Finset.Icc 1 (M s), b s + j * r s ∈ Finset.Icc 1 L) ∧
          (∀ i ∈ Finset.Icc 1 L,
            ∃! p : Σ s : Fin m, Finset.Icc 1 (M s), b p.1 + p.2.1 * r p.1 = i) ∧
          (∀ s, ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ j ∈ Finset.Icc 1 (M s),
            ‖Complex.exp (2 * Real.pi * Complex.I *
              ((∑ u : Fin (d + 1), φ u * ((b s + j * r s : ℕ) : ℝ) ^ u.1 : ℝ) : ℂ)) - θ‖ ≤ ε)

/- ### Main Reduction Theorem -/

def H2 : Prop :=
  ∀ (d : ℕ), 300 < d → 1 ≤ d → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
    ∀ (L : ℕ), (2 / ε) ^ (2 ^ (2 ^ (d + 4))) ≤ (L : ℝ) →
      ∀ (φ : Fin (d + 1) → ℝ),
        ∃ (m : ℕ) (b r M : Fin m → ℕ),
          (∀ s, 1 ≤ r s ∧ 1 ≤ M s ∧ (L : ℝ) ^ (((2 : ℝ) ^ (2 ^ (d + 4)))⁻¹) ≤ (M s : ℝ)) ∧
          (∀ s, ∀ j ∈ Finset.Icc 1 (M s), b s + j * r s ∈ Finset.Icc 1 L) ∧
          (∀ i ∈ Finset.Icc 1 L,
            ∃! p : Σ s : Fin m, Finset.Icc 1 (M s), b p.1 + p.2.1 * r p.1 = i) ∧
          (∀ s, ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ j ∈ Finset.Icc 1 (M s),
            ‖Complex.exp (2 * Real.pi * Complex.I *
              ((∑ u : Fin (d + 1), φ u * ((b s + j * r s : ℕ) : ℝ) ^ u.1 : ℝ) : ℂ)) - θ‖ ≤ ε)

/- ### Main Reduction Theorem -/

theorem main : H1 → H2 → OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R1.H2 := by
  intro h1 h2 d
  by_cases h : d ≤ 300
  · exact h1 d h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R1_H2_R1

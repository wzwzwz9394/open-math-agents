import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R2_H2_R3

/-!
Split H2 at c₁ = 0.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R2_H2_R3_H2_R1

open Filter Real Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ (c₁ : ℝ), c₁ ≤ 0 → ∀ (K₁ : ℕ), 0 < c₁ →
    ∃ (c₂ : ℝ) (K₂ : ℕ), 0 < c₂ ∧
      ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (α : ℝ),
        (∀ x, |f x| ≤ 1) → 0 < α →
        (∃ ξ : ZMod p → ZMod p,
          (p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
            ∑ h : ZMod p,
              ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 ∧
          c₁ * α ^ K₁ * (p : ℝ) ^ 3 ≤
            ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
              (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
                ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℕ) : ℝ)) →
        ∃ (H : Finset (ZMod p)) (m b : ZMod p),
          c₂ * α ^ K₂ * (p : ℝ) ≤ (H.card : ℝ) ∧
          c₂ * α ^ K₂ * (p : ℝ) ^ 3 ≤
            ∑ h ∈ H,
              ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((((x * (m * h + b)).val) : ℕ) : ℂ) / (p : ℂ))‖ ^ 2

def H2 : Prop :=
  ∀ (c₁ : ℝ), 0 < c₁ → ∀ (K₁ : ℕ), 0 < c₁ →
    ∃ (c₂ : ℝ) (K₂ : ℕ), 0 < c₂ ∧
      ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (α : ℝ),
        (∀ x, |f x| ≤ 1) → 0 < α →
        (∃ ξ : ZMod p → ZMod p,
          (p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
            ∑ h : ZMod p,
              ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 ∧
          c₁ * α ^ K₁ * (p : ℝ) ^ 3 ≤
            ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
              (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
                ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℕ) : ℝ)) →
        ∃ (H : Finset (ZMod p)) (m b : ZMod p),
          c₂ * α ^ K₂ * (p : ℝ) ≤ (H.card : ℝ) ∧
          c₂ * α ^ K₂ * (p : ℝ) ^ 3 ≤
            ∑ h ∈ H,
              ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((((x * (m * h + b)).val) : ℕ) : ℂ) / (p : ℂ))‖ ^ 2

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R2_H2_R3.H2 := by
  intro h1 h2 c₁
  rcases le_or_gt c₁ 0 with hle | hgt
  · exact h1 c₁ hle
  · exact h2 c₁ hgt

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R2_H2_R3_H2_R1

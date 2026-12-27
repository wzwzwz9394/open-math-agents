import OMAReductions.R_Green31_green_31_variants_zmod_p_R2

/-!
Split H1 at ε = 0.
-/

namespace OMA.R_Green31_green_31_variants_zmod_p_R2_H1_R1

open Filter

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∀ᶠ p : ℕ in atTop, p.Prime →
    ∃ T : Finset (ZMod p), IsSidon (T : Set (ZMod p)) ∧
      (1 - ε) * Real.sqrt (p : ℝ) ≤ (T.card : ℝ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∀ᶠ p : ℕ in atTop, p.Prime →
    ∃ T : Finset (ZMod p), IsSidon (T : Set (ZMod p)) ∧
      (1 - ε) * Real.sqrt (p : ℝ) ≤ (T.card : ℝ)

theorem main : H1 → H2 → OMA.R_Green31_green_31_variants_zmod_p_R2.H1 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_Green31_green_31_variants_zmod_p_R2_H1_R1

import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R1

/-!
Split H2 at β = 0.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R1_H2_R1

open Filter Real

def H1 : Prop :=
  ∀ β : ℝ, β ≤ 0 → 0 < β → β < 1 →
    (∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      c * x / Real.log x ^ C ≤
        (({p : ℕ | p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧
          ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ x ^ β}.ncard : ℕ) : ℝ)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      x ^ ((0.4736 : ℝ) * (1 - β) - ε) ≤ Erdos1057.carmichaelCounting x

def H2 : Prop :=
  ∀ β : ℝ, 0 < β → 0 < β → β < 1 →
    (∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      c * x / Real.log x ^ C ≤
        (({p : ℕ | p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧
          ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ x ^ β}.ncard : ℕ) : ℝ)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      x ^ ((0.4736 : ℝ) * (1 - β) - ε) ≤ Erdos1057.carmichaelCounting x

theorem main : H1 → H2 → OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R1.H2 := by
  intro h1 h2 β
  rcases le_or_gt β 0 with hle | hgt
  · exact h1 β hle
  · exact h2 β hgt

end OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R1_H2_R1

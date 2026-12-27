import OMAReductions.R_OeisA167918_conjecture1_R2

-- Reduction OeisA167918.conjecture1.R2.H1.R1 of step OeisA167918.conjecture1.R2.H1
-- Credit: @para1lel

namespace OMA.R_OeisA167918_conjecture1_R2_H1_R1

open scoped ArithmeticFunction

/-- A positive lower mean for the correlation on arbitrarily late blocks. -/
def H1 : Prop := ∃ c : ℕ, ∀ B : ℕ, ∃ m ≥ B, (2 : ℝ)^m ≤ c *
  ∑ t ∈ Finset.Ico (2^m) (2^(m+1)), Λ (6*t+5) * Λ (6*t+7) * Λ (12*t+7) * Λ (12*t+17)

/-- Removing proper prime powers costs `o(2^m)` on a dyadic block. -/
def H2 : Prop := ∀ k : ℕ, ∃ B : ℕ, ∀ m ≥ B,
  let block := Finset.Ico (2^m) (2^(m+1))
  let good := block.filter fun t : ℕ =>
    (6*t+5).Prime ∧ (6*t+7).Prime ∧ (12*t+7).Prime ∧ (12*t+17).Prime
  (k : ℝ) * (∑ t ∈ block, Λ (6*t+5) * Λ (6*t+7) * Λ (12*t+7) * Λ (12*t+17)) ≤
    (k * (8*m)^4 * good.card : ℕ) + (2 : ℝ)^m

theorem main : H1 → H2 → OMA.R_OeisA167918_conjecture1_R2.H1 := by
  rintro ⟨c, lower⟩ upper
  refine ⟨2*c*8^4, fun B => ?_⟩
  obtain ⟨D, hD⟩ := upper (2*c)
  obtain ⟨m, hm, h⟩ := lower (max B D)
  refine ⟨m, le_trans (le_max_left _ _) hm, ?_⟩
  have h' := hD m (le_trans (le_max_right _ _) hm)
  dsimp only at h'
  push_cast at h'
  let G := ((Finset.Ico (2^m) (2^(m+1))).filter fun t : ℕ =>
    (6*t+5).Prime ∧ (6*t+7).Prime ∧ (12*t+7).Prime ∧ (12*t+17).Prime).card
  change 2^m ≤ 2*c*8^4*m^4*G
  have hr : (2 : ℝ)^m ≤ 2 * (c : ℝ) * 8^4 * (m : ℝ)^4 * (G : ℝ) := by
    dsimp only [G]
    linarith only [h', h]
  exact_mod_cast hr

end OMA.R_OeisA167918_conjecture1_R2_H1_R1

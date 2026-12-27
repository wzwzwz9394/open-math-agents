import OMAReductions.R_OeisA1146_conjecture_R2_H1_R1_H2_R1

-- Step OeisA1146.conjecture.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction OeisA1146.conjecture.R2.H1.R1.H2.R1
-- Credit: @chrisneeley
-- H1 := ∀ k q p : ℕ, k ≤ 300 → p.Prime → 5 ≤ p →     4 * p ∣ k → 16 * p ^ 2 ≤ k →     k ^ 4 - 1 ∣ 2 ^ k - 1 →     q.Prime → q ∣ k - 1 → q % 4 = 1 →     4 * p ∣ q - 1 → 4 * p ∣ (k - 1) / q + 1 →     p ∣ orderOf (2 : ZMod q) →     False

theorem OMA.solution : OMA.R_OeisA1146_conjecture_R2_H1_R1_H2_R1.H1 := by
  intro k q p hk _ hp _ h16 _ _ _ _ _ _ _
  nlinarith


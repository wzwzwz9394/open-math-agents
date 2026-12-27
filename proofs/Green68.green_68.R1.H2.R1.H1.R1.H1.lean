import OMAReductions.R_Green68_green_68_R1_H2_R1_H1_R1

-- Step Green68.green_68.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Green68.green_68.R1.H2.R1.H1.R1
-- Credit: @huurou
-- H1 := ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ε < 1 → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →     ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost 2 A →       ε * p < (A.card : ℝ) ∧ (A.card : ℝ) ≤ (1 : ℝ) / 2 * p →         ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ 3 ∧           (numOffCurve F A : ℝ) ≤ ε * p

theorem OMA.solution : OMA.R_Green68_green_68_R1_H2_R1_H1_R1.H1 := by
  intro ε hNonpos hPos
  exact (not_lt_of_ge hNonpos hPos).elim

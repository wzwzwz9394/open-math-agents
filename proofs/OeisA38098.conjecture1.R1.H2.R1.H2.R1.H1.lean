import OMAReductions.R_OeisA38098_conjecture1_R1_H2_R1_H2_R1

-- Step OeisA38098.conjecture1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA38098.conjecture1.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ T : ℝ, T ≤ 0 → 2 ≤ T → T ≤ 100 →     |(∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) -       (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8)| <       0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588

theorem OMA.solution : OMA.R_OeisA38098_conjecture1_R1_H2_R1_H2_R1.H1 := by
  intro T hUpper hLower
  have impossible : ¬ (2 : ℝ) ≤ 0 := by norm_num
  exact (impossible (hLower.trans hUpper)).elim

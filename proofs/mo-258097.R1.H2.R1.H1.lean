import OMAReductions.R_mo_258097_R1_H2_R1


theorem OMA.solution : OMA.R_mo_258097_R1_H2_R1.H1 := by
  intro j y hj3
  dsimp only
  intro hy
  have hj_real : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj3
  set b : ℝ := 2 * (j : ℝ) + 1 / 3
  have hb6 : (6 : ℝ) < b := by unfold b; linarith
  have hdiff3 : (3 : ℝ) < b - y := by linarith
  have hsq9 : (9 : ℝ) < (b - y) ^ 2 := by nlinarith
  nlinarith

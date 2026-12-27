import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H2_R1

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H4.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ M a b c d e : ℕ, M ≤ 300 → 1024 ≤ M → 0 < a → 0 < b → 0 < c → 0 < d → 0 < e →     ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' (M-6) 13 ++ [a,b,c,d,e],       1 / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro M a b c d e hUpper hLower
  omega

import OMAReductions.R_mo_83550_R1_H2_R1

-- Credit: @bdolan02
-- Nonpositive thresholds in @walterreade's split of @01-1's reduction.
-- The bound already holds at n = 0, with no restriction on the integer m.
theorem OMA.solution : OMA.R_mo_83550_R1_H2_R1.H1 := by
  intro C hC
  refine ⟨0, ?_⟩
  intro n _ m
  exact hC.trans (mul_nonneg (sq_nonneg _) (abs_nonneg _))

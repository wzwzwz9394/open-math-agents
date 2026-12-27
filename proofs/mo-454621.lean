import OMAStatements.S_mo_454621
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_454621.main := by
  dsimp only
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have := Real.sqrt_nonneg 2
  refine ⟨by nlinarith, by nlinarith, ?_, by ring⟩
  rw [eq_div_iff (by linarith)]
  linear_combination h2

import OMAReductions.R_oeis_a238695_R1_H1_R1

-- Every partial product is at least one, including the empty product.
-- The limit therefore cannot lie in the nonpositive branch.
theorem OMA.solution : OMA.R_oeis_a238695_R1_H1_R1.H1 := by
  intro c hc hlim
  have lower : (1 : ℝ) ≤ c := by
    refine ge_of_tendsto' hlim (fun n => ?_)
    exact Finset.one_le_prod (fun k _ => le_add_of_nonneg_right (by positivity))
  exact False.elim ((not_lt_of_ge hc) (lt_of_lt_of_le zero_lt_one lower))

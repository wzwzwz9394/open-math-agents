import OMAReductions.R_arxiv_2306_09268_R1_H2_R1


theorem OMA.solution : OMA.R_arxiv_2306_09268_R1_H2_R1.H1 := by
  intro r hr
  dsimp only
  have hexp_pos : 0 < Real.exp (-r) := Real.exp_pos (-r)
  have hexp_lt1 : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · have hden : 1 - (1 - Real.exp (-r)) = Real.exp (-r) := by ring
    rw [hden, eq_div_iff hexp_pos.ne']
    have hprod : Real.exp r * Real.exp (-r) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  · intro n K
    congr 1
    ext y
    simp

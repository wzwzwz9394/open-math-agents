import OMAReductions.R_mo_511070_R1


theorem OMA.solution : OMA.R_mo_511070_R1.H1 := by
  rintro x ⟨q, hq, rfl⟩
  refine ⟨q, hq, ?_, le_refl _⟩
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hlog : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hexp : 0 < Real.exp (-Real.eulerMascheroniConstant) := Real.exp_pos _
  have hterm : 0 < 2 * Real.exp (-Real.eulerMascheroniConstant) * Real.log (q : ℝ) ^ 2 := by
    positivity
  linarith

import OMAReductions.R_mse_2490483_R1_H2_R1


theorem OMA.solution : OMA.R_mse_2490483_R1_H2_R1.H1 := by
  intro sq cu fo fi hs hc hf hg
  constructor
  · intro hgt7
    have hM_pr : (max (max sq cu) (max fo fi)).Prime := by
      rcases max_choice (max sq cu) (max fo fi) with h1 | h2
      · rw [h1]
        rcases max_choice sq cu with h3 | h4
        · rwa [h3]
        · rwa [h4]
      · rw [h2]
        rcases max_choice fo fi with h3 | h4
        · rwa [h3]
        · rwa [h4]
    set M := max (max sq cu) (max fo fi)
    by_contra hlt11
    have hle10 : M ≤ 10 := by omega
    have hge8 : 8 ≤ M := by omega
    interval_cases M <;> norm_num at hM_pr
  · intro h11
    omega

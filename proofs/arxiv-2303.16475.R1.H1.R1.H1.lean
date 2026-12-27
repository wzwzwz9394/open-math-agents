import OMAReductions.R_arxiv_2303_16475_R1_H1_R1


theorem OMA.solution : OMA.R_arxiv_2303_16475_R1_H1_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro p hp hmod
    have := hp.two_le
    omega
  · intro a ε _ hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    refine ⟨m, fun r => ?_⟩
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle_eps : 1 / ((m : ℝ) + 1) ≤ ε := by
      rw [div_le_iff₀ hm1]
      have hgt : 1 / ε < (m : ℝ) + 1 := by linarith
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    have hs_nn : 0 ≤ 2 * (2 * Real.sqrt ((2 : ℝ) ^ a - 1)) + 1 / ((m : ℝ) + 1) := by positivity
    exact pow_le_pow_left₀ hs_nn (by linarith) (2 * r)

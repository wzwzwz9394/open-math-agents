import OMAReductions.R_arxiv_2403_05364_R1_H2_R1


theorem OMA.solution : OMA.R_arxiv_2403_05364_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro d n X hle
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro A _ hcard
    have huniv : A.card ≤ n := by
      simpa using A.card_le_univ
    omega
  · intro M n e _
    exact mul_nonneg (Nat.cast_nonneg M) (Real.rpow_nonneg (Nat.cast_nonneg n) e)

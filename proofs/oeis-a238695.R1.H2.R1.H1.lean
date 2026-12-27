import OMAReductions.R_oeis_a238695_R1_H2_R1

-- Vacuous case: partial products are ≥ 1, contradicting c ≤ 0.
theorem OMA.solution : OMA.R_oeis_a238695_R1_H2_R1.H1 := by
  intro c hc ht
  have h1 : (1 : ℝ) ≤ c := ge_of_tendsto ht (Filter.Eventually.of_forall fun N => by
    apply Finset.one_le_prod
    intro k _
    have hk : (0 : ℝ) ≤ 1 / (k.factorial : ℝ) := by positivity
    linarith)
  linarith

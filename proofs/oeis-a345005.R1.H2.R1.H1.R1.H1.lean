import OMAReductions.R_oeis_a345005_R1_H2_R1_H1_R1

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a345005_R1_H2_R1_H1_R1.H1 := by
  intro k h1 h2 h3 _ _ _ _ _ _ _
  obtain ⟨m, rfl⟩ : ∃ m, k = 36 * m + 9 := ⟨k / 36, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hm2 : m ≤ 9 := by omega
  interval_cases m <;> decide +kernel

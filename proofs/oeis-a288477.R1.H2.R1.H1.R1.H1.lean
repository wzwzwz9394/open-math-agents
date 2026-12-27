import OMAReductions.R_oeis_a288477_R1_H2_R1_H1_R1

-- Step oeis-a288477.R1.H2.R1.H1.R1.H1: for each m up to 300, simp refutes m % 4 = 2, or norm_num finds k at most 4 with m + 2^k + 1 or m + 2^k - 1 prime, so m is not Good.

theorem OMA.solution : OMA.R_oeis_a288477_R1_H2_R1_H1_R1.H1 := by
  rintro m _ b - ⟨-, h⟩
  have : _ ∧ _ ∧ _ ∧ _ := ⟨h 1, h 2, h 3, h 4⟩
  interval_cases m <;> simp at b <;> norm_num [S_oeis_a288477.Composite] at this

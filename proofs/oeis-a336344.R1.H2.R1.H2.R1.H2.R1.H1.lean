import OMAReductions.R_oeis_a336344_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a336344_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n h0 h1 h2 h3 h4 h5 _ _ h8 _ _ _ _ h13 _ _ _ _ _ _
  have hn262 : n = 262 := by
    have hcases :
        n = 102 ∨ n = 134 ∨ n = 166 ∨ n = 198 ∨ n = 230 ∨
        n = 262 ∨ n = 294 ∨ n = 326 ∨ n = 358 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by decide : 102 % 3 = 0) h3
    · exact absurd (by decide : 134 % 27 = 26) h5
    · exact absurd (by decide : 166 % 2048 ∈ ([38, 166, 358, 390, 486, 614, 1542, 1830, 1958] : List ℕ)) h8
    · exact absurd (by decide : 198 % 3 = 0) h3
    · exact absurd (by decide : 230 % 49 ∈ ([6, 9, 18, 22, 34] : List ℕ)) h13
    · rfl
    · exact absurd (by decide : 294 % 3 = 0) h3
    · exact absurd (by decide : 326 % 9 ∈ ([2, 4] : List ℕ)) h4
    · exact absurd (by decide : 358 % 2048 ∈ ([38, 166, 358, 390, 486, 614, 1542, 1830, 1958] : List ℕ)) h8
  subst hn262
  have hcf1 : OMA.S_oeis_a336344.cfLen 262 35 = 3 := by
    rw [OMA.S_oeis_a336344.cfLen]; norm_num
    rw [OMA.S_oeis_a336344.cfLen]; norm_num
    rw [OMA.S_oeis_a336344.cfLen]; norm_num
    rw [OMA.S_oeis_a336344.cfLen]
  have hcf2 : OMA.S_oeis_a336344.cfLen (262 ^ 2) (35 ^ 2) = 6 := by
    norm_num
    rw [OMA.S_oeis_a336344.cfLen]; norm_num
    rw [OMA.S_oeis_a336344.cfLen]; norm_num
    rw [OMA.S_oeis_a336344.cfLen]; norm_num
    rw [OMA.S_oeis_a336344.cfLen]; norm_num
    rw [OMA.S_oeis_a336344.cfLen]; norm_num
    rw [OMA.S_oeis_a336344.cfLen]; norm_num
    rw [OMA.S_oeis_a336344.cfLen]
  refine ⟨35, by norm_num, by norm_num, by decide, ?_⟩
  rw [hcf1, hcf2]

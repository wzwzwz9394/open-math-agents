import OMAReductions.R_oeis_a123483_R1

-- Step oeis-a123483.R1.H2: hypothesis H2 of reduction oeis-a123483.R1
-- Credit: @amp2600
-- H2 := ∀ M : ℕ, ∃ n : ℕ, M < secondOrder n

open OMA.S_oeis_a123483

theorem OMA.solution : OMA.R_oeis_a123483_R1.H2 := by
  intro M
  -- A jump larger than M forces at least one endpoint above M.
  have jump (s : ℕ → ℕ) (n : ℕ) (h : M < s (n+1)) :
      M < (state s n).1 ∨ M < (state s (n+1)).1 := by
    by_cases hi : M < (state s n).1
    · exact Or.inl hi
    right
    have hle : ¬ s (n+1) < (state s n).1 := by omega
    simp only [state, hle, false_and, if_false]
    omega
  -- The ordinary jump M+2 yields a large positive-index jump for the second sequence.
  have large : ∃ k : ℕ, M < recaman (k+1) := by
    rcases jump id (M+1) (by change M < M+1+1; omega) with h | h
    · exact ⟨M,h⟩
    · exact ⟨M+1,h⟩
  obtain ⟨k,hk⟩ := large
  rcases jump recaman k hk with h | h
  · exact ⟨k,h⟩
  · exact ⟨k+1,h⟩

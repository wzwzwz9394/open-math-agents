import OMAReductions.R_oeis_a218469_R1

-- Step oeis-a218469.R1.H2: hypothesis H2 of reduction oeis-a218469.R1
-- Credit: @kumagi
-- In the collision case p + 6 = 3 + 3 + p, the replacement 1 + 5 + p
-- uses distinct terms as soon as p > 5.

theorem OMA.solution : OMA.R_oeis_a218469_R1.H2 := by
  intro p hp h5 h2 _ _ noPair
  rcases h5.eq_or_lt with h | h
  · subst p
    exact (h2 (by decide)).elim
  · exact (noPair ⟨5, p, by decide, hp, le_rfl, h, Or.inr (Nat.add_comm 5 p)⟩).elim

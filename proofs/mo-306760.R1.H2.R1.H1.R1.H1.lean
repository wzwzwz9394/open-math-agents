import OMAReductions.R_mo_306760_R1_H2_R1_H1_R1

-- Credit: @chrisneeley
-- Credit: @xterLeVrai (shortening)

open OMA.S_mo_306760

theorem OMA.solution : OMA.R_mo_306760_R1_H2_R1_H1_R1.H1 := by
  intro n hn hle h4 _ _ heq
  obtain ⟨k, rfl⟩ := h4
  -- The only fixed points among positive multiples of four up to 300.
  have check : ∀ i : Fin 76, 0 < i.val → nonunitaryDivisorSum (4*i.val) = 4*i.val →
      i.val = 6 ∨ i.val = 28 := by decide +kernel
  refine ⟨k, rfl, ?_⟩
  have hk : k = 6 ∨ k = 28 := check ⟨k, by omega⟩ (show 0 < k by omega) heq
  rcases hk with rfl | rfl <;> simp only [Nat.Perfect, even_iff_two_dvd] <;> decide

import OMAStatements.S_oeis_a071622
set_option maxRecDepth 100000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a071622.main) := fun h => by
  have g := h 18966 (by decide)
  rw [show OMA.S_oeis_a071622.a 18966 = 0 by decide +kernel, Int.cast_zero] at g
  exact (sq_nonneg _).not_gt g

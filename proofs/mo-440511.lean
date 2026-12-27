import OMAStatements.S_mo_440511

theorem OMA.solution : type_of% @OMA.S_mo_440511.main := by
  intro K f
  rw [lipschitzWith_iff_dist_le_mul]
  constructor
  · intro hL x h
    simpa [Real.dist_eq] using hL (x + h) x
  · intro H x y
    simpa [Real.dist_eq] using H y (x - y)

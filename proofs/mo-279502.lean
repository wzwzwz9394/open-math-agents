import OMAStatements.S_mo_279502

theorem OMA.solution : type_of% @OMA.S_mo_279502.main := fun a c d ha _ h => by
  have : c / a = 0 := by linear_combination -(h 1 + h (-1) - 2 * h 0)
  simp_all [ha.ne']

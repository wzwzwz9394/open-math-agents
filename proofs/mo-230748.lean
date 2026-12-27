import OMAStatements.S_mo_230748

theorem OMA.solution : type_of% @OMA.S_mo_230748.main := fun a b c d e f h => by
  and_intros <;> linarith [h 0 0, h 1 0, h (-1) 0, h 0 1, h 0 (-1), h 1 1]

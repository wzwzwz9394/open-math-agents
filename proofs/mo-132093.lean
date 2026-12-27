import OMAStatements.S_mo_132093

theorem OMA.solution : type_of% @OMA.S_mo_132093.main := ⟨by intros; ring, fun a b c d h => by
  have := h 1 0 1 0; have := h 1 0 0 1; have := h 0 1 1 0; have := h 0 1 0 1; simp_all⟩

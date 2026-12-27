import OMAReductions.R_mo_435985_R1


theorem OMA.solution : OMA.R_mo_435985_R1.H1 := by
  intro p _ K _ _ hndvd
  exact ⟨K, inferInstance, inferInstance, inferInstance, ⟨0, by simp⟩, hndvd⟩

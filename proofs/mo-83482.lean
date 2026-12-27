import OMAStatements.S_mo_83482

theorem OMA.solution : type_of% @OMA.S_mo_83482.main :=
  ⟨fun _ ht => ht.ne,
    fun _ h0 hpos δ hδ => ⟨δ / 2, by linarith, by linarith, by
      rw [hpos _ (by linarith), h0]
      norm_num⟩⟩

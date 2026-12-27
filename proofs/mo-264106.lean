import OMAStatements.S_mo_264106

theorem OMA.solution : type_of% @OMA.S_mo_264106.main :=
  ⟨fun A _ a b c => (mul_assoc a b c).symm, by
    intro A _ h0 ⟨x, hx⟩ hinj
    apply hx
    apply hinj
    ext b
    simp [h0]⟩

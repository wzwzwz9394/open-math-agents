import OMAStatements.S_oeis_a298799


theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a298799.main) := fun h =>
  absurd (h 19 362 (by decide) rfl (by decide) (by rintro ⟨_,_,_,_,_,_⟩; omega)) (by decide +kernel)

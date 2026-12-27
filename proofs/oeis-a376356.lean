import OMAStatements.S_oeis_a376356
open OMA.S_oeis_a376356

set_option maxRecDepth 100000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376356.main) := fun h => by
  have := h.le ⟨5256895, 5256905, by unfold Consecutive; decide +kernel, (rfl : 10 = _)⟩
  simp at this

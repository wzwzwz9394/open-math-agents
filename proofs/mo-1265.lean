import OMAStatements.S_mo_1265
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_1265.main := fun k hk ⟨m, hm⟩ => by
  rcases le_or_gt m (2 * k + 1) with h | h <;> nlinarith

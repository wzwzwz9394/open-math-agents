
import OMAStatements.S_oeis_a225662

-- Original counterexample and first proof: @ppleskov.
-- Shorter certificate of the same counterexample, n = 20655 and t = 8.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a225662.main) := λ h ↦
  absurd (h 20655 8) (by rw [S_oeis_a225662.hasPreperiod]; decide)

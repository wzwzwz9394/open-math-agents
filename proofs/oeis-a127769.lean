import OMAStatements.S_oeis_a127769
import Mathlib.Tactic
theorem OMA.solution : type_of% @OMA.S_oeis_a127769.main := by
  intro t
  simp [S_oeis_a127769.term,mul_add,add_assoc, Nat.factorial_succ]
  field_simp
  ring

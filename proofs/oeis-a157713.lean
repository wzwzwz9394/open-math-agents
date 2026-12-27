import OMAStatements.S_oeis_a157713

-- Shift the recurrence to n + 2 before expanding both factorials.

theorem OMA.solution : type_of% @OMA.S_oeis_a157713.main := by
  rintro (_|_|n) <;> simp [OMA.S_oeis_a157713.a, mul_add, Nat.factorial_succ]
  field_simp
  ring

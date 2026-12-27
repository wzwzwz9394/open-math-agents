import OMAStatements.S_oeis_a217447

open OMA.S_oeis_a217447 in
theorem OMA.solution : type_of% @OMA.S_oeis_a217447.main := by
  rintro (_|_|_|_|_|_|_|_|n) <;> try decide
  simp [a,Finset.sum_range_succ,Nat.factorial_succ]
  ring

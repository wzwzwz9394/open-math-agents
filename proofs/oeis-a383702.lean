import OMAStatements.S_oeis_a383702

open OMA.S_oeis_a383702 Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a383702.main := by
  rintro (_|_|_|k) h <;> try omega
  simp [a, row, Finset.prod_range_succ, mul_add,-map_add,-eq_intCast]
  ring

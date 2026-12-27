import OMAStatements.S_oeis_a006501

open OMA.S_oeis_a006501 PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a006501.main := by
  intro n
  have h : seriesA = (1 + X ^ 2) * seriesB := by
    unfold seriesA seriesB
    congr 2
    ring
  rw [h, add_mul, one_mul, map_add, coeff_X_pow_mul']

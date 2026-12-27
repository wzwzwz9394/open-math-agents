import OMAStatements.S_arxiv_2212_10781
open OMA.S_arxiv_2212_10781 LaurentPolynomial

-- Above degree 0 only coefficients of the tail above degree 1 contribute, and those vanish.
theorem OMA.solution : type_of% @OMA.S_arxiv_2212_10781.main := by
  refine fun t h => Finset.max_le fun n m => WithBot.coe_le_coe.2 (not_lt.1 fun g => ?_)
  have z k (i : 0 < k) : t.coeff (k + n) = 0 := by
    by_contra j
    have := WithBot.coe_le_coe.1 ((Finset.le_max (Finsupp.mem_support_iff.2 j)).trans h)
    omega
  simp_all [pairedMass, T, -single_eq_C_mul_T, sq, mul_sub, sub_mul, AddMonoidAlgebra.coeff_single_mul_apply]

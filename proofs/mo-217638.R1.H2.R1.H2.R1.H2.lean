import OMAReductions.R_mo_217638_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open MvPolynomial in
theorem OMA.solution : OMA.R_mo_217638_R1_H2_R1_H2_R1.H2 := by
  intro p d n hn hd hp K _ hcl f hf
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hc := totalDegree_eq_zero_iff_eq_C.1
    (Nat.le_zero.1 (hf.finSuccEquiv_coeff_isHomogeneous d 0 rfl).totalDegree_le)
  have hdeg := Nat.lt_succ_of_le
    ((natDegree_finSuccEquiv f).trans_le ((degreeOf_le_totalDegree f 0).trans hf.totalDegree_le))
  by_cases h0 : eval (Fin.cons 1 0) f = 0
  · exact ⟨_, fun h => by simpa using congr_fun h 0, h0⟩
  have hg : ((finSuccEquiv K _ f).map (eval 1)).natDegree = d := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_map_le.trans (by omega)) fun h => h0 ?_
    rw [Polynomial.coeff_map, hc, eval_C] at h
    simp_rw [eval_eq_eval_mv_eval', Polynomial.eval_one_map, Polynomial.eval_eq_sum_range' hdeg,
      one_pow, mul_one, map_sum, Finset.sum_range_succ, eval_zero]
    rwa [Finset.sum_eq_zero, zero_add]
    intro i hi
    simp at hi
    exact (hf.finSuccEquiv_coeff_isHomogeneous i (d - i) (by omega)).coeff_eq_zero (by simp; omega)
  obtain ⟨r, hr⟩ := hcl _ (hd.trans hg.ge) (hg ▸ hp)
  exact ⟨Fin.cons r 1, fun h => by simpa using congr_fun h 1, by rwa [eval_eq_eval_mv_eval']⟩

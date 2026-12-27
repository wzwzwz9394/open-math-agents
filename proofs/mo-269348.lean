import OMAStatements.S_mo_269348

-- The integer m is the resultant of p and X^N - 1, which is a combination of the two polynomials.
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_269348.main := by
  refine fun p => ⟨fun h N hN => ?_, fun h n hn ⟨q, e⟩ => ?_⟩
  · let f := algebraMap ℤ ℚ
    have j := f.injective_int
    have hc : IsCoprime (p.map f) ((X ^ N - 1 : ℤ[X]).map f) := by
      rw [← prod_cyclotomic_eq_X_pow_sub_one hN, Polynomial.map_prod]
      refine .prod_right fun i hi => ?_
      have hi := Nat.pos_of_mem_divisors hi
      have k := (cyclotomic.irreducible_rat hi).coprime_iff_not_dvd (n := p.map f)
      rw [← map_cyclotomic i f, map_dvd_map _ j (cyclotomic.monic i ℤ)] at k
      exact (k.2 (h i hi)).symm
    have ⟨a, b, _, _, e⟩ := exists_mul_add_mul_eq_C_resultant p (X ^ N - 1) le_rfl le_rfl (.inr (by simpa using (natDegree_X_pow_sub_C (R := ℤ) (r := 1)).trans_ne hN.ne'))
    refine ⟨p.resultant (X ^ N - 1), fun z => resultant_ne_zero _ _ hc ?_, fun G _ s x u v => ?_⟩
    rotate_left
    · simpa [mul_comm _ a, mul_comm _ b, u, v] using (congr(aeval s $e x)).symm
    · simp only [natDegree_map_eq_of_injective j, resultant_map_map, z, map_zero]
  · obtain ⟨m, hm, H⟩ := h n hn
    have z := Complex.isPrimitiveRoot_exp n hn.ne'
    have r := minpoly.aeval ℤ (Complex.exp (2 * Real.pi * Complex.I / n))
    rw [← cyclotomic_eq_minpoly z hn] at r
    have := H ℂ (Algebra.lmul ℤ ℂ _) 1 (by rw [aeval_algHom_apply, e, map_mul, r]; simp) (by rw [← map_pow, z.pow_eq_one]; simp)
    simp_all

import OMAStatements.S_mo_374025
open OMA.S_mo_374025 Polynomial Submodule

-- Disjointness: compare the coefficient in degree natDegree g + n - 1. Spanning: strong induction on monomials.
theorem OMA.solution : type_of% @OMA.S_mo_374025.main := by
  intro n h z k
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt h)
  have q : (m + 1 : ℂ) ≠ 0 := by norm_cast
  have A g : twistD (m + 1) z g = derivative g + C ((m + 1) / z) * (X ^ m * g) := by simp [twistD]
  have R := Complex.isPrimitiveRoot_exp (m + 1) (by simp)
  refine ⟨⟨disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff'.2 fun p ↦ ?_)⟩, fun g ↦ ?_, fun j _ ↦ ⟨-C (m + 1 : ℂ)⁻¹ * X ^ (j + 1), ?_⟩, fun j l ↦ ?_⟩
  · rintro _ h ⟨g, rfl⟩
    have := coeff_eq_zero_of_degree_lt ((mem_degreeLT.1 h).trans_le (Nat.cast_le.2 (Nat.le_add_left m g.natDegree)))
    rw [A, coeff_add, coeff_C_mul, coeff_X_pow_mul, coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega)] at this
    simp_all
  · rw [p.as_sum_support_C_mul_X_pow]
    refine sum_mem fun i t ↦ ?_
    clear t
    rw [← smul_eq_C_mul]
    apply smul_mem
    induction i using Nat.strong_induction_on with
    | _ i s =>
      by_cases l : i < m
      · exact mem_sup_left (mem_degreeLT.2 (by simpa))
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 l)
      have := sub_mem (mem_sup_right (LinearMap.mem_range_self _ (X ^ d))) (smul_mem _ (d : ℂ) (s (d - 1) (by omega)))
      rw [A, derivative_X_pow, smul_eq_C_mul, add_sub_cancel_left, ← smul_eq_C_mul, ← pow_add] at this
      exact (smul_mem_iff _ (div_ne_zero q k)).1 this
  · simp only [A]
    simp [div_eq_mul_inv]
    ring
  · have e := congr((C $(mul_inv_cancel₀ q) : ℂ[X]))
    simp only [A]
    simp [div_eq_mul_inv] at *
    linear_combination (-C z⁻¹ * X ^ (m + 1 + j)) * e
  · rw [show 2 * Real.pi * Complex.I * ((j + 1) / (m + 1 : ℕ)) = (j + 1 : ℕ) * (2 * Real.pi * Complex.I / (m + 1 : ℕ)) by push_cast; ring, Complex.exp_nat_mul]
    exact ⟨by rw [pow_right_comm, R.pow_eq_one, one_pow], R.pow_ne_one_of_pos_of_lt (by simp) l⟩

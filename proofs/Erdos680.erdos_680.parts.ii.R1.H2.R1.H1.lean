import OMAReductions.R_Erdos680_erdos_680_parts_ii_R1_H2_R1

open Real

theorem OMA.solution : OMA.R_Erdos680_erdos_680_parts_ii_R1_H2_R1.H1 := by
  intro m hm
  refine ⟨4 * m, ?_⟩
  intro t k ht hk
  set x := sqrt (k : ℝ)
  have hx : 0 ≤ x := sqrt_nonneg _
  have hsq : x ^ 2 = (k : ℝ) := sq_sqrt (Nat.cast_nonneg _)
  have htx : (t : ℝ) ≤ x := by
    have h : (t : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hdiv : 4 ≤ x / (m : ℝ) := by
    apply (le_div_iff₀ hm').2
    exact le_trans (by exact_mod_cast ht : 4 * (m : ℝ) ≤ (t : ℝ)) htx
  have hfactor : 5 ≤ exp (x / m) := by
    linarith [add_one_le_exp (x / m)]
  -- Squaring the linear lower bound at x/2 gives the quadratic estimate.
  have hquad : (k : ℝ) ≤ 4 * exp x := by
    have hhalf : x / 2 ≤ exp (x / 2) := by linarith [add_one_le_exp (x / 2)]
    have he : exp x = exp (x / 2) ^ 2 := by
      rw [sq, ← exp_add, add_halves]
    rw [he]
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ x / 2) hhalf 2]
  rw [show (1 + 1 / (m : ℝ)) * x = x + x / m by ring, exp_add]
  linarith [exp_le_exp.mpr htx, mul_le_mul_of_nonneg_left hfactor (exp_pos x).le]

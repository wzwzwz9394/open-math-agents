import OMAStatements.S_mo_61946

theorem OMA.solution : type_of% @OMA.S_mo_61946.main := by
  intro x a b hx ha hb
  have hs2 := Real.sq_sqrt ha.le
  have ht3 : (b ^ ((1 : ℝ) / 3)) ^ 3 = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num
  have hu3 : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hs0 := Real.sqrt_nonneg a
  have ht0 : 0 ≤ b ^ ((1 : ℝ) / 3) := by positivity
  have hu0 : 0 ≤ (2:ℝ) ^ ((1 : ℝ) / 3) := by positivity
  generalize Real.sqrt a = s at hs0 hs2 ⊢
  generalize b ^ ((1 : ℝ) / 3) = t at ht0 ht3 ⊢
  generalize (2 : ℝ) ^ ((1 : ℝ) / 3) = u at hu0 hu3 ⊢
  have hv : x * (1 / x) = 1 := by field_simp
  have hv0 : 0 < 1 / x := by positivity
  generalize 1 / x = v at hv0 hv ⊢
  have hA : 2 * s ≤ v + a * x := by
    linear_combination mul_nonneg hv0.le (sq_nonneg (1 - s * x)) - (2 * s - s ^ 2 * x) * hv + x * hs2
  have hB : 3 * u / 2 * t ≤ v + b * x ^ 2 := by
    linear_combination (mul_nonneg (mul_nonneg hv0.le (sq_nonneg (u * t * x - 1))) (by positivity : 0 ≤ u * t * x + 2)) / 2 - (3 / 2 * u * t - 1 / 2 * u ^ 3 * t ^ 3 * x ^ 2) * hv + 1 / 2 * x ^ 2 * t ^ 3 * hu3 + x ^ 2 * ht3
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hA ha.le, mul_le_mul_of_nonneg_left hB hb.le, mul_pos ha hb, mul_pos (mul_pos ha hb) hx, mul_pos (mul_pos ha hb) (pow_pos hx 2)]

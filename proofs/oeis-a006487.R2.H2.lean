import OMAReductions.R_oeis_a006487_R2

theorem OMA.solution : OMA.R_oeis_a006487_R2.H2 := by
  intro p q hq hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs' : (Real.sqrt 2 : ℝ) < 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hp' : (p : ℝ) < Real.sqrt 2 * q := (div_lt_iff₀ hq').mp hp
  have hs2 : (Real.sqrt 2 * (q : ℝ)) ^ 2 = 2 * (q : ℝ) ^ 2 := by rw [mul_pow, hs]
  have hlt : (p : ℝ) ^ 2 < 2 * (q : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((p : ℝ) - Real.sqrt 2 * q),
      mul_pos (sub_pos.mpr hp') (show 0 < Real.sqrt 2 * (q : ℝ) + p by positivity)]
  have hnat : p ^ 2 + 1 ≤ 2 * q ^ 2 := by
    have : p ^ 2 < 2 * q ^ 2 := by exact_mod_cast hlt
    omega
  have hnorm : (p : ℝ) ^ 2 + 1 ≤ 2 * (q : ℝ) ^ 2 := by exact_mod_cast hnat
  have hd : 0 < Real.sqrt 2 - (p : ℝ) / q := sub_pos.mpr hp
  apply (div_le_iff₀ hd).mpr
  have hbound : Real.sqrt 2 * (q : ℝ) + p ≤ 4 * (q : ℝ) := by
    nlinarith [mul_lt_mul_of_pos_right hs' hq']
  have hmul := mul_le_mul_of_nonneg_left hbound (le_of_lt (sub_pos.mpr hp'))
  have hprod : 1 ≤ (Real.sqrt 2 * (q : ℝ) - p) * (4 * (q : ℝ)) := by
    nlinarith only [hs2, hnorm, hmul]
  have he : (Real.sqrt 2 - (p : ℝ) / q) * q = Real.sqrt 2 * q - p := by
    field_simp [ne_of_gt hq'] <;> ring
  calc
    1 ≤ (Real.sqrt 2 * (q : ℝ) - p) * (4 * (q : ℝ)) := hprod
    _ = _ := by rw [← he]; ring

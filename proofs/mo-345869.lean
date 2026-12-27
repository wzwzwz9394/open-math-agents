import OMAStatements.S_mo_345869

open OMA.S_mo_345869 Complex

theorem OMA.solution : type_of% @OMA.S_mo_345869.main := by
  intro a p k hp hk
  unfold IsBarrierScattering transCoeff reflCoeff denom
  set s := sin ((k * a : ℝ) : ℂ)
  set c := cos ((k * a : ℝ) : ℂ)
  set d := 2 * (p : ℂ) * k * c - I * (p ^ 2 + k ^ 2) * s
  set ep := exp (I * p * a)
  set ep' := exp (-I * p * a)
  set ek := exp (I * k * a)
  set ek' := exp (-I * k * a)
  have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have hk0 : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hd2 : ‖d‖ ^ 2 = 4 * p ^ 2 * k ^ 2 + (p ^ 2 - k ^ 2) ^ 2 * Real.sin (k * a) ^ 2 := by
    rw [show d = ((2 * p * k * Real.cos (k * a) : ℝ) : ℂ) +
        ((-((p ^ 2 + k ^ 2) * Real.sin (k * a)) : ℝ) : ℂ) * I by
      simp only [d, c, s, ← ofReal_cos, ← ofReal_sin]; push_cast; ring,
      Complex.sq_norm, normSq_add_mul_I]
    linear_combination 4 * p ^ 2 * k ^ 2 * Real.sin_sq_add_cos_sq (k * a)
  have hd0 : 0 < ‖d‖ ^ 2 := by rw [hd2]; positivity
  have hd : d ≠ 0 := fun h => by simp [h] at hd0
  have hi : ∀ x : ℝ, exp (I * x * a) * exp (-I * x * a) = 1 := fun x => by
    rw [← exp_add, show I * x * a + -I * x * a = 0 by ring, exp_zero]
  have hp1 : ep * ep' = 1 := hi p
  have hk1 : ek * ek' = 1 := hi k
  have he : ek = c + I * s := by
    simp only [ek, c, s, show I * (k : ℂ) * a = ((k * a : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I]; ring
  have he' : ek' = c - I * s := by
    simp only [ek', c, s, show -I * (k : ℂ) * a = -((k * a : ℝ) : ℂ) * I by push_cast; ring,
      exp_mul_I, cos_neg, sin_neg]; ring
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨p * (k + p) / d * ek', p * (k - p) / d * ek, ?_, ?_, ?_, ?_⟩
    · rw [he, he']; field_simp [hd]; dsimp [d]; ring
    · rw [he, he']; field_simp [hd]; dsimp [d]; ring
    · field_simp [hd]; linear_combination 2 * k * (hk1 - hp1)
    · field_simp [hd]; linear_combination 2 * p * (hk1 - hp1)
  · intro A B C D ⟨h1, h2, h3, h4⟩
    have hC : 2 * k * C = (k + p) * A * ep * ek' := by
      linear_combination (k * h3 + h4) * ek' - 2 * k * C * hk1
    have hD : 2 * k * D = (k - p) * A * ep * ek := by
      linear_combination (k * h3 - h4) * ek - 2 * k * D * hk1
    have hs : 4 * p * k = (p + k) * (2 * k * C) + (p - k) * (2 * k * D) := by
      linear_combination 2 * k * p * h1 + 2 * k * h2
    have hA : A * ep * d = 2 * p * k := by
      rw [hC, hD, he, he'] at hs; dsimp [d]; linear_combination -hs / 2
    refine ⟨(eq_div_iff hd).2 (by linear_combination ep' * hA - A * d * hp1), (eq_div_iff hd).2 ?_⟩
    have hf : 4 * p * k * B = (p - k) * (2 * k * C) + (p + k) * (2 * k * D) := by
      linear_combination 2 * k * p * h1 - 2 * k * h2
    rw [hC, hD, he, he'] at hf
    have h4pk : 4 * (p : ℂ) * k ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hp0) hk0
    exact mul_left_cancel₀ h4pk (by linear_combination d * hf - 2 * I * (p ^ 2 - k ^ 2) * s * hA)
  · rw [norm_div, norm_div, div_pow, div_pow, ← add_div]
    have hne : ‖ep'‖ = 1 := by
      simp only [ep', show -I * (p : ℂ) * a = (-(p * a) : ℝ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
    rw [show ‖2 * (p : ℂ) * k * ep'‖ ^ 2 = 4 * p ^ 2 * k ^ 2 by
        simp only [norm_mul, hne, mul_one, norm_ofNat, norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring,
      show ‖-I * ((p : ℂ) ^ 2 - k ^ 2) * s‖ ^ 2 = (p ^ 2 - k ^ 2) ^ 2 * Real.sin (k * a) ^ 2 by
        simp only [s, show ((p : ℂ) ^ 2 - k ^ 2) = ((p ^ 2 - k ^ 2 : ℝ) : ℂ) by push_cast; ring,
          ← ofReal_sin, norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs],
      ← hd2, div_self hd0.ne']

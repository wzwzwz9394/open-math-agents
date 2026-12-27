import OMAStatements.S_mo_496984

open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_496984.main := by
  rintro ⟨F, g, hg, hsq⟩
  set R : ℝ := 1 + ∑ z ∈ F, ‖z‖ with hRdef
  have hsum : 0 ≤ ∑ z ∈ F, ‖z‖ := Finset.sum_nonneg (fun z _ => norm_nonneg z)
  have hR : 0 < R := by linarith
  let p : ℝ → ℂ := fun t => (R : ℂ) * exp ((t : ℂ) * I)
  have hpn : ∀ t : ℝ, ‖p t‖ = R := by
    intro t
    simp only [p, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact abs_of_pos hR
  have hp : ∀ t : ℝ, p t ∈ (↑F : Set ℂ)ᶜ := by
    intro t hmem
    have hle : ‖p t‖ ≤ ∑ z ∈ F, ‖z‖ :=
      Finset.single_le_sum (f := fun z => ‖z‖) (fun z _ => norm_nonneg z) hmem
    rw [hpn] at hle
    linarith
  let d : ℝ → ℂ := fun t => ((Real.sqrt R : ℝ) : ℂ) * exp (((t / 2 : ℝ) : ℂ) * I)
  have hd0 : ∀ t, d t ≠ 0 := fun t => mul_ne_zero (by simp [hR.ne', hR.le]) (Complex.exp_ne_zero _)
  have hdsq : ∀ t, d t ^ 2 = p t := by
    intro t
    simp only [d, p, mul_pow]
    rw [← Complex.ofReal_pow, Real.sq_sqrt hR.le, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  let h : ℝ → ℂ := fun t => g (p t) / d t
  have hc : Continuous h := (hg.continuousOn.comp_continuous (by fun_prop) hp).div (by fun_prop) hd0
  have hh2 : h (2 * Real.pi) = - h 0 := by
    simp only [h, p, d]
    push_cast
    rw [Complex.exp_two_pi_mul_I, show 2 * (Real.pi : ℂ) / 2 * I = Real.pi * I by ring, Complex.exp_pi_mul_I]
    simp [div_neg]
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := 0) (b := 2 * Real.pi) (Complex.continuous_re.comp hc).continuousOn
    (show (0 : ℝ) ∈ Set.uIcc (h 0).re (h (2 * Real.pi)).re by
      rw [hh2, Complex.neg_re]; rcases le_total 0 (h 0).re with k | k <;> simp [k])
  have e : h t ^ 2 = 1 := by
    simp only [h, div_pow, hsq _ (hp t), hdsq]
    exact div_self fun h0 => by simp [p, hR.ne'] at h0
  have := congrArg Complex.re e
  simp [sq, show (h t).re = 0 from ht] at this; nlinarith [mul_self_nonneg (h t).im]

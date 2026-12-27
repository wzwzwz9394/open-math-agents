import OMAStatements.S_mo_16425

namespace Work16425

open OMA.S_mo_16425 Complex

noncomputable def f (k : ℕ) (τ z s : ℂ) : ℂ := exp (2 * Real.pi * I * k * (τ * s ^ 2 + z * s))

lemma theta_eq (k : ℕ) (m : ℤ) (τ z : ℂ) :
    theta k m τ z = ∑' n : ℤ, f k τ z ((n : ℂ) + (m : ℂ) / (2 * k)) := rfl

lemma split_int (N : ℕ) [NeZero N] (g : ℤ → ℂ) (hg : Summable g) :
    ∑' n : ℤ, g n = ∑ j : Fin N, ∑' q : ℤ, g (((j : ℕ) : ℤ) + q * (N : ℤ)) := by
  have hsp : Summable (fun p : ℤ × Fin N => g ((Int.divModEquiv N).symm p)) :=
    (Int.divModEquiv N).symm.summable_iff.2 hg
  rw [← (Int.divModEquiv N).symm.tsum_eq g, hsp.tsum_prod, Summable.tsum_comm (by exact hsp.prod_symm),
    tsum_fintype]
  refine Finset.sum_congr rfl (fun j _ => tsum_congr (fun q => ?_))
  congr 1
  simp [Int.divModEquiv, add_comm]

lemma theta_S (k : ℕ) (hk : 0 < k) (m : ℤ) (τ z : ℂ) (hτ : 0 < τ.im) :
    theta k m (-1 / τ) (z / τ)
      = (-I * τ / (2 * k)) ^ (1 / 2 : ℂ) * exp (Real.pi * I * k * z ^ 2 / (2 * τ)) *
        ∑ j ∈ Finset.range (2 * k), exp (-(Real.pi * I * m * j / k)) * theta k j τ z := by
  have hτ0 : τ ≠ 0 := by
    rintro rfl; simp at hτ
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set a : ℂ := 2 * I * k / τ with ha
  have ha0 : a ≠ 0 := by simp [ha, hk.ne', hτ0]
  have hare : 0 < a.re := by
    rw [show a.re = 2 * k * τ.im / Complex.normSq τ by
      rw [ha, Complex.div_re]; simp [Complex.mul_re, Complex.mul_im]]
    have := Complex.normSq_pos.2 hτ0
    positivity
  set μ : ℂ := (m : ℂ) / (2 * k) with hμ
  set b : ℂ := -(a / 2) * (2 * μ - z) with hb
  set E : ℂ := exp (-(Real.pi * a * (μ ^ 2 - z * μ))) with hE
  set g : ℤ → ℂ := fun n => exp (-(Real.pi * I * m * n / k)) * f k τ z ((n : ℂ) / (2 * k)) with hg
  have h1 : theta k m (-1 / τ) (z / τ)
      = E * ∑' n : ℤ, exp (-Real.pi * a * (n : ℂ) ^ 2 + 2 * Real.pi * b * n) := by
    rw [theta_eq, ← tsum_mul_left]
    refine tsum_congr (fun n => ?_)
    unfold f
    rw [← hμ, hE, ← Complex.exp_add]
    congr 1
    rw [hb, ha]
    field_simp
    ring
  have h2 : ∀ n : ℤ, E * exp (-Real.pi / a * (((-n : ℤ) : ℂ) + I * b) ^ 2)
      = exp (Real.pi * I * k * z ^ 2 / (2 * τ)) * g n := by
    intro n
    simp only [hg]
    unfold f
    rw [hE, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [hb, ha, hμ]
    push_cast
    field_simp
    ring_nf
    simp only [I_sq, show (I : ℂ) ^ 4 = 1 from I_pow_four]
    ring
  have hgs : Summable g := by
    refine ((summable_jacobiTheta₂_term_iff (z / 2 - m / (2 * k)) (τ / (2 * k))).2 ?_).congr
      fun n => ?_
    · rw [show (2 * k : ℂ) = ((2 * k : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]
      positivity
    simp only [hg]
    unfold f jacobiTheta₂_term
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring
  have h3 : ∑' n : ℤ, g n
      = ∑ j ∈ Finset.range (2 * k), exp (-(Real.pi * I * m * j / k)) * theta k j τ z := by
    have : NeZero (2 * k) := ⟨by omega⟩
    rw [split_int (2 * k) _ hgs, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [theta_eq, ← tsum_mul_left]
    refine tsum_congr fun q => ?_
    simp only [hg]
    congr 1
    · exact exp_eq_exp_iff_exists_int.2 ⟨-(m * q), by push_cast; field_simp; ring⟩
    · congr 1; push_cast; field_simp; ring
  have h5 : (1 : ℂ) / a ^ (1 / 2 : ℂ) = (-I * τ / (2 * k)) ^ (1 / 2 : ℂ) := by
    have e : -I * τ / (2 * k) = a⁻¹ := by
      rw [ha, inv_div]
      field_simp
      rw [I_sq]
      try ring
    rw [e, Complex.inv_cpow _ _ (arg_lt_pi_iff.2 (.inl hare.le)).ne, one_div]
  rw [h1, Complex.tsum_exp_neg_quadratic hare b, h5, ← tsum_comp_neg, ← h3, mul_left_comm,
    mul_assoc]
  congr 1
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr h2

lemma theta_T (k : ℕ) (hk : 0 < k) (m : ℤ) (τ z : ℂ) :
    theta k m (τ + 1) z = exp (Real.pi * I * m ^ 2 / (2 * k)) * theta k m τ z := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [theta_eq, theta_eq, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold f
  rw [← Complex.exp_add]
  exact exp_eq_exp_iff_exists_int.2 ⟨k * n ^ 2 + n * m, by push_cast; field_simp; ring⟩

lemma theta_per (k : ℕ) (hk : 0 < k) (m : ℤ) (τ z : ℂ) :
    theta k (m + 2 * k) τ z = theta k m τ z := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [theta_eq, theta_eq, ← (Equiv.addRight (-1 : ℤ)).tsum_eq]
  refine tsum_congr (fun n => ?_)
  congr 1
  simp only [Equiv.coe_addRight]
  push_cast
  field_simp
  ring

lemma sum_odd (p : ℕ) (g : ℕ → ℂ) (h0 : g 0 = 0) (h1 : g (p + 1) = 0) :
    ∑ j ∈ Finset.range (2 * (p + 1)), g j
      = ∑ i ∈ Finset.range p, (g (i + 1) + g (2 * (p + 1) - (i + 1))) := by
  rw [Finset.sum_add_distrib]
  conv_lhs => rw [two_mul, Finset.sum_range_add, Finset.sum_range_succ' g p,
    Finset.sum_range_succ' (fun x => g (p + 1 + x)) p]
  simp only [h0, h1, add_zero]
  congr 1
  rw [← Finset.sum_range_reflect (fun x => g (p + 1 + (x + 1))) p]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have := Finset.mem_range.1 hi
  congr 1
  omega

lemma alt_S (p : ℕ) (m : ℤ) (τ z : ℂ) (hτ : 0 < τ.im) :
    alt (p + 1) m (-1 / τ) (z / τ)
      = (-I * τ / (2 * ((p + 1 : ℕ) : ℂ))) ^ (1 / 2 : ℂ)
          * exp (Real.pi * I * ((p + 1 : ℕ) : ℂ) * z ^ 2 / (2 * τ))
          * (-2 * I) * ∑ i ∈ Finset.range p,
            (Real.sin (Real.pi * m * (i + 1) / (p + 1)) : ℂ) * alt (p + 1) ((i : ℤ) + 1) τ z := by
  have hk : 0 < p + 1 := Nat.succ_pos p
  have hp0 : ((p : ℂ) + 1) ≠ 0 := by exact_mod_cast hk.ne'
  set c : ℕ → ℂ := fun j => exp (-(Real.pi * I * m * j / ((p + 1 : ℕ) : ℂ)))
    - exp (-(Real.pi * I * ((-m : ℤ) : ℂ) * j / ((p + 1 : ℕ) : ℂ))) with hc
  have hcs : ∀ j : ℕ, c j = -2 * I * (Real.sin (Real.pi * m * j / (p + 1)) : ℂ) := by
    intro j
    simp only [hc, ofReal_sin, Complex.sin]
    push_cast
    ring_nf
    simp only [I_sq]
    ring
  set g : ℕ → ℂ := fun j => c j * theta (p + 1) j τ z with hg
  have h0 : g 0 = 0 := by
    simp [hg, hc]
  have h1 : g (p + 1) = 0 := by
    simp only [hg, hc]
    rw [sub_eq_zero.2, zero_mul]
    exact exp_eq_exp_iff_exists_int.2 ⟨-m, by push_cast; field_simp; ring⟩
  unfold alt
  rw [theta_S (p + 1) hk m τ z hτ, theta_S (p + 1) hk (-m) τ z hτ, ← mul_sub,
    ← Finset.sum_sub_distrib, mul_assoc _ (-2 * I)]
  congr 1
  trans ∑ j ∈ Finset.range (2 * (p + 1)), g j
  · exact Finset.sum_congr rfl fun j _ => by simp only [hg, hc]; ring
  rw [sum_odd p g h0 h1, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have := Finset.mem_range.1 hi
  have hle : i + 1 ≤ 2 * (p + 1) := by omega
  have e : ((2 * (p + 1) - (i + 1) : ℕ) : ℤ) = -((i : ℤ) + 1) + 2 * ((p + 1 : ℕ) : ℤ) := by omega
  have hcr : c (2 * (p + 1) - (i + 1)) = -c (i + 1) := by
    simp only [hc, neg_sub]
    congr 1
    · exact exp_eq_exp_iff_exists_int.2 ⟨-m, by push_cast [Nat.cast_sub hle]; field_simp; ring⟩
    · exact exp_eq_exp_iff_exists_int.2 ⟨m, by push_cast [Nat.cast_sub hle]; field_simp; ring⟩
  simp only [hg]
  rw [e, theta_per (p + 1) hk, hcr, hcs (i + 1)]
  push_cast
  ring

lemma chi_S (k l : ℕ) (τ z : ℂ) (hτ : 0 < τ.im) :
    chi k l (-1 / τ) (z / τ)
      = exp (Real.pi * I * k * z ^ 2 / (2 * τ)) *
        ∑ j ∈ Finset.range (k + 1),
          (Real.sqrt (2 / (k + 2)) * Real.sin (Real.pi * (l + 1) * (j + 1) / (k + 2)) : ℝ) *
            chi k j τ z := by
  have hτ0 : τ ≠ 0 := by
    rintro rfl; simp at hτ
  have hx : -I * τ / 4 ≠ 0 := by simp [hτ0]
  set w : ℂ := (-I * τ / 4) ^ (1 / 2 : ℂ) with hw
  have hw0 : w ≠ 0 := by simp [hw, hτ0]
  have hroot : (-I * τ / (2 * ((k + 1 + 1 : ℕ) : ℂ))) ^ (1 / 2 : ℂ)
      = (Real.sqrt (2 / (k + 2)) : ℂ) * w := by
    have hr : (0 : ℝ) ≤ 2 / (k + 2) := by positivity
    have hrne : ((2 / (k + 2) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show (2 / (k + 2) : ℝ) ≠ 0 by positivity)
    have : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
    have : ((k : ℂ) + 1 + 1) ≠ 0 := by exact_mod_cast (show k + 1 + 1 ≠ 0 by omega)
    rw [show -I * τ / (2 * ((k + 1 + 1 : ℕ) : ℂ)) = ((2 / (k + 2) : ℝ) : ℂ) * (-I * τ / 4) by
        push_cast; field_simp; ring,
      Real.sqrt_eq_rpow, Complex.ofReal_cpow hr, hw, cpow_def_of_ne_zero (mul_ne_zero hrne hx),
      cpow_def_of_ne_zero hrne, cpow_def_of_ne_zero hx, log_ofReal_mul (by positivity) hx,
      ofReal_log hr, ← exp_add, add_mul]
    norm_num
  have hden : alt 2 1 (-1 / τ) (z / τ)
      = w * exp (Real.pi * I * 2 * z ^ 2 / (2 * τ)) * (-2 * I) * alt 2 1 τ z := by
    have h := alt_S 1 1 τ z hτ
    rw [Finset.sum_range_one, show -I * τ / (2 * ((1 + 1 : ℕ) : ℂ)) = -I * τ / 4 by push_cast; ring,
      ← hw] at h
    norm_num at h ⊢
    exact h
  have hnum := alt_S (k + 1) ((l : ℤ) + 1) τ z hτ
  rw [hroot, show exp (Real.pi * I * ((k + 1 + 1 : ℕ) : ℂ) * z ^ 2 / (2 * τ))
      = exp (Real.pi * I * k * z ^ 2 / (2 * τ)) * exp (Real.pi * I * 2 * z ^ 2 / (2 * τ)) by
    rw [← exp_add]; congr 1; push_cast; ring] at hnum
  have key : ∀ a b c d e f g : ℂ, b * d * e ≠ 0 →
      a * b * (c * d) * e * f / (b * d * e * g) = c * (a * f / g) := fun a b c d e f g h => by
    rw [mul_div_assoc', ← mul_div_mul_left _ g h]; ring
  unfold chi
  rw [show k + 2 = k + 1 + 1 from rfl, hnum, hden,
    key _ _ _ _ _ _ _ (mul_ne_zero (mul_ne_zero hw0 (exp_ne_zero _)) (by simp))]
  congr 1
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring_nf

lemma alt_T (k : ℕ) (hk : 0 < k) (m : ℤ) (τ z : ℂ) :
    alt k m (τ + 1) z = exp (Real.pi * I * m ^ 2 / (2 * k)) * alt k m τ z := by
  unfold alt
  rw [theta_T k hk, theta_T k hk, mul_sub, Int.cast_neg, neg_sq]

lemma chi_T (k l : ℕ) (τ z : ℂ) :
    chi k l (τ + 1) z
      = exp (2 * Real.pi * I * (((l : ℂ) + 1) ^ 2 / (4 * (k + 2)) - 1 / 8)) * chi k l τ z := by
  unfold chi
  rw [alt_T (k + 2) (by omega), alt_T 2 (by omega), mul_div_mul_comm, ← Complex.exp_sub]
  congr 2
  have : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
  push_cast
  field_simp
  ring

lemma den_ne (t : ℝ) (ht : 0 < t) : alt 2 1 (I * t) (1 / 2) ≠ 0 := by
  have hth : ∀ m : ℤ, theta 2 m (I * t) (1 / 2)
      = ((∑' n : ℤ, Real.exp (-(4 * Real.pi * t * ((n : ℝ) + m / 4) ^ 2)) : ℝ) : ℂ)
        * exp (Real.pi / 2 * I * m) := by
    intro m
    rw [theta_eq, ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr fun n => ?_
    unfold f
    rw [ofReal_exp, ← exp_add]
    exact exp_eq_exp_iff_exists_int.2 ⟨n, by
      push_cast; linear_combination (4 * Real.pi * t * ((n : ℂ) + m / 4) ^ 2) * I_sq⟩
  have hpos : ∀ m : ℤ, 0 < ∑' n : ℤ, Real.exp (-(4 * Real.pi * t * ((n : ℝ) + m / 4) ^ 2)) := by
    intro m
    refine Summable.tsum_pos ?_ (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)
    refine (((summable_jacobiTheta₂_term_iff (I * ((t * m : ℝ) : ℂ)) (I * ((4 * t : ℝ) : ℂ))).2
      (by rw [I_mul_im, ofReal_re]; positivity)).norm.mul_left
        (Real.exp (-(Real.pi * t * m ^ 2 / 4)))).congr fun n => ?_
    simp only [norm_jacobiTheta₂_term, I_mul_im, ofReal_re, ← Real.exp_add]
    congr 1
    ring
  unfold alt
  rw [hth, hth, show Real.pi / 2 * I * ((-1 : ℤ) : ℂ) = Real.pi / 2 * I * ((1 : ℤ) : ℂ) - Real.pi * I by
    push_cast; ring, exp_sub_pi_mul_I, mul_neg, sub_neg_eq_add, ← add_mul]
  exact mul_ne_zero (by exact_mod_cast (add_pos (hpos 1) (hpos (-1))).ne') (exp_ne_zero _)

end Work16425

theorem OMA.solution : type_of% @OMA.S_mo_16425.main :=
  ⟨Work16425.theta_S, Work16425.theta_T, fun k l _ τ z h => Work16425.chi_S k l τ z h,
    Work16425.chi_T, Work16425.den_ne⟩

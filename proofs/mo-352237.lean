import OMAStatements.S_mo_352237

section

open OMA.S_mo_352237 QuadraticAlgebra

lemma cof (z : ℤ) (hz : z ≠ 0) : ∀ᶠ p : Nat.Primes in Filter.cofinite, ‖(z : ℚ_[p])‖ = 1 := by
  filter_upwards [Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually
    (Nat.cofinite_eq_atTop ▸ Filter.eventually_gt_atTop z.natAbs)] with p hp
  exact (Padic.norm_int_le_one z).antisymm (not_lt.1 fun h =>
    hz (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Padic.norm_intCast_lt_one_iff.1 h) hp))

lemma loc {F} [NormedField F] [CharZero F] {d : F} (hd : d ≠ 0) (u : QuadraticAlgebra F d 0)
    (hu : u * star u = 1) : ∃ y : QuadraticAlgebra F d 0, (IsUnit y ∧ star y = u * y) ∧
      ((∀ s t : F, ‖s + t‖ ≤ max ‖s‖ ‖t‖) → ‖u.re‖ ≤ 1 ∧ ‖u.im‖ ≤ 1 → ‖(2 : F)‖ = 1 → ‖d‖ = 1 →
        (‖y.re‖ ≤ 1 ∧ ‖y.im‖ ≤ 1) ∧ ‖y.norm‖ = 1) := by
  have h : u.re * (u.re + 0 * u.im) + d * u.im * -u.im = 1 := congrArg re hu
  have k (H : ∀ s t : F, ‖s + t‖ ≤ max ‖s‖ ‖t‖) (h2 : ‖(2 : F)‖ = 1) :
      1 ≤ max ‖1 + u.re‖ ‖1 + -u.re‖ := h2 ▸ (H _ _).trans_eq' (by ring_nf)
  by_cases c : ‖1 + -u.re‖ ≤ ‖1 + u.re‖
  · have n : (⟨1 + u.re, -u.im⟩ : QuadraticAlgebra F d 0).norm = 2 * (1 + u.re) := by
      simp only [norm_def]; linear_combination h
    refine ⟨⟨1 + u.re, -u.im⟩, ⟨isUnit_iff_norm_isUnit.2 (n ▸ Ne.isUnit (mul_ne_zero two_ne_zero
      fun h0 => ?_)), ?_⟩, fun H ⟨ha, hb⟩ h2 _ => ?_⟩
    · exact two_ne_zero
        (by linear_combination h0 + norm_le_zero_iff.1 (c.trans (norm_le_zero_iff.2 h0)) : (2 : F) = 0)
    · ext <;> simp only [re_star, re_mul, im_star, im_mul]
      · linear_combination -h
      · ring
    · have k1 := (H 1 _).trans (max_le (by simp) ha)
      refine ⟨⟨k1, by simpa using hb⟩, ?_⟩
      rw [n, norm_mul, h2, one_mul]
      exact k1.antisymm ((k H h2).trans_eq (max_eq_left c))
  · have n : (⟨d * u.im, 1 + -u.re⟩ : QuadraticAlgebra F d 0).norm = -2 * d * (1 + -u.re) := by
      simp only [norm_def]; linear_combination (-d) * h
    refine ⟨⟨d * u.im, 1 + -u.re⟩, ⟨isUnit_iff_norm_isUnit.2 (n ▸ Ne.isUnit (mul_ne_zero
      (mul_ne_zero (by norm_num) hd) fun h0 => c ((norm_le_zero_iff.2 h0).trans (norm_nonneg _)))),
      ?_⟩, fun H ⟨ha, hb⟩ h2 hd1 => ?_⟩
    · ext <;> simp only [re_star, re_mul, im_star, im_mul]
      · ring
      · linear_combination h
    · have k2 := (H 1 _).trans (max_le (by simp) ((_root_.norm_neg _).trans_le ha))
      refine ⟨⟨by simpa [hd1], k2⟩, ?_⟩
      rw [n, norm_mul, norm_mul, _root_.norm_neg, h2, hd1, one_mul, one_mul]
      exact k2.antisymm ((k H h2).trans_eq (max_eq_right (not_le.1 c).le))

theorem OMA.solution : type_of% @OMA.S_mo_352237.main := by
  intro D hD
  refine ⟨fun u hu => ?_, fun u hu => (loc (Int.cast_ne_zero.2 hD) u hu).imp fun y h => h.1,
    fun x hx c hc => ⟨fun h => ?_, ?_⟩⟩
  · choose x k using fun p => loc (Int.cast_ne_zero.2 hD) (u p) (hu.1 p)
    exact ⟨x, ⟨fun p => (k p).1.1, by
      filter_upwards [hu.2, cof 2 two_ne_zero, cof D hD] with p a b e
        using (k p).2 Padic.nonarchimedean a (by exact_mod_cast b) e⟩, fun p => (k p).1.2⟩
  · have hN := (isUnit_iff_norm_isUnit.1 hc).ne_zero
    obtain ⟨t, k⟩ : ∃ t : ∀ p : Nat.Primes, ℚ_[p], ∀ p, x p = t p • emb D p c :=
      ⟨fun p => ((x p).re * c.re - D * (x p).im * c.im) / c.norm, fun p => by
        have := congrArg im (h p).symm
        simp only [im_mul, re_star, im_star, emb] at this
        push_cast at this
        ext <;> simp only [re_smul, im_smul, smul_eq_mul, emb] <;>
          rw [div_mul_eq_mul_div, eq_div_iff (Rat.cast_ne_zero.2 hN), norm_def] <;> push_cast
        · linear_combination (D * c.im / 2 : ℚ_[p]) * this
        · linear_combination (c.re / 2 : ℚ_[p]) * this⟩
    refine ⟨t, fun p h0 => (hx.1 p).ne_zero (by rw [k p, h0, zero_smul]), ?_, k⟩
    filter_upwards [hx.2, cof _ (Rat.num_ne_zero.2 hN), cof c.norm.den (by simp)] with p h1 h2 h3
    have := h1.2
    rw [k p, (show (t p • emb D p c).norm = t p ^ 2 * c.norm by
      simp only [norm_def, re_smul, im_smul, smul_eq_mul, emb]; push_cast; ring), norm_mul,
      norm_pow, Rat.cast_def, norm_div, h2, ← Int.cast_natCast, h3, div_one, mul_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  · rintro ⟨t, -, -, k⟩ p
    rw [k p]
    ext <;> simp only [re_mul, im_mul, re_star, im_star, re_smul, im_smul, smul_eq_mul, emb] <;>
      push_cast <;> ring

end

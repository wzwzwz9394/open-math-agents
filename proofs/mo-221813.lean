import OMAStatements.S_mo_221813

section
open OMA.S_mo_221813 Complex

private lemma E {a b : ℂ} (h : ∀ t : ℝ, exp (a * t) = exp (b * t)) : a = b := by
  have := ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul a).cexp.deriv
  have := ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul b).cexp.deriv
  simp_all

private lemma B {k₁ k₂ : ℤ} {w₁ w₂ : ℂ}
    (h : ∀ z : ℂˣ, complexHeckeChar k₁ w₁ z = complexHeckeChar k₂ w₂ z) : k₁ = k₂ ∧ w₁ = w₂ :=
  ⟨by
    simpa using E (a := k₁ * I) (b := k₂ * I) fun t => by
      simpa [complexHeckeChar, ← exp_int_mul, ← mul_assoc] using h (Units.mk0 _ (exp_ne_zero (I * t))),
    E fun t => by simpa [complexHeckeChar, norm_exp] using h (Units.mk0 _ (exp_ne_zero t))⟩

theorem OMA.solution : type_of% @OMA.S_mo_221813.main :=
  ⟨⟨fun ε s => ⟨by simp [realHeckeChar, sgnFactor], fun x y => by
      rcases x.ne_zero.lt_or_gt with h | h <;> rcases y.ne_zero.lt_or_gt with g | g <;> cases ε <;>
        simp [realHeckeChar, sgnFactor, mul_neg_iff, h, g, lt_asymm h, lt_asymm g, Real.log_mul,
          mul_add, exp_add]⟩,
    fun ε₁ ε₂ s₁ s₂ h => ⟨by
      have := h (-1)
      cases ε₁ <;> cases ε₂ <;> norm_num [realHeckeChar, sgnFactor] at this <;> rfl,
      E fun t => by
        simpa [realHeckeChar, sgnFactor, lt_asymm (Real.exp_pos t)] using
          h (Units.mk0 _ (Real.exp_ne_zero t))⟩,
    fun ε s => by
      have (x : ℝˣ) : ‖realHeckeChar ε s x‖ = Real.exp (s.re * Real.log |(x : ℝ)|) := by
        unfold realHeckeChar sgnFactor; split_ifs <;> simp [norm_exp]
      simp only [this]
      exact ⟨fun h => by simpa using h (Units.mk0 _ (Real.exp_ne_zero 1)), fun h x => by simp [h]⟩,
    fun ε s n => ⟨fun h => E fun t => by
        simpa [realHeckeChar, sgnFactor, lt_asymm (Real.exp_pos t), ← exp_int_mul] using
          h (Units.mk0 _ (Real.exp_ne_zero t)) (Real.exp_pos t),
      by
        rintro rfl x hx
        simp [realHeckeChar, sgnFactor, lt_asymm hx, exp_int_mul, ← ofReal_exp, Real.exp_log hx]⟩⟩,
   fun ε hε => by
    obtain ⟨L, rfl⟩ : ∃ L, Real.exp L = ε := ⟨_, Real.exp_log (by linarith)⟩
    have hL : 0 < L := by simpa using hε
    have hL0 : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 hL.ne'
    intro u
    refine ⟨fun s₁ s₂ => ?_, fun a₁ a₂ m hm h => ?_,
      fun k => ⟨fun x₁ x₂ => ?_, fun m => ?_, fun hk n h => ?_⟩⟩
    · simp [realQuadArchChar, u, exp_eq_one_iff, eq_div_iff hL0]
      exact exists_congr fun k => by constructor <;> intro h <;> linear_combination h
    · have := congrArg (‖·‖) h
      simp [realQuadArchChar, u, Units.val_zpow_eq_zpow_val, norm_exp] at this
      have : ((a₁ : ℝ) - a₂) * (m * L) = 0 := by linear_combination this
      simpa [sub_eq_zero, hm, hL.ne'] using this
    · simp [realQuadArchChar, heckeParam, norm_exp]
    · constructor <;> simp [realQuadArchChar, heckeParam, u, Units.val_zpow_eq_zpow_val, exp_eq_one_iff] <;>
        exact ⟨k * m, by push_cast; field_simp; ring⟩
    · simpa [heckeParam, hk, hL.ne', Real.pi_ne_zero] using congrArg im h,
   ⟨fun s y hy => by
      have H (t : ℝ) (ht : t ≠ 0) : HasDerivAt (powerFn s) (powerFn s t * (s * (t⁻¹ : ℝ))) t :=
        ((Real.hasDerivAt_log ht).ofReal_comp.const_mul s).cexp
      rw [Filter.EventuallyEq.deriv_eq ((eventually_ne_nhds hy.ne').mono fun t ht => (H t ht).deriv),
        ((H y hy.ne').fun_mul ((hasDerivAt_inv hy.ne').ofReal_comp.const_mul s)).deriv]
      have : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
      push_cast
      field_simp
      ring,
    fun r => ⟨by push_cast; linear_combination -(r : ℂ) ^ 2 * I_sq, by linarith [sq_nonneg r], by simp⟩,
    fun ε hε k => by
      have := Real.log_pos hε
      refine ⟨⟨fun h => ?_, by rintro rfl; simp⟩, fun hk => lt_add_of_pos_right _ (by positivity)⟩
      by_contra! hk
      exact (lt_add_of_pos_right _ (by positivity)).ne' h⟩,
   ⟨fun k w => ⟨by simp [complexHeckeChar], fun z₁ z₂ => by
      simp [complexHeckeChar, Real.log_mul, mul_add, exp_add, mul_div_mul_comm, mul_zpow]; ring⟩,
    fun _ _ _ _ => B,
    fun k w p q => by
      have A (z : ℂˣ) : complexHeckeChar (p - q) ↑(p + q) z = z ^ p * starRingEnd ℂ z ^ q := by
        obtain ⟨a, b, h⟩ : ∃ a b : ℝ, exp (a + b * I) = z :=
          ⟨(log z).re, (log z).im, by rw [re_add_im, exp_log z.ne_zero]⟩
        rw [complexHeckeChar, ← h, ← exp_conj]
        simp [norm_exp, ← exp_sub, ← exp_int_mul, ← exp_add]
        congr 1
        ring
      exact ⟨fun h => B fun z => by rw [h, A], by rintro ⟨rfl, rfl⟩; exact A⟩⟩⟩

end

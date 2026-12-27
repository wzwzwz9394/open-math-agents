import OMAStatements.S_arxiv_2112_01976

open OMA.S_arxiv_2112_01976 Real Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_01976.main := by
  have hdr {x t : ℝ} (ht : 0 < t) : HasDerivAt (· ^ x) (x * t ^ (x - 1)) t :=
    hasDerivAt_rpow_const (Or.inl ht.ne')
  have asm {f f' f'' : ℝ → ℝ} {T : ℝ} (hT : 1 < T)
      (hd : ∀ t > 0, HasDerivAt f (f' t) t)
      (hd2 : ∀ t > 0, HasDerivAt f' (f'' t) t)
      (hpos : ∀ t ∈ Ioo 0 T, 0 < f' t)
      (hneg : ∀ t > T, f' t < 0)
      (h2 : ∀ t ∈ Ioo 0 T, f'' t ≤ 0)
      (hsign : ∀ t > 0, SignType.sign (f t) = SignType.sign (t - 1)) :
      (1 < T ∧ IsMaxOn f (Ioi 0) T) ∧
      (∀ t > 0, SignType.sign (f t) = SignType.sign (t - 1)) ∧
      (StrictMonoOn f (Ioo 0 T) ∧ ConcaveOn ℝ (Ioo 0 T) f) := by
    have hT0 : 0 < T := zero_lt_one.trans hT
    have hc : ContinuousOn f (Ioi 0) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
    have hm := strictMonoOn_of_deriv_pos (convex_Ioc 0 T) (hc.mono Ioc_subset_Ioi_self) fun x hx => by
      rw [interior_Ioc] at hx; rw [(hd x hx.1).deriv]; exact hpos x hx
    have ha := strictAntiOn_of_deriv_neg (convex_Ici T) (hc.mono fun x hx => hT0.trans_le hx) fun x hx => by
      rw [interior_Ici] at hx; rw [(hd x (hT0.trans hx)).deriv]; exact hneg x hx
    refine ⟨⟨hT, fun t ht => ?_⟩, hsign, hm.mono Ioo_subset_Ioc_self, ?_⟩
    · rcases le_or_gt t T with h | h
      · exact hm.monotoneOn ⟨ht, h⟩ ⟨hT0, le_rfl⟩ h
      · exact (ha (le_refl T) h.le h).le
    · refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := f') (f'' := f'') (convex_Ioo 0 T) (hc.mono fun x hx => hx.1) ?_ ?_ ?_ <;>
        (rw [interior_Ioo]; intro x hx)
      · exact (hd x hx.1).hasDerivWithinAt
      · exact (hd2 x hx.1).hasDerivWithinAt
      · exact h2 x hx
  intro p q hp hq
  wlog hqp : q ≤ p generalizing p q
  · have hne : p ≠ q := ne_of_lt (not_le.1 hqp)
    have hpq0 : 0 ≤ p / q := (div_pos_of_neg_of_neg hp hq).le
    rw [show g p q = g q p by
          ext t; simp [g, hne, hne.symm]; rw [← neg_sub (t ^ q), ← neg_sub q, neg_div_neg_eq],
        show τ p q = τ q p by
          simp [τ, hne, hne.symm]
          rw [← inv_div p q, inv_rpow hpq0, ← rpow_neg hpq0, ← inv_neg, neg_sub]]
    exact this q p hq hp (le_of_not_ge hqp)
  rcases hqp.eq_or_lt with rfl | hlt
  · rw [show g q q = fun t => t ^ q * log t by ext t; simp [g],
        show τ q q = exp (-1 / q) by simp [τ]]
    have hlog {t : ℝ} (ht : 0 < t) (h : t < exp (-1 / q)) : 0 < q * log t + 1 := by
      have := mul_lt_mul_of_neg_left (by simpa [log_exp] using log_lt_log ht h) hq
      rw [mul_div_cancel₀ (-1) hq.ne] at this; linarith only [this]
    refine asm (one_lt_exp_iff.2 (div_pos_of_neg_of_neg (by norm_num) hq))
      (fun t ht => ((hdr ht).mul (hasDerivAt_log ht.ne')).congr_deriv
        (by dsimp; rw [rpow_sub_one ht.ne']; field_simp))
      (fun t ht => (hdr ht).mul (((hasDerivAt_log ht.ne').const_mul q).add_const 1))
      (fun t ⟨ht, h⟩ => mul_pos (rpow_pos_of_pos ht _) (hlog ht h))
      (fun t h => by
        have := mul_lt_mul_of_neg_left (by simpa [log_exp] using log_lt_log (exp_pos _) h) hq
        rw [mul_div_cancel₀ (-1) hq.ne] at this
        exact mul_neg_of_pos_of_neg (rpow_pos_of_pos ((exp_pos _).trans h) _) (by linarith only [this]))
      (fun t ⟨ht, h⟩ => (add_neg
        (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.2 (hq.trans zero_lt_one)) (rpow_pos_of_pos ht _)) (hlog ht h))
        (mul_neg_of_pos_of_neg (rpow_pos_of_pos ht _) (mul_neg_of_neg_of_pos hq (inv_pos.2 ht)))).le)
      fun t ht => by
        rw [sign_mul, sign_pos (rpow_pos_of_pos ht _), one_mul]
        rcases lt_trichotomy t 1 with h | rfl | h
        · rw [sign_neg (log_neg ht h), sign_neg (sub_neg.2 h)]
        · simp
        · rw [sign_pos (log_pos h), sign_pos (sub_pos.2 h)]
  · have hne : p ≠ q := hlt.ne'
    have hd : 0 < p - q := sub_pos.2 hlt
    have hpq0 : 0 < p / q := div_pos_of_neg_of_neg hp hq
    rw [show g p q = fun t => (t ^ p - t ^ q) / (p - q) by ext t; simp [g, hne],
        show τ p q = (p / q) ^ (1 / (q - p)) by simp [τ, hne]]
    set T := (p / q) ^ (1 / (q - p))
    have hT1 : 1 < T := one_lt_rpow_of_pos_of_lt_one_of_neg hpq0 ((div_lt_one_of_neg hq).2 hlt)
      (div_neg_of_pos_of_neg one_pos (sub_neg.2 hlt))
    have hT0 : 0 < T := zero_lt_one.trans hT1
    have hTqp : T ^ (q - p) = p / q := by
      rw [← rpow_mul hpq0.le, one_div_mul_cancel (sub_ne_zero.2 hne.symm), rpow_one]
    have hsp {t : ℝ} (ht : 0 < t) (a : ℝ) : t ^ (p - a) * t ^ (q - p) = t ^ (q - a) := by
      rw [← rpow_add ht]; ring_nf
    have hlt_q {t : ℝ} (ht : 0 < t) (h : t < T) : q * t ^ (q - p) < p := by
      have := mul_lt_mul_of_neg_left (hTqp ▸ rpow_lt_rpow_of_neg ht h (sub_neg.2 hlt)) hq
      rwa [mul_div_cancel₀ p hq.ne] at this
    refine asm hT1
      (fun t ht => ((hdr ht).sub (hdr ht)).div_const _)
      (fun t ht => (((hdr ht).const_mul p).sub ((hdr ht).const_mul q)).div_const _)
      (fun t ⟨ht, h⟩ => div_pos (by
        have := hsp ht 1
        rw [show p * t ^ (p - 1) - q * t ^ (q - 1) = t ^ (p - 1) * (p - q * t ^ (q - p)) by rw [← this]; ring]
        exact mul_pos (rpow_pos_of_pos ht _) (sub_pos.2 (hlt_q ht h))) hd)
      (fun t h => by
        have ht := hT0.trans h
        have hqt := mul_lt_mul_of_neg_left (hTqp ▸ rpow_lt_rpow_of_neg hT0 h (sub_neg.2 hlt)) hq
        rw [mul_div_cancel₀ p hq.ne] at hqt
        have := hsp ht 1
        exact div_neg_of_neg_of_pos (by
          rw [show p * t ^ (p - 1) - q * t ^ (q - 1) = t ^ (p - 1) * (p - q * t ^ (q - p)) by rw [← this]; ring]
          exact mul_neg_of_pos_of_neg (rpow_pos_of_pos ht _) (sub_neg.2 hqt)) hd)
      (fun t ⟨ht, h⟩ => (div_neg_of_neg_of_pos (by
        have he : t ^ (p - 1 - 1) * t ^ (q - p) = t ^ (q - 1 - 1) := by simpa [sub_sub] using hsp ht (1 + 1)
        have hqt := hlt_q ht h
        rw [show p * ((p - 1) * t ^ (p - 1 - 1)) - q * ((q - 1) * t ^ (q - 1 - 1)) =
            t ^ (p - 1 - 1) * (p * (p - 1) - q * (q - 1) * t ^ (q - p)) by rw [← he]; ring]
        exact mul_neg_of_pos_of_neg (rpow_pos_of_pos ht _) (by
          nlinarith only [mul_neg_of_neg_of_pos (sub_neg.2 (hp.trans zero_lt_one)) (sub_pos.2 hqt),
            mul_neg_of_neg_of_pos (hqt.trans hp) hd])) hd).le)
      fun t ht => by
        rcases lt_trichotomy t 1 with h | rfl | h
        · rw [sign_neg (sub_neg.2 h)]
          exact sign_neg (div_neg_of_neg_of_pos (sub_neg.2 (rpow_lt_rpow_of_exponent_gt ht h hlt)) hd)
        · simp
        · rw [sign_pos (sub_pos.2 h)]
          exact sign_pos (div_pos (sub_pos.2 (rpow_lt_rpow_of_exponent_lt h hlt)) hd)

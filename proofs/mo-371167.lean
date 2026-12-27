import OMAStatements.S_mo_371167

open OMA.S_mo_371167

-- Open disc: 1 <= (n+1) * |n+1|_p gives |b (n+1)| <= C (n+1), compared with the summable series (n+1) |z|^(n+1).
-- Closed disc: the coefficients at p^k are all 1, so the terms do not tend to 0 on the unit circle.
theorem OMA.solution : type_of% @OMA.S_mo_371167.main := by
  intro p h
  have u := h.1.pos
  refine ⟨fun a b C c f z y => ?_, squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat, fun b f => ?_⟩
  · have s := ((summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one (r := ‖z‖) 1 (by simpa))).mul_left C
    refine (summable_nat_add_iff 1).1 (.of_norm_bounded s fun n => ?_)
    have k := c n
    have : 1 ≤ (n + 1) * ‖(n + 1 : ℚ_[p])‖ := by
      rw [← Nat.cast_succ, ← Nat.cast_succ, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 n.succ_ne_zero), Padic.valuation_natCast, zpow_neg, ← div_eq_mul_inv, zpow_natCast, one_le_div₀ (by positivity)]
      exact_mod_cast Nat.le_of_dvd n.succ_pos pow_padicValNat_dvd
    rw [← f, norm_mul] at k
    rw [norm_mul, norm_pow, ← mul_assoc]
    gcongr
    push_cast
    nlinarith [norm_nonneg (b (n + 1))]
  · unfold tateEx
    split_ifs with h
    · have : (n + 1 : ℝ) = p ^ Nat.log p (n + 1) := by exact_mod_cast h
      rw [h, this]
      simp
    · simp
      positivity
  · have t k : b (p ^ k) = 1 := by
      have ⟨n, e⟩ := Nat.exists_eq_add_one_of_ne_zero (pow_pos u k).ne'
      rw [e]
      exact mul_left_cancel₀ n.cast_add_one_ne_zero ((f n).trans (by rw [tateEx, if_pos (by rw [← e, Nat.log_pow h.1.one_lt])]; simp))
    exact ⟨t, fun z y s => by simpa [t, y] using (s.tendsto_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt h.1.one_lt)).norm⟩

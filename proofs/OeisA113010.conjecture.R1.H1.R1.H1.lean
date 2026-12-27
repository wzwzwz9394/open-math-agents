import OMAReductions.R_OeisA113010_conjecture_R1_H1_R1


private lemma no_hit_small :
    ∀ k ∈ Finset.Icc 3 10, ∀ s ∈ Finset.range 10,
      ¬ ((Nat.digits 10 (k ^ s)).length = k ∧ (Nat.digits 10 (k ^ s)).sum = s) := by
  decide

theorem OMA.solution : OMA.R_OeisA113010_conjecture_R1_H1_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro k s hk1 hlo hhi
    have hpos : 0 < k ^ s := lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hlo
    have hne : k ^ s ≠ 0 := Nat.pos_iff_ne_zero.mp hpos
    rw [Nat.digits_len 10 (k ^ s) (by norm_num) hne]
    have hlog_ge : k - 1 ≤ Nat.log 10 (k ^ s) :=
      (Nat.le_log_iff_pow_le (by norm_num) hne).mpr hlo
    have hlog_lt : Nat.log 10 (k ^ s) < k :=
      (Nat.log_lt_iff_lt_pow (by norm_num) hne).mpr hhi
    omega
  · intro k s hk3 hk10 ⟨hlen, hsum⟩
    have hlt : k ^ s < 10 ^ k := by
      simpa [hlen] using Nat.lt_base_pow_length_digits (b := 10) (m := k ^ s) (by norm_num)
    have hs10 : s < 10 := by
      by_contra hge
      have hs_ge : 10 ≤ s := by omega
      have hk_pos : 0 < k := by omega
      have hpow : k ^ 10 ≤ k ^ s := Nat.pow_le_pow_right hk_pos hs_ge
      interval_cases k <;> (norm_num at hpow hlt; omega)
    exact no_hit_small k (Finset.mem_Icc.mpr ⟨hk3, hk10⟩) s (Finset.mem_range.mpr hs10) ⟨hlen, hsum⟩

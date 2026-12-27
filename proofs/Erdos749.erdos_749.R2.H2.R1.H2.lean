import OMAReductions.R_Erdos749_erdos_749_R2_H2_R1

open Filter Set

theorem OMA.solution : OMA.R_Erdos749_erdos_749_R2_H2_R1.H2 := by
  intro S δ hδ K h
  unfold lowerDensity
  refine le_liminf_of_le ?_ ?_
  · exact (show IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => S.partialDensity univ n) from
      ⟨1, eventually_map.mpr (Eventually.of_forall (partialDensity_le_one S univ))⟩).isCoboundedUnder_ge
  filter_upwards [eventually_ge_atTop (2^K : ℕ)] with n hn
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  obtain ⟨k, hlo, hhi⟩ := exists_nat_pow_near (Nat.succ_le_of_lt hn') (by decide : 1 < (2 : ℕ))
  have hk : K ≤ k + 1 := by
    by_contra! hlt
    exact hhi.not_ge ((pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hlt.le).trans hn)
  have hm : (Iio n \ S).ncard ≤ (Iio (2^(k+1) : ℕ) \ S).ncard :=
    ncard_le_ncard (sdiff_subset_sdiff_left (Iio_subset_Iio hhi.le))
      ((finite_Iio _).sdiff)
  have hb := (Nat.cast_le (α := ℝ) |>.mpr hm).trans (h _ hk)
  rw [pow_succ] at hb
  have hd := mul_le_mul_of_nonneg_left (show (2 : ℝ)^k ≤ n by exact_mod_cast hlo) hδ.le
  have hc := ncard_inter_add_ncard_sdiff_eq_ncard (Iio n) S (finite_Iio n)
  rw [Nat.ncard_Iio, inter_comm] at hc
  have he := congrArg (Nat.cast : ℕ → ℝ) hc
  rw [Nat.cast_add] at he
  simp only [partialDensity, inter_univ, univ_inter, Nat.ncard_Iio]
  apply (le_div_iff₀ (by exact_mod_cast hn' : (0 : ℝ) < n)).2
  linarith

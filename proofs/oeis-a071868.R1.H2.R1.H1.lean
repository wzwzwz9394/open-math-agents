import OMAReductions.R_oeis_a071868_R1_H2_R1


open Filter Topology Finset

private lemma a_mono : Monotone OMA.S_oeis_a071868.a := by
  intro m n hmn
  unfold OMA.S_oeis_a071868.a
  apply card_le_card
  intro k hk
  simp only [mem_filter, mem_Icc] at hk ⊢
  exact ⟨⟨hk.1.1, hk.1.2.trans hmn⟩, hk.2⟩

theorem OMA.solution : OMA.R_oeis_a071868_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro c hc0 hlim
    have hnonneg : ∀ N : ℕ, 0 ≤ OMA.S_oeis_a071868.constPartialProd N := by
      intro N
      unfold OMA.S_oeis_a071868.constPartialProd
      apply prod_nonneg
      intro p hp
      have hp3 : 3 ≤ p := (mem_Icc.mp (mem_filter.mp hp).1).1
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have habs : |(-1 : ℝ) ^ ((p - 1) / 2)| = 1 := by simp
      have hle1 : (-1 : ℝ) ^ ((p - 1) / 2) ≤ 1 := (le_abs_self _).trans_eq habs
      have hdiv : ((-1 : ℝ) ^ ((p - 1) / 2)) / ((p : ℝ) - 1) ≤ 1 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
    have hge : 0 ≤ c := ge_of_tendsto' hlim hnonneg
    exact lt_of_le_of_ne hge hc0.symm
  · intro c hc hsq
    have hsqrt_top : Tendsto Nat.sqrt atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨b * b, fun n hn => Nat.le_sqrt.mpr hn⟩
    have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hstep : Tendsto (fun m : ℕ => (((m : ℝ) + 1) / (m : ℝ)) ^ 2) atTop (𝓝 1) := by
      have hbase : Tendsto (fun m : ℕ => (1 : ℝ) + (1 : ℝ) / (m : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hinv
      rw [add_zero] at hbase
      have hb : Tendsto (fun m : ℕ => ((m : ℝ) + 1) / (m : ℝ)) atTop (𝓝 1) := by
        refine hbase.congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
        have hne : (m : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      simpa using hb.pow 2
    have hstep_inv : Tendsto (fun m : ℕ => ((m : ℝ) / ((m : ℝ) + 1)) ^ 2) atTop (𝓝 1) := by
      have h := hstep.inv₀ one_ne_zero
      rw [inv_one] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
      field_simp
    have hsucc_sq : Tendsto (fun m : ℕ =>
        (OMA.S_oeis_a071868.a ((m + 1) ^ 2) : ℝ) /
          (c * (((m + 1) ^ 2 : ℕ) : ℝ) / (4 * Real.log ((m + 1 : ℕ) : ℝ)))) atTop (𝓝 1) :=
      hsq.comp (tendsto_add_atTop_nat 1)
    have hlo := (by simpa using hsq.mul hstep_inv : Tendsto _ atTop (𝓝 (1 : ℝ))).comp hsqrt_top
    have hhi := (by simpa using hsucc_sq.mul hstep : Tendsto _ atTop (𝓝 (1 : ℝ))).comp hsqrt_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop (9 : ℕ)] with n hn
      dsimp only [Function.comp_apply]
      set m := Nat.sqrt n
      have hm3 : 3 ≤ m := Nat.le_sqrt.mpr (by omega)
      have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      have hmn : m ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
      have hnm1 : n < (m + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
      have hnR_ge : (m : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hmn
      have hnR_le : (n : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by exact_mod_cast hnm1.le
      have hln_m : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
      have hln_n : 0 < Real.log (n : ℝ) := Real.log_pos (by nlinarith)
      have hlog_ge : 2 * Real.log (m : ℝ) ≤ Real.log (n : ℝ) := by
        have := Real.log_le_log (by positivity) hnR_ge
        simpa [Real.log_pow] using this
      have ha_le : (OMA.S_oeis_a071868.a (m ^ 2) : ℝ) ≤ OMA.S_oeis_a071868.a n := by
        exact_mod_cast a_mono hmn
      have ha_nn : (0 : ℝ) ≤ OMA.S_oeis_a071868.a (m ^ 2) := Nat.cast_nonneg _
      push_cast
      have hnR_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hcn_pos : (0 : ℝ) < c * (n : ℝ) := mul_pos hc hnR_pos
      have hlhs : ((OMA.S_oeis_a071868.a (m ^ 2) : ℝ) / (c * (m : ℝ) ^ 2 / (4 * Real.log (m : ℝ)))) *
          ((m : ℝ) / ((m : ℝ) + 1)) ^ 2 =
          (OMA.S_oeis_a071868.a (m ^ 2) : ℝ) * (4 * Real.log (m : ℝ)) / (c * ((m : ℝ) + 1) ^ 2) := by
        field_simp [hc.ne', hln_m.ne', (show (m : ℝ) ≠ 0 by linarith),
          (show (m : ℝ) + 1 ≠ 0 by linarith)]
      have hrhs : (OMA.S_oeis_a071868.a n : ℝ) / (c * (n : ℝ) / (2 * Real.log (n : ℝ))) =
          (OMA.S_oeis_a071868.a n : ℝ) * (2 * Real.log (n : ℝ)) / (c * (n : ℝ)) := by
        field_simp [hc.ne', hln_n.ne', hnR_pos.ne']
      rw [hlhs, hrhs, div_le_div_iff₀ (by positivity) hcn_pos]
      have hnum : (OMA.S_oeis_a071868.a (m ^ 2) : ℝ) * (4 * Real.log (m : ℝ)) ≤
          (OMA.S_oeis_a071868.a n : ℝ) * (2 * Real.log (n : ℝ)) :=
        mul_le_mul ha_le (by linarith) (by positivity) (Nat.cast_nonneg _)
      have hden : c * (n : ℝ) ≤ c * ((m : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hnR_le hc.le
      exact mul_le_mul hnum hden (by nlinarith) (by positivity)
    · filter_upwards [eventually_ge_atTop (9 : ℕ)] with n hn
      dsimp only [Function.comp_apply]
      set m := Nat.sqrt n
      have hm3 : 3 ≤ m := Nat.le_sqrt.mpr (by omega)
      have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      have hmn : m ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
      have hnm1 : n < (m + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
      have hnR_ge : (m : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hmn
      have hnR_le : (n : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by exact_mod_cast hnm1.le
      have hln_m1 : 0 < Real.log ((m : ℝ) + 1) := Real.log_pos (by linarith)
      have hln_n : 0 < Real.log (n : ℝ) := Real.log_pos (by nlinarith)
      have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.log ((m : ℝ) + 1) := by
        have := Real.log_le_log (by nlinarith) hnR_le
        simpa [Real.log_pow] using this
      have ha_le : (OMA.S_oeis_a071868.a n : ℝ) ≤ OMA.S_oeis_a071868.a ((m + 1) ^ 2) := by
        exact_mod_cast a_mono hnm1.le
      push_cast
      have hnR_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hcn_pos : (0 : ℝ) < c * (n : ℝ) := mul_pos hc hnR_pos
      have hlhs : (OMA.S_oeis_a071868.a n : ℝ) / (c * (n : ℝ) / (2 * Real.log (n : ℝ))) =
          (OMA.S_oeis_a071868.a n : ℝ) * (2 * Real.log (n : ℝ)) / (c * (n : ℝ)) := by
        field_simp [hc.ne', hln_n.ne', hnR_pos.ne']
      have hrhs : ((OMA.S_oeis_a071868.a ((m + 1) ^ 2) : ℝ) /
          (c * ((m : ℝ) + 1) ^ 2 / (4 * Real.log ((m : ℝ) + 1)))) *
          (((m : ℝ) + 1) / (m : ℝ)) ^ 2 =
          (OMA.S_oeis_a071868.a ((m + 1) ^ 2) : ℝ) * (4 * Real.log ((m : ℝ) + 1)) / (c * (m : ℝ) ^ 2) := by
        field_simp [hc.ne', hln_m1.ne', (show (m : ℝ) ≠ 0 by linarith),
          (show (m : ℝ) + 1 ≠ 0 by linarith)]
      rw [hlhs, hrhs, div_le_div_iff₀ hcn_pos (by positivity)]
      have hnum : (OMA.S_oeis_a071868.a n : ℝ) * (2 * Real.log (n : ℝ)) ≤
          (OMA.S_oeis_a071868.a ((m + 1) ^ 2) : ℝ) * (4 * Real.log ((m : ℝ) + 1)) :=
        mul_le_mul ha_le (by linarith) (by positivity) (Nat.cast_nonneg _)
      have hden : c * (m : ℝ) ^ 2 ≤ c * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hnR_ge hc.le
      exact mul_le_mul hnum hden (by positivity) (by positivity)


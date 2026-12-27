import OMAReductions.R_arxiv_2009_05000_R1_H2_R1


open Filter Topology Real

theorem OMA.solution : OMA.R_arxiv_2009_05000_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro c hc
    have hpos : 0 < c - 1 := sub_pos.mpr hc
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (c - 1))
    refine ⟨m, ?_⟩
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hgt : 1 / (c - 1) < (m : ℝ) + 1 := by linarith
    have hmul := (div_lt_iff₀ hpos).mp hgt
    rw [div_le_iff₀ hm1]
    nlinarith
  · intro n hn
    have hlog1 : ∀ᶠ x : ℝ in atTop, 0 < Real.log x :=
      Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)
    have hlog2 : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log (Real.log x) :=
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 1)
    have hn1 : ∀ᶠ x : ℝ in atTop, 1 ≤ n x :=
      hn.eventually (eventually_ge_atTop 1)
    filter_upwards [hlog1, hlog2, hn1] with x hx1 hx2 hnx
    refine ⟨hx1, le_min hx2 ?_⟩
    have hnxR : (1 : ℝ) ≤ (n x : ℝ) := by exact_mod_cast hnx
    nlinarith

import OMAReductions.R_mse_922134_R1_H1_R1


open Filter Topology

theorem OMA.solution : OMA.R_mse_922134_R1_H1_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro γ hγ n
    have hmem : γ n ∈ Set.range γ := ⟨n, rfl⟩
    rw [hγ.2] at hmem
    exact hmem.1
  · have hinv : Tendsto (fun n : ℕ => (2 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    have hnum : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - (2 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hinv
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
      have hne : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hne]
      ring
    have hinvN : Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have harg : Tendsto (fun n : ℕ => ((n : ℝ) + 2) / (n : ℝ)) atTop (𝓝 1) := by
      have hadd : Tendsto (fun n : ℕ => (1 : ℝ) + (2 : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hinvN
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      field_simp [hne]
    have hlog_diff : Tendsto (fun n : ℕ => Real.log (((n : ℝ) + 2) / (n : ℝ))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log (x := 1) one_ne_zero).tendsto.comp harg
    have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hlog_ratio : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) / Real.log (n : ℝ)) atTop (𝓝 1) := by
      have hq : Tendsto (fun n : ℕ => (1 : ℝ) + Real.log (((n : ℝ) + 2) / (n : ℝ)) / Real.log (n : ℝ))
          atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (hlog_diff.div_atTop hlog_top)
      rw [add_zero] at hq
      refine hq.congr' ?_
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlog : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
      rw [Real.log_div (by linarith) (by linarith)]
      field_simp [hlog]
      ring
    have hprod := hnum.mul hlog_ratio
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlog2 : Real.log ((n : ℝ) + 2) ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [hlog, hlog2, (show (n : ℝ) + 2 ≠ 0 by linarith)]


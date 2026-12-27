import OMAReductions.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1

-- Credit: @casadipietra
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/aab9947afedf3433afc50e54e0703b5433afbeda/proofs/Mandelbrot.volume_frontier_multibrotSet_eq_zero.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/aab9947afedf3433afc50e54e0703b5433afbeda/reductions/Mandelbrot.volume_frontier_multibrotSet_eq_zero.R2.lean (degenerate-exponent argument by @chenran818)

open MeasureTheory Mandelbrot Filter

theorem OMA.solution : OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1.H1 := by
  intro n hn
  interval_cases n
  · have hs : multibrotSet 0 = Set.univ := by
      ext c
      simp only [multibrotSet, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      intro h
      rw [← tendsto_norm_atTop_iff_cobounded] at h
      obtain ⟨K, hK⟩ := eventually_atTop.mp
        (tendsto_atTop.1 h (‖(1 : ℂ) + c‖ + 1))
      have hh := hK (K + 1) (by omega)
      simp [Function.iterate_succ_apply'] at hh
      linarith
    simp [hs]
  · have hs : multibrotSet 1 = {0} := by
      ext c
      simp only [multibrotSet, Set.mem_setOf_eq, Set.mem_singleton_iff]
      rw [← tendsto_norm_atTop_iff_cobounded]
      simp only [pow_one, add_right_iterate, zero_add,
        ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
      by_cases hc : c = 0
      · simp [hc, not_tendsto_const_atTop]
      · simpa [hc] using
          (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (norm_pos_iff.mpr hc)
    rw [hs]
    exact measure_mono_null frontier_subset_closure (by simp)

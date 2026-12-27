import OMAReductions.R_oeis_a335214_R1_H2_R1


open OMA.S_oeis_a335214

theorem OMA.solution : OMA.R_oeis_a335214_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro a hext
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · obtain ⟨f, hf, hfa⟩ := hext (i + 1)
      rw [← hfa i (by omega)]
      exact hf.1 i
    · obtain ⟨f, hf, hfa⟩ := hext (max i j + 1)
      have hi : f i = a i := hfa i (by omega)
      have hj : f j = a j := hfa j (by omega)
      exact hf.2.1 (by rw [hi, hj, hij])
  · rintro a m K ⟨i₀, rfl⟩
    exact ⟨max K (i₀ + 1), le_max_left _ _, i₀, lt_of_lt_of_le (by omega) (le_max_right _ _), rfl⟩

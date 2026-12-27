import OMAReductions.R_Erdos7_erdos_7_R3_H1_R1

theorem OMA.solution : OMA.R_Erdos7_erdos_7_R3_H1_R1.H2 := by
  intro p n hp hp3 _ hn hs hd
  have hc := hp.coprime_iff_not_dvd.mpr hd
  refine ⟨(hp.odd_of_ne_two (by omega)).mul hn,
    (Nat.squarefree_mul hc).mpr ⟨hp.squarefree, hs⟩, ?_⟩
  intro i b
  have hcop := Nat.isCoprime_iff_coprime.mpr hc
  obtain ⟨u, v, huv⟩ := hcop
  refine ⟨i + u * p * (b - i), ?_⟩
  intro z hi hb
  rw [Nat.cast_mul]
  apply (Nat.isCoprime_iff_coprime.mpr hc).mul_dvd
  · rw [← sub_sub]
    exact dvd_sub hi (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  · obtain ⟨k, hk⟩ := hb
    refine ⟨k + v * (b - i), ?_⟩
    linear_combination hk - (b - i) * huv

import OMAReductions.R_mo_105865_R1_H2_R1


theorem OMA.solution : OMA.R_mo_105865_R1_H2_R1.H1 := by
  refine ⟨inferInstance, ?_⟩
  intro n hn c he0 i j
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp [he0 i j]
  · intro m _ hm
    simp [hm]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

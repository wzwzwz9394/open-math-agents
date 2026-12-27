import OMAReductions.R_mo_503294_R1_H1_R1


theorem OMA.solution : OMA.R_mo_503294_R1_H1_R1.H1 := by
  intro k hk
  refine ⟨{k, k + 1}, ⟨k, by simp⟩, ?_, ?_, ?_⟩
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> omega
  · intro a ha b hb hlt
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · omega
    · nlinarith
    · omega
    · omega
  · intro p hp _ c
    refine ⟨⟨0, hp⟩, k, by simp, k + 1, by simp, by omega,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩

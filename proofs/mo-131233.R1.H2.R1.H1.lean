import OMAReductions.R_mo_131233_R1_H2_R1


private lemma zmod2_ne_zero_eq_one : ∀ v : ZMod 2, v ≠ 0 → v = 1 := by decide

theorem OMA.solution : OMA.R_mo_131233_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro _ a i j
    have hu1 : ∀ u : (ZMod 2)ˣ, u = 1 :=
      fun u => Units.ext (zmod2_ne_zero_eq_one (u : ZMod 2) (Units.ne_zero u))
    rw [hu1 i, hu1 j]
  · intro p _ a i j h
    rcases h with rfl | rfl | rfl
    · rfl
    · simp
    · simp

import OMAReductions.R_Bugeaud08_problem_10_8_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Bugeaud08_problem_10_8_R1_H2_R1_H2_R1.H1 := by
  intro ξ hle _ hge _ _ hbad
  have hξ : ξ = 0 := by linarith
  rcases hbad with ⟨k, _, hk⟩
  have h1 := hk 1 le_rfl
  simp only [hξ, mul_zero, distToNearestInt, round_zero, Int.cast_zero, sub_zero, abs_zero] at h1
  linarith

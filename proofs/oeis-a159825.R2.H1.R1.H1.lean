import OMAReductions.R_oeis_a159825_R2_H1_R1

-- Step oeis-a159825.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a159825.R2.H1.R1
-- Credit: @benfavre
-- The denominator of q is at most n, so it divides n!, and n! * q is an integer.

theorem OMA.solution : OMA.R_oeis_a159825_R2_H1_R1.H1 := by
  intro q n hn
  obtain ⟨c, hc⟩ := Nat.dvd_factorial q.den_pos hn
  refine ⟨q.num * c, ?_⟩
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  rw [Rat.cast_def, hc]
  push_cast
  field_simp

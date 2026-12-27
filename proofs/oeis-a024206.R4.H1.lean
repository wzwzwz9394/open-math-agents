import OMAReductions.R_oeis_a024206_R4

theorem OMA.solution : OMA.R_oeis_a024206_R4.H1 := by
  unfold OMA.R_oeis_a024206_R4.H1
  intro t p hp hp17 h
  have ht : t = Nat.sqrt (t * (t + 1)) := Nat.eq_sqrt.2 ⟨by nlinarith, by nlinarith⟩
  rw [h] at ht
  subst ht
  revert h
  interval_cases p <;> first | (exfalso; revert hp; decide) | decide +kernel

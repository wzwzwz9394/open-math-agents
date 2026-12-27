-- Source: https://oeis.org/A094339

import OMAReductions.R_oeis_a094339_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a094339_R1_H1_R1.H1 := by
  intro m hm he N
  subst m
  exact ⟨N, le_rfl, one_dvd _⟩

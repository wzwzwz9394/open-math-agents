import OMAReductions.R_oeis_a046040_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Zihanbubu, @Dugongue
-- Source: https://oeis.org/A046040

theorem OMA.solution : OMA.R_oeis_a046040_R1_H2_R1_H2_R1.H1 := by
  intro c u h
  obtain ⟨d, hd⟩ : ∃ d : ℕ, c = d + u := ⟨c-u, by omega⟩
  subst c
  have : d + u - u = d := by omega
  rw [this]
  exact ⟨by omega, by ring⟩

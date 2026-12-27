import OMAReductions.R_Erdos242_erdos_242_R1_H1_R2_H2_R1_H2_R1

/-! The bounded congruence class in the Erdős–Straus reduction contains no primes. -/

-- Step Erdos242.erdos_242.R1.H1.R2.H2.R1.H2.R1.H1
-- Credit: @qwe75983 with OpenAI Codex

theorem OMA.solution : OMA.R_Erdos242_erdos_242_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro p hp hbound h24 h5
  -- The two congruences give 49 modulo 120. All three candidates are squares.
  have h : p = 49 ∨ p = 169 ∨ p = 289 := by omega
  exfalso
  rcases h with rfl | rfl | rfl <;> norm_num at hp

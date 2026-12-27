import OMAReductions.R_oeis_a166051_R2_H2_R1_H2_R1_H1_R1

/-!
Vacuous proof of `OMA.R_oeis_a166051_R2_H2_R1_H2_R1_H1_R1.H1`: the only integers in
`(165, 465]` with `k % 168 = 21` are `189` (which is divisible by `3 ^ 2`, hence not
`Squarefree`) and `357` (for which `jacobiSym 5 357 = -1 < 0`).
-/

theorem OMA.solution : OMA.R_oeis_a166051_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro k hlo hhi hmod hsqf h5 _ _
  have hk : k = 189 ∨ k = 357 := by omega
  rcases hk with rfl | rfl
  · exfalso
    have hunit : IsUnit (3 : ℕ) := hsqf 3 (by decide)
    exact absurd hunit (by decide)
  · exact absurd h5 (by decide +kernel)

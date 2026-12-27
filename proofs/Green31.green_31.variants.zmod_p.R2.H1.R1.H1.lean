import OMAReductions.R_Green31_green_31_variants_zmod_p_R2_H1_R1

-- Step Green31.green_31.variants.zmod_p.R2.H1.R1.H1: hypothesis H1 of reduction Green31.green_31.variants.zmod_p.R2.H1.R1
-- Credit: @huurou
-- H1 := ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∀ᶠ p : ℕ in atTop, p.Prime →     ∃ T : Finset (ZMod p), IsSidon (T : Set (ZMod p)) ∧       (1 - ε) * Real.sqrt (p : ℝ) ≤ (T.card : ℝ)

theorem OMA.solution : OMA.R_Green31_green_31_variants_zmod_p_R2_H1_R1.H1 := by
  intro ε hNonpos hPos
  exact (not_lt_of_ge hNonpos hPos).elim


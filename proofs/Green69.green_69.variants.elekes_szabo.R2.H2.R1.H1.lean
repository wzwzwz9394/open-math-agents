import OMAReductions.R_Green69_green_69_variants_elekes_szabo_R2_H2_R1

-- Step Green69.green_69.variants.elekes_szabo.R2.H2.R1.H1: hypothesis H1 of reduction Green69.green_69.variants.elekes_szabo.R2.H2.R1
-- Credit: @huurou
-- H1 := ∀ c : ℝ, c ≤ 0 → 0 < c → ∃ n₀ : ℕ, ∀ A : Finset (ℝ × ℝ), n₀ < #A →     (¬ ∃ B C : Finset ℝ, A = B ×ˢ C) →     c * (#A : ℝ) ^ 2 ≤ (tripleLines A).ncard → ∃ S ⊆ A, #S = 10 ∧ OnCubic S

theorem OMA.solution : OMA.R_Green69_green_69_variants_elekes_szabo_R2_H2_R1.H1 := by
  intro c hcNonpos hcPos
  exact (not_lt_of_ge hcNonpos hcPos).elim

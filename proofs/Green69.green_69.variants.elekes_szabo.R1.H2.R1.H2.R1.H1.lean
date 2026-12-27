import OMAReductions.R_Green69_green_69_variants_elekes_szabo_R1_H2_R1_H2_R1

-- Step Green69.green_69.variants.elekes_szabo.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Green69.green_69.variants.elekes_szabo.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ c : ℝ, c ≤ 0 → 0 < c → c < 4 / 25 → ∃ d : ℕ, ∃ c' : ℝ, 0 < c' ∧ ∀ m : ℕ, ∃ n₀ : ℕ,     ∀ A : Finset (ℝ × ℝ), n₀ < #A →     AtMostOnLine 3 A →     (∀ T ⊆ A, #T = 7 → ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ 2 →       ∃ a ∈ T, MvPolynomial.eval ![a.1, a.2] F ≠ 0) →     (∀ T ⊆ A, #T = 9 → ∀ F G : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ 3 → G.totalDegree ≤ 3 →       (∀ a ∈ T, MvPolynomial.eval ![a.1, a.2] F = 0) →       (∀ a ∈ T, MvPolynomial.eval ![a.1, a.2] G = 0) →       ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • F + b • G = 0) →     (∀ B ⊆ A, m ≤ #B →       (∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧         ∀ a ∈ B, MvPolynomial.eval ![a.1, a.2] F = 0) →       ((tripleLines B).ncard : ℝ) < c' * (#B : ℝ) ^ 2) →     c * (#A : ℝ) ^ 2 ≤ (tripleLines A).ncard →     (∀ p ∈ A, c * (#A : ℝ) ≤       ({L ∈ tripleLines A | p ∈ L} : Set (AffineSubspace ℝ (ℝ × ℝ))).ncard) →     ∃ S ⊆ A, #S = 10 ∧ OnCubic S

theorem OMA.solution : OMA.R_Green69_green_69_variants_elekes_szabo_R1_H2_R1_H2_R1.H1 := by
  intro c hc_nonpos hc_pos
  exact (not_lt_of_ge hc_nonpos hc_pos).elim


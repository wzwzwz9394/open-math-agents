import OMAReductions.R_Green69_green_69_variants_elekes_szabo_R1_H2_R2

/-!
Split H2 at c = 0.
-/

namespace OMA.R_Green69_green_69_variants_elekes_szabo_R1_H2_R2_H2_R1

open Green69 Finset
open scoped Classical Pointwise

def H1 : Prop :=
  ∀ c : ℝ, c ≤ 0 → 0 < c → ∃ d : ℕ, ∃ c' : ℝ, 0 < c' ∧ ∀ m : ℕ, ∃ n₀ : ℕ,
    ∀ A : Finset (ℝ × ℝ), n₀ < #A →
    AtMostOnLine 3 A →
    (∀ T ⊆ A, #T = 7 → ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ 2 →
      ∃ a ∈ T, MvPolynomial.eval ![a.1, a.2] F ≠ 0) →
    (∀ T ⊆ A, #T = 9 → ∀ F G : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ 3 → G.totalDegree ≤ 3 →
      (∀ a ∈ T, MvPolynomial.eval ![a.1, a.2] F = 0) →
      (∀ a ∈ T, MvPolynomial.eval ![a.1, a.2] G = 0) →
      ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • F + b • G = 0) →
    (∀ B ⊆ A, m ≤ #B →
      (∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        ∀ a ∈ B, MvPolynomial.eval ![a.1, a.2] F = 0) →
      ((tripleLines B).ncard : ℝ) < c' * (#B : ℝ) ^ 2) →
    c * (#A : ℝ) ^ 2 ≤ (tripleLines A).ncard →
    (∀ p ∈ A, c * (#A : ℝ) ≤
      ({L ∈ tripleLines A | p ∈ L} : Set (AffineSubspace ℝ (ℝ × ℝ))).ncard) →
    (∀ B ⊆ A, ∀ C ⊆ A, ∀ f g : (ℝ × ℝ) →+ (ℝ × ℝ),
      Function.Injective f → Function.Injective g → ∀ U : Finset (ℝ × ℝ),
      #{xy ∈ B ×ˢ C | f xy.1 + g xy.2 ∈ U} ^ 2 ≤ 8 * #B * #C * #U) →
    ∃ S ⊆ A, #S = 10 ∧ OnCubic S

def H2 : Prop :=
  ∀ c : ℝ, 0 < c → 0 < c → ∃ d : ℕ, ∃ c' : ℝ, 0 < c' ∧ ∀ m : ℕ, ∃ n₀ : ℕ,
    ∀ A : Finset (ℝ × ℝ), n₀ < #A →
    AtMostOnLine 3 A →
    (∀ T ⊆ A, #T = 7 → ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ 2 →
      ∃ a ∈ T, MvPolynomial.eval ![a.1, a.2] F ≠ 0) →
    (∀ T ⊆ A, #T = 9 → ∀ F G : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ 3 → G.totalDegree ≤ 3 →
      (∀ a ∈ T, MvPolynomial.eval ![a.1, a.2] F = 0) →
      (∀ a ∈ T, MvPolynomial.eval ![a.1, a.2] G = 0) →
      ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • F + b • G = 0) →
    (∀ B ⊆ A, m ≤ #B →
      (∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        ∀ a ∈ B, MvPolynomial.eval ![a.1, a.2] F = 0) →
      ((tripleLines B).ncard : ℝ) < c' * (#B : ℝ) ^ 2) →
    c * (#A : ℝ) ^ 2 ≤ (tripleLines A).ncard →
    (∀ p ∈ A, c * (#A : ℝ) ≤
      ({L ∈ tripleLines A | p ∈ L} : Set (AffineSubspace ℝ (ℝ × ℝ))).ncard) →
    (∀ B ⊆ A, ∀ C ⊆ A, ∀ f g : (ℝ × ℝ) →+ (ℝ × ℝ),
      Function.Injective f → Function.Injective g → ∀ U : Finset (ℝ × ℝ),
      #{xy ∈ B ×ˢ C | f xy.1 + g xy.2 ∈ U} ^ 2 ≤ 8 * #B * #C * #U) →
    ∃ S ⊆ A, #S = 10 ∧ OnCubic S

theorem main : H1 → H2 → OMA.R_Green69_green_69_variants_elekes_szabo_R1_H2_R2.H2 := by
  intro h1 h2 c
  rcases le_or_gt c 0 with hle | hgt
  · exact h1 c hle
  · exact h2 c hgt

end OMA.R_Green69_green_69_variants_elekes_szabo_R1_H2_R2_H2_R1

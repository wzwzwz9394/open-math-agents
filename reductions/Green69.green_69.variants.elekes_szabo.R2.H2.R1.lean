import OMAReductions.R_Green69_green_69_variants_elekes_szabo_R2

/-!
Split H2 at c = 0.
-/

namespace OMA.R_Green69_green_69_variants_elekes_szabo_R2_H2_R1

open Green69
open scoped Finset

def H1 : Prop :=
  ∀ c : ℝ, c ≤ 0 → 0 < c → ∃ n₀ : ℕ, ∀ A : Finset (ℝ × ℝ), n₀ < #A →
    (¬ ∃ B C : Finset ℝ, A = B ×ˢ C) →
    c * (#A : ℝ) ^ 2 ≤ (tripleLines A).ncard → ∃ S ⊆ A, #S = 10 ∧ OnCubic S

def H2 : Prop :=
  ∀ c : ℝ, 0 < c → 0 < c → ∃ n₀ : ℕ, ∀ A : Finset (ℝ × ℝ), n₀ < #A →
    (¬ ∃ B C : Finset ℝ, A = B ×ˢ C) →
    c * (#A : ℝ) ^ 2 ≤ (tripleLines A).ncard → ∃ S ⊆ A, #S = 10 ∧ OnCubic S

theorem main : H1 → H2 → OMA.R_Green69_green_69_variants_elekes_szabo_R2.H2 := by
  intro h1 h2 c
  rcases le_or_gt c 0 with hle | hgt
  · exact h1 c hle
  · exact h2 c hgt

end OMA.R_Green69_green_69_variants_elekes_szabo_R2_H2_R1

import OMAReductions.R_ABC_abc_variants_quality_R1_H2_R1

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_ABC_abc_variants_quality_R1_H2_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∃ K : ℕ,
    {(a, b, c) : ℕ × ℕ × ℕ |
      0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ ¬ Squarefree c ∧ ¬ Squarefree (a * b) ∧
      (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < (c : ℝ) ∧
      K * ABC.radical (a * b * c) ^ 2 < a * b * c ∧
      ABC.radical c ^ 2 < c ∧
      (c : ℝ) ≤ (ABC.radical c : ℝ)^2 * (ABC.radical (a * b * c) : ℝ)^ε ∧
      (ABC.radical (a * b) : ℝ)^2 * (ABC.radical (a * b * c) : ℝ)^ε < (c : ℝ) ∧
      (∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ c)}.Finite

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∃ K : ℕ,
    {(a, b, c) : ℕ × ℕ × ℕ |
      0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ ¬ Squarefree c ∧ ¬ Squarefree (a * b) ∧
      (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < (c : ℝ) ∧
      K * ABC.radical (a * b * c) ^ 2 < a * b * c ∧
      ABC.radical c ^ 2 < c ∧
      (c : ℝ) ≤ (ABC.radical c : ℝ)^2 * (ABC.radical (a * b * c) : ℝ)^ε ∧
      (ABC.radical (a * b) : ℝ)^2 * (ABC.radical (a * b * c) : ℝ)^ε < (c : ℝ) ∧
      (∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ c)}.Finite

theorem main : H1 → H2 → OMA.R_ABC_abc_variants_quality_R1_H2_R1.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_ABC_abc_variants_quality_R1_H2_R1_H2_R1

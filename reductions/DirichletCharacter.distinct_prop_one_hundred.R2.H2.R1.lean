import OMAReductions.R_DirichletCharacter_distinct_prop_one_hundred_R2

/-!
Split H2 at M = 300.
-/

namespace OMA.R_DirichletCharacter_distinct_prop_one_hundred_R2_H2_R1

open ZetaZeros Filter Asymptotics

def H1 : Prop :=
  ∀ (M : ℕ), M ≤ 300 → ∀ [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∀ j : ℕ, 1 ≤ j → ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (j - 1) * N (DirichletCharacter.LFunction χ) T (2 * T) ≤ j * Nd (DirichletCharacter.LFunction χ) T (2 * T)

def H2 : Prop :=
  ∀ (M : ℕ), 300 < M → ∀ [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∀ j : ℕ, 1 ≤ j → ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (j - 1) * N (DirichletCharacter.LFunction χ) T (2 * T) ≤ j * Nd (DirichletCharacter.LFunction χ) T (2 * T)

theorem main : H1 → H2 → OMA.R_DirichletCharacter_distinct_prop_one_hundred_R2.H2 := by
  intro h1 h2 M
  by_cases h : M ≤ 300
  · exact h1 M h
  · exact h2 M (Nat.lt_of_not_ge h)

end OMA.R_DirichletCharacter_distinct_prop_one_hundred_R2_H2_R1

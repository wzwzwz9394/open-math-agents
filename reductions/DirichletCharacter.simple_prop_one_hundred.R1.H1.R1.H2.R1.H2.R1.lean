import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R1_H1_R1_H2_R1

/-!
Split H2 at M = 300.
-/

namespace OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (M : ℕ), M ≤ 300 → ∀ [NeZero M], 3 ≤ M → ∀ χ : DirichletCharacter ℂ M, χ.IsPrimitive →
    ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → 0 ≤ s.im →
      DirichletCharacter.LFunction χ s ≠ 0

def H2 : Prop :=
  ∀ (M : ℕ), 300 < M → ∀ [NeZero M], 3 ≤ M → ∀ χ : DirichletCharacter ℂ M, χ.IsPrimitive →
    ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → 0 ≤ s.im →
      DirichletCharacter.LFunction χ s ≠ 0

theorem main : H1 → H2 → OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 M
  by_cases h : M ≤ 300
  · exact h1 M h
  · exact h2 M (Nat.lt_of_not_ge h)

end OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H1_R1_H2_R1_H2_R1

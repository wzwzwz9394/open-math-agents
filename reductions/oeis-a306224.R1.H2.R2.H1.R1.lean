import OMAReductions.R_oeis_a306224_R1_H2_R2

/-!
Split H1 at N = 300.
-/

namespace OMA.R_oeis_a306224_R1_H2_R2_H1_R1

open ArithmeticFunction Finset

def H1 : Prop :=
  ∀ (N : ℕ), N ≤ 300 → ∀ [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

def H2 : Prop :=
  ∀ (N : ℕ), 300 < N → ∀ [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a306224_R1_H2_R2.H1 := by
  intro h1 h2 N
  by_cases h : N ≤ 300
  · exact h1 N h
  · exact h2 N (Nat.lt_of_not_ge h)

end OMA.R_oeis_a306224_R1_H2_R2_H1_R1

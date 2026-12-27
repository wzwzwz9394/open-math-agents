import OMAReductions.R_Erdos985_erdos_985_R1_H1_R1

/-!
Split H2 at M = 300.
-/

namespace OMA.R_Erdos985_erdos_985_R1_H1_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ (M : ℕ), M ≤ 300 → ∀ [NeZero M] (ψ : DirichletCharacter ℂ M),
    ψ.IsPrimitive → 1 < M →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → ψ.LFunction s ≠ 0

def H2 : Prop :=
  ∀ (M : ℕ), 300 < M → ∀ [NeZero M] (ψ : DirichletCharacter ℂ M),
    ψ.IsPrimitive → 1 < M →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → ψ.LFunction s ≠ 0

theorem main : H1 → H2 → OMA.R_Erdos985_erdos_985_R1_H1_R1.H2 := by
  intro h1 h2 M
  by_cases h : M ≤ 300
  · exact h1 M h
  · exact h2 M (Nat.lt_of_not_ge h)

end OMA.R_Erdos985_erdos_985_R1_H1_R1_H2_R1

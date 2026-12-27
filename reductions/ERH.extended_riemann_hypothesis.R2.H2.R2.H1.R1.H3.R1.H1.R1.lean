import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R1

/-!
Split H1 at q = 300.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R1_H1_R1

open Filter Topology Complex Real

def H1 : Prop :=
  ∀ (q : ℕ), q ≤ 300 → ∀ [NeZero q], 3 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ^ 2 = 1 →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 ≤ s.im → ((q = 3 ∨ q = 4) → 1 / 3 < s.im) →
      χ.LFunction s ≠ 0

def H2 : Prop :=
  ∀ (q : ℕ), 300 < q → ∀ [NeZero q], 3 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ^ 2 = 1 →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 ≤ s.im → ((q = 3 ∨ q = 4) → 1 / 3 < s.im) →
      χ.LFunction s ≠ 0

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R1.H1 := by
  intro h1 h2 q
  by_cases h : q ≤ 300
  · exact h1 q h
  · exact h2 q (Nat.lt_of_not_ge h)

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R1_H1_R1

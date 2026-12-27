import OMAReductions.R_oeis_a274721_R1_H2_R1

/-!
Split H1 at D = 300.
-/

namespace OMA.R_oeis_a274721_R1_H2_R1_H1_R1

open Pell Pell.Solution₁

def H1 : Prop :=
  ∀ D u v : ℕ, D ≤ 300 → Squarefree D → 1 < D → ¬ 17 ∣ D → 0 < u → u ^ 2 + 1 = D * v ^ 2 →
    (∀ a b : ℕ, 0 < a → a ^ 2 + 1 = D * b ^ 2 → u ≤ a) →
      ∀ h : ℕ, 7 ≤ h → 17 ^ h ∣ v → 25 ^ h ≤ u

def H2 : Prop :=
  ∀ D u v : ℕ, 300 < D → Squarefree D → 1 < D → ¬ 17 ∣ D → 0 < u → u ^ 2 + 1 = D * v ^ 2 →
    (∀ a b : ℕ, 0 < a → a ^ 2 + 1 = D * b ^ 2 → u ≤ a) →
      ∀ h : ℕ, 7 ≤ h → 17 ^ h ∣ v → 25 ^ h ≤ u

theorem main : H1 → H2 → OMA.R_oeis_a274721_R1_H2_R1.H1 := by
  intro h1 h2 D u v
  by_cases h : D ≤ 300
  · exact h1 D u v h
  · exact h2 D u v (Nat.lt_of_not_ge h)

end OMA.R_oeis_a274721_R1_H2_R1_H1_R1

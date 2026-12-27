import OMAReductions.R_oeis_a122863_R1

/-!
Split H1 at ε = 0.
-/

namespace OMA.R_oeis_a122863_R1_H1_R1

open OMA.S_oeis_a122863 Filter
open scoped Topology

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, 2 * a n ≤ k → (k : ℝ) ≤ (1 - ε) * Real.exp (n : ℝ) →
      Rep (terms (n - 1)) k ∨ Rep (terms (n - 1)) (k - a n)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, 2 * a n ≤ k → (k : ℝ) ≤ (1 - ε) * Real.exp (n : ℝ) →
      Rep (terms (n - 1)) k ∨ Rep (terms (n - 1)) (k - a n)

theorem main : H1 → H2 → OMA.R_oeis_a122863_R1.H1 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_oeis_a122863_R1_H1_R1

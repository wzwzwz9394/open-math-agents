import OMAReductions.R_oeis_a241605_R1

/-!
Split H1 at α = 0.
-/

namespace OMA.R_oeis_a241605_R1_H1_R1

open Filter

def H1 : Prop :=
  ∀ α : ℝ, α ≤ 0 → 1 < α → ∀ᶠ p : ℕ in atTop,
    p.Prime → (p % 120 = 1 ∨ p % 120 = 49) →
      ∃ i : ℕ, ¬ IsSquare ((Nat.fib i : ℕ) : ZMod p) ∧ (i : ℝ) ≤ α * Real.logb 2 (p : ℝ)

def H2 : Prop :=
  ∀ α : ℝ, 0 < α → 1 < α → ∀ᶠ p : ℕ in atTop,
    p.Prime → (p % 120 = 1 ∨ p % 120 = 49) →
      ∃ i : ℕ, ¬ IsSquare ((Nat.fib i : ℕ) : ZMod p) ∧ (i : ℝ) ≤ α * Real.logb 2 (p : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a241605_R1.H1 := by
  intro h1 h2 α
  rcases le_or_gt α 0 with hle | hgt
  · exact h1 α hle
  · exact h2 α hgt

end OMA.R_oeis_a241605_R1_H1_R1

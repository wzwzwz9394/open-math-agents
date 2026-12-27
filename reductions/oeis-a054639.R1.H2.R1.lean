import OMAReductions.R_oeis_a054639_R1

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_oeis_a054639_R1_H2_R1

open Filter OMA.S_oeis_a054639
open scoped BigOperators Topology

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ᶠ N : ℕ in atTop,
    (@Nat.count (fun p : ℕ =>
      (p.Prime ∧ (p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7)) ∧
      ∃ q > B, q.Prime ∧ 2 < q ∧ q ∣ p - 1 ∧
        (2 : ZMod p) ^ ((p - 1) / q) = 1) (Classical.decPred _) N : ℝ) *
      Real.log (N : ℝ) / N ≤ ε

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ᶠ N : ℕ in atTop,
    (@Nat.count (fun p : ℕ =>
      (p.Prime ∧ (p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7)) ∧
      ∃ q > B, q.Prime ∧ 2 < q ∧ q ∣ p - 1 ∧
        (2 : ZMod p) ^ ((p - 1) / q) = 1) (Classical.decPred _) N : ℝ) *
      Real.log (N : ℝ) / N ≤ ε

theorem main : H1 → H2 → OMA.R_oeis_a054639_R1.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_oeis_a054639_R1_H2_R1

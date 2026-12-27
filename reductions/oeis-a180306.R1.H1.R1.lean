import OMAReductions.R_oeis_a180306_R1

/-!
Split H1 at δ = 0.
-/

namespace OMA.R_oeis_a180306_R1_H1_R1

open Filter OMA.S_oeis_a180306
open scoped Topology

def H1 : Prop :=
  ∀ δ : ℝ, δ ≤ 0 → 0 < δ → δ ≤ 1 → ∀ᶠ n in atTop, ∀ m : ℕ,
    (3 + δ) * (prime n : ℝ) < m → (m : ℝ) ≤ (3 + δ) * (prime n : ℝ) + prime n →
    Even m → ∃ q r : ℕ, q.Prime ∧ prime n ≤ q ∧ r.Prime ∧ prime n ≤ r ∧ m = q + r

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → 0 < δ → δ ≤ 1 → ∀ᶠ n in atTop, ∀ m : ℕ,
    (3 + δ) * (prime n : ℝ) < m → (m : ℝ) ≤ (3 + δ) * (prime n : ℝ) + prime n →
    Even m → ∃ q r : ℕ, q.Prime ∧ prime n ≤ q ∧ r.Prime ∧ prime n ≤ r ∧ m = q + r

theorem main : H1 → H2 → OMA.R_oeis_a180306_R1.H1 := by
  intro h1 h2 δ
  rcases le_or_gt δ 0 with hle | hgt
  · exact h1 δ hle
  · exact h2 δ hgt

end OMA.R_oeis_a180306_R1_H1_R1

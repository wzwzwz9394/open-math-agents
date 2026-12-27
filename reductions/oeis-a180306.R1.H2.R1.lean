import OMAReductions.R_oeis_a180306_R1

/-!
Split H2 at δ = 0.
-/

namespace OMA.R_oeis_a180306_R1_H2_R1

open Filter OMA.S_oeis_a180306
open scoped Topology

def H1 : Prop :=
  ∀ δ : ℝ, δ ≤ 0 → 0 < δ → δ ≤ 1 → ∀ᶠ n in atTop, ∀ m : ℕ,
    (3 + δ) * (prime n : ℝ) < m → (m : ℝ) ≤ (3 + δ) * (prime n : ℝ) + prime n →
    Odd m → ∃ q r s : ℕ, q.Prime ∧ prime n ≤ q ∧ r.Prime ∧ prime n ≤ r ∧
      s.Prime ∧ prime n ≤ s ∧ m = q + r + s

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → 0 < δ → δ ≤ 1 → ∀ᶠ n in atTop, ∀ m : ℕ,
    (3 + δ) * (prime n : ℝ) < m → (m : ℝ) ≤ (3 + δ) * (prime n : ℝ) + prime n →
    Odd m → ∃ q r s : ℕ, q.Prime ∧ prime n ≤ q ∧ r.Prime ∧ prime n ≤ r ∧
      s.Prime ∧ prime n ≤ s ∧ m = q + r + s

theorem main : H1 → H2 → OMA.R_oeis_a180306_R1.H2 := by
  intro h1 h2 δ
  rcases le_or_gt δ 0 with hle | hgt
  · exact h1 δ hle
  · exact h2 δ hgt

end OMA.R_oeis_a180306_R1_H2_R1

import OMAReductions.R_oeis_a000705_R1_H2_R3_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a000705_R1_H2_R3_H2_R1_H1_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ p q b : ℕ, p ≤ 300 → p.Prime → q.Prime → p ≠ q → 2 ≤ b →
    ∀ ε : ℝ, 0 < ε → ε < 1 / 20 → Transcendental ℤ ε →
      (p : ℝ) ^ ε = 2 → (q : ℝ) ^ ε ≠ ((b : ℝ) + 1) / (b : ℝ)

def H2 : Prop :=
  ∀ p q b : ℕ, 300 < p → p.Prime → q.Prime → p ≠ q → 2 ≤ b →
    ∀ ε : ℝ, 0 < ε → ε < 1 / 20 → Transcendental ℤ ε →
      (p : ℝ) ^ ε = 2 → (q : ℝ) ^ ε ≠ ((b : ℝ) + 1) / (b : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a000705_R1_H2_R3_H2_R1.H1 := by
  intro h1 h2 p q b
  by_cases h : p ≤ 300
  · exact h1 p q b h
  · exact h2 p q b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a000705_R1_H2_R3_H2_R1_H1_R1

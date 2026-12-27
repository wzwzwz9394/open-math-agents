import OMAReductions.R_oeis_a000043_R1_H2_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p a u : ℕ, p ≤ 300 → p.Prime → 101 ≤ p → p % 4 = 1 → 2 ≤ a → Odd u → 3 ≤ u →
    p - 1 = 2 ^ a * u → Squarefree (2 ^ p - 1) →
    u ^ (2 ^ p - 2) ≡ 1 [MOD 2 ^ p - 1] →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ p - 1 → 2 * p ∣ q - 1 ∧ (q % 8 = 1 ∨ q % 8 = 7)) →
    (2 ^ p - 1).Prime

def H2 : Prop :=
  ∀ p a u : ℕ, 300 < p → p.Prime → 101 ≤ p → p % 4 = 1 → 2 ≤ a → Odd u → 3 ≤ u →
    p - 1 = 2 ^ a * u → Squarefree (2 ^ p - 1) →
    u ^ (2 ^ p - 2) ≡ 1 [MOD 2 ^ p - 1] →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ p - 1 → 2 * p ∣ q - 1 ∧ (q % 8 = 1 ∨ q % 8 = 7)) →
    (2 ^ p - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a000043_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p a u
  by_cases h : p ≤ 300
  · exact h1 p a u h
  · exact h2 p a u (Nat.lt_of_not_ge h)

end OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a002383_R1_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a002383_R1_H1_R1_H2_R1

open scoped BigOperators
open OMA.R_oeis_a002383_R1

def H1 : Prop :=
  ∀ p b c r : ℕ, p ≤ 300 → Nat.Prime p → 1000000000000000 ≤ p → 4 ≤ b → 2 ≤ c → c < b →
    Nat.Prime r → 11 ≤ r → (∑ i ∈ Finset.range 7, b ^ i) = p →
    p * (c + 1) = c ^ r + 1 → p % (14 * r) = 1 → b ^ 6 < c ^ (r - 1) →
    ∃ k : ℕ, p = k ^ 2 + k + 1

def H2 : Prop :=
  ∀ p b c r : ℕ, 300 < p → Nat.Prime p → 1000000000000000 ≤ p → 4 ≤ b → 2 ≤ c → c < b →
    Nat.Prime r → 11 ≤ r → (∑ i ∈ Finset.range 7, b ^ i) = p →
    p * (c + 1) = c ^ r + 1 → p % (14 * r) = 1 → b ^ 6 < c ^ (r - 1) →
    ∃ k : ℕ, p = k ^ 2 + k + 1

theorem main : H1 → H2 → OMA.R_oeis_a002383_R1_H1_R1.H2 := by
  intro h1 h2 p b c r
  by_cases h : p ≤ 300
  · exact h1 p b c r h
  · exact h2 p b c r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002383_R1_H1_R1_H2_R1

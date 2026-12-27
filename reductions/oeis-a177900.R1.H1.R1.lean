import OMAReductions.R_oeis_a177900_R1

namespace OMA.R_oeis_a177900_R1_H1_R1

open OMA.S_oeis_a177900

/-- Primes `11 ≤ p ≤ 109`: every such prime decomposes as `1 + q + r` with distinct primes `q, r`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p → p ≤ 109 →
    ¬ (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1 + q + r = p) →
    ∃ k : ℕ, 0 < k ∧ k ≤ (p - 1) ^ 2 ∧ properDivSum k = p

/-- Remaining primes `110 ≤ p`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 110 ≤ p →
    ¬ (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1 + q + r = p) →
    ∃ k : ℕ, 0 < k ∧ k ≤ (p - 1) ^ 2 ∧ properDivSum k = p

theorem main : H1 → H2 → OMA.R_oeis_a177900_R1.H1 := by
  intro h1 h2 p hp h11 hnot
  by_cases hle : p ≤ 109
  · exact h1 p hp h11 hle hnot
  · exact h2 p hp (by omega) hnot

end OMA.R_oeis_a177900_R1_H1_R1

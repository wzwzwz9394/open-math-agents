import OMAReductions.R_oeis_a350072_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a350072_R1_H1_R1

open Finset OMA.S_oeis_a350072

def H1 : Prop :=
  ∀ p r b : ℕ, p ≤ 300 → p.Prime → r.Prime → 5 ≤ r → Odd r →
    r ∣ nextPrime p - 1 → r - 1 < 2 * b → b < r - 1 →
    nextPrime p ^ 3 ∣ p ^ (nextPrime p - 1) - 1 →
    (∑ j ∈ range r, p ^ j) ≠ nextPrime p ^ b

def H2 : Prop :=
  ∀ p r b : ℕ, 300 < p → p.Prime → r.Prime → 5 ≤ r → Odd r →
    r ∣ nextPrime p - 1 → r - 1 < 2 * b → b < r - 1 →
    nextPrime p ^ 3 ∣ p ^ (nextPrime p - 1) - 1 →
    (∑ j ∈ range r, p ^ j) ≠ nextPrime p ^ b

theorem main : H1 → H2 → OMA.R_oeis_a350072_R1.H1 := by
  intro h1 h2 p r b
  by_cases h : p ≤ 300
  · exact h1 p r b h
  · exact h2 p r b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a350072_R1_H1_R1

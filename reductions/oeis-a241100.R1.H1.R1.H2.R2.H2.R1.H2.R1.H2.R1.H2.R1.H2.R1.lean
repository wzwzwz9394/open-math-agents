import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @Pampasgras

/-
  Finite settlement for 641 < n <= 669, leaving the unbounded tail n > 669 as a leftover
  (continuing the finite split pattern of reduction oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1).

  H1 is a finite computation: for all 28 lengths 642 <= n <= 669 and all d in {3, 7, 9},
  every one of the 84 numbers 1dd...d is composite (certified by a proper prime divisor or a
  failing base-2 Fermat test), so H1 holds vacuously.
  H2 is the same claim for n > 669; it is still open (C. Wu's conjecture on A241100).
-/

namespace OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a241100
open Finset

/-- For 641 < n <= 669: if 1 followed by copies of 3, 7, or 9 is prime, some candidate is smaller. -/
def H1 : Prop :=
  ∀ n : ℕ, 641 < n → n ≤ 669 → ∀ d : ℕ, (d = 3 ∨ d = 7 ∨ d = 9) →
    (10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)).Prime →
    ∃ q : ℕ, IsCandidate n q ∧ q < 10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)

/-- For n > 669: if 1 followed by copies of 3, 7, or 9 is prime, some candidate is smaller. -/
def H2 : Prop :=
  ∀ n : ℕ, 669 < n → ∀ d : ℕ, (d = 3 ∨ d = 7 ∨ d = 9) →
    (10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)).Prime →
    ∃ q : ℕ, IsCandidate n q ∧ q < 10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)

theorem main : H1 → H2 → OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 669 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

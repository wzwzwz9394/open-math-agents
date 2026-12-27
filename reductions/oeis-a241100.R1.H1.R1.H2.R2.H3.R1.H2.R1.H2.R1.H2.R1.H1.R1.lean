import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a241100.R1.H1.R1.H2.R2.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step oeis-a241100.R1.H1.R1.H2.R2.H3.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @Pampasgras

/-
  Split finite interval 250 < n <= 550 at n = 300 into 250 < n <= 300 and 300 < n <= 550.

  H1 is a finite computation: for each n in 251..300 one explicit prime with n - 1 digits 1 and
  leading digit 1 lies below 1333...3 < 2 * 10^(n-1), certified by a Pocklington primality
  certificate, so the premise of H3 fails at these lengths.
  H2 is the remaining finite sub-interval 300 < n <= 550.
-/

namespace OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a241100
open Finset

/-- For 250 < n <= 300: at a length with no candidate starting with 1, one of the eight numbers
a11...1 (a = 2, ..., 9) is a prime below or equal to a given candidate. -/
def H1 : Prop :=
  ∀ n : ℕ, 250 < n → n ≤ 300 → (∀ t : ℕ, IsCandidate n t → 2 * 10 ^ (n - 1) ≤ t) →
    ∀ q : ℕ, IsCandidate n q → ∃ a : ℕ, 2 ≤ a ∧ a < 10 ∧
      (a * 10 ^ (n - 1) + ∑ j ∈ range (n - 1), 10 ^ j).Prime ∧
      a * 10 ^ (n - 1) + ∑ j ∈ range (n - 1), 10 ^ j ≤ q

/-- For 300 < n <= 550: at a length with no candidate starting with 1, one of the eight numbers
a11...1 (a = 2, ..., 9) is a prime below or equal to a given candidate. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 550 → (∀ t : ℕ, IsCandidate n t → 2 * 10 ^ (n - 1) ≤ t) →
    ∀ q : ℕ, IsCandidate n q → ∃ a : ℕ, 2 ≤ a ∧ a < 10 ∧
      (a * 10 ^ (n - 1) + ∑ j ∈ range (n - 1), 10 ^ j).Prime ∧
      a * 10 ^ (n - 1) + ∑ j ∈ range (n - 1), 10 ^ j ≤ q

theorem main : H1 → H2 → OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h hhi
  · exact h1 n hlo h

end OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

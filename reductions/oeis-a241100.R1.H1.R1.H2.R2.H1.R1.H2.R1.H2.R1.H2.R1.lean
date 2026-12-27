import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1

-- Reduction oeis-a241100.R1.H1.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1 of step oeis-a241100.R1.H1.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2
-- Credit: @Pampasgras

/-
  Finite settlement for 250 < n <= 300, leaving the unbounded tail n > 300 as a leftover
  (continuing the finite split pattern of reduction oeis-a241100.R1.H1.R1.H2.R2.H1.R1.H2.R1.H2.R1).

  H1 is a finite computation: for each such n one explicit prime with n - 1 equal digits
  (certified by Morrison N + 1 Lucas or Pocklington primality certificate) is a candidate of length n.
  H2 is the same claim for n > 300; it is still open (C. Wu's conjecture on A241100).
-/

namespace OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a241100

/-- For 250 < n <= 300 some prime of length n has all but at most one decimal digit equal. -/
def H1 : Prop := ∀ n : ℕ, 250 < n → n ≤ 300 → ∃ q : ℕ, IsCandidate n q

/-- For n > 300 some prime of length n has all but at most one decimal digit equal. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → ∃ q : ℕ, IsCandidate n q

theorem main : H1 → H2 → OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

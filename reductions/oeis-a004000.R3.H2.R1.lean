import OMAReductions.R_oeis_a004000_R3

namespace OMA.R_oeis_a004000_R3_H2_R1

open OMA.S_oeis_a004000

/-- Sorted numbers congruent to three modulo nine with at most 6 digits reach a cycle. -/
def H1 : Prop := ∀ m : ℕ, (Nat.digits 10 m).SortedGE → m % 9 = 3 →
  (Nat.digits 10 m).length ≤ 6 →
  ∃ i p : ℕ, 0 < p ∧ (rats^[2])^[i + p] m = (rats^[2])^[i] m

/-- Sorted numbers congruent to three modulo nine with more than 6 digits reach a cycle. -/
def H2 : Prop := ∀ m : ℕ, (Nat.digits 10 m).SortedGE → m % 9 = 3 →
  6 < (Nat.digits 10 m).length →
  ∃ i p : ℕ, 0 < p ∧ (rats^[2])^[i + p] m = (rats^[2])^[i] m

theorem main : H1 → H2 → OMA.R_oeis_a004000_R3.H2 := by
  intro finite tail m hsort hmod
  rcases le_or_gt (Nat.digits 10 m).length 6 with h | h
  · exact finite m hsort hmod h
  · exact tail m hsort hmod h

end OMA.R_oeis_a004000_R3_H2_R1

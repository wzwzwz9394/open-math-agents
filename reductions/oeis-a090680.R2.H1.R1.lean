import OMAReductions.R_oeis_a090680_R2

/-!
Split H1 at n = 1300.
-/

namespace OMA.R_oeis_a090680_R2_H1_R1

open OMA.S_oeis_a090680

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 1300 → Even n →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n

def H2 : Prop :=
  ∀ n : ℕ, 1300 < n → Even n →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n

theorem main : H1 → H2 → OMA.R_oeis_a090680_R2.H1 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1300
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a090680_R2_H1_R1

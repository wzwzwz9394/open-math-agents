import OMAReductions.R_oeis_a069160_R1_H2_R1_H2_R1_H2_R1

/-!
Split H2 at n = 4900.
-/

namespace OMA.R_oeis_a069160_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 4600 < n → n ≤ 4900 → 1 ≤ n → ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 4900 < n → 1 ≤ n → ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a069160_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 4900
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a069160_R1_H2_R1_H2_R1_H2_R1_H2_R1

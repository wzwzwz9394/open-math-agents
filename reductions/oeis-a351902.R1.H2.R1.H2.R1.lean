import OMAReductions.R_oeis_a351902_R1_H2_R1

/-!
Split H2 at n = 262444.
-/

namespace OMA.R_oeis_a351902_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 262144 ≤ n → n ≤ 262444 → (∃ a b : ℕ, n = 4^(a+1) * (8*b+7)) →
    ∃ w d m : ℕ, 0 < w ∧ 0 < d ∧ 0 < m ∧ ¬ IsSquare m ∧
      (∃ k : ℤ, (m : ℤ) ∣ k^2+k-1) ∧ n = w^2 + 1 + d^2*m

def H2 : Prop :=
  ∀ n : ℕ, 262444 < n → (∃ a b : ℕ, n = 4^(a+1) * (8*b+7)) →
    ∃ w d m : ℕ, 0 < w ∧ 0 < d ∧ 0 < m ∧ ¬ IsSquare m ∧
      (∃ k : ℤ, (m : ℤ) ∣ k^2+k-1) ∧ n = w^2 + 1 + d^2*m

theorem main : H1 → H2 → OMA.R_oeis_a351902_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 262444
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a351902_R1_H2_R1_H2_R1

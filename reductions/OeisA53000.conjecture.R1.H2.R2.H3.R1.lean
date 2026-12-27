import OMAReductions.R_OeisA53000_conjecture_R1_H2_R2

/-!
Split H3 at n = 11489125593.
-/

namespace OMA.R_OeisA53000_conjecture_R1_H2_R2_H3_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 11489125293 ≤ n → n ≤ 11489125593 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 11489125593 < n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

theorem main : H1 → H2 → OMA.R_OeisA53000_conjecture_R1_H2_R2.H3 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 11489125593
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA53000_conjecture_R1_H2_R2_H3_R1

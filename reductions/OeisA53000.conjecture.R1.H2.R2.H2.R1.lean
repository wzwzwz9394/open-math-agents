import OMAReductions.R_OeisA53000_conjecture_R1_H2_R2

/-!
Split H2 at n = 100300.
-/

namespace OMA.R_OeisA53000_conjecture_R1_H2_R2_H2_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 100000 < n → n ≤ 100300 → n ≤ 11489125293 →
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p ≤ n ^ 2 + 1854

def H2 : Prop :=
  ∀ n : ℕ, 100300 < n → n ≤ 11489125293 →
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p ≤ n ^ 2 + 1854

theorem main : H1 → H2 → OMA.R_OeisA53000_conjecture_R1_H2_R2.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 100300
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA53000_conjecture_R1_H2_R2_H2_R1

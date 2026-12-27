import OMAReductions.R_mo_268590_R2_H1_R1

/-!
Split H2 at N = 300.
-/

namespace OMA.R_mo_268590_R2_H1_R1_H2_R1

open OMA.S_mo_268590

def H1 : Prop :=
  ∀ N b k : ℕ, N ≤ 300 → 2 ≤ b → 4 ≤ k →
    (∀ i < 4, (Nat.digits (b + i) N).length = 2 * k + 1) →
    ¬ (∀ i < 4, NontrivPalindrome (b + i) N)

def H2 : Prop :=
  ∀ N b k : ℕ, 300 < N → 2 ≤ b → 4 ≤ k →
    (∀ i < 4, (Nat.digits (b + i) N).length = 2 * k + 1) →
    ¬ (∀ i < 4, NontrivPalindrome (b + i) N)

theorem main : H1 → H2 → OMA.R_mo_268590_R2_H1_R1.H2 := by
  intro h1 h2 N b k
  by_cases h : N ≤ 300
  · exact h1 N b k h
  · exact h2 N b k (Nat.lt_of_not_ge h)

end OMA.R_mo_268590_R2_H1_R1_H2_R1

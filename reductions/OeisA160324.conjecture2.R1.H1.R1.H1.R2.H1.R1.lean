import OMAReductions.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2

/-!
Split H1 at n = 1000000300.
-/

namespace OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2_H1_R1

open MeasureTheory
open OeisA160324
open OeisA160324

def H1 : Prop :=
  ∀ n : ℕ, 1000000000 < n → n ≤ 1000000300 → (6*n+1)%35∈[0,14,15,21,25,30] →
    ∃ x a b : ℤ, 6*(n:ℤ)+1=6*x^2+a^2+3*b^2 ∧ a%3=2 ∧ -1≤a+3*b ∧
      (|a-b|=1 ∨ |a-b|%4=3)

def H2 : Prop :=
  ∀ n : ℕ, 1000000300 < n → (6*n+1)%35∈[0,14,15,21,25,30] →
    ∃ x a b : ℤ, 6*(n:ℤ)+1=6*x^2+a^2+3*b^2 ∧ a%3=2 ∧ -1≤a+3*b ∧
      (|a-b|=1 ∨ |a-b|%4=3)

theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2.H1 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000000300
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2_H1_R1

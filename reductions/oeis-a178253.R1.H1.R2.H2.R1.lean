import OMAReductions.R_oeis_a178253_R1_H1_R2

/-!
Split H2 at a = 300.
-/

namespace OMA.R_oeis_a178253_R1_H1_R2_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ a b c : ℕ, a ≤ 300 → 0 < a → a < b → b < c → (a,b,c) ≠ (1,2,3) →
    (∀ i j i' j' : ℕ, i+j ≤ 24 → i'+j' ≤ 24 →
      (i ≠ i' ∨ j ≠ j') → j*b+i*a+42 ≤ j'*b+i'*a ∨ j'*b+i'*a+42 ≤ j*b+i*a) →
    (∃ i j k i' j' k' : ℕ, i+j+k ≤ 24 ∧ i'+j'+k' ≤ 24 ∧ k ≠ k' ∧
      ((k*c+j*b+i*a : ℕ) : ℤ) - ((k'*c+j'*b+i'*a : ℕ) : ℤ) < 42 ∧
      -42 < ((k*c+j*b+i*a : ℕ) : ℤ) - ((k'*c+j'*b+i'*a : ℕ) : ℤ)) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^m)).sum

def H2 : Prop :=
  ∀ a b c : ℕ, 300 < a → 0 < a → a < b → b < c → (a,b,c) ≠ (1,2,3) →
    (∀ i j i' j' : ℕ, i+j ≤ 24 → i'+j' ≤ 24 →
      (i ≠ i' ∨ j ≠ j') → j*b+i*a+42 ≤ j'*b+i'*a ∨ j'*b+i'*a+42 ≤ j*b+i*a) →
    (∃ i j k i' j' k' : ℕ, i+j+k ≤ 24 ∧ i'+j'+k' ≤ 24 ∧ k ≠ k' ∧
      ((k*c+j*b+i*a : ℕ) : ℤ) - ((k'*c+j'*b+i'*a : ℕ) : ℤ) < 42 ∧
      -42 < ((k*c+j*b+i*a : ℕ) : ℤ) - ((k'*c+j'*b+i'*a : ℕ) : ℤ)) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^m)).sum

theorem main : H1 → H2 → OMA.R_oeis_a178253_R1_H1_R2.H2 := by
  intro h1 h2 a b c
  by_cases h : a ≤ 300
  · exact h1 a b c h
  · exact h2 a b c (Nat.lt_of_not_ge h)

end OMA.R_oeis_a178253_R1_H1_R2_H2_R1

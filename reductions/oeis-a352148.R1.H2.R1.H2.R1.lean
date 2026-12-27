import OMAReductions.R_oeis_a352148_R1_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a352148_R1_H2_R1_H2_R1

open OMA.S_oeis_a352148 (P)
open OMA.S_oeis_a352148
open OMA.S_oeis_a352148
open A352148 OMA.S_oeis_a352148

def H1 : Prop :=
  ∀ k c a : ℕ, k ≤ 300 → 0 < k →
    (∀ z ∈ Nat.digits 10 c, z = 0 ∨ z = 1) → 10049880 ≤ Nat.sqrt c →
    (¬ ∀ z ∈ Nat.digits 10 (Nat.sqrt c), z = 0 ∨ z = 1) →
    a < 10^k → a % 10 = 1 → (∀ z ∈ Nat.digits 10 a, z = 0 ∨ z = 1) →
    ¬ ∀ z ∈ Nat.digits 10 ((a+10^k*Nat.sqrt c)^2+Nat.sqrt c), z = 0 ∨ z = 1

def H2 : Prop :=
  ∀ k c a : ℕ, 300 < k → 0 < k →
    (∀ z ∈ Nat.digits 10 c, z = 0 ∨ z = 1) → 10049880 ≤ Nat.sqrt c →
    (¬ ∀ z ∈ Nat.digits 10 (Nat.sqrt c), z = 0 ∨ z = 1) →
    a < 10^k → a % 10 = 1 → (∀ z ∈ Nat.digits 10 a, z = 0 ∨ z = 1) →
    ¬ ∀ z ∈ Nat.digits 10 ((a+10^k*Nat.sqrt c)^2+Nat.sqrt c), z = 0 ∨ z = 1

theorem main : H1 → H2 → OMA.R_oeis_a352148_R1_H2_R1.H2 := by
  intro h1 h2 k c a
  by_cases h : k ≤ 300
  · exact h1 k c a h
  · exact h2 k c a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a352148_R1_H2_R1_H2_R1

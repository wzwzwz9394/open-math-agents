import OMAReductions.R_mo_450427_R2_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_450427_R2_H2_R1_H2_R1

open Nat
open OMA.S_mo_450427 (HasPrimeSumPath Admissible)
open scoped BigOperators

def H1 : Prop :=
  ∀ n a b : ℕ, n ≤ 300 → 13 ≤ n → Odd n → a ∈ Finset.Icc 1 n → b ∈ Finset.Icc 1 n →
    a < b → b < n → Admissible n a b →
    (∀ m c d : ℕ, 2 ≤ m → m < n → c ∈ Finset.Icc 1 m → d ∈ Finset.Icc 1 m →
       c ≠ d → Admissible m c d → HasPrimeSumPath m c d) → HasPrimeSumPath n a b

def H2 : Prop :=
  ∀ n a b : ℕ, 300 < n → 13 ≤ n → Odd n → a ∈ Finset.Icc 1 n → b ∈ Finset.Icc 1 n →
    a < b → b < n → Admissible n a b →
    (∀ m c d : ℕ, 2 ≤ m → m < n → c ∈ Finset.Icc 1 m → d ∈ Finset.Icc 1 m →
       c ≠ d → Admissible m c d → HasPrimeSumPath m c d) → HasPrimeSumPath n a b

theorem main : H1 → H2 → OMA.R_mo_450427_R2_H2_R1.H2 := by
  intro h1 h2 n a b
  by_cases h : n ≤ 300
  · exact h1 n a b h
  · exact h2 n a b (Nat.lt_of_not_ge h)

end OMA.R_mo_450427_R2_H2_R1_H2_R1

import OMAReductions.R_mo_450427_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_450427_R1_H2_R1

open OMA.S_mo_450427

def H1 : Prop :=
  ∀ n a b : ℕ, n ≤ 300 → 8 ≤ n → Even n → a ∈ Finset.Icc 1 n → b ∈ Finset.Icc 1 n →
    Odd a → Even b → HasPrimeSumPath n a b

def H2 : Prop :=
  ∀ n a b : ℕ, 300 < n → 8 ≤ n → Even n → a ∈ Finset.Icc 1 n → b ∈ Finset.Icc 1 n →
    Odd a → Even b → HasPrimeSumPath n a b

theorem main : H1 → H2 → OMA.R_mo_450427_R1.H2 := by
  intro h1 h2 n a b
  by_cases h : n ≤ 300
  · exact h1 n a b h
  · exact h2 n a b (Nat.lt_of_not_ge h)

end OMA.R_mo_450427_R1_H2_R1

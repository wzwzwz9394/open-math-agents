import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R4

/-!
Split H2 at y = 300.
-/

namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R4_H2_R1

open Finset

def H1 : Prop :=
  ∀ y m n : ℕ, y ≤ 300 → 3 ≤ y → 4 ≤ n → n < m →
    (Odd y → Odd n) →
    (y - 1) * (2 ^ m - 1) = y ^ n - 1 →
    2 ^ m - 1 = Goormaghtigh.repunit y n →
    m ≠ 2 * n - 1 →
    False

def H2 : Prop :=
  ∀ y m n : ℕ, 300 < y → 3 ≤ y → 4 ≤ n → n < m →
    (Odd y → Odd n) →
    (y - 1) * (2 ^ m - 1) = y ^ n - 1 →
    2 ^ m - 1 = Goormaghtigh.repunit y n →
    m ≠ 2 * n - 1 →
    False

theorem main : H1 → H2 → OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R4.H2 := by
  intro h1 h2 y m n
  by_cases h : y ≤ 300
  · exact h1 y m n h
  · exact h2 y m n (Nat.lt_of_not_ge h)

end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R4_H2_R1

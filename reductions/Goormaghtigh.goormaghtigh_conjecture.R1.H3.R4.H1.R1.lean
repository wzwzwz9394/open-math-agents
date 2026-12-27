import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R4

/-!
Split H1 at x = 300.
-/

namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R4_H1_R1

open Finset

def H1 : Prop :=
  ∀ x y m n : ℕ, x ≤ 300 → 3 ≤ x → x < y → Odd x → Odd y →
    4 ≤ n → n < m → 6 ≤ m → Even m → Even n →
    (x + 1) ∣ Goormaghtigh.repunit x m → (y + 1) ∣ Goormaghtigh.repunit y n →
    (y - 1) * (x ^ m - 1) = (x - 1) * (y ^ n - 1) →
    Goormaghtigh.repunit x m = Goormaghtigh.repunit y n →
    m ≠ 2 * n - 1 → y ≠ x + 2 →
    False

def H2 : Prop :=
  ∀ x y m n : ℕ, 300 < x → 3 ≤ x → x < y → Odd x → Odd y →
    4 ≤ n → n < m → 6 ≤ m → Even m → Even n →
    (x + 1) ∣ Goormaghtigh.repunit x m → (y + 1) ∣ Goormaghtigh.repunit y n →
    (y - 1) * (x ^ m - 1) = (x - 1) * (y ^ n - 1) →
    Goormaghtigh.repunit x m = Goormaghtigh.repunit y n →
    m ≠ 2 * n - 1 → y ≠ x + 2 →
    False

theorem main : H1 → H2 → OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R4.H1 := by
  intro h1 h2 x y m n
  by_cases h : x ≤ 300
  · exact h1 x y m n h
  · exact h2 x y m n (Nat.lt_of_not_ge h)

end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R4_H1_R1

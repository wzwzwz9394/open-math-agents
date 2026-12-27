import OMAReductions.R_oeis_a047222_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_oeis_a047222_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 300 → ¬ IsSquare (6 * m) → (m % 5 = 2 ∨ m % 5 = 3) →
    Set.Infinite {p : ℕ | Nat.Prime p ∧ 6 * m < p ^ 2 ∧
      Nat.Prime (p ^ 2 - 6 * m) ∧ Nat.Prime (p ^ 2 + 6 * m)}

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → ¬ IsSquare (6 * m) → (m % 5 = 2 ∨ m % 5 = 3) →
    Set.Infinite {p : ℕ | Nat.Prime p ∧ 6 * m < p ^ 2 ∧
      Nat.Prime (p ^ 2 - 6 * m) ∧ Nat.Prime (p ^ 2 + 6 * m)}

theorem main : H1 → H2 → OMA.R_oeis_a047222_R1.H2 := by
  intro h1 h2 m hn
  by_cases h : m ≤ 300
  · exact h1 m hn h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a047222_R1_H2_R1

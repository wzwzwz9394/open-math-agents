import OMAReductions.R_GoldbachConjecture_goldbach_R1_H2_R1_H2_R1

/-!
Split H2 at m = 5350.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 5050 < m → m ≤ 5350 → ∃ p : ℕ, 3 ≤ p ∧ p ≤ m ∧
    (p = 3 ∨ p = 5 ∨ Nat.Coprime p 30) ∧ Nat.Coprime (2 * m - p) 30 ∧
    (∀ r : ℕ, r.Prime → 7 ≤ r → r ^ 2 ≤ p → ¬ r ∣ p) ∧
    (∀ r : ℕ, r.Prime → 7 ≤ r → r ^ 2 ≤ 2 * m - p → ¬ r ∣ (2 * m - p))

def H2 : Prop :=
  ∀ m : ℕ, 5350 < m → ∃ p : ℕ, 3 ≤ p ∧ p ≤ m ∧
    (p = 3 ∨ p = 5 ∨ Nat.Coprime p 30) ∧ Nat.Coprime (2 * m - p) 30 ∧
    (∀ r : ℕ, r.Prime → 7 ≤ r → r ^ 2 ≤ p → ¬ r ∣ p) ∧
    (∀ r : ℕ, r.Prime → 7 ≤ r → r ^ 2 ≤ 2 * m - p → ¬ r ∣ (2 * m - p))

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hn
  by_cases h : m ≤ 5350
  · exact h1 m hn h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_GoldbachConjecture_goldbach_R1_H2_R1_H2_R1_H2_R1

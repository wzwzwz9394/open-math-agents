import OMAReductions.R_oeis_a053695_R2

/-!
Split H2 at m = 375.
-/

namespace OMA.R_oeis_a053695_R2_H2_R1

open OMA.S_oeis_a053695

def H1 : Prop :=
  ∀ m : ℕ, 75 ≤ m → m ≤ 375 → ∃ x : ℕ, 2 ≤ x ∧ x < 2 ^ (m + 3) ∧
    ∀ y : ℕ, x < y → y < x + (m ^ 2 + 2) / 3 → ¬ y.Prime

def H2 : Prop :=
  ∀ m : ℕ, 375 < m → ∃ x : ℕ, 2 ≤ x ∧ x < 2 ^ (m + 3) ∧
    ∀ y : ℕ, x < y → y < x + (m ^ 2 + 2) / 3 → ¬ y.Prime

theorem main : H1 → H2 → OMA.R_oeis_a053695_R2.H2 := by
  intro h1 h2 m hn
  by_cases h : m ≤ 375
  · exact h1 m hn h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a053695_R2_H2_R1

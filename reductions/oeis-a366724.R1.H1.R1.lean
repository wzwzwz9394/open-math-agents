import OMAReductions.R_oeis_a366724_R1

/-!
Split H1 at x = 300.
-/

namespace OMA.R_oeis_a366724_R1_H1_R1

def H1 : Prop :=
  ∀ x y z : ℕ, x ≤ 300 → x < y → y < z → x + z = 2 * y →
    (x = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧
      24 * (x : ℤ) = ((k : ℤ) - 1) * ((k : ℤ) ^ 3 + 3 * (k : ℤ) ^ 2 - 10 * k + 72)) →
    (y = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧
      24 * (y : ℤ) = ((k : ℤ) - 1) * ((k : ℤ) ^ 3 + 3 * (k : ℤ) ^ 2 - 10 * k + 72)) →
    ¬ (z = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧
      24 * (z : ℤ) = ((k : ℤ) - 1) * ((k : ℤ) ^ 3 + 3 * (k : ℤ) ^ 2 - 10 * k + 72))

def H2 : Prop :=
  ∀ x y z : ℕ, 300 < x → x < y → y < z → x + z = 2 * y →
    (x = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧
      24 * (x : ℤ) = ((k : ℤ) - 1) * ((k : ℤ) ^ 3 + 3 * (k : ℤ) ^ 2 - 10 * k + 72)) →
    (y = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧
      24 * (y : ℤ) = ((k : ℤ) - 1) * ((k : ℤ) ^ 3 + 3 * (k : ℤ) ^ 2 - 10 * k + 72)) →
    ¬ (z = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧
      24 * (z : ℤ) = ((k : ℤ) - 1) * ((k : ℤ) ^ 3 + 3 * (k : ℤ) ^ 2 - 10 * k + 72))

theorem main : H1 → H2 → OMA.R_oeis_a366724_R1.H1 := by
  intro h1 h2 x y z
  by_cases h : x ≤ 300
  · exact h1 x y z h
  · exact h2 x y z (Nat.lt_of_not_ge h)

end OMA.R_oeis_a366724_R1_H1_R1

import OMAReductions.R_oeis_a240809_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a240809_R1_H2_R1

open OMA.S_oeis_a240809

def H1 : Prop :=
  ∀ (k : ℕ), k ≤ 300 → ∀ (f : ℕ → ℕ), 100 ≤ k →
    (∀ m, 1 ≤ m → m ≤ 4 → f m = m) →
    (∀ m, 5 ≤ m → m ≤ 2 * k →
      f (m - 2) < m ∧ f (m - 4) < m ∧
      f m = f (m - f (m - 2)) + f (m - f (m - 4))) →
    f (2 * k - 1) < 2 * k + 1 ∧ f (2 * k - 3) < 2 * k + 1

def H2 : Prop :=
  ∀ (k : ℕ), 300 < k → ∀ (f : ℕ → ℕ), 100 ≤ k →
    (∀ m, 1 ≤ m → m ≤ 4 → f m = m) →
    (∀ m, 5 ≤ m → m ≤ 2 * k →
      f (m - 2) < m ∧ f (m - 4) < m ∧
      f m = f (m - f (m - 2)) + f (m - f (m - 4))) →
    f (2 * k - 1) < 2 * k + 1 ∧ f (2 * k - 3) < 2 * k + 1

theorem main : H1 → H2 → OMA.R_oeis_a240809_R1.H2 := by
  intro h1 h2 k
  by_cases h : k ≤ 300
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a240809_R1_H2_R1

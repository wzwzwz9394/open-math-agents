import OMAReductions.R_oeis_a240827_R1

/-!
Split H3 at k = 300.
-/

namespace OMA.R_oeis_a240827_R1_H3_R1

open OMA.S_oeis_a240827

def H1 : Prop :=
  ∀ (k : ℕ), k ≤ 300 → ∀ (f : ℕ → ℕ), 100 ≤ k →
    (∀ m, 1 ≤ m → m ≤ 6 → f m = m) →
    (∀ m, 7 ≤ m → m ≤ 3 * k + 1 →
      f (m - 3) < m ∧ f (m - 6) < m ∧
      f m = f (m - f (m - 3)) + f (m - f (m - 6))) →
    f (3 * k - 1) < 3 * k + 2 ∧ f (3 * k - 4) < 3 * k + 2

def H2 : Prop :=
  ∀ (k : ℕ), 300 < k → ∀ (f : ℕ → ℕ), 100 ≤ k →
    (∀ m, 1 ≤ m → m ≤ 6 → f m = m) →
    (∀ m, 7 ≤ m → m ≤ 3 * k + 1 →
      f (m - 3) < m ∧ f (m - 6) < m ∧
      f m = f (m - f (m - 3)) + f (m - f (m - 6))) →
    f (3 * k - 1) < 3 * k + 2 ∧ f (3 * k - 4) < 3 * k + 2

theorem main : H1 → H2 → OMA.R_oeis_a240827_R1.H3 := by
  intro h1 h2 k
  by_cases h : k ≤ 300
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a240827_R1_H3_R1

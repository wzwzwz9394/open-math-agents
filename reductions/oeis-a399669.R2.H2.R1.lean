import OMAReductions.R_oeis_a399669_R2

/-!
Split H2 at n = 405.
-/

namespace OMA.R_oeis_a399669_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 105 < n → n ≤ 405 → 3 ∣ n → n ≠ 165 → ¬ (2 * n - 1).Prime →
    ∃ l p q : ℕ, l.Prime ∧ ¬ l ∣ 2 * n ∧
      (∀ r : ℕ, r.Prime → r < l → r ∣ 2 * n) ∧
      p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 ∧ l + 2 < q ∧ l ∣ q - 2

def H2 : Prop :=
  ∀ n : ℕ, 405 < n → 3 ∣ n → n ≠ 165 → ¬ (2 * n - 1).Prime →
    ∃ l p q : ℕ, l.Prime ∧ ¬ l ∣ 2 * n ∧
      (∀ r : ℕ, r.Prime → r < l → r ∣ 2 * n) ∧
      p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 ∧ l + 2 < q ∧ l ∣ q - 2

theorem main : H1 → H2 → OMA.R_oeis_a399669_R2.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 405
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a399669_R2_H2_R1

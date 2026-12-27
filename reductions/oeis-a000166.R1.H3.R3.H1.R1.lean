import OMAReductions.R_oeis_a000166_R1_H3_R3

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a000166_R1_H3_R3_H1_R1

def H1 : Prop :=
  ∀ n a k : ℕ, n ≤ 300 → 10000 < n → 1 < a → k.Prime → Odd k →
    (Odd n → n % 8 = 1 ∧ k ∣ (n - 1).factorization 2) →
    ¬ (n % 9 = 4 ∨ n % 9 = 7) →
    (∀ p : ℕ, p ≤ 71 → p.Prime →
      p ∣ numDerangements (n % p) → p ^ 2 ∣ numDerangements (n % p ^ 2)) →
    (∀ p : ℕ, (p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29) →
      p ∣ n - 1 → p ^ 2 ∣ n - 1) →
    (∀ p : ℕ, p ≤ 71 → p.Prime → p ≠ 3 → p ≠ 11 → p ∣ n - 1 → k ∣ (n - 1).factorization p) →
    ¬ ((n - 1) % 121 = 44 ∧ (n - 1) % 1331 ≠ 649 ∧ k ≠ 3) →
    ¬ 121 ∣ n - 1 → numDerangements n ≠ a ^ k

def H2 : Prop :=
  ∀ n a k : ℕ, 300 < n → 10000 < n → 1 < a → k.Prime → Odd k →
    (Odd n → n % 8 = 1 ∧ k ∣ (n - 1).factorization 2) →
    ¬ (n % 9 = 4 ∨ n % 9 = 7) →
    (∀ p : ℕ, p ≤ 71 → p.Prime →
      p ∣ numDerangements (n % p) → p ^ 2 ∣ numDerangements (n % p ^ 2)) →
    (∀ p : ℕ, (p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29) →
      p ∣ n - 1 → p ^ 2 ∣ n - 1) →
    (∀ p : ℕ, p ≤ 71 → p.Prime → p ≠ 3 → p ≠ 11 → p ∣ n - 1 → k ∣ (n - 1).factorization p) →
    ¬ ((n - 1) % 121 = 44 ∧ (n - 1) % 1331 ≠ 649 ∧ k ≠ 3) →
    ¬ 121 ∣ n - 1 → numDerangements n ≠ a ^ k

theorem main : H1 → H2 → OMA.R_oeis_a000166_R1_H3_R3.H1 := by
  intro h1 h2 n a k
  by_cases h : n ≤ 300
  · exact h1 n a k h
  · exact h2 n a k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a000166_R1_H3_R3_H1_R1
